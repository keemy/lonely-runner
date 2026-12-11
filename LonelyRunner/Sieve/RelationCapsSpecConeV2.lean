module

public import LonelyRunner.Sieve.RelationCapsSpecCone

@[expose] public section

/-!
# Zero-Enumeration Spectral-Cone v2 (`V3`) Algebraic `scCap` Formalization

Formalizes the three zero-enumeration algebraic upgrades (`V1`, `V2`, `V3`) on top of
`LonelyRunner.Sieve.RelationCapsSpecCone` (`Theorem 3C`):

1. **Rank-2 Spectral Cone (`spectral_cone_rank2_ineq`):**
   Extracts `0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ μ_m` and orthonormal eigenvectors `u₁, u₂` from
   `Matrix.IsHermitian.spectral_theorem` with both Rank-1 (`P₁ = u₁ u₁ᵀ`) and Rank-2
   (`P₂ = u₁ u₁ᵀ + u₂ u₂ᵀ`) quadratic-form lower bounds.
2. **Exact 2-Multiplier AM-GM Duals (`checkInfeasLow`, `checkInfeasHigh`, `checkQ1Dual`, `checkQ2Dual`):**
   Zero-duality-gap pure-`ℕ` certificates over arbitrary `λ₂` partitions `[lo/1000, hi/1000]`.
3. **Signature-Orbit Invariants, Heterogeneous `D^{1/2}` Scaling & Unified Block-Bessel Projection:**
   - Universal Heterogeneous Cauchy–Schwarz (`card_het_cone_le`) for all `|S| ≥ 2` buckets
     (including non-unit `|S| = 2, 4` and `|S| = 7`).
   - Exact closed-form Block-Bessel Projection (`P_r² = P_r`, `K = 1, 2, 3`, `r = 1, 2`),
     Global Centered Spectral-Frobenius (`global_sf_cap`), Markov/diagonal trace, support-existence
     filters, and `coneWt3Cap` reuse.
   - Coupled `P₁ ≤ P₂` adaptive sub-box enclosures + polynomial-only Joint Rank-1 Pairwise
     Exclusivity (`r1_buckets_incompat_sound`) with independent-set covers.
4. **Kernel-Verified `scCapConeV2_{17..20}` Tables (`k = 18..21`):**
   Dominates `scCapCone{17..20}` universally (`scCapConeV2_dominates_scCapCone`) and provides
   drop-in soundness theorems `rankR_det_le_scCapConeV2_{17..20}`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
pure kernel verification (`decide +kernel`), and zero warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV2

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone

/-! ## §1. Rank-2 Spectral-Cone Decomposition (`λ₁ ≤ λ₂ ≤ λ₃ ≤ μ_m`) -/

section Rank2SpectralCone

/-- **Rank-2 Spectral-Cone Decomposition via `Matrix.IsHermitian.spectral_theorem`:**
For any `j ≥ 3` and positive-definite symmetric matrix `M : Matrix (Fin j) (Fin j) ℝ` with
`M.trace = j`, there exist eigenvalues `0 < λ₁ ≤ λ₂ ≤ λ₃`, remaining eigenvalues
`μ : Fin (j - 3) → ℝ` with `∀ m, λ₃ ≤ μ m`, and orthonormal eigenvectors `u₁, u₂ : Fin j → ℝ`
such that:
1. `λ₁ + λ₂ + λ₃ + ∑ m, μ m = j`,
2. `λ₁ * λ₂ * λ₃ * ∏ m, μ m = M.det`,
3. Rank-1 bound: `λ₂ ‖y‖² - yᵀ M y ≤ (λ₂ - λ₁) (u₁ · y)²`,
4. Rank-2 bound: `λ₃ ‖y‖² - yᵀ M y ≤ (λ₃ - λ₁) ((u₁ · y)² + (u₂ · y)²)`. -/
theorem spectral_cone_rank2_ineq {j : ℕ} (hj3 : 3 ≤ j)
    {M : Matrix (Fin j) (Fin j) ℝ} (hM : M.PosDef) (htr : M.trace = (j : ℝ)) :
    ∃ (lam1 lam2 lam3 : ℝ) (μ : Fin (j - 3) → ℝ) (u1 u2 : Fin j → ℝ),
      0 < lam1 ∧ lam1 ≤ lam2 ∧ lam2 ≤ lam3 ∧ (∀ m : Fin (j - 3), lam3 ≤ μ m) ∧
      (∑ i : Fin j, (u1 i) ^ 2 = 1) ∧
      (∑ i : Fin j, (u2 i) ^ 2 = 1) ∧
      (∑ i : Fin j, u1 i * u2 i = 0) ∧
      (lam1 + lam2 + lam3 + ∑ m : Fin (j - 3), μ m = (j : ℝ)) ∧
      (lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m = M.det) ∧
      (∀ y : Fin j → ℝ,
        lam2 * (∑ i : Fin j, (y i) ^ 2) - (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k) ≤
          (lam2 - lam1) * (∑ i : Fin j, u1 i * y i) ^ 2) ∧
      (∀ y : Fin j → ℝ,
        lam3 * (∑ i : Fin j, (y i) ^ 2) - (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k) ≤
          (lam3 - lam1) * ((∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2)) := by
  classical
  have hH : M.IsHermitian := hM.isHermitian
  let ev : Fin j → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin j, 0 < ev i := fun i => hM.eigenvalues_pos i
  let σ : Equiv.Perm (Fin j) := Tuple.sort ev
  have hmono : Monotone (ev ∘ σ) := Tuple.monotone_sort ev
  let i0 : Fin j := ⟨0, by omega⟩
  let i1 : Fin j := ⟨1, by omega⟩
  let i2 : Fin j := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let lam1 : ℝ := ev (σ i0)
  let lam2 : ℝ := ev (σ i1)
  let lam3 : ℝ := ev (σ i2)
  let μ : Fin (j - 3) → ℝ := fun m => ev (σ ⟨m.1 + 3, by omega⟩)
  let b := hH.eigenvectorBasis
  let u1 : Fin j → ℝ := fun i => (b (σ i0)).ofLp i
  let u2 : Fin j → ℝ := fun i => (b (σ i1)).ofLp i
  have hlam1_pos : 0 < lam1 := hev_pos _
  have hlam12 : lam1 ≤ lam2 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hlam23 : lam2 ≤ lam3 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hμ_ge : ∀ m : Fin (j - 3), lam3 ≤ μ m := fun m =>
    hmono (Fin.mk_le_mk.mpr (by omega))
  have hu1_norm : ∑ i : Fin j, (u1 i) ^ 2 = 1 := by
    have hn : ‖b (σ i0)‖ = 1 := b.orthonormal.1 _
    have hsq : ‖b (σ i0)‖ ^ 2 = ∑ i : Fin j, (u1 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [u1, Real.norm_eq_abs, sq_abs]
    linarith [show ‖b (σ i0)‖ ^ 2 = 1 by rw [hn]; ring]
  have hu2_norm : ∑ i : Fin j, (u2 i) ^ 2 = 1 := by
    have hn : ‖b (σ i1)‖ = 1 := b.orthonormal.1 _
    have hsq : ‖b (σ i1)‖ ^ 2 = ∑ i : Fin j, (u2 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [u2, Real.norm_eq_abs, sq_abs]
    linarith [show ‖b (σ i1)‖ ^ 2 = 1 by rw [hn]; ring]
  have hu12_orth : ∑ i : Fin j, u1 i * u2 i = 0 := by
    have horth : @inner ℝ _ _ (b (σ i0)) (b (σ i1)) = 0 :=
      b.orthonormal.2 (fun heq => h01 (σ.injective heq))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [u1, u2, dotProduct, star_trivial, mul_comm] using horth
  have htr_ev : ∑ i : Fin j, ev (σ i) = (j : ℝ) := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [htr] at h1
    rw [Equiv.sum_comp σ ev]
    simpa [ev] using h1.symm
  have hdet_ev : ∏ i : Fin j, ev (σ i) = M.det := by
    have h1 := hH.det_eq_prod_eigenvalues
    rw [Equiv.prod_comp σ ev]
    simpa [ev] using h1.symm
  let S3 : Finset (Fin j) := ((Finset.univ.erase i0).erase i1).erase i2
  have hsum_split : lam1 + lam2 + lam3 + ∑ m : Fin (j - 3), μ m = ∑ i : Fin j, ev (σ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
    have hbij : ∑ m : Fin (j - 3), μ m = ∑ i ∈ S3, ev (σ i) := by
      refine Finset.sum_bij (fun (m : Fin (j - 3)) _ => (⟨m.1 + 3, by omega⟩ : Fin j))
        (fun m _ => Finset.mem_erase.mpr ⟨by simp [i2, Fin.ext_iff],
          Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩⟩)
        (fun a₁ _ a₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun i hi => by
          have hne2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hne1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          exact ⟨⟨i.1 - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]; dsimp only [lam1, lam2, lam3, S3]; ring
  have hprod_split : lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m = ∏ i : Fin j, ev (σ i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
    have hbij : ∏ m : Fin (j - 3), μ m = ∏ i ∈ S3, ev (σ i) := by
      refine Finset.prod_bij (fun (m : Fin (j - 3)) _ => (⟨m.1 + 3, by omega⟩ : Fin j))
        (fun m _ => Finset.mem_erase.mpr ⟨by simp [i2, Fin.ext_iff],
          Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩⟩)
        (fun a₁ _ a₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun i hi => by
          have hne2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hne1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          exact ⟨⟨i.1 - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]; dsimp only [lam1, lam2, lam3, S3]; ring
  have hspec_all : ∀ y : Fin j → ℝ,
      let z : Fin j → ℝ := fun a => ∑ i : Fin j, (b (σ a)).ofLp i * y i
      (∑ a : Fin j, (z a) ^ 2 = ∑ i : Fin j, (y i) ^ 2) ∧
      (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k = ∑ a : Fin j, ev (σ a) * (z a) ^ 2) := by
    intro y z
    let yE : EuclideanSpace ℝ (Fin j) := WithLp.toLp 2 y
    have hz_inner : ∀ a : Fin j, z a = @inner ℝ _ _ (b (σ a)) yE := fun a => by
      simp only [z, yE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
    constructor
    · have h1 : ∑ a : Fin j, (z a) ^ 2 = ∑ a : Fin j, ‖@inner ℝ _ _ (b a) yE‖ ^ 2 := by
        have hperm : ∑ a : Fin j, (z a) ^ 2 = ∑ a : Fin j, (@inner ℝ _ _ (b (σ a)) yE) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by rw [hz_inner]
        rw [hperm, Equiv.sum_comp σ (fun a => (@inner ℝ _ _ (b a) yE) ^ 2)]
        refine Finset.sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [h1, b.sum_sq_norm_inner_right yE, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [yE, Real.norm_eq_abs, sq_abs]
    · have hst := hH.spectral_theorem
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
              calc ∑ i : Fin j, ∑ k : Fin j, ∑ a : Fin j,
                      ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k)
                  = ∑ i : Fin j, ∑ a : Fin j, ∑ k : Fin j,
                      ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ a : Fin j, ∑ i : Fin j, ∑ k : Fin j,
                      ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) := Finset.sum_comm
                _ = ∑ a : Fin j, ev a * (∑ i : Fin j, (b a).ofLp i * y i) * (∑ k : Fin j, (b a).ofLp k * y k) := by
                      refine Finset.sum_congr rfl fun a _ => ?_
                      symm; rw [Finset.mul_sum (a := ev a), Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin j, ev a * (∑ i : Fin j, (b a).ofLp i * y i) ^ 2 :=
              Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
              symm; exact Equiv.sum_comp σ (fun a => ev a * (∑ i : Fin j, (b a).ofLp i * y i) ^ 2)
  refine ⟨lam1, lam2, lam3, μ, u1, u2, hlam1_pos, hlam12, hlam23, hμ_ge,
    hu1_norm, hu2_norm, hu12_orth, hsum_split.trans htr_ev, hprod_split.trans hdet_ev, ?_, ?_⟩
  · -- Rank-1 bound
    intro y
    obtain ⟨hparseval, hspec_quad⟩ := hspec_all y
    let z : Fin j → ℝ := fun a => ∑ i : Fin j, (b (σ a)).ofLp i * y i
    change lam2 * (∑ i : Fin j, (y i) ^ 2) - (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k) ≤
      (lam2 - lam1) * (z i0) ^ 2
    rw [hspec_quad, ← hparseval]
    have hge_rest : ∀ a ∈ Finset.univ.erase i0, lam2 * (z a) ^ 2 ≤ ev (σ a) * (z a) ^ 2 := fun a ha => by
      have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      exact mul_le_mul_of_nonneg_right (hmono (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
    have hsum_ge : lam1 * (z i0) ^ 2 + lam2 * ∑ a ∈ Finset.univ.erase i0, (z a) ^ 2 ≤
        ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun a => ev (σ a) * (z a) ^ 2) (Finset.mem_univ i0),
          Finset.mul_sum]
      exact add_le_add_right (Finset.sum_le_sum hge_rest) _
    have hsplit_z : (z i0) ^ 2 + ∑ a ∈ Finset.univ.erase i0, (z a) ^ 2 = ∑ a : Fin j, (z a) ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun a => (z a) ^ 2) (Finset.mem_univ i0)
    nlinarith
  · -- Rank-2 bound
    intro y
    obtain ⟨hparseval, hspec_quad⟩ := hspec_all y
    let z : Fin j → ℝ := fun a => ∑ i : Fin j, (b (σ a)).ofLp i * y i
    change lam3 * (∑ i : Fin j, (y i) ^ 2) - (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k) ≤
      (lam3 - lam1) * ((z i0) ^ 2 + (z i1) ^ 2)
    rw [hspec_quad, ← hparseval]
    have hge_rest : ∀ a ∈ (Finset.univ.erase i0).erase i1, lam3 * (z a) ^ 2 ≤ ev (σ a) * (z a) ^ 2 := fun a ha => by
      have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
      exact mul_le_mul_of_nonneg_right (hmono (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
    have hsum_ge : lam1 * (z i0) ^ 2 + lam1 * (z i1) ^ 2 +
        lam3 * ∑ a ∈ (Finset.univ.erase i0).erase i1, (z a) ^ 2 ≤
        ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun a => ev (σ a) * (z a) ^ 2) (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => ev (σ a) * (z a) ^ 2)
              (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
          Finset.mul_sum]
      have h12_z : lam1 * (z i1) ^ 2 ≤ lam2 * (z i1) ^ 2 :=
        mul_le_mul_of_nonneg_right hlam12 (sq_nonneg _)
      have hrest := Finset.sum_le_sum hge_rest
      dsimp only [lam1, lam2] at h12_z ⊢
      linarith
    have hsplit_z : (z i0) ^ 2 + (z i1) ^ 2 + ∑ a ∈ (Finset.univ.erase i0).erase i1, (z a) ^ 2 =
        ∑ a : Fin j, (z a) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun a => (z a) ^ 2) (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => (z a) ^ 2)
              (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
          add_assoc]
    nlinarith

end Rank2SpectralCone

/-! ## §2. Exact Pure-`ℕ` 2-Multiplier AM-GM Dual Certificates & Soundness -/

section AmGmDuals

/-- Standard `j`-term AM-GM inequality on `Fin j → ℝ`. -/
lemma amgm_fin_prod_le {j : ℕ} (hj : 0 < j) (z : Fin j → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i : Fin j, z i ≤ ((∑ i : Fin j, z i) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin j => (1 : ℝ) / (j : ℝ)) z
    (fun _ _ => by positivity) (by simp [ne_of_gt hj_pos]) (fun i _ => hz i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) ham j
  have hlhs : (∏ i : Fin j, z i ^ ((1 : ℝ) / (j : ℝ))) ^ j = ∏ i : Fin j, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    simp [ne_of_gt hj_pos]
  have hrhs : ∑ i : Fin j, (1 : ℝ) / (j : ℝ) * z i = (∑ i : Fin j, z i) / (j : ℝ) := by
    rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- Pure-`ℕ` certificate proving `λ₂ ≤ hi / 1000` is infeasible for `tr = j, det ≥ T / p`. -/
def checkInfeasLow (j T p hi nuNum nuDen : ℕ) : Bool :=
  if j < 2 || hi == 0 || nuDen == 0 || nuNum == 0 then false
  else
    decide ((1000 * j * nuDen + 2 * nuNum * hi) ^ j * p <
      (1000 * j) ^ j * (nuDen + nuNum) ^ 2 * nuDen ^ (j - 2) * T)

/-- Pure-`ℕ` certificate proving `lo / 1000 ≤ λ₂` is infeasible for `tr = j, det ≥ T / p`. -/
def checkInfeasHigh (j T p lo nuNum nuDen : ℕ) : Bool :=
  if j < 2 || lo == 0 then false
  else if 1000 * j ≤ (j - 1) * lo then true
  else if nuDen == 0 || nuDen ≤ nuNum || 1000 * j * nuDen ≤ nuNum * (j - 1) * lo then false
  else
    decide ((1000 * j * nuDen - nuNum * (j - 1) * lo) ^ j * p <
      (1000 * j) ^ j * (nuDen - nuNum) ^ (j - 1) * nuDen * T)

/-- Pure-`ℕ` 2-multiplier AM-GM dual certificate proving `lo / 1000 ≤ λ₂ → (u₁ · y)² ≥ q1 / 1000`. -/
def checkQ1Dual (j ss w T p lo q1 : ℕ) (useHalf : Bool) (mNum nNum multDen : ℕ) : Bool :=
  if j < 3 || w == 0 || multDen == 0 || q1 == 0 || 1000 * ss ≤ q1 then false
  else if useHalf && 1000 * ss < 2 * q1 then false
  else
    let W := 1000 * w
    let a1 := if useHalf then 500 * ss else q1
    let a2 := if useHalf then 500 * ss else 1000 * ss - q1
    let dw := multDen * W
    if dw + mNum * a2 ≤ nNum * W then false
    else if 1000 * j * multDen + 1000 * mNum ≤ nNum * lo then false
    else
      let sNum := 1000 * j * multDen + 1000 * mNum - nNum * lo
      decide (sNum ^ j * (dw * dw) * p <
        (1000 * j * multDen) ^ j * (dw + mNum * a1) * (dw + mNum * a2 - nNum * W) * T)

/-- Pure-`ℕ` 2-multiplier AM-GM dual certificate proving `λ₂ ≤ hi / 1000 → (u₁·y)² + (u₂·y)² ≥ q2 / 1000`. -/
def checkQ2Dual (j ss w T p hi q2 mode mNum nNum multDen : ℕ) : Bool :=
  if j < 4 || w == 0 || hi == 0 || multDen == 0 || q2 == 0 || 1000 * ss ≤ q2 then false
  else
    let W6 := 6000 * w
    let S6 := 6000 * ss
    let q2_6 := 6 * q2
    let (ok, c1, c2, c3) :=
      if mode == 0 then (true, q2_6, 0, S6 - q2_6)
      else if mode == 1 then
        let half := (S6 - q2_6) / 2
        (true, q2_6, half, half)
      else if mode == 2 then
        let third := 2000 * ss
        (decide (q2_6 ≤ third), third, third, third)
      else (false, 0, 0, 0)
    if !ok then false
    else
      let dw := multDen * W6
      let sNum := 1000 * j * multDen + 1000 * mNum + nNum * hi
      decide (sNum ^ j * (dw * dw * dw) * p <
        (1000 * j * multDen) ^ j * (dw + mNum * c1) * (dw + mNum * c2 + nNum * W6) * (dw + mNum * c3) * T)

/-- Helper: split a `Fin j` function with custom entries at indices `0, 1` and tail `μ : Fin (j - 2) → ℝ`. -/
private lemma fin_sum_prod_split2 {j : ℕ} (hj2 : 2 ≤ j) (x0 x1 : ℝ) (tail : Fin (j - 2) → ℝ) :
    let z : Fin j → ℝ := fun i =>
      if h0 : i.1 = 0 then x0 else if h1 : i.1 = 1 then x1 else tail ⟨i.1 - 2, by omega⟩
    (∑ i : Fin j, z i = x0 + x1 + ∑ m : Fin (j - 2), tail m) ∧
    (∏ i : Fin j, z i = x0 * x1 * ∏ m : Fin (j - 2), tail m) := by
  intro z
  let i0 : Fin j := ⟨0, by omega⟩
  let i1 : Fin j := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hz0 : z i0 = x0 := by simp [z, i0]
    have hz1 : z i1 = x1 := by simp [z, i1]
    rw [hz0, hz1, add_assoc]; congr 1; congr 1
    refine Finset.sum_bij (fun i hi =>
      (⟨i.1 - 2, by
        have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        omega⟩ : Fin (j - 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
        have h0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
        have h1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
        have h0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun m _ => ⟨⟨m.1 + 2, by omega⟩,
        Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff], Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [z, h0, h1])
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hz0 : z i0 = x0 := by simp [z, i0]
    have hz1 : z i1 = x1 := by simp [z, i1]
    rw [hz0, hz1, mul_assoc]; congr 1; congr 1
    refine Finset.prod_bij (fun i hi =>
      (⟨i.1 - 2, by
        have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        omega⟩ : Fin (j - 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
        have h0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
        have h1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
        have h0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun m _ => ⟨⟨m.1 + 2, by omega⟩,
        Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff], Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [z, h0, h1])

/-- Helper: split a `Fin j` function with custom entries at indices `0, 1, 2` and tail `μ : Fin (j - 3) → ℝ`. -/
private lemma fin_sum_prod_split3 {j : ℕ} (hj3 : 3 ≤ j) (x0 x1 x2 : ℝ) (tail : Fin (j - 3) → ℝ) :
    let z : Fin j → ℝ := fun i =>
      if h0 : i.1 = 0 then x0 else if h1 : i.1 = 1 then x1 else if h2 : i.1 = 2 then x2 else tail ⟨i.1 - 3, by omega⟩
    (∑ i : Fin j, z i = x0 + x1 + x2 + ∑ m : Fin (j - 3), tail m) ∧
    (∏ i : Fin j, z i = x0 * x1 * x2 * ∏ m : Fin (j - 3), tail m) := by
  intro z
  let i0 : Fin j := ⟨0, by omega⟩
  let i1 : Fin j := ⟨1, by omega⟩
  let i2 : Fin j := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
    have hz0 : z i0 = x0 := by simp [z, i0]
    have hz1 : z i1 = x1 := by simp [z, i1]
    have hz2 : z i2 = x2 := by simp [z, i2]
    rw [hz0, hz1, hz2]
    have hrest : ∑ i ∈ ((Finset.univ.erase i0).erase i1).erase i2, z i = ∑ m : Fin (j - 3), tail m := by
      refine Finset.sum_bij (fun i hi =>
        (⟨i.1 - 3, by
          have h2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          omega⟩ : Fin (j - 3)))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h2a : a₁.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
          have h1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
          have h0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).2).1 (Fin.ext h)
          have h2b : a₂.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
          have h1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
          have h0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).2).1 (Fin.ext h)
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
        (fun m _ => ⟨⟨m.1 + 3, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [i2, Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff],
              Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have h2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          simp [z, h0, h1, h2])
    rw [hrest]; ring
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
    have hz0 : z i0 = x0 := by simp [z, i0]
    have hz1 : z i1 = x1 := by simp [z, i1]
    have hz2 : z i2 = x2 := by simp [z, i2]
    rw [hz0, hz1, hz2]
    have hrest : ∏ i ∈ ((Finset.univ.erase i0).erase i1).erase i2, z i = ∏ m : Fin (j - 3), tail m := by
      refine Finset.prod_bij (fun i hi =>
        (⟨i.1 - 3, by
          have h2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          omega⟩ : Fin (j - 3)))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h2a : a₁.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
          have h1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
          have h0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).2).1 (Fin.ext h)
          have h2b : a₂.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
          have h1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
          have h0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).2).1 (Fin.ext h)
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
        (fun m _ => ⟨⟨m.1 + 3, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [i2, Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [i1, Fin.ext_iff],
              Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩⟩⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have h2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
          simp [z, h0, h1, h2])
    rw [hrest]; ring

/-- Soundness of `checkInfeasLow`: if `checkInfeasLow j T p hi nuNum nuDen = true`, then
no spectrum `0 < λ₁ ≤ λ₂ ≤ μ_m` with `tr = j` and `det ≥ T / p` can satisfy `λ₂ ≤ hi / 1000`. -/
theorem infeasLow_sound {j T p hi nuNum nuDen : ℕ} (hp_pos : 0 < p)
    (hchk : checkInfeasLow j T p hi nuNum nuDen = true)
    {lam1 lam2 : ℝ} {μ : Fin (j - 2) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hμ_ge : ∀ m, lam2 ≤ μ m)
    (htr : lam1 + lam2 + ∑ m : Fin (j - 2), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ m)
    (hle : lam2 ≤ (hi : ℝ) / 1000) : False := by
  unfold checkInfeasLow at hchk
  by_cases hg : (j < 2 || hi == 0 || nuDen == 0 || nuNum == 0) = true
  · rw [hg] at hchk; simp at hchk
  have hgf : (j < 2 || hi == 0 || nuDen == 0 || nuNum == 0) = false := Bool.eq_false_iff.mpr hg
  rw [hgf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hgf
  have hj2 : 2 ≤ j := by omega
  have hden_pos : 0 < nuDen := by omega
  let ν : ℝ := (nuNum : ℝ) / (nuDen : ℝ)
  have hν_nn : 0 ≤ ν := by positivity
  let z : Fin j → ℝ := fun i =>
    if h0 : i.1 = 0 then (1 + ν) * lam1
    else if h1 : i.1 = 1 then (1 + ν) * lam2
    else μ ⟨i.1 - 2, by omega⟩
  have hz_nn : ∀ i : Fin j, 0 ≤ z i := fun i => by
    dsimp only [z]; split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (le_of_lt (lt_of_lt_of_le hlam1_pos hlam12))
    · exact le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlam1_pos hlam12) (hμ_ge _))
  obtain ⟨hsum, hprod⟩ := fin_sum_prod_split2 hj2 ((1 + ν) * lam1) ((1 + ν) * lam2) μ
  change ∑ i : Fin j, z i = _ at hsum
  change ∏ i : Fin j, z i = _ at hprod
  have hsum_le : ∑ i : Fin j, z i ≤ (j : ℝ) + 2 * ν * ((hi : ℝ) / 1000) := by
    rw [hsum]
    have h12 : lam1 + lam2 ≤ 2 * ((hi : ℝ) / 1000) := by linarith
    have hmul : ν * (lam1 + lam2) ≤ ν * (2 * ((hi : ℝ) / 1000)) :=
      mul_le_mul_of_nonneg_left h12 hν_nn
    linarith
  have ham := amgm_fin_prod_le (by omega : 0 < j) z hz_nn
  have hprod_ge : (1 + ν) ^ 2 * ((T : ℝ) / (p : ℝ)) ≤ ∏ i : Fin j, z i := by
    rw [hprod]
    have heq : (1 + ν) * lam1 * ((1 + ν) * lam2) * ∏ m, μ m =
        (1 + ν) ^ 2 * (lam1 * lam2 * ∏ m, μ m) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hdet (by positivity)
  have hub : (1 + ν) ^ 2 * ((T : ℝ) / (p : ℝ)) ≤
      (((j : ℝ) + 2 * ν * ((hi : ℝ) / 1000)) / (j : ℝ)) ^ j := by
    refine le_trans hprod_ge (le_trans ham ?_)
    exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hz_nn i) (by positivity))
      (div_le_div_of_nonneg_right hsum_le (by positivity)) j
  -- Clear denominators and contradict `hchk`
  have hdenR : (0 : ℝ) < (nuDen : ℝ) := Nat.cast_pos.mpr hden_pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + ν = ((nuDen + nuNum : ℕ) : ℝ) / (nuDen : ℝ) := by
    dsimp only [ν]; push_cast; field_simp [ne_of_gt hdenR]
  have h2 : ((j : ℝ) + 2 * ν * ((hi : ℝ) / 1000)) / (j : ℝ) =
      ((1000 * j * nuDen + 2 * nuNum * hi : ℕ) : ℝ) / ((1000 * j : ℕ) * (nuDen : ℝ)) := by
    dsimp only [ν]; push_cast; field_simp [ne_of_gt hdenR, ne_of_gt hjR]
  rw [h1, h2, div_pow, div_pow, mul_pow] at hub
  have hscale_pos : (0 : ℝ) < (p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j := by positivity
  have hmul := mul_le_mul_of_nonneg_right hub (le_of_lt hscale_pos)
  have hpow_split : (nuDen : ℝ) ^ j = (nuDen : ℝ) ^ 2 * (nuDen : ℝ) ^ (j - 2) := by
    rw [← pow_add]; congr 1; omega
  have hL : ((nuDen + nuNum : ℕ) : ℝ) ^ 2 / (nuDen : ℝ) ^ 2 * ((T : ℝ) / (p : ℝ)) *
      ((p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) =
      ((1000 * j : ℕ) : ℝ) ^ j * ((nuDen + nuNum : ℕ) : ℝ) ^ 2 * (nuDen : ℝ) ^ (j - 2) * (T : ℝ) := by
    rw [hpow_split]; field_simp [ne_of_gt hdenR, ne_of_gt hpR]
  have hR : ((1000 * j * nuDen + 2 * nuNum * hi : ℕ) : ℝ) ^ j /
      (((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) *
      ((p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) =
      ((1000 * j * nuDen + 2 * nuNum * hi : ℕ) : ℝ) ^ j * (p : ℝ) := by
    have hne1 : ((1000 * j : ℕ) : ℝ) ^ j ≠ 0 := by positivity
    have hne2 : (nuDen : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [hL, hR] at hmul
  have hchkR : ((1000 * j * nuDen + 2 * nuNum * hi : ℕ) : ℝ) ^ j * (p : ℝ) <
      ((1000 * j : ℕ) : ℝ) ^ j * ((nuDen + nuNum : ℕ) : ℝ) ^ 2 * (nuDen : ℝ) ^ (j - 2) * (T : ℝ) := by
    exact_mod_cast hchk
  linarith

/-- Soundness of `checkInfeasHigh`: if `checkInfeasHigh j T p lo nuNum nuDen = true`, then
no spectrum `0 < λ₁ ≤ λ₂ ≤ μ_m` with `tr = j` and `det ≥ T / p` can satisfy `lo / 1000 ≤ λ₂`. -/
theorem infeasHigh_sound {j T p lo nuNum nuDen : ℕ} (hp_pos : 0 < p)
    (hchk : checkInfeasHigh j T p lo nuNum nuDen = true)
    {lam1 lam2 : ℝ} {μ : Fin (j - 2) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hμ_ge : ∀ m, lam2 ≤ μ m)
    (htr : lam1 + lam2 + ∑ m : Fin (j - 2), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ m)
    (hge : (lo : ℝ) / 1000 ≤ lam2) : False := by
  unfold checkInfeasHigh at hchk
  by_cases hg1 : (j < 2 || lo == 0) = true
  · rw [hg1] at hchk; simp at hchk
  have hg1f : (j < 2 || lo == 0) = false := Bool.eq_false_iff.mpr hg1
  rw [hg1f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hg1f
  by_cases hg2 : 1000 * j ≤ (j - 1) * lo
  · have hj2 : 2 ≤ j := by omega
    have hsum_tail : ((j - 2 : ℕ) : ℝ) * lam2 ≤ ∑ m : Fin (j - 2), μ m := by
      calc ((j - 2 : ℕ) : ℝ) * lam2 = ∑ _m : Fin (j - 2), lam2 := by simp
        _ ≤ ∑ m : Fin (j - 2), μ m := Finset.sum_le_sum fun m _ => hμ_ge m
    have hge_all : ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000) ≤ lam2 + ∑ m : Fin (j - 2), μ m := by
      have hcast : ((j - 1 : ℕ) : ℝ) = 1 + ((j - 2 : ℕ) : ℝ) := by
        have : j - 1 = 1 + (j - 2) := by omega
        rw [this]; push_cast; rfl
      rw [hcast]; nlinarith
    have hbig : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000) := by
      have h1 : ((1000 * j : ℕ) : ℝ) ≤ (((j - 1) * lo : ℕ) : ℝ) := by exact_mod_cast hg2
      push_cast at h1; linarith
    linarith
  · simp only [hg2, ↓reduceIte] at hchk
    by_cases hg3 : (nuDen == 0 || nuDen ≤ nuNum || 1000 * j * nuDen ≤ nuNum * (j - 1) * lo) = true
    · simp [hg3] at hchk
    have hg3f : (nuDen == 0 || nuDen ≤ nuNum || 1000 * j * nuDen ≤ nuNum * (j - 1) * lo) = false :=
      Bool.eq_false_iff.mpr hg3
    rw [hg3f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hg3f
    have hj2 : 2 ≤ j := by omega
    have hden_pos : 0 < nuDen := by omega
    have hnum_lt : nuNum < nuDen := by omega
    have hrem_pos : nuNum * (j - 1) * lo < 1000 * j * nuDen := by omega
    let ν : ℝ := (nuNum : ℝ) / (nuDen : ℝ)
    have hν_nn : 0 ≤ ν := by positivity
    have h1ν_pos : 0 < 1 - ν := by
      dsimp only [ν]; rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hden_pos)]; exact_mod_cast hnum_lt
    let z : Fin j → ℝ := fun i =>
      if h0 : i.1 = 0 then lam1
      else if h1 : i.1 = 1 then (1 - ν) * lam2
      else (1 - ν) * μ ⟨i.1 - 2, by omega⟩
    have hz_nn : ∀ i : Fin j, 0 ≤ z i := fun i => by
      dsimp only [z]; split_ifs
      · exact le_of_lt hlam1_pos
      · exact mul_nonneg (le_of_lt h1ν_pos) (le_of_lt (lt_of_lt_of_le hlam1_pos hlam12))
      · exact mul_nonneg (le_of_lt h1ν_pos) (le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlam1_pos hlam12) (hμ_ge _)))
    obtain ⟨hsum, hprod⟩ := fin_sum_prod_split2 hj2 lam1 ((1 - ν) * lam2) (fun m => (1 - ν) * μ m)
    change ∑ i : Fin j, z i = _ at hsum
    change ∏ i : Fin j, z i = _ at hprod
    have hsum_tail : ((j - 2 : ℕ) : ℝ) * lam2 ≤ ∑ m : Fin (j - 2), μ m := by
      calc ((j - 2 : ℕ) : ℝ) * lam2 = ∑ _m : Fin (j - 2), lam2 := by simp
        _ ≤ ∑ m : Fin (j - 2), μ m := Finset.sum_le_sum fun m _ => hμ_ge m
    have hge_all : ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000) ≤ lam2 + ∑ m : Fin (j - 2), μ m := by
      have hcast : ((j - 1 : ℕ) : ℝ) = 1 + ((j - 2 : ℕ) : ℝ) := by
        have : j - 1 = 1 + (j - 2) := by omega
        rw [this]; push_cast; rfl
      rw [hcast]; nlinarith
    have hsum_le : ∑ i : Fin j, z i ≤ (j : ℝ) - ν * ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000) := by
      rw [hsum, ← Finset.mul_sum]
      have hmul : ν * (((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000)) ≤ ν * (lam2 + ∑ m : Fin (j - 2), μ m) :=
        mul_le_mul_of_nonneg_left hge_all hν_nn
      linarith
    have hprod_eq : ∏ i : Fin j, z i = (1 - ν) ^ (j - 1) * (lam1 * lam2 * ∏ m : Fin (j - 2), μ m) := by
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow : (1 - ν) * (1 - ν) ^ (j - 2) = (1 - ν) ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      calc lam1 * ((1 - ν) * lam2) * ((1 - ν) ^ (j - 2) * ∏ m, μ m)
          = ((1 - ν) * (1 - ν) ^ (j - 2)) * (lam1 * lam2 * ∏ m, μ m) := by ring
        _ = (1 - ν) ^ (j - 1) * (lam1 * lam2 * ∏ m, μ m) := by rw [hpow]
    have ham := amgm_fin_prod_le (by omega : 0 < j) z hz_nn
    have hub : (1 - ν) ^ (j - 1) * ((T : ℝ) / (p : ℝ)) ≤
        (((j : ℝ) - ν * ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000)) / (j : ℝ)) ^ j := by
      refine le_trans (mul_le_mul_of_nonneg_left hdet (pow_nonneg (le_of_lt h1ν_pos) _)) ?_
      rw [← hprod_eq]
      refine le_trans ham ?_
      exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hz_nn i) (by positivity))
        (div_le_div_of_nonneg_right hsum_le (by positivity)) j
    have hdenR : (0 : ℝ) < (nuDen : ℝ) := Nat.cast_pos.mpr hden_pos
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 - ν = ((nuDen - nuNum : ℕ) : ℝ) / (nuDen : ℝ) := by
      dsimp only [ν]; rw [Nat.cast_sub (le_of_lt hnum_lt)]; field_simp [ne_of_gt hdenR]
    have h2 : ((j : ℝ) - ν * ((j - 1 : ℕ) : ℝ) * ((lo : ℝ) / 1000)) / (j : ℝ) =
        ((1000 * j * nuDen - nuNum * (j - 1) * lo : ℕ) : ℝ) / ((1000 * j : ℕ) * (nuDen : ℝ)) := by
      dsimp only [ν]; rw [Nat.cast_sub (le_of_lt hrem_pos)]; push_cast
      field_simp [ne_of_gt hdenR, ne_of_gt hjR]
    rw [h1, h2, div_pow, div_pow, mul_pow] at hub
    have hscale_pos : (0 : ℝ) < (p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j := by positivity
    have hmul := mul_le_mul_of_nonneg_right hub (le_of_lt hscale_pos)
    have hpow_split : (nuDen : ℝ) ^ j = (nuDen : ℝ) ^ (j - 1) * (nuDen : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hL : ((nuDen - nuNum : ℕ) : ℝ) ^ (j - 1) / (nuDen : ℝ) ^ (j - 1) * ((T : ℝ) / (p : ℝ)) *
        ((p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) =
        ((1000 * j : ℕ) : ℝ) ^ j * ((nuDen - nuNum : ℕ) : ℝ) ^ (j - 1) * (nuDen : ℝ) * (T : ℝ) := by
      rw [hpow_split]; field_simp [ne_of_gt hdenR, ne_of_gt hpR]
    have hR : ((1000 * j * nuDen - nuNum * (j - 1) * lo : ℕ) : ℝ) ^ j /
        (((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) *
        ((p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j * (nuDen : ℝ) ^ j) =
        ((1000 * j * nuDen - nuNum * (j - 1) * lo : ℕ) : ℝ) ^ j * (p : ℝ) := by
      have hne1 : ((1000 * j : ℕ) : ℝ) ^ j ≠ 0 := by positivity
      have hne2 : (nuDen : ℝ) ^ j ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hL, hR] at hmul
    have hchkR : ((1000 * j * nuDen - nuNum * (j - 1) * lo : ℕ) : ℝ) ^ j * (p : ℝ) <
        ((1000 * j : ℕ) : ℝ) ^ j * ((nuDen - nuNum : ℕ) : ℝ) ^ (j - 1) * (nuDen : ℝ) * (T : ℝ) := by
      exact_mod_cast hchk
    linarith

/-- Soundness of `checkQ1Dual`: proves `(q1 : ℝ) / 1000 ≤ dotSq` whenever `lo / 1000 ≤ λ₂`
and `λ₂ * ss - w ≤ (λ₂ - λ₁) * dotSq`. -/
theorem q1Dual_sound {j ss w T p lo q1 : ℕ} {useHalf : Bool} {mNum nNum multDen : ℕ}
    (hp_pos : 0 < p)
    (hchk : checkQ1Dual j ss w T p lo q1 useHalf mNum nNum multDen = true)
    {lam1 lam2 : ℝ} {μ : Fin (j - 2) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hμ_ge : ∀ m, lam2 ≤ μ m)
    (htr : lam1 + lam2 + ∑ m : Fin (j - 2), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ m)
    (hlo : (lo : ℝ) / 1000 ≤ lam2)
    {dotSq : ℝ} (hcone : lam2 * (ss : ℝ) - (w : ℝ) ≤ (lam2 - lam1) * dotSq) :
    (q1 : ℝ) / 1000 ≤ dotSq := by
  unfold checkQ1Dual at hchk
  by_cases hg1 : (j < 3 || w == 0 || multDen == 0 || q1 == 0 || 1000 * ss ≤ q1) = true
  · simp [hg1] at hchk
  have hg1f : (j < 3 || w == 0 || multDen == 0 || q1 == 0 || 1000 * ss ≤ q1) = false := Bool.eq_false_iff.mpr hg1
  rw [hg1f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hg1f
  by_cases hg2 : (useHalf && 1000 * ss < 2 * q1) = true
  · simp [hg2] at hchk
  have hg2f : (useHalf && 1000 * ss < 2 * q1) = false := Bool.eq_false_iff.mpr hg2
  rw [hg2f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hj3 : 3 ≤ j := by omega
  have hw_pos : 0 < w := by omega
  have hmd_pos : 0 < multDen := by omega
  have hq_lt : q1 < 1000 * ss := by omega
  set W := 1000 * w
  set a1 := if useHalf then 500 * ss else q1
  set a2 := if useHalf then 500 * ss else 1000 * ss - q1
  set dw := multDen * W
  set sNum := 1000 * j * multDen + 1000 * mNum - nNum * lo
  have hW_pos : 0 < W := by positivity
  have hdw_pos : 0 < dw := by positivity
  by_cases hg3 : dw + mNum * a2 ≤ nNum * W
  · simp [hg3] at hchk
  simp only [hg3, ↓reduceIte] at hchk
  by_cases hg4 : 1000 * j * multDen + 1000 * mNum ≤ nNum * lo
  · simp [hg4] at hchk
  simp only [hg4, ↓reduceIte, decide_eq_true_eq] at hchk
  have hw2_posN : nNum * W < dw + mNum * a2 := by omega
  have hsNum_posN : nNum * lo < 1000 * j * multDen + 1000 * mNum := by omega
  by_contra hlt
  push Not at hlt
  have hWR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hmdR : (0 : ℝ) < (multDen : ℝ) := Nat.cast_pos.mpr hmd_pos
  have hdwR : (0 : ℝ) < (dw : ℝ) := Nat.cast_pos.mpr hdw_pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Deduce `(a1 / W) * lam1 + (a2 / W) * lam2 ≤ 1`
  have hlin0 : ((q1 : ℝ) / (W : ℝ)) * lam1 + (((1000 * ss - q1 : ℕ) : ℝ) / (W : ℝ)) * lam2 ≤ 1 := by
    have hmul : (lam2 - lam1) * dotSq ≤ (lam2 - lam1) * ((q1 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (sub_nonneg.mpr hlam12)
    have hsub : ((1000 * ss - q1 : ℕ) : ℝ) = 1000 * (ss : ℝ) - (q1 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hq_lt)]; push_cast; rfl
    rw [hsub]
    have hW_eq : (W : ℝ) = 1000 * (w : ℝ) := by dsimp only [W]; push_cast; rfl
    rw [hW_eq]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one (by positivity)]
    linarith
  have hlin : ((a1 : ℝ) / (W : ℝ)) * lam1 + ((a2 : ℝ) / (W : ℝ)) * lam2 ≤ 1 := by
    dsimp only [a1, a2]
    cases useHalf
    · simpa using hlin0
    · simp only [Bool.true_and, decide_eq_true_eq, not_lt] at hg2
      simp only [↓reduceIte]
      have hdiff : ((q1 : ℝ) / (W : ℝ)) ≤ ((500 * ss : ℕ) : ℝ) / (W : ℝ) := by
        rw [div_le_div_iff_of_pos_right hWR]
        have : (2 * q1 : ℝ) ≤ (1000 * ss : ℝ) := by exact_mod_cast hg2
        push_cast; linarith
      have hsum_a : ((q1 : ℝ) / (W : ℝ)) + (((1000 * ss - q1 : ℕ) : ℝ) / (W : ℝ)) =
          ((500 * ss : ℕ) : ℝ) / (W : ℝ) + ((500 * ss : ℕ) : ℝ) / (W : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hq_lt)]; push_cast; ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam12) (sub_nonneg.mpr hdiff)]
  -- Step 2: Apply AM-GM with `μ_m = mNum / multDen`, `ν_m = nNum / multDen`
  let muR : ℝ := (mNum : ℝ) / (multDen : ℝ)
  let nuR : ℝ := (nNum : ℝ) / (multDen : ℝ)
  have hmuR_nn : 0 ≤ muR := by positivity
  have hnuR_nn : 0 ≤ nuR := by positivity
  let w1 : ℝ := 1 + muR * ((a1 : ℝ) / (W : ℝ))
  let w2 : ℝ := 1 + muR * ((a2 : ℝ) / (W : ℝ)) - nuR
  have hw1_eq : w1 = ((dw + mNum * a1 : ℕ) : ℝ) / (dw : ℝ) := by
    dsimp only [w1, muR, dw]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hWR]
  have hw2_eq : w2 = ((dw + mNum * a2 - nNum * W : ℕ) : ℝ) / (dw : ℝ) := by
    dsimp only [w2, muR, nuR]
    rw [Nat.cast_sub (le_of_lt hw2_posN)]; dsimp only [dw]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hWR]
  have hw1_pos : 0 < w1 := by rw [hw1_eq]; positivity
  have hw2_pos : 0 < w2 := by
    rw [hw2_eq]; exact div_pos (Nat.cast_pos.mpr (by omega)) hdwR
  let z : Fin j → ℝ := fun i =>
    if h0 : i.1 = 0 then w1 * lam1 else if h1 : i.1 = 1 then w2 * lam2 else μ ⟨i.1 - 2, by omega⟩
  have hz_nn : ∀ i : Fin j, 0 ≤ z i := fun i => by
    dsimp only [z]; split_ifs
    · exact le_of_lt (mul_pos hw1_pos hlam1_pos)
    · exact le_of_lt (mul_pos hw2_pos (lt_of_lt_of_le hlam1_pos hlam12))
    · exact le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlam1_pos hlam12) (hμ_ge _))
  obtain ⟨hsum, hprod⟩ := fin_sum_prod_split2 (by omega : 2 ≤ j) (w1 * lam1) (w2 * lam2) μ
  change ∑ i : Fin j, z i = _ at hsum
  change ∏ i : Fin j, z i = _ at hprod
  have hsum_le : ∑ i : Fin j, z i ≤ (j : ℝ) + muR - nuR * ((lo : ℝ) / 1000) := by
    rw [hsum]
    have hmul1 : muR * (((a1 : ℝ) / (W : ℝ)) * lam1 + ((a2 : ℝ) / (W : ℝ)) * lam2) ≤ muR := by
      nlinarith
    have hmul2 : nuR * ((lo : ℝ) / 1000) ≤ nuR * lam2 := mul_le_mul_of_nonneg_left hlo hnuR_nn
    have hexp : w1 * lam1 + w2 * lam2 + ∑ m, μ m =
        (lam1 + lam2 + ∑ m, μ m) + muR * (((a1 : ℝ) / (W : ℝ)) * lam1 + ((a2 : ℝ) / (W : ℝ)) * lam2) -
        nuR * lam2 := by dsimp only [w1, w2]; ring
    rw [hexp, htr]; linarith
  have ham := amgm_fin_prod_le (by omega : 0 < j) z hz_nn
  have hub : w1 * w2 * ((T : ℝ) / (p : ℝ)) ≤ (((j : ℝ) + muR - nuR * ((lo : ℝ) / 1000)) / (j : ℝ)) ^ j := by
    refine le_trans (mul_le_mul_of_nonneg_left hdet (le_of_lt (mul_pos hw1_pos hw2_pos))) ?_
    have hpe : w1 * w2 * (lam1 * lam2 * ∏ m, μ m) = ∏ i : Fin j, z i := by rw [hprod]; ring
    rw [hpe]
    exact le_trans ham (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hz_nn i) (by positivity))
      (div_le_div_of_nonneg_right hsum_le (by positivity)) j)
  have hs_eq : ((j : ℝ) + muR - nuR * ((lo : ℝ) / 1000)) / (j : ℝ) =
      (sNum : ℝ) / ((1000 * j * multDen : ℕ) : ℝ) := by
    dsimp only [sNum, muR, nuR]
    rw [Nat.cast_sub (le_of_lt hsNum_posN)]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hjR]
  rw [hw1_eq, hw2_eq, hs_eq, div_pow] at hub
  have hscale_pos : (0 : ℝ) < (dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hub (le_of_lt hscale_pos)
  have hL : ((dw + mNum * a1 : ℕ) : ℝ) / (dw : ℝ) *
      (((dw + mNum * a2 - nNum * W : ℕ) : ℝ) / (dw : ℝ)) * ((T : ℝ) / (p : ℝ)) *
      ((dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j) =
      ((1000 * j * multDen : ℕ) : ℝ) ^ j * ((dw + mNum * a1 : ℕ) : ℝ) *
      ((dw + mNum * a2 - nNum * W : ℕ) : ℝ) * (T : ℝ) := by
    field_simp [ne_of_gt hdwR, ne_of_gt hpR]
  have hR : (sNum : ℝ) ^ j / ((1000 * j * multDen : ℕ) : ℝ) ^ j *
      ((dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j) =
      (sNum : ℝ) ^ j * ((dw : ℝ) * (dw : ℝ)) * (p : ℝ) := by
    have hne : ((1000 * j * multDen : ℕ) : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hne]
  rw [hL, hR] at hmul
  have hchkR : (sNum : ℝ) ^ j * ((dw : ℝ) * (dw : ℝ)) * (p : ℝ) <
      ((1000 * j * multDen : ℕ) : ℝ) ^ j * ((dw + mNum * a1 : ℕ) : ℝ) *
      ((dw + mNum * a2 - nNum * W : ℕ) : ℝ) * (T : ℝ) := by
    have h1 : ((sNum ^ j * (dw * dw) * p : ℕ) : ℝ) <
        (((1000 * j * multDen) ^ j * (dw + mNum * a1) * (dw + mNum * a2 - nNum * W) * T : ℕ) : ℝ) := by
      exact_mod_cast hchk
    push_cast at h1 ⊢; linarith
  linarith

/-- Soundness of `checkQ2Dual`: proves `(q2 : ℝ) / 1000 ≤ dot2Sq` whenever `λ₂ ≤ hi / 1000`
and `λ₃ * ss - w ≤ (λ₃ - λ₁) * dot2Sq`. -/
theorem q2Dual_sound {j ss w T p hi q2 mode mNum nNum multDen : ℕ}
    (hp_pos : 0 < p)
    (hchk : checkQ2Dual j ss w T p hi q2 mode mNum nNum multDen = true)
    {lam1 lam2 lam3 : ℝ} {μ : Fin (j - 3) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hlam23 : lam2 ≤ lam3)
    (hμ_ge : ∀ m, lam3 ≤ μ m)
    (htr : lam1 + lam2 + lam3 + ∑ m : Fin (j - 3), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m)
    (hhi : lam2 ≤ (hi : ℝ) / 1000)
    {dot2Sq : ℝ} (hcone : lam3 * (ss : ℝ) - (w : ℝ) ≤ (lam3 - lam1) * dot2Sq) :
    (q2 : ℝ) / 1000 ≤ dot2Sq := by
  unfold checkQ2Dual at hchk
  by_cases hg1 : (j < 4 || w == 0 || hi == 0 || multDen == 0 || q2 == 0 || 1000 * ss ≤ q2) = true
  · rw [hg1] at hchk; simp at hchk
  have hg1f : (j < 4 || w == 0 || hi == 0 || multDen == 0 || q2 == 0 || 1000 * ss ≤ q2) = false :=
    Bool.eq_false_iff.mpr hg1
  rw [hg1f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hg1f
  have hj4 : 4 ≤ j := by omega
  have hw_pos : 0 < w := by omega
  have hmd_pos : 0 < multDen := by omega
  have hq_lt : q2 < 1000 * ss := by omega
  set W6 := 6000 * w
  set S6 := 6000 * ss
  set q2_6 := 6 * q2
  set dw := multDen * W6
  set sNum := 1000 * j * multDen + 1000 * mNum + nNum * hi
  -- Extract valid `(c1, c2, c3)` with `c1 + c2 + c3 = S6` and `q2_6 ≤ c1`
  have hc_ex : ∃ c1 c2 c3 : ℕ, c1 + c2 + c3 = S6 ∧ q2_6 ≤ c1 ∧
      sNum ^ j * (dw * dw * dw) * p <
        (1000 * j * multDen) ^ j * (dw + mNum * c1) * (dw + mNum * c2 + nNum * W6) * (dw + mNum * c3) * T := by
    by_cases hm0 : mode = 0
    · subst hm0; simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true, decide_eq_true_eq] at hchk
      exact ⟨q2_6, 0, S6 - q2_6, by dsimp [S6, q2_6]; omega, le_rfl, hchk⟩
    · have hm0b : (mode == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hm1 : mode = 1
      · subst hm1; simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true, decide_eq_true_eq] at hchk
        exact ⟨q2_6, (S6 - q2_6) / 2, (S6 - q2_6) / 2, by dsimp [S6, q2_6]; omega, le_rfl, hchk⟩
      · have hm1b : (mode == 1) = false := beq_false_of_ne hm1
        simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hm2 : mode = 2
        · subst hm2; simp only [beq_self_eq_true, ↓reduceIte] at hchk
          by_cases hle3 : q2_6 ≤ 2000 * ss
          · simp only [hle3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
            exact ⟨2000 * ss, 2000 * ss, 2000 * ss, by dsimp [S6]; omega, hle3, hchk⟩
          · simp [hle3] at hchk
        · have hm2b : (mode == 2) = false := beq_false_of_ne hm2
          simp [hm2b] at hchk
  obtain ⟨c1, c2, c3, hc_sum, hc1_ge, hineq⟩ := hc_ex
  by_contra hlt
  push Not at hlt
  have hW6R : (0 : ℝ) < (W6 : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hmdR : (0 : ℝ) < (multDen : ℝ) := Nat.cast_pos.mpr hmd_pos
  have hdwR : (0 : ℝ) < (dw : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Deduce `(c1/W6)*lam1 + (c2/W6)*lam2 + (c3/W6)*lam3 ≤ 1`
  have hlin0 : (q2_6 : ℝ) * lam1 + ((S6 - q2_6 : ℕ) : ℝ) * lam3 ≤ (W6 : ℝ) := by
    have hmul : (lam3 - lam1) * dot2Sq ≤ (lam3 - lam1) * ((q2 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith)
    rw [Nat.cast_sub (by dsimp [S6, q2_6]; omega)]
    dsimp only [S6, q2_6, W6]; push_cast; linarith
  have hlin : ((c1 : ℝ) / (W6 : ℝ)) * lam1 + ((c2 : ℝ) / (W6 : ℝ)) * lam2 + ((c3 : ℝ) / (W6 : ℝ)) * lam3 ≤ 1 := by
    have hsumR : (c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ) = (S6 : ℝ) := by exact_mod_cast hc_sum
    have hc1R : (q2_6 : ℝ) ≤ (c1 : ℝ) := by exact_mod_cast hc1_ge
    have hsubR : ((S6 - q2_6 : ℕ) : ℝ) = (S6 : ℝ) - (q2_6 : ℝ) :=
      Nat.cast_sub (by dsimp [S6, q2_6]; omega)
    rw [hsubR] at hlin0
    have hdiff : (c1 : ℝ) * lam1 + (c2 : ℝ) * lam2 + (c3 : ℝ) * lam3 ≤
        (q2_6 : ℝ) * lam1 + ((S6 : ℝ) - (q2_6 : ℝ)) * lam3 := by
      have hc3_eq : (c3 : ℝ) = (S6 : ℝ) - (c1 : ℝ) - (c2 : ℝ) := by linarith
      rw [hc3_eq]
      have h1 : ((c1 : ℝ) - (q2_6 : ℝ)) * (lam1 - lam3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : (c2 : ℝ) * (lam2 - lam3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      linarith
    have hleW : (c1 : ℝ) * lam1 + (c2 : ℝ) * lam2 + (c3 : ℝ) * lam3 ≤ (W6 : ℝ) := le_trans hdiff hlin0
    have hdiv := div_le_div_of_nonneg_right hleW (le_of_lt hW6R)
    rw [div_self (ne_of_gt hW6R)] at hdiv
    linarith [show ((c1 : ℝ) / (W6 : ℝ)) * lam1 + ((c2 : ℝ) / (W6 : ℝ)) * lam2 + ((c3 : ℝ) / (W6 : ℝ)) * lam3 =
      ((c1 : ℝ) * lam1 + (c2 : ℝ) * lam2 + (c3 : ℝ) * lam3) / (W6 : ℝ) by ring]
  -- Step 2: Apply AM-GM to `(w1*lam1, w2*lam2, w3*lam3, μ_0, ...)`
  let muR : ℝ := (mNum : ℝ) / (multDen : ℝ)
  let nuR : ℝ := (nNum : ℝ) / (multDen : ℝ)
  have hmuR_nn : 0 ≤ muR := by positivity
  have hnuR_nn : 0 ≤ nuR := by positivity
  let w1 : ℝ := 1 + muR * ((c1 : ℝ) / (W6 : ℝ))
  let w2 : ℝ := 1 + muR * ((c2 : ℝ) / (W6 : ℝ)) + nuR
  let w3 : ℝ := 1 + muR * ((c3 : ℝ) / (W6 : ℝ))
  have hw1_pos : 0 < w1 := by dsimp only [w1]; positivity
  have hw2_pos : 0 < w2 := by dsimp only [w2]; positivity
  have hw3_pos : 0 < w3 := by dsimp only [w3]; positivity
  let z : Fin j → ℝ := fun i =>
    if h0 : i.1 = 0 then w1 * lam1 else if h1 : i.1 = 1 then w2 * lam2 else if h2 : i.1 = 2 then w3 * lam3
    else μ ⟨i.1 - 3, by omega⟩
  have hz_nn : ∀ i : Fin j, 0 ≤ z i := fun i => by
    dsimp only [z]; split_ifs
    · exact le_of_lt (mul_pos hw1_pos hlam1_pos)
    · exact le_of_lt (mul_pos hw2_pos (by linarith))
    · exact le_of_lt (mul_pos hw3_pos (by linarith))
    · exact le_of_lt (lt_of_lt_of_le (by linarith : 0 < lam3) (hμ_ge _))
  obtain ⟨hsum, hprod⟩ := fin_sum_prod_split3 (by omega : 3 ≤ j) (w1 * lam1) (w2 * lam2) (w3 * lam3) μ
  change ∑ i : Fin j, z i = _ at hsum
  change ∏ i : Fin j, z i = _ at hprod
  have hsum_le : ∑ i : Fin j, z i ≤ (j : ℝ) + muR + nuR * ((hi : ℝ) / 1000) := by
    rw [hsum]
    have hmul1 : muR * (((c1 : ℝ) / (W6 : ℝ)) * lam1 + ((c2 : ℝ) / (W6 : ℝ)) * lam2 + ((c3 : ℝ) / (W6 : ℝ)) * lam3) ≤ muR := by
      nlinarith
    have hmul2 : nuR * lam2 ≤ nuR * ((hi : ℝ) / 1000) := mul_le_mul_of_nonneg_left hhi hnuR_nn
    have hexp : w1 * lam1 + w2 * lam2 + w3 * lam3 + ∑ m, μ m =
        (lam1 + lam2 + lam3 + ∑ m, μ m) +
        muR * (((c1 : ℝ) / (W6 : ℝ)) * lam1 + ((c2 : ℝ) / (W6 : ℝ)) * lam2 + ((c3 : ℝ) / (W6 : ℝ)) * lam3) +
        nuR * lam2 := by dsimp only [w1, w2, w3]; ring
    rw [hexp, htr]; linarith
  have ham := amgm_fin_prod_le (by omega : 0 < j) z hz_nn
  have hub : w1 * w2 * w3 * ((T : ℝ) / (p : ℝ)) ≤
      (((j : ℝ) + muR + nuR * ((hi : ℝ) / 1000)) / (j : ℝ)) ^ j := by
    refine le_trans (mul_le_mul_of_nonneg_left hdet (by positivity)) ?_
    have hpe : w1 * w2 * w3 * (lam1 * lam2 * lam3 * ∏ m, μ m) = ∏ i : Fin j, z i := by rw [hprod]; ring
    rw [hpe]
    exact le_trans ham (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hz_nn i) (by positivity))
      (div_le_div_of_nonneg_right hsum_le (by positivity)) j)
  have hw1_eq : w1 = ((dw + mNum * c1 : ℕ) : ℝ) / (dw : ℝ) := by
    dsimp only [w1, muR, dw]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hW6R]
  have hw2_eq : w2 = ((dw + mNum * c2 + nNum * W6 : ℕ) : ℝ) / (dw : ℝ) := by
    dsimp only [w2, muR, nuR, dw]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hW6R]
  have hw3_eq : w3 = ((dw + mNum * c3 : ℕ) : ℝ) / (dw : ℝ) := by
    dsimp only [w3, muR, dw]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hW6R]
  have hs_eq : ((j : ℝ) + muR + nuR * ((hi : ℝ) / 1000)) / (j : ℝ) =
      (sNum : ℝ) / ((1000 * j * multDen : ℕ) : ℝ) := by
    dsimp only [sNum, muR, nuR]; push_cast; field_simp [ne_of_gt hmdR, ne_of_gt hjR]
  rw [hw1_eq, hw2_eq, hw3_eq, hs_eq, div_pow] at hub
  have hscale_pos : (0 : ℝ) < (dw : ℝ) * (dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hub (le_of_lt hscale_pos)
  have hL : ((dw + mNum * c1 : ℕ) : ℝ) / (dw : ℝ) *
      (((dw + mNum * c2 + nNum * W6 : ℕ) : ℝ) / (dw : ℝ)) *
      (((dw + mNum * c3 : ℕ) : ℝ) / (dw : ℝ)) * ((T : ℝ) / (p : ℝ)) *
      ((dw : ℝ) * (dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j) =
      ((1000 * j * multDen : ℕ) : ℝ) ^ j * ((dw + mNum * c1 : ℕ) : ℝ) *
      ((dw + mNum * c2 + nNum * W6 : ℕ) : ℝ) * ((dw + mNum * c3 : ℕ) : ℝ) * (T : ℝ) := by
    field_simp [ne_of_gt hdwR, ne_of_gt hpR]
  have hR : (sNum : ℝ) ^ j / ((1000 * j * multDen : ℕ) : ℝ) ^ j *
      ((dw : ℝ) * (dw : ℝ) * (dw : ℝ) * (p : ℝ) * ((1000 * j * multDen : ℕ) : ℝ) ^ j) =
      (sNum : ℝ) ^ j * ((dw : ℝ) * (dw : ℝ) * (dw : ℝ)) * (p : ℝ) := by
    have hne : ((1000 * j * multDen : ℕ) : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hne]
  rw [hL, hR] at hmul
  have hchkR : (sNum : ℝ) ^ j * ((dw : ℝ) * (dw : ℝ) * (dw : ℝ)) * (p : ℝ) <
      ((1000 * j * multDen : ℕ) : ℝ) ^ j * ((dw + mNum * c1 : ℕ) : ℝ) *
      ((dw + mNum * c2 + nNum * W6 : ℕ) : ℝ) * ((dw + mNum * c3 : ℕ) : ℝ) * (T : ℝ) := by
    have h1 : ((sNum ^ j * (dw * dw * dw) * p : ℕ) : ℝ) <
        (((1000 * j * multDen) ^ j * (dw + mNum * c1) * (dw + mNum * c2 + nNum * W6) * (dw + mNum * c3) * T : ℕ) : ℝ) := by
      exact_mod_cast hineq
    push_cast at h1 ⊢; linarith
  linarith

end AmGmDuals


/-! ## §3. Abstract Signature-Orbit Invariants, Block-Bessel Projection, Het-CS & R1 Exclusivity -/

section OrbitBounds

/-- Any negation-closed finite set of nonzero vectors has even cardinality. -/
lemma even_card_of_neg_closed {j : ℕ} (S : Finset (Fin j → ℤ))
    (hS_nz : ∀ c ∈ S, c ≠ 0) (hS_neg : ∀ c ∈ S, -c ∈ S) :
    ∃ m : ℕ, S.card = 2 * m := by
  classical
  have hsupp_ne : ∀ c ∈ S, (Finset.univ.filter fun i : Fin j => c i ≠ 0).Nonempty := fun c hc => by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hS_nz c hc; funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun k : Fin j => c k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  let isPos (c : Fin j → ℤ) : Prop :=
    if h : (Finset.univ.filter fun i : Fin j => c i ≠ 0).Nonempty then
      0 < c ((Finset.univ.filter fun i : Fin j => c i ≠ 0).min' h)
    else False
  let Spos := S.filter isPos
  let Sneg := S.filter (fun c => ¬ isPos c)
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Spos ∪ Sneg = S := by ext c; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]; tauto
  have hsupp_neg : ∀ c : Fin j → ℤ,
      (Finset.univ.filter fun i : Fin j => (-c) i ≠ 0) =
      (Finset.univ.filter fun i : Fin j => c i ≠ 0) := fun c => by
    ext i; simp
  have hflip_pos : ∀ c ∈ S, isPos (-c) ↔ ¬ isPos c := fun c hc => by
    have hne := hsupp_ne c hc
    have hne' : (Finset.univ.filter fun i : Fin j => (-c) i ≠ 0).Nonempty := by rwa [hsupp_neg]
    dsimp only [isPos]
    simp only [hne', hne, ↓reduceDIte]
    have hmin_eq : (Finset.univ.filter fun i : Fin j => (-c) i ≠ 0).min' hne' =
        (Finset.univ.filter fun i : Fin j => c i ≠ 0).min' hne := by
      congr 1; exact hsupp_neg c
    rw [hmin_eq]
    have hnz : c ((Finset.univ.filter fun i : Fin j => c i ≠ 0).min' hne) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    simp only [Pi.neg_apply]; omega
  have hcard_eq : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun c _ => -c) ?_ ?_ ?_
    · intro c hc
      have hcS := (Finset.mem_filter.mp hc).1
      have hcp := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨hS_neg c hcS, ?_⟩
      intro hbad; exact ((hflip_pos c hcS).mp hbad) hcp
    · intro a _ b _ heq; exact neg_inj.mp heq
    · intro c hc
      have hcS := (Finset.mem_filter.mp hc).1
      have hcn := (Finset.mem_filter.mp hc).2
      refine ⟨-c, Finset.mem_filter.mpr ⟨hS_neg c hcS, (hflip_pos c hcS).mpr hcn⟩, neg_neg c⟩
  refine ⟨Spos.card, ?_⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hcard_eq] at hsum; omega

/-- Symmetrization `S ∪ (-S)` preserves membership in any negation-closed superset and has even card. -/
lemma even_symmetrize_le {j : ℕ} (C : Finset (Fin j → ℤ)) :
    let S := C ∪ C.image Neg.neg
    C.card ≤ S.card ∧ (∀ c ∈ S, -c ∈ S) ∧
    (∀ c ∈ S, c ∈ C ∨ -c ∈ C) := by
  intro S
  refine ⟨Finset.card_le_card Finset.subset_union_left, fun c hc => ?_, fun c hc => ?_⟩
  · rcases Finset.mem_union.mp hc with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]; exact Finset.mem_union_left _ hx
  · rcases Finset.mem_union.mp hc with h1 | h2
    · exact Or.inl h1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]; exact Or.inr hx

/-- **Universal Heterogeneous Cauchy–Schwarz (`card_het_cone_le`):**
For any unit vector `u : Fin j → ℝ`, weights `s : Fin j → ℕ`, and negation-closed subset
`S` of vectors `c` with `∑ s_i c_i^2 = ss`, off-diagonal dot bound `|∑ s_i c1_i c2_i| ≤ mOff`
for `c2 ≠ ±c1`, and `(∑ u_i √(s_i) c_i)^2 ≥ q1 / 1000` with `q1 > 1000 * mOff`:
`S.card ≤ 2 * (1000 * (ss - mOff) / (q1 - 1000 * mOff))`. -/
theorem card_het_cone_le {j ss mOff q1 : ℕ}
    {s : Fin j → ℕ} {u : Fin j → ℝ} (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    (C : Finset (Fin j → ℤ))
    (hC_ss : ∀ c ∈ C, ∑ i : Fin j, (s i : ℝ) * (c i : ℝ) ^ 2 = (ss : ℝ))
    (hC_off : ∀ c1 ∈ C, ∀ c2 ∈ C, c2 ≠ c1 → c2 ≠ -c1 →
      |∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (mOff : ℝ))
    (hC_cone : ∀ c ∈ C, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ)) ^ 2) :
    (1000 * ss < q1 → C.card = 0) ∧
    (1000 * mOff < q1 → mOff ≤ ss → C.card ≤ 2 * (1000 * (ss - mOff) / (q1 - 1000 * mOff))) := by
  classical
  constructor
  · intro hgt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => Real.sqrt (s i : ℝ) * (c i : ℝ))
    have hyn : ∑ i : Fin j, (Real.sqrt (s i : ℝ) * (c i : ℝ)) ^ 2 = (ss : ℝ) := by
      rw [← hC_ss c hc]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdot_eq : ∑ i : Fin j, u i * (Real.sqrt (s i : ℝ) * (c i : ℝ)) =
        ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hyn, hdot_eq] at hcs
    have hcone := hC_cone c hc
    have hgtR : (ss : ℝ) < (q1 : ℝ) / 1000 := by
      have : ((1000 * ss : ℕ) : ℝ) < (q1 : ℝ) := by exact_mod_cast hgt
      push_cast at this; linarith
    nlinarith
  · intro hq_gt hm_le
    let signRep (c : Fin j → ℤ) : Fin j → ℤ :=
      if 0 ≤ ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ) then c else -c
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
    have hP_ss : ∀ p ∈ P, ∑ i : Fin j, (s i : ℝ) * (p i : ℝ) ^ 2 = (ss : ℝ) := fun p hp => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [signRep]; split_ifs
      · exact hC_ss c hc
      · simpa using hC_ss c hc
    have hP_dot : ∀ p ∈ P, Real.sqrt ((q1 : ℝ) / 1000) ≤ ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (p i : ℝ) := by
      intro p hp; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      have hcone := hC_cone c hc
      dsimp only [signRep]; split_ifs with hs
      · rw [← Real.sqrt_sq hs]; exact Real.sqrt_le_sqrt hcone
      · have hneg : ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * ((-c) i : ℝ) =
            -(∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by simp
        rw [hneg]; have hnn : 0 ≤ -(∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ)) := by linarith
        rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt (by linarith [show (-(∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ))) ^ 2 = (∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (c i : ℝ)) ^ 2 by ring])
    have hP_off : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) ≤ (mOff : ℝ) := by
      intro p1 hp1 p2 hp2 hne
      obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨c2, hc2, rfl⟩ := Finset.mem_image.mp hp2
      by_cases hneg : signRep c2 = -signRep c1
      · have h1 := hP_dot (signRep c1) (Finset.mem_image_of_mem _ hc1)
        have h2 := hP_dot (signRep c2) (Finset.mem_image_of_mem _ hc2)
        rw [hneg] at h2
        have hsum_neg : ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * ((-signRep c1) i : ℝ) =
            -(∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (signRep c1 i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by simp
        rw [hsum_neg] at h2
        have hq_pos : 0 < Real.sqrt ((q1 : ℝ) / 1000) := Real.sqrt_pos.mpr (by
          have : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity)
        linarith
      · have hc_ne1 : c2 ≠ c1 := fun h => by subst h; exact hne rfl
        have hc_ne2 : c2 ≠ -c1 := fun h => by
          subst h
          have hsr : signRep (-c1) = signRep c1 ∨ signRep (-c1) = -signRep c1 := by
            dsimp only [signRep]; split_ifs <;> simp
          rcases hsr with h1 | h2
          · exact hne h1.symm
          · exact hneg h2
        have habs := hC_off c1 hc1 c2 hc2 hc_ne1 hc_ne2
        have hsame : |∑ i : Fin j, (s i : ℝ) * (signRep c1 i : ℝ) * (signRep c2 i : ℝ)| =
            |∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| := by
          dsimp only [signRep]
          split_ifs <;> simp [Finset.sum_neg_distrib, abs_neg]
        exact le_trans (le_abs_self _) (hsame ▸ habs)
    -- Apply Cauchy-Schwarz to `u` and `∑ p ∈ P, y(p)`
    let Y : Fin j → ℝ := fun i => ∑ p ∈ P, Real.sqrt (s i : ℝ) * (p i : ℝ)
    have hdot_sum : (P.card : ℝ) * Real.sqrt ((q1 : ℝ) / 1000) ≤ ∑ i : Fin j, u i * Y i := by
      have hswap : ∑ i : Fin j, u i * Y i = ∑ p ∈ P, ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (p i : ℝ) := by
        calc ∑ i : Fin j, u i * Y i
            = ∑ i : Fin j, ∑ p ∈ P, u i * Real.sqrt (s i : ℝ) * (p i : ℝ) :=
              Finset.sum_congr rfl fun i _ => by dsimp only [Y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p ∈ P, ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (p i : ℝ) := Finset.sum_comm
      rw [hswap]
      calc (P.card : ℝ) * Real.sqrt ((q1 : ℝ) / 1000) = ∑ _p ∈ P, Real.sqrt ((q1 : ℝ) / 1000) := by simp
        _ ≤ ∑ p ∈ P, ∑ i : Fin j, u i * Real.sqrt (s i : ℝ) * (p i : ℝ) := Finset.sum_le_sum hP_dot
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u Y
    have hY_sq : ∑ i : Fin j, (Y i) ^ 2 ≤ (P.card : ℝ) * (ss : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) * (mOff : ℝ) := by
      have hexp : ∑ i : Fin j, (Y i) ^ 2 = ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) := by
        have h1 : ∀ i : Fin j, (Y i) ^ 2 = ∑ p1 ∈ P, ∑ p2 ∈ P, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) := fun i => by
          dsimp only [Y]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p2 _ => by
            have hsq : Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ) = (s i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
            calc Real.sqrt (s i : ℝ) * (p1 i : ℝ) * (Real.sqrt (s i : ℝ) * (p2 i : ℝ))
                = (Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ)) * (p1 i : ℝ) * (p2 i : ℝ) := by ring
              _ = (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) := by rw [hsq]
        simp_rw [h1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
      rw [hexp]
      have hrow : ∀ p1 ∈ P, ∑ p2 ∈ P, ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) ≤
          (ss : ℝ) + ((P.card : ℝ) - 1) * (mOff : ℝ) := fun p1 hp1 => by
        rw [← Finset.add_sum_erase _ _ hp1]
        have hdiag : ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p1 i : ℝ) = (ss : ℝ) := by
          rw [← hP_ss p1 hp1]; exact Finset.sum_congr rfl fun i _ => by ring
        have hoff : ∑ p2 ∈ P.erase p1, ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ) ≤
            ((P.erase p1).card : ℝ) * (mOff : ℝ) := by
          calc ∑ p2 ∈ P.erase p1, ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ)
              ≤ ∑ _p2 ∈ P.erase p1, (mOff : ℝ) := Finset.sum_le_sum fun p2 hp2 =>
                  hP_off p1 hp1 p2 (Finset.mem_of_mem_erase hp2) (Finset.ne_of_mem_erase hp2).symm
            _ = ((P.erase p1).card : ℝ) * (mOff : ℝ) := by simp
        have hcard_er : ((P.erase p1).card : ℝ) = (P.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hp1, Nat.cast_sub (by omega : 1 ≤ P.card)]; simp
        rw [hcard_er] at hoff; linarith
      calc ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ i : Fin j, (s i : ℝ) * (p1 i : ℝ) * (p2 i : ℝ)
          ≤ ∑ _p1 ∈ P, ((ss : ℝ) + ((P.card : ℝ) - 1) * (mOff : ℝ)) := Finset.sum_le_sum hrow
        _ = (P.card : ℝ) * (ss : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) * (mOff : ℝ) := by simp; ring
    have hsq_ge : ((P.card : ℝ) ^ 2) * ((q1 : ℝ) / 1000) ≤ (∑ i : Fin j, u i * Y i) ^ 2 := by
      have hnn : 0 ≤ (P.card : ℝ) * Real.sqrt ((q1 : ℝ) / 1000) := by positivity
      have h1 := pow_le_pow_left₀ hnn hdot_sum 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; exact h1
    have hY_nn : 0 ≤ ∑ i : Fin j, (Y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmain : (P.card : ℝ) ^ 2 * ((q1 : ℝ) / 1000) ≤
        (P.card : ℝ) * (ss : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) * (mOff : ℝ) := by nlinarith
    have hP_posR : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
    have hdiv : (P.card : ℝ) * ((q1 : ℝ) / 1000 - (mOff : ℝ)) ≤ (ss : ℝ) - (mOff : ℝ) := by nlinarith
    have hnat : P.card * (q1 - 1000 * mOff) ≤ 1000 * (ss - mOff) := by
      have hR : ((P.card * (q1 - 1000 * mOff) : ℕ) : ℝ) ≤ ((1000 * (ss - mOff) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (le_of_lt hq_gt), Nat.cast_sub hm_le]; linarith
      exact_mod_cast hR
    have hPle : P.card ≤ 1000 * (ss - mOff) / (q1 - 1000 * mOff) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hnat
    omega

private lemma r1_pair_incompat_alg {ss1 ss2 dp q1a q1b : ℕ}
    (hss1 : 0 < ss1)
    (hprod_gt : 1000000 * dp * dp < q1a * q1b)
    (hL_pos : 1000 * ss1 * ss2 < q1a * ss2 + q1b * ss1 + 1000 * dp * dp)
    (hL_sq : 4 * dp * dp * q1a * q1b < (q1a * ss2 + q1b * ss1 + 1000 * dp * dp - 1000 * ss1 * ss2) ^ 2)
    {a b d : ℝ}
    (hgram : (b - a * d / (ss1 : ℝ)) ^ 2 ≤ (1 - a ^ 2 / (ss1 : ℝ)) * ((ss2 : ℝ) - d ^ 2 / (ss1 : ℝ)))
    (ha_le_ss1 : a ^ 2 ≤ (ss1 : ℝ)) (hb_le_ss2 : b ^ 2 ≤ (ss2 : ℝ))
    (hdp : |d| ≤ (dp : ℝ))
    (ha : (q1a : ℝ) / 1000 ≤ a ^ 2) (hb : (q1b : ℝ) / 1000 ≤ b ^ 2) : False := by
  have hss1R : (0 : ℝ) < (ss1 : ℝ) := Nat.cast_pos.mpr hss1
  have hgram2 : a ^ 2 * (ss2 : ℝ) + b ^ 2 * (ss1 : ℝ) - 2 * a * b * d ≤ (ss1 : ℝ) * (ss2 : ℝ) - d ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgram (sq_nonneg (ss1 : ℝ))
    have hL : (ss1 : ℝ) ^ 2 * (b - a * d / (ss1 : ℝ)) ^ 2 = (b * (ss1 : ℝ) - a * d) ^ 2 := by
      field_simp [ne_of_gt hss1R]
    have hR : (ss1 : ℝ) ^ 2 * ((1 - a ^ 2 / (ss1 : ℝ)) * ((ss2 : ℝ) - d ^ 2 / (ss1 : ℝ))) =
        ((ss1 : ℝ) - a ^ 2) * ((ss1 : ℝ) * (ss2 : ℝ) - d ^ 2) := by
      field_simp [ne_of_gt hss1R]
    rw [hL, hR] at hmul; nlinarith
  have hab_bd : (|a| * |b| - |d|) ^ 2 ≤ ((ss1 : ℝ) - a ^ 2) * ((ss2 : ℝ) - b ^ 2) := by
    have h1 : a * b * d ≤ |a| * |b| * |d| := by
      have : a * b * d ≤ |a * b * d| := le_abs_self _
      rwa [abs_mul, abs_mul] at this
    have hsq_a : |a| ^ 2 = a ^ 2 := sq_abs a
    have hsq_b : |b| ^ 2 = b ^ 2 := sq_abs b
    have hsq_d : |d| ^ 2 = d ^ 2 := sq_abs d
    nlinarith
  set r : ℝ := Real.sqrt ((q1a : ℝ) / 1000) * Real.sqrt ((q1b : ℝ) / 1000) with hr_def
  have hr_nn : 0 ≤ r := by rw [hr_def]; positivity
  have hr_sq : r ^ 2 = ((q1a : ℝ) / 1000) * ((q1b : ℝ) / 1000) := by
    rw [hr_def, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hra : Real.sqrt ((q1a : ℝ) / 1000) ≤ |a| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ha
  have hrb : Real.sqrt ((q1b : ℝ) / 1000) ≤ |b| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
  have hr_le : r ≤ |a| * |b| := mul_le_mul hra hrb (by positivity) (abs_nonneg _)
  have hdp_lt : (dp : ℝ) < r := by
    have h1 : ((1000000 * dp * dp : ℕ) : ℝ) < ((q1a * q1b : ℕ) : ℝ) := by exact_mod_cast hprod_gt
    have hsq : (dp : ℝ) ^ 2 < r ^ 2 := by rw [hr_sq]; push_cast at h1; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) dp]
  have hsq_mono : (r - (dp : ℝ)) ^ 2 ≤ ((ss1 : ℝ) - (q1a : ℝ) / 1000) * ((ss2 : ℝ) - (q1b : ℝ) / 1000) := by
    have h1 : (r - (dp : ℝ)) ^ 2 ≤ (|a| * |b| - |d|) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : ((ss1 : ℝ) - a ^ 2) * ((ss2 : ℝ) - b ^ 2) ≤
        ((ss1 : ℝ) - (q1a : ℝ) / 1000) * ((ss2 : ℝ) - (q1b : ℝ) / 1000) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact le_trans h1 (le_trans hab_bd h2)
  set Lnat : ℕ := q1a * ss2 + q1b * ss1 + 1000 * dp * dp - 1000 * ss1 * ss2
  have hL_le : (Lnat : ℝ) ≤ 2000 * (dp : ℝ) * r := by
    have hcast : (Lnat : ℝ) = (q1a : ℝ) * (ss2 : ℝ) + (q1b : ℝ) * (ss1 : ℝ) +
        1000 * (dp : ℝ) * (dp : ℝ) - 1000 * (ss1 : ℝ) * (ss2 : ℝ) := by
      dsimp only [Lnat]; rw [Nat.cast_sub (le_of_lt hL_pos)]; push_cast; ring
    rw [hcast]
    have hsub : (r - (dp : ℝ)) ^ 2 = ((q1a : ℝ) / 1000) * ((q1b : ℝ) / 1000) - 2 * (dp : ℝ) * r + (dp : ℝ) ^ 2 := by
      rw [sub_sq, hr_sq]; ring
    rw [hsub] at hsq_mono
    linarith [show ((ss1 : ℝ) - (q1a : ℝ) / 1000) * ((ss2 : ℝ) - (q1b : ℝ) / 1000) =
      (ss1 : ℝ) * (ss2 : ℝ) - (q1a : ℝ) * (ss2 : ℝ) / 1000 - (q1b : ℝ) * (ss1 : ℝ) / 1000 +
      ((q1a : ℝ) / 1000) * ((q1b : ℝ) / 1000) by ring]
  have hsq_bad : (Lnat : ℝ) ^ 2 ≤ 4 * ((dp : ℝ) ^ 2 * (q1a : ℝ) * (q1b : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
    have h2 : (2000 * (dp : ℝ) * r) ^ 2 = 4 * ((dp : ℝ) ^ 2 * (q1a : ℝ) * (q1b : ℝ)) := by
      calc (2000 * (dp : ℝ) * r) ^ 2 = 4000000 * (dp : ℝ) ^ 2 * r ^ 2 := by ring
        _ = 4000000 * (dp : ℝ) ^ 2 * (((q1a : ℝ) / 1000) * ((q1b : ℝ) / 1000)) := by rw [hr_sq]
        _ = 4 * ((dp : ℝ) ^ 2 * (q1a : ℝ) * (q1b : ℝ)) := by ring
    linarith
  have hL_sqR : 4 * ((dp : ℝ) ^ 2 * (q1a : ℝ) * (q1b : ℝ)) < (Lnat : ℝ) ^ 2 := by
    have h1 : ((4 * dp * dp * q1a * q1b : ℕ) : ℝ) < ((Lnat ^ 2 : ℕ) : ℝ) := by exact_mod_cast hL_sq
    push_cast at h1; linarith
  linarith

/-- **Polynomial Joint Rank-1 Pairwise Exclusivity (`r1_pair_incompat`):**
If `y1, y2 : Fin j → ℝ` have `‖y1‖² = ss1`, `‖y2‖² = ss2`, `|y1 · y2| ≤ dp`, and
`q1a * q1b > (1000 * dp)²`, `L = q1a * ss2 + q1b * ss1 + 1000 * dp² - 1000 * ss1 * ss2 > 0`,
`4 * dp² * q1a * q1b < L²`, then NO sub-unit vector `u` (`‖u‖² ≤ 1`) can satisfy BOTH
`(u · y1)² ≥ q1a / 1000` and `(u · y2)² ≥ q1b / 1000`! -/
theorem r1_pair_incompat {j ss1 ss2 dp q1a q1b : ℕ}
    (hss1 : 0 < ss1) (_hss2 : 0 < ss2)
    (hprod_gt : 1000000 * dp * dp < q1a * q1b)
    (hL_pos : 1000 * ss1 * ss2 < q1a * ss2 + q1b * ss1 + 1000 * dp * dp)
    (hL_sq : 4 * dp * dp * q1a * q1b < (q1a * ss2 + q1b * ss1 + 1000 * dp * dp - 1000 * ss1 * ss2) ^ 2)
    {u y1 y2 : Fin j → ℝ}
    (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    (hy1 : ∑ i : Fin j, (y1 i) ^ 2 = (ss1 : ℝ))
    (hy2 : ∑ i : Fin j, (y2 i) ^ 2 = (ss2 : ℝ))
    (hdp : |∑ i : Fin j, y1 i * y2 i| ≤ (dp : ℝ))
    (ha : (q1a : ℝ) / 1000 ≤ (∑ i : Fin j, u i * y1 i) ^ 2)
    (hb : (q1b : ℝ) / 1000 ≤ (∑ i : Fin j, u i * y2 i) ^ 2) : False := by
  set a := ∑ i : Fin j, u i * y1 i
  set b := ∑ i : Fin j, u i * y2 i
  set d := ∑ i : Fin j, y1 i * y2 i
  have hss1R : (0 : ℝ) < (ss1 : ℝ) := Nat.cast_pos.mpr hss1
  let z1 : Fin j → ℝ := fun i => u i - (a / (ss1 : ℝ)) * y1 i
  let z2 : Fin j → ℝ := fun i => y2 i - (d / (ss1 : ℝ)) * y1 i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z1 z2
  have hz1_sq : ∑ i : Fin j, (z1 i) ^ 2 ≤ 1 - a ^ 2 / (ss1 : ℝ) := by
    have hexp : ∑ i : Fin j, (z1 i) ^ 2 =
        (∑ i : Fin j, (u i) ^ 2) - 2 * (a / (ss1 : ℝ)) * a +
        (a / (ss1 : ℝ)) ^ 2 * (∑ i : Fin j, (y1 i) ^ 2) := by
      dsimp only [z1]
      calc ∑ i : Fin j, (u i - a / (ss1 : ℝ) * y1 i) ^ 2
          = ∑ i : Fin j, ((u i) ^ 2 - 2 * (a / (ss1 : ℝ)) * (u i * y1 i) + (a / (ss1 : ℝ)) ^ 2 * (y1 i) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin j, (u i) ^ 2) - 2 * (a / (ss1 : ℝ)) * a +
            (a / (ss1 : ℝ)) ^ 2 * (∑ i : Fin j, (y1 i) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hy1]
    have hsimp : -2 * (a / (ss1 : ℝ)) * a + (a / (ss1 : ℝ)) ^ 2 * (ss1 : ℝ) = -(a ^ 2 / (ss1 : ℝ)) := by
      field_simp [ne_of_gt hss1R]; ring
    linarith
  have hz2_sq : ∑ i : Fin j, (z2 i) ^ 2 = (ss2 : ℝ) - d ^ 2 / (ss1 : ℝ) := by
    dsimp only [z2]
    calc ∑ i : Fin j, (y2 i - d / (ss1 : ℝ) * y1 i) ^ 2
        = ∑ i : Fin j, ((y2 i) ^ 2 - 2 * (d / (ss1 : ℝ)) * (y1 i * y2 i) + (d / (ss1 : ℝ)) ^ 2 * (y1 i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin j, (y2 i) ^ 2) - 2 * (d / (ss1 : ℝ)) * d +
          (d / (ss1 : ℝ)) ^ 2 * (∑ i : Fin j, (y1 i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (ss2 : ℝ) - d ^ 2 / (ss1 : ℝ) := by
            rw [hy1, hy2]; field_simp [ne_of_gt hss1R]; ring
  have hz12 : ∑ i : Fin j, z1 i * z2 i = b - a * d / (ss1 : ℝ) := by
    dsimp only [z1, z2]
    calc ∑ i : Fin j, (u i - a / (ss1 : ℝ) * y1 i) * (y2 i - d / (ss1 : ℝ) * y1 i)
        = ∑ i : Fin j, (u i * y2 i - (d / (ss1 : ℝ)) * (u i * y1 i) - (a / (ss1 : ℝ)) * (y1 i * y2 i) +
            (a * d / (ss1 : ℝ) ^ 2) * (y1 i) ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = b - (d / (ss1 : ℝ)) * a - (a / (ss1 : ℝ)) * d +
          (a * d / (ss1 : ℝ) ^ 2) * (∑ i : Fin j, (y1 i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = b - a * d / (ss1 : ℝ) := by
            rw [hy1]; field_simp [ne_of_gt hss1R]; ring
  rw [hz12, hz2_sq] at hcs
  have hz2_nn : 0 ≤ (ss2 : ℝ) - d ^ 2 / (ss1 : ℝ) := by
    rw [← hz2_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgram : (b - a * d / (ss1 : ℝ)) ^ 2 ≤ (1 - a ^ 2 / (ss1 : ℝ)) * ((ss2 : ℝ) - d ^ 2 / (ss1 : ℝ)) :=
    le_trans hcs (mul_le_mul_of_nonneg_right hz1_sq hz2_nn)
  have ha_le : a ^ 2 ≤ (ss1 : ℝ) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u y1
    rw [hy1] at this; nlinarith [Nat.cast_nonneg (α := ℝ) ss1]
  have hb_le : b ^ 2 ≤ (ss2 : ℝ) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u y2
    rw [hy2] at this; nlinarith [Nat.cast_nonneg (α := ℝ) ss2]
  exact r1_pair_incompat_alg hss1 hprod_gt hL_pos hL_sq hgram ha_le hb_le hdp ha hb

end OrbitBounds

/-! ## §3b. Unified Block-Bessel Projection (`P_r² = P_r`), Markov Trace, Global SF & Support Existence -/

section BlockBessel

/-- Flip-involution oddness lemma: if `B` is closed under `flip i` and `F (flip i c) = -F c`,
then `∑ c ∈ B, F c = 0`. -/
lemma sum_odd_flip_zero {j : ℕ} {B : Finset (Fin j → ℤ)}
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    (i : Fin j) (F : (Fin j → ℤ) → ℝ)
    (hF : ∀ c ∈ B, F (Function.update c i (-c i)) = -F c) :
    ∑ c ∈ B, F c = 0 := by
  have hbij : ∑ c ∈ B, F (Function.update c i (-c i)) = ∑ c ∈ B, F c := by
    refine Finset.sum_bij (fun c _ => Function.update c i (-c i))
      (fun c hc => hB_flip i c hc)
      (fun a _ b _ heq => by
        funext t
        have ht := congrFun heq t
        by_cases hti : t = i
        · subst hti; simp at ht; omega
        · simpa [Function.update_of_ne hti] using ht)
      (fun c hc => ⟨Function.update c i (-c i), hB_flip i c hc, by
        funext t; by_cases hti : t = i
        · subst hti; simp
        · simp [Function.update_of_ne hti]⟩)
      (fun _ _ => rfl)
  have hneg : ∑ c ∈ B, F (Function.update c i (-c i)) = -(∑ c ∈ B, F c) := by
    rw [Finset.sum_congr rfl hF, Finset.sum_neg_distrib]
  linarith

/-- Swap-invariance lemma: if `B` is closed under `c ∘ swap i k`, then sums over `B` are invariant. -/
lemma sum_swap_eq {j : ℕ} {B : Finset (Fin j → ℤ)}
    {i k : Fin j} (hB_swap : ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (F : (Fin j → ℤ) → ℝ) :
    ∑ c ∈ B, F (c ∘ Equiv.swap i k) = ∑ c ∈ B, F c := by
  refine Finset.sum_bij (fun c _ => c ∘ Equiv.swap i k)
    (fun c hc => hB_swap c hc)
    (fun a _ b _ heq => by
      funext t
      have ht := congrFun heq (Equiv.swap i k t)
      simpa using ht)
    (fun c hc => ⟨c ∘ Equiv.swap i k, hB_swap c hc, by funext t; simp⟩)
    (fun _ _ => rfl)

/-- Helper: `Function.update c i (-c i)` negates entry `i` and preserves all other entries. -/
private lemma update_neg_sq {j : ℕ} (c : Fin j → ℤ) (i t : Fin j) :
    ((Function.update c i (-c i) t : ℤ) : ℝ) ^ 2 = (c t : ℝ) ^ 2 := by
  by_cases h : t = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Off-diagonal coordinate product sums to `0` on a flip-closed orbit. -/
lemma sum_B_off_zero {j : ℕ} {B : Finset (Fin j → ℤ)}
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    {i k : Fin j} (hik : i ≠ k) :
    ∑ c ∈ B, (c i : ℝ) * (c k : ℝ) = 0 :=
  sum_odd_flip_zero hB_flip i (fun c => (c i : ℝ) * (c k : ℝ)) fun c _ => by
    simp [Function.update_of_ne hik.symm]

/-- Off-diagonal times any diagonal square sums to `0` on a flip-closed orbit. -/
lemma sum_B_off_mul_diag_zero {j : ℕ} {B : Finset (Fin j → ℤ)}
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    {i k l : Fin j} (hik : i ≠ k) :
    ∑ c ∈ B, (c i : ℝ) * (c k : ℝ) * ((c l : ℝ) ^ 2) = 0 :=
  sum_odd_flip_zero hB_flip i (fun c => (c i : ℝ) * (c k : ℝ) * ((c l : ℝ) ^ 2)) fun c _ => by
    rw [update_neg_sq c i l, Function.update_self, Function.update_of_ne hik.symm]
    push_cast; ring

/-- Distinct unordered off-diagonal pairs are orthogonal on a flip-closed orbit. -/
lemma sum_B_off_mul_off_zero {j : ℕ} {B : Finset (Fin j → ℤ)}
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    {i k l m : Fin j} (hik : i ≠ k) (hlm : l ≠ m)
    (hne : ({i, k} : Finset (Fin j)) ≠ {l, m}) :
    ∑ c ∈ B, ((c i : ℝ) * (c k : ℝ)) * ((c l : ℝ) * (c m : ℝ)) = 0 := by
  have hex : (i ≠ l ∧ i ≠ m) ∨ (k ≠ l ∧ k ≠ m) := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h1, h2⟩
    apply hne; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hil : i = l
    · by_cases hkl : k = l
      · exact absurd (hil.trans hkl.symm) hik
      · have hkm := h2 hkl; subst hil; subst hkm; tauto
    · have him := h1 hil
      by_cases hkm : k = m
      · exact absurd (him.trans hkm.symm) hik
      · have hkl : k = l := by by_contra h; exact hkm (h2 h)
        subst him; subst hkl; tauto
  rcases hex with ⟨hil, him⟩ | ⟨hkl, hkm⟩
  · exact sum_odd_flip_zero hB_flip i _ fun c _ => by
      simp [Function.update_of_ne hik.symm, Function.update_of_ne hil.symm, Function.update_of_ne him.symm]
  · exact sum_odd_flip_zero hB_flip k _ fun c _ => by
      simp [Function.update_of_ne hik, Function.update_of_ne hkl.symm, Function.update_of_ne hkm.symm]

/-- First moment of `s_i c_i^2` on a swap-invariant orbit. -/
lemma sum_B_coord_sq {j K : ℕ} {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng cg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {B : Finset (Fin j → ℤ)}
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_cg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (s i : ℝ) * (c i : ℝ) ^ 2 = (cg g : ℝ))
    (g : Fin K) (i : Fin j) (hi : grpOf i = g) :
    ∑ c ∈ B, (s i : ℝ) * (c i : ℝ) ^ 2 = (B.card : ℝ) * (cg g : ℝ) / (ng g : ℝ) := by
  let Gg := Finset.univ.filter (fun x : Fin j => grpOf x = g)
  have hconst : ∀ i' ∈ Gg, ∑ c ∈ B, (s i' : ℝ) * (c i' : ℝ) ^ 2 = ∑ c ∈ B, (s i : ℝ) * (c i : ℝ) ^ 2 := by
    intro i' hi'
    have hi'_g : grpOf i' = g := (Finset.mem_filter.mp hi').2
    have hs_eq : s i' = s i := by rw [hs_grp i', hs_grp i, hi'_g, hi]
    rw [hs_eq, ← sum_swap_eq (hB_swap i i' (hi.trans hi'_g.symm)) (fun c => (s i : ℝ) * (c i : ℝ) ^ 2)]
    refine Finset.sum_congr rfl fun c _ => by simp
  have hsum : ∑ i' ∈ Gg, ∑ c ∈ B, (s i' : ℝ) * (c i' : ℝ) ^ 2 = (B.card : ℝ) * (cg g : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ c ∈ B, ∑ i' ∈ Gg, (s i' : ℝ) * (c i' : ℝ) ^ 2
        = ∑ _c ∈ B, (cg g : ℝ) := Finset.sum_congr rfl fun c hc => hB_cg g c hc
      _ = (B.card : ℝ) * (cg g : ℝ) := by simp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hng_card g] at hsum
  have hngR : (0 : ℝ) < (ng g : ℝ) := Nat.cast_pos.mpr (hng_pos g)
  rw [eq_div_iff (ne_of_gt hngR)]; linarith

/-- Cross-group second moment of `(s_i c_i^2)(s_k c_k^2)`. -/
lemma sum_B_pair_sq_diff_grp {j K : ℕ} {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng cg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {B : Finset (Fin j → ℤ)}
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_cg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (s i : ℝ) * (c i : ℝ) ^ 2 = (cg g : ℝ))
    {g h : Fin K} (hgh : g ≠ h) {i k : Fin j} (hi : grpOf i = g) (hk : grpOf k = h) :
    ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) =
      (B.card : ℝ) * ((cg g : ℝ) * (cg h : ℝ)) / ((ng g : ℝ) * (ng h : ℝ)) := by
  let Gg := Finset.univ.filter (fun x : Fin j => grpOf x = g)
  let Gh := Finset.univ.filter (fun x : Fin j => grpOf x = h)
  have hconst : ∀ i' ∈ Gg, ∀ k' ∈ Gh,
      ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
      ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) := by
    intro i' hi' k' hk'
    have hi'_g : grpOf i' = g := (Finset.mem_filter.mp hi').2
    have hk'_h : grpOf k' = h := (Finset.mem_filter.mp hk').2
    have hs1 : s i' = s i := by rw [hs_grp i', hs_grp i, hi'_g, hi]
    have hs2 : s k' = s k := by rw [hs_grp k', hs_grp k, hk'_h, hk]
    have hik'_ne : k' ≠ i := fun heq => hgh (hi.symm.trans (heq ▸ hk'_h))
    have hik'_ne2 : k' ≠ i' := fun heq => hgh (hi'_g.symm.trans (heq ▸ hk'_h))
    have hki_ne : i ≠ k := fun heq => hgh (hi.symm.trans (heq ▸ hk))
    have hstep1 : ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
        ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) := by
      rw [hs1, ← sum_swap_eq (hB_swap i i' (hi.trans hi'_g.symm))
        (fun c => ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2))]
      refine Finset.sum_congr rfl fun c _ => by
        simp [Equiv.swap_apply_of_ne_of_ne hik'_ne hik'_ne2]
    have hstep2 : ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
        ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) := by
      have hi_nek' : i ≠ k' := hik'_ne.symm
      rw [hs2, ← sum_swap_eq (hB_swap k k' (hk.trans hk'_h.symm))
        (fun c => ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2))]
      refine Finset.sum_congr rfl fun c _ => by
        simp [Equiv.swap_apply_of_ne_of_ne hki_ne hi_nek']
    exact hstep1.trans hstep2
  have hsum : ∑ i' ∈ Gg, ∑ k' ∈ Gh, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
      (B.card : ℝ) * ((cg g : ℝ) * (cg h : ℝ)) := by
    calc ∑ i' ∈ Gg, ∑ k' ∈ Gh, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2)
        = ∑ i' ∈ Gg, ∑ c ∈ B, ∑ k' ∈ Gh, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c ∈ B, ∑ i' ∈ Gg, ∑ k' ∈ Gh, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) :=
            Finset.sum_comm
      _ = ∑ c ∈ B, (∑ i' ∈ Gg, (s i' : ℝ) * (c i' : ℝ) ^ 2) * (∑ k' ∈ Gh, (s k' : ℝ) * (c k' : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun c _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ _c ∈ B, (cg g : ℝ) * (cg h : ℝ) := Finset.sum_congr rfl fun c hc => by rw [hB_cg g c hc, hB_cg h c hc]
      _ = (B.card : ℝ) * ((cg g : ℝ) * (cg h : ℝ)) := by simp
  have hconst_sum : ∑ i' ∈ Gg, ∑ k' ∈ Gh, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
      ((ng g : ℝ) * (ng h : ℝ)) * ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) := by
    have h1 : ∀ i' ∈ Gg, ∑ k' ∈ Gh, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) =
        (ng h : ℝ) * ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) := fun i' hi' => by
      rw [Finset.sum_congr rfl fun k' hk' => hconst i' hi' k' hk', Finset.sum_const, nsmul_eq_mul, hng_card h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hng_card g]; ring
  rw [hconst_sum] at hsum
  have hden_pos : (0 : ℝ) < (ng g : ℝ) * (ng h : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (hng_pos g)) (Nat.cast_pos.mpr (hng_pos h))
  rw [eq_div_iff (ne_of_gt hden_pos)]; linarith

/-- Within-group second moment of `(s_i c_i^2)(s_k c_k^2)` for `i ≠ k` in the same group `G_g`. -/
lemma sum_B_pair_sq_same_grp {j K : ℕ} {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng cg qg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    {B : Finset (Fin j → ℤ)}
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_cg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (s i : ℝ) * (c i : ℝ) ^ 2 = (cg g : ℝ))
    (hB_qg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = (qg g : ℝ))
    {g : Fin K} (hng2 : 2 ≤ ng g) {i k : Fin j} (hi : grpOf i = g) (hk : grpOf k = g) (hik : i ≠ k) :
    ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) =
      (B.card : ℝ) * ((cg g : ℝ) ^ 2 - (qg g : ℝ)) / ((ng g : ℝ) * ((ng g : ℝ) - 1)) := by
  let Gg := Finset.univ.filter (fun x : Fin j => grpOf x = g)
  let F (a b : Fin j) : ℝ := ∑ c ∈ B, ((s a : ℝ) * (c a : ℝ) ^ 2) * ((s b : ℝ) * (c b : ℝ) ^ 2)
  have hF_symm : ∀ a b : Fin j, F a b = F b a := fun a b =>
    Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hF_step : ∀ a b b' : Fin j, grpOf a = g → grpOf b = g → grpOf b' = g → a ≠ b → a ≠ b' →
      F a b' = F a b := fun a b b' ha hb hb' hab hab' => by
    dsimp only [F]
    have hs_eq : s b' = s b := by rw [hs_grp b', hs_grp b, hb', hb]
    rw [hs_eq, ← sum_swap_eq (hB_swap b b' (hb.trans hb'.symm))
      (fun c => ((s a : ℝ) * (c a : ℝ) ^ 2) * ((s b : ℝ) * (c b : ℝ) ^ 2))]
    refine Finset.sum_congr rfl fun c _ => by
      simp [Equiv.swap_apply_of_ne_of_ne hab hab']
  have hconst : ∀ i' ∈ Gg, ∀ k' ∈ Gg.erase i', F i' k' = F i k := by
    intro i' hi' k' hk'
    have hi'_g : grpOf i' = g := (Finset.mem_filter.mp hi').2
    have hk'_g : grpOf k' = g := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk')).2
    have hne' : i' ≠ k' := (Finset.ne_of_mem_erase hk').symm
    by_cases hik' : i' = k
    · by_cases hk'i : k' = i
      · rw [hik', hk'i]; exact hF_symm k i
      · rw [hik']; exact (hF_step k i k' hk hi hk'_g hik.symm (hik' ▸ hne')).trans (hF_symm k i)
    · calc F i' k' = F i' k := hF_step i' k k' hi'_g hk hk'_g hik' hne'
        _ = F k i' := hF_symm i' k
        _ = F k i := hF_step k i i' hk hi hi'_g hik.symm (Ne.symm hik')
        _ = F i k := hF_symm k i
  have hsum : ∑ i' ∈ Gg, ∑ k' ∈ Gg.erase i', F i' k' = (B.card : ℝ) * ((cg g : ℝ) ^ 2 - (qg g : ℝ)) := by
    dsimp only [F]
    calc ∑ i' ∈ Gg, ∑ k' ∈ Gg.erase i', ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2)
        = ∑ i' ∈ Gg, ∑ c ∈ B, ∑ k' ∈ Gg.erase i', ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c ∈ B, ∑ i' ∈ Gg, ∑ k' ∈ Gg.erase i', ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) :=
            Finset.sum_comm
      _ = ∑ c ∈ B, ((∑ i' ∈ Gg, (s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2 - ∑ i' ∈ Gg, ((s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hsq : (∑ i' ∈ Gg, (s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2 =
                (∑ i' ∈ Gg, ((s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2) +
                ∑ i' ∈ Gg, ∑ k' ∈ Gg.erase i', ((s i' : ℝ) * (c i' : ℝ) ^ 2) * ((s k' : ℝ) * (c k' : ℝ) ^ 2) := by
              rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i' hi' => ?_
              rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi']; ring
            linarith only [hsq]
      _ = ∑ _c ∈ B, ((cg g : ℝ) ^ 2 - (qg g : ℝ)) := Finset.sum_congr rfl fun c hc => by rw [hB_cg g c hc, hB_qg g c hc]
      _ = (B.card : ℝ) * ((cg g : ℝ) ^ 2 - (qg g : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hconst_sum : ∑ i' ∈ Gg, ∑ k' ∈ Gg.erase i', F i' k' = ((ng g : ℝ) * ((ng g : ℝ) - 1)) * F i k := by
    have h1 : ∀ i' ∈ Gg, ∑ k' ∈ Gg.erase i', F i' k' = ((ng g : ℝ) - 1) * F i k := fun i' hi' => by
      rw [Finset.sum_congr rfl fun k' hk' => hconst i' hi' k' hk', Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hi', hng_card g, Nat.cast_sub (by omega : 1 ≤ ng g)]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hng_card g]; ring
  rw [hconst_sum] at hsum
  have hngR : (2 : ℝ) ≤ (ng g : ℝ) := by exact_mod_cast hng2
  have hden_pos : (0 : ℝ) < (ng g : ℝ) * ((ng g : ℝ) - 1) := by nlinarith
  change F i k = _
  rw [eq_div_iff (ne_of_gt hden_pos)]; linarith

/-- Within-group fourth-moment (centered diagonal variance) on a swap-invariant orbit. -/
lemma sum_B_diag_sq {j K : ℕ} {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng qg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {B : Finset (Fin j → ℤ)}
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_qg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = (qg g : ℝ))
    (g : Fin K) (i : Fin j) (hi : grpOf i = g) :
    ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = (B.card : ℝ) * (qg g : ℝ) / (ng g : ℝ) := by
  let Gg := Finset.univ.filter (fun x : Fin j => grpOf x = g)
  have hconst : ∀ i' ∈ Gg, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2 = ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 := by
    intro i' hi'
    have hi'_g : grpOf i' = g := (Finset.mem_filter.mp hi').2
    have hs_eq : s i' = s i := by rw [hs_grp i', hs_grp i, hi'_g, hi]
    rw [hs_eq, ← sum_swap_eq (hB_swap i i' (hi.trans hi'_g.symm)) (fun c => ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2)]
    refine Finset.sum_congr rfl fun c _ => by simp
  have hsum : ∑ i' ∈ Gg, ∑ c ∈ B, ((s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2 = (B.card : ℝ) * (qg g : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ c ∈ B, ∑ i' ∈ Gg, ((s i' : ℝ) * (c i' : ℝ) ^ 2) ^ 2
        = ∑ _c ∈ B, (qg g : ℝ) := Finset.sum_congr rfl fun c hc => hB_qg g c hc
      _ = (B.card : ℝ) * (qg g : ℝ) := by simp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hng_card g] at hsum
  have hngR : (0 : ℝ) < (ng g : ℝ) := Nat.cast_pos.mpr (hng_pos g)
  rw [eq_div_iff (ne_of_gt hngR)]; linarith

/-- **Master Exact Variance Inequality on a Signature Orbit (`sum_B_quad_fluct_sq_le`):**
For ANY symmetric matrix `P : Matrix (Fin j) (Fin j) ℝ` and any flip+swap-invariant orbit `B`:
1. `∑ c ∈ B, (f c - μ) = 0`, where `f c = y(c)ᵀ P y(c)` and `μ = ∑ g, (c_g / n_g) * P_g`,
2. `∑ c ∈ B, (f c - μ)² ≤ |B| * ( ∑_{g < h} (4 c_g c_h / (n_g n_h)) t_{gh} + ∑_g l_{gg}(g) (t_{gg} - P_g² / n_g) )`. -/
theorem sum_B_quad_fluct_sq_le {j K : ℕ} {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng cg qg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {B : Finset (Fin j → ℤ)}
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_cg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (s i : ℝ) * (c i : ℝ) ^ 2 = (cg g : ℝ))
    (hB_qg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = (qg g : ℝ))
    (P : Matrix (Fin j) (Fin j) ℝ) (hP_symm : ∀ i k, P i k = P k i) :
    let G : Fin K → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOf i = g
    let f : (Fin j → ℤ) → ℝ := fun c =>
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (s i : ℝ) * (c i : ℝ)) * (Real.sqrt (s k : ℝ) * (c k : ℝ))
    let Pg : Fin K → ℝ := fun g => ∑ i ∈ G g, P i i
    let μ : ℝ := ∑ g : Fin K, ((cg g : ℝ) / (ng g : ℝ)) * Pg g
    let t : Fin K → Fin K → ℝ := fun g h => ∑ i ∈ G g, ∑ k ∈ G h, (P i k) ^ 2
    let lgg : Fin K → ℝ := fun g =>
      if ng g ≤ 1 then 0
      else max (2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) ((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) /
        ((ng g : ℝ) * ((ng g : ℝ) - 1))
    (∑ c ∈ B, (f c - μ) = 0) ∧
    (∑ c ∈ B, (f c - μ) ^ 2 ≤ (B.card : ℝ) * (
      (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
        4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * t g h) +
      (∑ g : Fin K, lgg g * (t g g - (Pg g) ^ 2 / (ng g : ℝ))))) := by
  classical
  intro G f Pg μ t lgg
  let d : (Fin j → ℤ) → Fin j → ℝ := fun c i =>
    (s i : ℝ) * (c i : ℝ) ^ 2 - (cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ)
  let A : (Fin j → ℤ) → ℝ := fun c =>
    ∑ g : Fin K, ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) * d c i
  let E : (Fin j → ℤ) → ℝ := fun c =>
    ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k),
      (2 * P i k * Real.sqrt (s i : ℝ) * Real.sqrt (s k : ℝ)) * ((c i : ℝ) * (c k : ℝ))
  -- Step 1: Decompose `f c - μ = A c + E c` for every `c ∈ B`!
  have hf_decomp : ∀ c ∈ B, f c - μ = A c + E c := by
    intro c hc
    -- Split `f c` into diagonal + off-diagonal (`i < k` and `k < i`)
    have hf_split : f c = (∑ i : Fin j, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2)) + E c := by
      dsimp only [f, E]
      have hdiag : ∀ i : Fin j,
          P i i * (Real.sqrt (s i : ℝ) * (c i : ℝ)) * (Real.sqrt (s i : ℝ) * (c i : ℝ)) =
          P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) := fun i => by
        have hsq : Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ) = (s i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc P i i * (Real.sqrt (s i : ℝ) * (c i : ℝ)) * (Real.sqrt (s i : ℝ) * (c i : ℝ))
            = P i i * ((Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ)) * (c i : ℝ) ^ 2) := by ring
          _ = P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) := by rw [hsq]
      let term (i k : Fin j) : ℝ :=
        P i k * (Real.sqrt (s i : ℝ) * (c i : ℝ)) * (Real.sqrt (s k : ℝ) * (c k : ℝ))
      have hsymm : ∀ i k, term i k = term k i := fun i k => by
        dsimp only [term]; rw [hP_symm i k]; ring
      have htri : ∑ i : Fin j, ∑ k : Fin j, term i k =
          (∑ i : Fin j, term i i) +
          (∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k), term i k) +
          (∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => k < i), term i k) := by
        have hrow : ∀ i : Fin j, ∑ k : Fin j, term i k =
            term i i + (∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k), term i k) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin j => k < i), term i k) := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hpart : Finset.univ.erase i =
              (Finset.univ.filter fun k : Fin j => i < k) ∪ (Finset.univ.filter fun k : Fin j => k < i) := by
            ext k; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
            constructor
            · intro hne; exact lt_or_gt_of_ne (Ne.symm hne)
            · rintro (h | h)
              · exact ne_of_gt h
              · exact ne_of_lt h
          have hdisj : Disjoint (Finset.univ.filter fun k : Fin j => i < k) (Finset.univ.filter fun k : Fin j => k < i) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            exact lt_asymm e1 e2
          rw [hpart, Finset.sum_union hdisj, add_assoc]
        simp_rw [hrow, Finset.sum_add_distrib]
      have hswap_lt : ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => k < i), term i k =
          ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k), term i k := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · exact hsymm k i
        · rfl
      change ∑ i : Fin j, ∑ k : Fin j, term i k = _
      rw [htri, hswap_lt]
      have hdiag_s : ∑ i : Fin j, term i i = ∑ i : Fin j, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun i _ => hdiag i
      have hoff_s : (∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k), term i k) +
          (∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k), term i k) =
          ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j => i < k),
            (2 * P i k * Real.sqrt (s i : ℝ) * Real.sqrt (s k : ℝ)) * ((c i : ℝ) * (c k : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [term]; ring
      rw [hdiag_s, add_assoc, hoff_s]
    -- Partition diagonal sum by groups `G g`
    have hdiag_part : ∑ i : Fin j, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) - μ = A c := by
      have hpart : ∑ i : Fin j, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) =
          ∑ g : Fin K, ∑ i ∈ G g, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp [G]
        · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
          rw [Finset.disjoint_left]; intro i h1 h2
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          exact hne (e1.symm.trans e2)
      rw [hpart]; dsimp only [μ, A]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hng_pos g))
      have hd_sum : ∑ i ∈ G g, d c i = 0 := by
        have h1 : ∀ i ∈ G g, d c i = (s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := fun i hi => by
          dsimp only [d]; rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hB_cg g c hc, Finset.sum_const, nsmul_eq_mul, hng_card g]
        field_simp [hng_ne]; ring
      have hP_sum : ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hng_card g]
        dsimp only [Pg]; field_simp [hng_ne]; ring
      calc ∑ i ∈ G g, P i i * ((s i : ℝ) * (c i : ℝ) ^ 2) - (cg g : ℝ) / (ng g : ℝ) * Pg g
          = ∑ i ∈ G g, P i i * (d c i + (cg g : ℝ) / (ng g : ℝ)) - (cg g : ℝ) / (ng g : ℝ) * Pg g := by
              congr 1; refine Finset.sum_congr rfl fun i hi => by
                dsimp only [d]; rw [(Finset.mem_filter.mp hi).2]; ring
        _ = ∑ i ∈ G g, P i i * d c i := by
              have h1 : ∑ i ∈ G g, P i i * (d c i + (cg g : ℝ) / (ng g : ℝ)) =
                  (∑ i ∈ G g, P i i * d c i) + ((cg g : ℝ) / (ng g : ℝ)) * Pg g := by
                simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp only [Pg]; ring
              linarith
        _ = ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) * d c i := by
              have h2 : ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) * d c i =
                  (∑ i ∈ G g, P i i * d c i) - (Pg g / (ng g : ℝ)) * ∑ i ∈ G g, d c i := by
                simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [h2, hd_sum, mul_zero, sub_zero]
    linarith
  -- Step 2: `∑ c ∈ B, A c = 0` and `∑ c ∈ B, E c = 0`
  have hsum_d : ∀ i : Fin j, ∑ c ∈ B, d c i = 0 := fun i => by
    dsimp only [d]; rw [Finset.sum_sub_distrib,
      sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg (grpOf i) i rfl,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_A : ∑ c ∈ B, A c = 0 := by
    dsimp only [A]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hsum_d i, mul_zero]
  have hsum_E : ∑ c ∈ B, E c = 0 := by
    dsimp only [E]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.mul_sum, sum_B_off_zero hB_flip (ne_of_lt (Finset.mem_filter.mp hk).2), mul_zero]
  constructor
  · rw [Finset.sum_congr rfl hf_decomp, Finset.sum_add_distrib, hsum_A, hsum_E, add_zero]
  -- Step 3: Cross term `∑ c ∈ B, A c * E c = 0`!
  have hAE_zero : ∑ c ∈ B, A c * E c = 0 := by
    have hmul_d_off : ∀ (i k l : Fin j), i < k → ∑ c ∈ B, d c l * ((c i : ℝ) * (c k : ℝ)) = 0 := fun i k l hik => by
      dsimp only [d]
      have h1 : ∑ c ∈ B, ((s l : ℝ) * (c l : ℝ) ^ 2 - (cg (grpOf l) : ℝ) / (ng (grpOf l) : ℝ)) * ((c i : ℝ) * (c k : ℝ)) =
          (s l : ℝ) * (∑ c ∈ B, (c i : ℝ) * (c k : ℝ) * (c l : ℝ) ^ 2) -
          ((cg (grpOf l) : ℝ) / (ng (grpOf l) : ℝ)) * (∑ c ∈ B, (c i : ℝ) * (c k : ℝ)) := by
        have h1a : ∑ c ∈ B, ((s l : ℝ) * (c l : ℝ) ^ 2 - (cg (grpOf l) : ℝ) / (ng (grpOf l) : ℝ)) * ((c i : ℝ) * (c k : ℝ)) =
            (∑ c ∈ B, (s l : ℝ) * ((c i : ℝ) * (c k : ℝ) * (c l : ℝ) ^ 2)) -
            (∑ c ∈ B, ((cg (grpOf l) : ℝ) / (ng (grpOf l) : ℝ)) * ((c i : ℝ) * (c k : ℝ))) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1a, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [h1, sum_B_off_mul_diag_zero hB_flip (ne_of_lt hik), sum_B_off_zero hB_flip (ne_of_lt hik)]; ring
    dsimp only [A, E]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hpull : ∑ c ∈ B, (P l l - Pg g / (ng g : ℝ)) * d c l *
        (2 * P i k * Real.sqrt (s i : ℝ) * Real.sqrt (s k : ℝ) * ((c i : ℝ) * (c k : ℝ))) =
        ((P l l - Pg g / (ng g : ℝ)) * (2 * P i k * Real.sqrt (s i : ℝ) * Real.sqrt (s k : ℝ))) *
          ∑ c ∈ B, d c l * ((c i : ℝ) * (c k : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpull, hmul_d_off i k l (Finset.mem_filter.mp hk).2, mul_zero]
  -- Step 4: Evaluate `∑ c ∈ B, (A c)^2`!
  have hA_sq : ∑ c ∈ B, (A c) ^ 2 ≤
      (B.card : ℝ) * ∑ g : Fin K, lgg g * (∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2) := by
    let Ag (g : Fin K) (c : Fin j → ℤ) : ℝ := ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) * d c i
    have hcross_grp : ∀ g h : Fin K, g ≠ h → ∑ c ∈ B, Ag g c * Ag h c = 0 := fun g h hgh => by
      dsimp only [Ag]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k hk => ?_
      have hi_g : grpOf i = g := (Finset.mem_filter.mp hi).2
      have hk_h : grpOf k = h := (Finset.mem_filter.mp hk).2
      have hcov0 : ∑ c ∈ B, d c i * d c k = 0 := by
        dsimp only [d]; rw [hi_g, hk_h]
        have hexp : ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) *
            ((s k : ℝ) * (c k : ℝ) ^ 2 - (cg h : ℝ) / (ng h : ℝ)) =
            (∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2)) -
            ((cg h : ℝ) / (ng h : ℝ)) * (∑ c ∈ B, (s i : ℝ) * (c i : ℝ) ^ 2) -
            ((cg g : ℝ) / (ng g : ℝ)) * (∑ c ∈ B, (s k : ℝ) * (c k : ℝ) ^ 2) +
            (B.card : ℝ) * (((cg g : ℝ) / (ng g : ℝ)) * ((cg h : ℝ) / (ng h : ℝ))) := by
          have h1 : ∀ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) *
              ((s k : ℝ) * (c k : ℝ) ^ 2 - (cg h : ℝ) / (ng h : ℝ)) =
              ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) -
              ((cg h : ℝ) / (ng h : ℝ)) * ((s i : ℝ) * (c i : ℝ) ^ 2) -
              ((cg g : ℝ) / (ng g : ℝ)) * ((s k : ℝ) * (c k : ℝ) ^ 2) +
              ((cg g : ℝ) / (ng g : ℝ)) * ((cg h : ℝ) / (ng h : ℝ)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
        rw [hexp, sum_B_pair_sq_diff_grp hs_grp hng_card hng_pos hB_swap hB_cg hgh hi_g hk_h,
            sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg g i hi_g,
            sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg h k hk_h]
        ring
      have hpull : ∑ c ∈ B, (P i i - Pg g / (ng g : ℝ)) * d c i * ((P k k - Pg h / (ng h : ℝ)) * d c k) =
          ((P i i - Pg g / (ng g : ℝ)) * (P k k - Pg h / (ng h : ℝ))) * ∑ c ∈ B, d c i * d c k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hpull, hcov0, mul_zero]
    have hsplit_A : ∑ c ∈ B, (A c) ^ 2 = ∑ g : Fin K, ∑ c ∈ B, (Ag g c) ^ 2 := by
      have hsq : ∀ c : Fin j → ℤ, (A c) ^ 2 = ∑ g : Fin K, ∑ h : Fin K, Ag g c * Ag h c := fun c => by
        dsimp only [A, Ag]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
      have hrest : ∑ h ∈ Finset.univ.erase g, ∑ c ∈ B, Ag g c * Ag h c = 0 :=
        Finset.sum_eq_zero fun h hh => hcross_grp g h (Finset.ne_of_mem_erase hh).symm
      rw [hrest, add_zero]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit_A, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hng1 : ng g ≤ 1
    · have hng_eq1 : ng g = 1 := by have := hng_pos g; omega
      have hcard1 : (G g).card = 1 := by rw [hng_card g, hng_eq1]
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard1
      have hAg0 : ∀ c : Fin j → ℤ, Ag g c = 0 := fun c => by
        dsimp only [Ag, Pg]; rw [hi0, hng_eq1]; simp
      simp [hAg0, lgg, hng1]
    · have hng2 : 2 ≤ ng g := by omega
      have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hng1_ne : (ng g : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (ng g : ℝ) := by exact_mod_cast hng2
        linarith
      let x (i : Fin j) : ℝ := P i i - Pg g / (ng g : ℝ)
      have hx_sum : ∑ i ∈ G g, x i = 0 := by
        dsimp only [x, Pg]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hng_card g]
        field_simp [hng_ne]; ring
      let α : ℝ := (B.card : ℝ) * ((qg g : ℝ) - (cg g : ℝ) ^ 2 / (ng g : ℝ)) / (ng g : ℝ)
      let β : ℝ := -((B.card : ℝ) * ((qg g : ℝ) - (cg g : ℝ) ^ 2 / (ng g : ℝ)) / ((ng g : ℝ) * ((ng g : ℝ) - 1)))
      have hdiag_v : ∀ i ∈ G g, ∑ c ∈ B, (d c i) ^ 2 = α := fun i hi => by
        have hi_g : grpOf i = g := (Finset.mem_filter.mp hi).2
        dsimp only [d, α]; rw [hi_g]
        have hexp : ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) ^ 2 =
            (∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2) -
            2 * ((cg g : ℝ) / (ng g : ℝ)) * (∑ c ∈ B, (s i : ℝ) * (c i : ℝ) ^ 2) +
            (B.card : ℝ) * ((cg g : ℝ) / (ng g : ℝ)) ^ 2 := by
          have h1 : ∀ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) ^ 2 =
              ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 - 2 * ((cg g : ℝ) / (ng g : ℝ)) * ((s i : ℝ) * (c i : ℝ) ^ 2) +
              ((cg g : ℝ) / (ng g : ℝ)) ^ 2 := fun _ _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        rw [hexp, sum_B_diag_sq hs_grp hng_card hng_pos hB_swap hB_qg g i hi_g,
            sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg g i hi_g]
        field_simp [hng_ne]; ring
      have hoff_v : ∀ i ∈ G g, ∀ k ∈ G g, i ≠ k → ∑ c ∈ B, d c i * d c k = β := fun i hi k hk hik => by
        have hi_g : grpOf i = g := (Finset.mem_filter.mp hi).2
        have hk_g : grpOf k = g := (Finset.mem_filter.mp hk).2
        dsimp only [d, β]; rw [hi_g, hk_g]
        have hexp : ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) *
            ((s k : ℝ) * (c k : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) =
            (∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2)) -
            ((cg g : ℝ) / (ng g : ℝ)) * (∑ c ∈ B, (s i : ℝ) * (c i : ℝ) ^ 2) -
            ((cg g : ℝ) / (ng g : ℝ)) * (∑ c ∈ B, (s k : ℝ) * (c k : ℝ) ^ 2) +
            (B.card : ℝ) * ((cg g : ℝ) / (ng g : ℝ)) ^ 2 := by
          have h1 : ∀ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) *
              ((s k : ℝ) * (c k : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ)) =
              ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) -
              ((cg g : ℝ) / (ng g : ℝ)) * ((s i : ℝ) * (c i : ℝ) ^ 2) -
              ((cg g : ℝ) / (ng g : ℝ)) * ((s k : ℝ) * (c k : ℝ) ^ 2) +
              ((cg g : ℝ) / (ng g : ℝ)) ^ 2 := fun _ _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
        rw [hexp, sum_B_pair_sq_same_grp hs_grp hng_card hB_swap hB_cg hB_qg hng2 hi_g hk_g hik,
            sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg g i hi_g,
            sum_B_coord_sq hs_grp hng_card hng_pos hB_swap hB_cg g k hk_g]
        field_simp [hng_ne, hng1_ne]; ring
      have hAg_eq : ∑ c ∈ B, (Ag g c) ^ 2 = (α - β) * ∑ i ∈ G g, (x i) ^ 2 := by
        have hexp : ∑ c ∈ B, (Ag g c) ^ 2 = ∑ i ∈ G g, ∑ k ∈ G g, (x i * x k) * ∑ c ∈ B, d c i * d c k := by
          dsimp only [Ag, x]
          have h1 : ∀ c : Fin j → ℤ, (∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) * d c i) ^ 2 =
              ∑ i ∈ G g, ∑ k ∈ G g, ((P i i - Pg g / (ng g : ℝ)) * (P k k - Pg g / (ng g : ℝ))) * (d c i * d c k) := fun c => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hexp]
        have hrow : ∀ i ∈ G g, ∑ k ∈ G g, (x i * x k) * ∑ c ∈ B, d c i * d c k = (α - β) * (x i) ^ 2 := fun i hi => by
          rw [← Finset.add_sum_erase _ _ hi]
          have hdiag_i : (x i * x i) * ∑ c ∈ B, d c i * d c i = α * (x i) ^ 2 := by
            have : ∑ c ∈ B, d c i * d c i = ∑ c ∈ B, (d c i) ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
            rw [this, hdiag_v i hi]; ring
          have hoff_i : ∑ k ∈ (G g).erase i, (x i * x k) * ∑ c ∈ B, d c i * d c k = -(β * (x i) ^ 2) := by
            have h1 : ∑ k ∈ (G g).erase i, (x i * x k) * ∑ c ∈ B, d c i * d c k =
                β * x i * ∑ k ∈ (G g).erase i, x k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => by
                rw [hoff_v i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm]; ring
            have h2 : ∑ k ∈ (G g).erase i, x k = -x i := by
              have := Finset.add_sum_erase (G g) x hi; linarith
            rw [h1, h2]; ring
          linarith
        rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
      rw [hAg_eq]
      have hαβ : α - β = (B.card : ℝ) * (((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) / ((ng g : ℝ) * ((ng g : ℝ) - 1))) := by
        dsimp only [α, β]; field_simp [hng_ne, hng1_ne]; ring
      rw [hαβ]
      have hle_lgg : ((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) / ((ng g : ℝ) * ((ng g : ℝ) - 1)) ≤ lgg g := by
        dsimp only [lgg]; simp only [hng1, ↓reduceIte]
        have hden_pos : (0 : ℝ) < (ng g : ℝ) * ((ng g : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (ng g : ℝ) := by exact_mod_cast hng2
          nlinarith
        exact div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hden_pos)
      have hsq_nn : 0 ≤ ∑ i ∈ G g, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      calc (B.card : ℝ) * (((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) / ((ng g : ℝ) * ((ng g : ℝ) - 1))) *
              ∑ i ∈ G g, (x i) ^ 2
          ≤ (B.card : ℝ) * lgg g * ∑ i ∈ G g, (x i) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_lgg hB_nn) hsq_nn
        _ = (B.card : ℝ) * (lgg g * ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2) := by dsimp only [x]; ring
  -- Step 5: Evaluate `∑ c ∈ B, (E c)^2`!
  have hE_sq : ∑ c ∈ B, (E c) ^ 2 ≤ (B.card : ℝ) * (
      (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
        4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * t g h) +
      (∑ g : Fin K, lgg g * ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2)) := by
    let pairs : Finset (Fin j × Fin j) := Finset.univ.filter fun p : Fin j × Fin j => p.1 < p.2
    let coeff (p : Fin j × Fin j) : ℝ := 2 * P p.1 p.2 * Real.sqrt (s p.1 : ℝ) * Real.sqrt (s p.2 : ℝ)
    have hE_eq : ∀ c : Fin j → ℤ, E c = ∑ p ∈ pairs, coeff p * ((c p.1 : ℝ) * (c p.2 : ℝ)) := fun c => by
      dsimp only [E, pairs, coeff]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (q : Σ _ : Fin j, Fin j) _ => (q.1, q.2))
        (fun q hq => by
          have h1 := (Finset.mem_sigma.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩)
        (fun a _ b _ heq => by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          cases heq; rfl)
        (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    have hE_orth : ∑ c ∈ B, (E c) ^ 2 = ∑ p ∈ pairs, (coeff p) ^ 2 * ∑ c ∈ B, ((c p.1 : ℝ) * (c p.2 : ℝ)) ^ 2 := by
      simp_rw [hE_eq]
      have hsq : ∀ c : Fin j → ℤ, (∑ p ∈ pairs, coeff p * ((c p.1 : ℝ) * (c p.2 : ℝ))) ^ 2 =
          ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, (coeff p1 * coeff p2) * (((c p1.1 : ℝ) * (c p1.2 : ℝ)) * ((c p2.1 : ℝ) * (c p2.2 : ℝ))) := fun c => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p2 _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hp1]
      have hrest : ∑ p2 ∈ pairs.erase p1, ∑ c ∈ B, (coeff p1 * coeff p2) *
          (((c p1.1 : ℝ) * (c p1.2 : ℝ)) * ((c p2.1 : ℝ) * (c p2.2 : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun p2 hp2 => ?_
        rw [← Finset.mul_sum]
        have hp1_lt : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
        have hp2_lt : p2.1 < p2.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp2)).2
        have hne_p : p1 ≠ p2 := (Finset.ne_of_mem_erase hp2).symm
        have hset_ne : ({p1.1, p1.2} : Finset (Fin j)) ≠ {p2.1, p2.2} := by
          intro hset
          have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin j)) := hset ▸ by simp
          have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin j)) := hset ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          apply hne_p; apply Prod.ext
          · rcases h1 with h | h <;> rcases h2 with h' | h'
            · exact absurd (h.trans h'.symm) (ne_of_lt hp1_lt)
            · exact h
            · exfalso; exact lt_asymm hp1_lt (h ▸ h' ▸ hp2_lt)
            · exact absurd (h.trans h'.symm) (ne_of_lt hp1_lt)
          · rcases h1 with h | h <;> rcases h2 with h' | h'
            · exact absurd (h.trans h'.symm) (ne_of_lt hp1_lt)
            · exact h'
            · exfalso; exact lt_asymm hp1_lt (h ▸ h' ▸ hp2_lt)
            · exact absurd (h.trans h'.symm) (ne_of_lt hp1_lt)
        rw [sum_B_off_mul_off_zero hB_flip (ne_of_lt hp1_lt) (ne_of_lt hp2_lt) hset_ne, mul_zero]
      rw [hrest, add_zero, ← Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun c _ => by ring
    rw [hE_orth]
    -- Rewrite each term `(coeff p)^2 * ∑ c, (c p.1 * c p.2)^2` as `4 * (P p.1 p.2)^2 * ∑ c, (s p.1 c^2)(s p.2 c^2)`
    have hterm_eq : ∀ p ∈ pairs, (coeff p) ^ 2 * ∑ c ∈ B, ((c p.1 : ℝ) * (c p.2 : ℝ)) ^ 2 =
        4 * (P p.1 p.2) ^ 2 * ∑ c ∈ B, ((s p.1 : ℝ) * (c p.1 : ℝ) ^ 2) * ((s p.2 : ℝ) * (c p.2 : ℝ) ^ 2) := fun p _ => by
      dsimp only [coeff]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 : Real.sqrt (s p.1 : ℝ) ^ 2 = (s p.1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have h2 : Real.sqrt (s p.2 : ℝ) ^ 2 = (s p.2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      calc (2 * P p.1 p.2 * Real.sqrt (s p.1 : ℝ) * Real.sqrt (s p.2 : ℝ)) ^ 2 * ((c p.1 : ℝ) * (c p.2 : ℝ)) ^ 2
          = 4 * (P p.1 p.2) ^ 2 * ((Real.sqrt (s p.1 : ℝ) ^ 2 * (c p.1 : ℝ) ^ 2) *
              (Real.sqrt (s p.2 : ℝ) ^ 2 * (c p.2 : ℝ) ^ 2)) := by ring
        _ = 4 * (P p.1 p.2) ^ 2 * (((s p.1 : ℝ) * (c p.1 : ℝ) ^ 2) * ((s p.2 : ℝ) * (c p.2 : ℝ) ^ 2)) := by
              rw [h1, h2]
    rw [Finset.sum_congr rfl hterm_eq]
    -- Convert `∑ p ∈ pairs` into `(1/2) * ∑ i, ∑ k ≠ i` by symmetry, then partition by `(grpOf i, grpOf k)`!
    let Q (i k : Fin j) : ℝ :=
      2 * (P i k) ^ 2 * ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2)
    have hQ_symm : ∀ i k, Q i k = Q k i := fun i k => by
      dsimp only [Q]; rw [hP_symm i k]
      congr 1; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have hpairs_eq : ∑ p ∈ pairs, 4 * (P p.1 p.2) ^ 2 * ∑ c ∈ B, ((s p.1 : ℝ) * (c p.1 : ℝ) ^ 2) * ((s p.2 : ℝ) * (c p.2 : ℝ) ^ 2) =
        ∑ i : Fin j, ∑ k ∈ Finset.univ.erase i, Q i k := by
      have h2 : ∀ p ∈ pairs, 4 * (P p.1 p.2) ^ 2 * ∑ c ∈ B, ((s p.1 : ℝ) * (c p.1 : ℝ) ^ 2) * ((s p.2 : ℝ) * (c p.2 : ℝ) ^ 2) =
          Q p.1 p.2 + Q p.2 p.1 := fun p _ => by rw [hQ_symm p.2 p.1]; dsimp only [Q]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
      have h1 : ∑ p ∈ pairs, Q p.1 p.2 = ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k => i < k), Q i k := by
        dsimp only [pairs]; rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : Fin j, Fin j))
          (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
          (fun a _ b _ heq => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases heq; rfl)
          (fun q hq => ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩, rfl⟩)
          (fun _ _ => rfl)
      have h2' : ∑ p ∈ pairs, Q p.2 p.1 = ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k => k < i), Q i k := by
        dsimp only [pairs]; rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : Fin j, Fin j))
          (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
          (fun a _ b _ heq => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases heq; rfl)
          (fun q hq => ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, h2', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpart : Finset.univ.erase i =
          (Finset.univ.filter fun k : Fin j => i < k) ∪ (Finset.univ.filter fun k : Fin j => k < i) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
        constructor
        · intro hne; exact lt_or_gt_of_ne (Ne.symm hne)
        · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
      have hdisj : Disjoint (Finset.univ.filter fun k : Fin j => i < k) (Finset.univ.filter fun k : Fin j => k < i) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj]
    rw [hpairs_eq]
    -- Partition `∑ i, ∑ k ≠ i, Q i k` into `grpOf i = grpOf k` and `grpOf i ≠ grpOf k`!
    have hsplit_Q : ∑ i : Fin j, ∑ k ∈ Finset.univ.erase i, Q i k =
        (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), 2 * ∑ i ∈ G g, ∑ k ∈ G h, Q i k) +
        (∑ g : Fin K, ∑ i ∈ G g, ∑ k ∈ (G g).erase i, Q i k) := by
      have hbi_i : ∀ F : Fin j → ℝ, ∑ i : Fin j, F i = ∑ g : Fin K, ∑ i ∈ G g, F i := fun F => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp [G]
        · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
          rw [Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi_i]
      have hinner : ∀ g : Fin K, ∑ i ∈ G g, ∑ k ∈ Finset.univ.erase i, Q i k =
          (∑ h ∈ Finset.univ.erase g, ∑ i ∈ G g, ∑ k ∈ G h, Q i k) +
          (∑ i ∈ G g, ∑ k ∈ (G g).erase i, Q i k) := fun g => by
        have hi_split : ∀ i ∈ G g, ∑ k ∈ Finset.univ.erase i, Q i k =
            (∑ h ∈ Finset.univ.erase g, ∑ k ∈ G h, Q i k) + ∑ k ∈ (G g).erase i, Q i k := fun i hi => by
          have hset : Finset.univ.erase i = ((Finset.univ.erase g).biUnion G) ∪ (G g).erase i := by
            ext k; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, and_true, true_and, G,
              Finset.mem_filter]
            by_cases hkg : grpOf k = g
            · constructor
              · intro hne; exact Or.inr ⟨hne, hkg⟩
              · rintro (⟨h, hne, rfl⟩ | ⟨hne, _⟩)
                · exact absurd hkg hne
                · exact hne
            · constructor
              · intro _; exact Or.inl ⟨grpOf k, hkg, rfl⟩
              · intro _ hki; subst hki; exact hkg (Finset.mem_filter.mp hi).2
          have hdisj : Disjoint ((Finset.univ.erase g).biUnion G) ((G g).erase i) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            obtain ⟨h, hh, hkh⟩ := Finset.mem_biUnion.mp h1
            have e1 := (Finset.mem_filter.mp hkh).2
            have e2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2
            exact (Finset.ne_of_mem_erase hh) (e1.symm.trans e2)
          rw [hset, Finset.sum_union hdisj, Finset.sum_biUnion]
          intro h1 _ h2 _ hne; change Disjoint (G h1) (G h2)
          rw [Finset.disjoint_left]; intro k hk1 hk2
          exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
        rw [Finset.sum_congr rfl hi_split, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
      rw [Finset.sum_congr rfl fun g _ => hinner g, Finset.sum_add_distrib]
      congr 1
      let Sgh (g h : Fin K) : ℝ := ∑ i ∈ G g, ∑ k ∈ G h, Q i k
      have hSgh_symm : ∀ g h, Sgh g h = Sgh h g := fun g h => by
        dsimp only [Sgh]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => hQ_symm i k
      change ∑ g : Fin K, ∑ h ∈ Finset.univ.erase g, Sgh g h = _
      have htri : ∑ g : Fin K, ∑ h ∈ Finset.univ.erase g, Sgh g h =
          (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Sgh g h) +
          (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => h < g), Sgh g h) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hpart : Finset.univ.erase g =
            (Finset.univ.filter fun h : Fin K => g < h) ∪ (Finset.univ.filter fun h : Fin K => h < g) := by
          ext h; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
          constructor
          · intro hne; exact lt_or_gt_of_ne (Ne.symm hne)
          · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
        have hdisj : Disjoint (Finset.univ.filter fun h : Fin K => g < h) (Finset.univ.filter fun h : Fin K => h < g) := by
          rw [Finset.disjoint_left]; intro h h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hpart, Finset.sum_union hdisj]
      have hswap_g : ∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => h < g), Sgh g h =
          ∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Sgh g h := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        split_ifs; exact hSgh_symm h g; rfl
      rw [htri, hswap_g, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [hsplit_Q, mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun g _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hgh : g ≠ h := ne_of_lt (Finset.mem_filter.mp hh).2
      dsimp only [Q, t]
      have h1 : ∀ i ∈ G g, ∀ k ∈ G h,
          2 * (P i k) ^ 2 * ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2) =
          (2 * (B.card : ℝ) * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ)))) * (P i k) ^ 2 := fun i hi k hk => by
        rw [sum_B_pair_sq_diff_grp hs_grp hng_card hng_pos hB_swap hB_cg hgh
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2]; ring
      calc 2 * ∑ i ∈ G g, ∑ k ∈ G h, 2 * (P i k) ^ 2 * ∑ c ∈ B, ((s i : ℝ) * (c i : ℝ) ^ 2) * ((s k : ℝ) * (c k : ℝ) ^ 2)
          = 2 * ∑ i ∈ G g, ∑ k ∈ G h, (2 * (B.card : ℝ) * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ)))) * (P i k) ^ 2 := by
              congr 1; exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => h1 i hi k hk
        _ = (B.card : ℝ) * (4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * ∑ i ∈ G g, ∑ k ∈ G h, (P i k) ^ 2) := by
              simp_rw [← Finset.mul_sum]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hng1 : ng g ≤ 1
      · have hng_eq1 : ng g = 1 := by have := hng_pos g; omega
        have hcard1 : (G g).card = 1 := by rw [hng_card g, hng_eq1]
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard1
        simp [hi0, lgg, hng1]
      · have hng2 : 2 ≤ ng g := by omega
        have h1 : ∀ i ∈ G g, ∀ k ∈ (G g).erase i, Q i k =
            (B.card : ℝ) * ((2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) / ((ng g : ℝ) * ((ng g : ℝ) - 1))) * (P i k) ^ 2 := fun i hi k hk => by
          dsimp only [Q]
          rw [sum_B_pair_sq_same_grp hs_grp hng_card hB_swap hB_cg hB_qg hng2
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
            (Finset.ne_of_mem_erase hk).symm]; ring
        have heq : ∑ i ∈ G g, ∑ k ∈ (G g).erase i, Q i k =
            (B.card : ℝ) * ((2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) / ((ng g : ℝ) * ((ng g : ℝ) - 1))) *
              ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2 := by
          rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => h1 i hi k hk]
          simp_rw [← Finset.mul_sum]
        rw [heq]
        have hden_pos : (0 : ℝ) < (ng g : ℝ) * ((ng g : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (ng g : ℝ) := by exact_mod_cast hng2
          nlinarith
        have hle_lgg : (2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) / ((ng g : ℝ) * ((ng g : ℝ) - 1)) ≤ lgg g := by
          dsimp only [lgg]; simp only [hng1, ↓reduceIte]
          exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos)
        have hsq_nn : 0 ≤ ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        calc (B.card : ℝ) * ((2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) / ((ng g : ℝ) * ((ng g : ℝ) - 1))) *
                ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2
            ≤ (B.card : ℝ) * lgg g * ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_lgg hB_nn) hsq_nn
          _ = (B.card : ℝ) * (lgg g * ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2) := by ring
  -- Step 6: Combine `hA_sq` + `hE_sq` using `∑_{i ∈ G g} (P_{ii} - P_g/n_g)^2 + ∑_{i ≠ k ∈ G g} P_{ik}^2 = t_{gg} - P_g^2/n_g`!
  have hcombine : ∑ c ∈ B, (f c - μ) ^ 2 = (∑ c ∈ B, (A c) ^ 2) + (∑ c ∈ B, (E c) ^ 2) := by
    have h1 : ∀ c ∈ B, (f c - μ) ^ 2 = (A c) ^ 2 + (E c) ^ 2 + 2 * (A c * E c) := fun c hc => by
      rw [hf_decomp c hc]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hAE_zero]
    ring
  have hgg_id : ∀ g : Fin K,
      (∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2) + (∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2) =
      t g g - (Pg g) ^ 2 / (ng g : ℝ) := fun g => by
    have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hng_pos g))
    have h1 : ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2 =
        (∑ i ∈ G g, (P i i) ^ 2) - (Pg g) ^ 2 / (ng g : ℝ) := by
      have hexp : ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2 =
          (∑ i ∈ G g, (P i i) ^ 2) - 2 * (Pg g / (ng g : ℝ)) * (∑ i ∈ G g, P i i) +
          (ng g : ℝ) * (Pg g / (ng g : ℝ)) ^ 2 := by
        have hpt : ∀ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2 =
            (P i i) ^ 2 - 2 * (Pg g / (ng g : ℝ)) * P i i + (Pg g / (ng g : ℝ)) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hng_card g]
      rw [hexp]; dsimp only [Pg]; field_simp [hng_ne]; ring
    have h2 : t g g = (∑ i ∈ G g, (P i i) ^ 2) + ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2 := by
      dsimp only [t]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase _ _ hi).symm
    linarith
  rw [hcombine]
  have hsum_add : (B.card : ℝ) * (∑ g : Fin K, lgg g * ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2) +
      (B.card : ℝ) * (
        (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
          4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * t g h) +
        (∑ g : Fin K, lgg g * ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2)) =
      (B.card : ℝ) * (
        (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
          4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * t g h) +
        (∑ g : Fin K, lgg g * (t g g - (Pg g) ^ 2 / (ng g : ℝ)))) := by
    have hmerge : (∑ g : Fin K, lgg g * ∑ i ∈ G g, (P i i - Pg g / (ng g : ℝ)) ^ 2) +
        (∑ g : Fin K, lgg g * ∑ i ∈ G g, ∑ k ∈ (G g).erase i, (P i k) ^ 2) =
        ∑ g : Fin K, lgg g * (t g g - (Pg g) ^ 2 / (ng g : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by rw [← mul_add, hgg_id g]
    rw [← mul_add]; congr 1; linarith
  linarith

end BlockBessel

section CorollariesAndProj

/-- Orthogonal projection properties for Rank-1 (`P₁ = u₁ u₁ᵀ`) and Rank-2 (`P₂ = u₁ u₁ᵀ + u₂ u₂ᵀ`). -/
lemma proj_rank1_props {j K : ℕ} {grpOf : Fin j → Fin K}
    {ng : Fin K → ℕ} (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1) :
    let P : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
    let G : Fin K → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOf i = g
    let Pg : Fin K → ℝ := fun g => ∑ i ∈ G g, P i i
    let t : Fin K → Fin K → ℝ := fun g h => ∑ i ∈ G g, ∑ k ∈ G h, (P i k) ^ 2
    (∀ i k, P i k = P k i) ∧
    (∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P i k * y i * y k = (∑ i : Fin j, u1 i * y i) ^ 2) ∧
    (∑ g : Fin K, Pg g = 1) ∧
    (∀ g : Fin K, 0 ≤ Pg g ∧ Pg g ≤ 1 ∧ Pg g ≤ (ng g : ℝ)) ∧
    (∀ g h : Fin K, t g h = Pg g * Pg h) ∧
    (∀ g : Fin K, ∑ h : Fin K, t g h = Pg g) ∧
    (∀ i k : Fin j, (P i k) ^ 2 = (u1 i) ^ 2 * (u1 k) ^ 2) ∧
    (∑ i : Fin j, ∑ k : Fin j, (P i k - if i = k then (1 : ℝ) / (j : ℝ) else 0) ^ 2 =
      if j = 0 then 0 else ((j : ℝ) - 1) / (j : ℝ)) := by
  classical
  intro P G Pg t
  have hP_symm : ∀ i k, P i k = P k i := fun i k => by simp [P, mul_comm]
  have hquad : ∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P i k * y i * y k = (∑ i : Fin j, u1 i * y i) ^ 2 := fun y => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [P]; ring
  have hPg_eq : ∀ g, Pg g = ∑ i ∈ G g, (u1 i) ^ 2 := fun g =>
    Finset.sum_congr rfl fun i _ => by simp [P, sq]
  have hPg_sum : ∑ g : Fin K, Pg g = 1 := by
    simp_rw [hPg_eq]
    rw [← Finset.sum_biUnion]
    · have hun : (Finset.univ : Finset (Fin K)).biUnion G = Finset.univ := by ext i; simp [G]
      rw [hun, hu1]
    · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hPg_bd : ∀ g : Fin K, 0 ≤ Pg g ∧ Pg g ≤ 1 ∧ Pg g ≤ (ng g : ℝ) := fun g => by
    rw [hPg_eq g]
    have hnn : 0 ≤ ∑ i ∈ G g, (u1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle1 : ∑ i ∈ G g, (u1 i) ^ 2 ≤ 1 := by
      rw [← hu1]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hle_ng : ∑ i ∈ G g, (u1 i) ^ 2 ≤ (ng g : ℝ) := by
      calc ∑ i ∈ G g, (u1 i) ^ 2 ≤ ∑ _i ∈ G g, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [← hu1]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = (ng g : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g]
    exact ⟨hnn, hle1, hle_ng⟩
  have ht_eq : ∀ g h, t g h = Pg g * Pg h := fun g h => by
    dsimp only [t]; rw [hPg_eq g, hPg_eq h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [P]; ring
  have ht_sum : ∀ g, ∑ h : Fin K, t g h = Pg g := fun g => by
    simp_rw [ht_eq g]; rw [← Finset.mul_sum, hPg_sum, mul_one]
  refine ⟨hP_symm, hquad, hPg_sum, hPg_bd, ht_eq, ht_sum, fun i k => by simp [P]; ring, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp
  simp only [hj0, ↓reduceIte]
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have h1 : ∑ i : Fin j, ∑ k : Fin j, (P i k - if i = k then (1 : ℝ) / (j : ℝ) else 0) ^ 2 =
      (∑ i : Fin j, ∑ k : Fin j, (P i k) ^ 2) -
      2 * ((1 : ℝ) / (j : ℝ)) * (∑ i : Fin j, P i i) + (j : ℝ) * ((1 : ℝ) / (j : ℝ)) ^ 2 := by
    have hrow : ∀ i : Fin j, ∑ k : Fin j, (P i k - if i = k then (1 : ℝ) / (j : ℝ) else 0) ^ 2 =
        (∑ k : Fin j, (P i k) ^ 2) - 2 * ((1 : ℝ) / (j : ℝ)) * P i i + ((1 : ℝ) / (j : ℝ)) ^ 2 := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, (P i k - if i = k then (1 : ℝ) / (j : ℝ) else 0) ^ 2 =
          ∑ k ∈ Finset.univ.erase i, (P i k) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm]
      rw [hrest]; simp; ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr1 : ∑ i : Fin j, P i i = 1 := by simpa [P, sq] using hu1
  have hsq1 : ∑ i : Fin j, ∑ k : Fin j, (P i k) ^ 2 = 1 := by
    have : ∑ i : Fin j, ∑ k : Fin j, (P i k) ^ 2 = (∑ i : Fin j, (u1 i) ^ 2) * (∑ k : Fin j, (u1 k) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [P]; ring
    rw [this, hu1, mul_one]
  rw [h1, hsq1, htr1]; field_simp [hjne]; ring

/-- Orthogonal projection properties for Rank-2 (`P₂ = u₁ u₁ᵀ + u₂ u₂ᵀ`) and coupling `P₁ ≤ P₂`. -/
lemma proj_rank2_props {j K : ℕ} {grpOf : Fin j → Fin K}
    {ng : Fin K → ℕ} (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0) :
    let P1 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
    let P2 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k + u2 i * u2 k
    let G : Fin K → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOf i = g
    let P1g : Fin K → ℝ := fun g => ∑ i ∈ G g, P1 i i
    let P2g : Fin K → ℝ := fun g => ∑ i ∈ G g, P2 i i
    let t2 : Fin K → Fin K → ℝ := fun g h => ∑ i ∈ G g, ∑ k ∈ G h, (P2 i k) ^ 2
    (∀ i k, P2 i k = P2 k i) ∧
    (∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P2 i k * y i * y k =
      (∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2) ∧
    (∑ g : Fin K, P2g g = 2) ∧
    (∀ g : Fin K, P1g g ≤ P2g g ∧ P2g g ≤ P1g g + 1 ∧ 0 ≤ P2g g ∧ P2g g ≤ 2 ∧ P2g g ≤ (ng g : ℝ)) ∧
    (∀ g : Fin K, ∑ h : Fin K, t2 g h = P2g g) ∧
    (∀ g : Fin K, (P2g g) ^ 2 / ((min 2 (ng g) : ℕ) : ℝ) ≤ t2 g g) ∧
    (∑ i : Fin j, ∑ k : Fin j, (P2 i k - if i = k then (2 : ℝ) / (j : ℝ) else 0) ^ 2 =
      if j = 0 then 0 else 2 * ((j : ℝ) - 2) / (j : ℝ)) := by
  classical
  intro P1 P2 G P1g P2g t2
  have hP2_symm : ∀ i k, P2 i k = P2 k i := fun i k => by simp [P2, mul_comm]
  have hquad : ∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P2 i k * y i * y k =
      (∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2 := fun y => by
    have hsplit : ∑ i : Fin j, ∑ k : Fin j, P2 i k * y i * y k =
        (∑ i : Fin j, ∑ k : Fin j, (u1 i * u1 k) * y i * y k) +
        (∑ i : Fin j, ∑ k : Fin j, (u2 i * u2 k) * y i * y k) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp [P2]; ring
    rw [hsplit, sq, sq, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hP2_idem : ∀ i : Fin j, ∑ k : Fin j, (P2 i k) ^ 2 = P2 i i := fun i => by
    have hexp : ∑ k : Fin j, (P2 i k) ^ 2 =
        (u1 i) ^ 2 * (∑ k : Fin j, (u1 k) ^ 2) + 2 * (u1 i * u2 i) * (∑ k : Fin j, u1 k * u2 k) +
        (u2 i) ^ 2 * (∑ k : Fin j, (u2 k) ^ 2) := by
      have h1 : ∀ k : Fin j, (P2 i k) ^ 2 =
          (u1 i) ^ 2 * (u1 k) ^ 2 + 2 * (u1 i * u2 i) * (u1 k * u2 k) + (u2 i) ^ 2 * (u2 k) ^ 2 := fun k => by
        simp [P2]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hu1, hu2, hu12]; simp [P2]; ring
  have hP2_diag_le1 : ∀ i : Fin j, P2 i i ≤ 1 := fun i => by
    -- Project standard basis vector `e_i` onto orthonormal `{u1, u2}`: `u1_i^2 + u2_i^2 ≤ 1`!
    -- Elementary proof: `0 ≤ ∑ k, (e_i k - u1 i * u1 k - u2 i * u2 k)^2 = 1 - (u1 i)^2 - (u2 i)^2`!
    have hnn : 0 ≤ ∑ k : Fin j, ((if k = i then (1 : ℝ) else 0) - u1 i * u1 k - u2 i * u2 k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ k : Fin j, ((if k = i then (1 : ℝ) else 0) - u1 i * u1 k - u2 i * u2 k) ^ 2 =
        1 - (u1 i) ^ 2 - (u2 i) ^ 2 := by
      have h1 : ∀ k : Fin j, ((if k = i then (1 : ℝ) else 0) - u1 i * u1 k - u2 i * u2 k) ^ 2 =
          (if k = i then (1 : ℝ) else 0) - 2 * u1 i * (if k = i then u1 k else 0) -
          2 * u2 i * (if k = i then u2 k else 0) +
          (u1 i) ^ 2 * (u1 k) ^ 2 + (u2 i) ^ 2 * (u2 k) ^ 2 + 2 * (u1 i * u2 i) * (u1 k * u2 k) := fun k => by
        by_cases hk : k = i <;> simp [hk] <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [hu1, hu2, hu12]; ring
    simp only [P2, Matrix.of_apply]; linarith
  have hbi : ∀ F : Fin j → ℝ, ∑ g : Fin K, ∑ i ∈ G g, F i = ∑ i : Fin j, F i := fun F => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [G]
    · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hP2g_sum : ∑ g : Fin K, P2g g = 2 := by
    dsimp only [P2g]; rw [hbi]
    have h1 : ∑ i : Fin j, P2 i i = (∑ i : Fin j, (u1 i) ^ 2) + (∑ i : Fin j, (u2 i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [P2]; ring
    rw [h1, hu1, hu2]; norm_num
  have hP2g_bd : ∀ g : Fin K, P1g g ≤ P2g g ∧ P2g g ≤ P1g g + 1 ∧ 0 ≤ P2g g ∧ P2g g ≤ 2 ∧ P2g g ≤ (ng g : ℝ) := by
    intro g
    have hdiff : P2g g - P1g g = ∑ i ∈ G g, (u2 i) ^ 2 := by
      dsimp only [P2g, P1g]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [P1, P2, sq]
    have hu2_nn : 0 ≤ ∑ i ∈ G g, (u2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu2_le1 : ∑ i ∈ G g, (u2 i) ^ 2 ≤ 1 := by
      rw [← hu2]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hu1_nn : 0 ≤ P1g g := Finset.sum_nonneg fun i _ => by simp [P1, mul_self_nonneg]
    have hu1_le1 : P1g g ≤ 1 := by
      have : P1g g = ∑ i ∈ G g, (u1 i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp [P1, sq]
      rw [this, ← hu1]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hle_ng : P2g g ≤ (ng g : ℝ) := by
      calc P2g g = ∑ i ∈ G g, P2 i i := rfl
        _ ≤ ∑ _i ∈ G g, (1 : ℝ) := Finset.sum_le_sum fun i _ => hP2_diag_le1 i
        _ = (ng g : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g]
    refine ⟨by linarith, by linarith, by linarith, by linarith, hle_ng⟩
  have ht2_sum : ∀ g : Fin K, ∑ h : Fin K, t2 g h = P2g g := fun g => by
    dsimp only [t2, P2g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbi (fun k => (P2 i k) ^ 2), hP2_idem i]
  have ht2_ge : ∀ g : Fin K, (P2g g) ^ 2 / ((min 2 (ng g) : ℕ) : ℝ) ≤ t2 g g := fun g => by
    by_cases hng1 : ng g ≤ 1
    · have hng_eq1 : ng g = 1 := by have := hng_pos g; omega
      have hmin1 : min 2 (ng g) = 1 := by omega
      rw [hmin1]; simp only [Nat.cast_one, div_one]
      have hcard1 : (G g).card = 1 := by rw [hng_card g, hng_eq1]
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard1
      dsimp only [t2, P2g]; rw [hi0]; simp
    · have hmin2 : min 2 (ng g) = 2 := by omega
      rw [hmin2]; simp only [Nat.cast_ofNat]
      -- `t2 g g = a^2 + 2*c^2 + b^2 ≥ (a+b)^2 / 2` where `a = ∑_{G g} u1^2`, `b = ∑_{G g} u2^2`, `c = ∑_{G g} u1 u2`!
      let a := ∑ i ∈ G g, (u1 i) ^ 2
      let b := ∑ i ∈ G g, (u2 i) ^ 2
      let c := ∑ i ∈ G g, u1 i * u2 i
      have hP_ab : P2g g = a + b := by
        dsimp only [P2g, a, b]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [P2]; ring
      have ht_abc : t2 g g = a ^ 2 + 2 * c ^ 2 + b ^ 2 := by
        dsimp only [t2]
        have hexp : ∑ i ∈ G g, ∑ k ∈ G g, (P2 i k) ^ 2 =
            (∑ i ∈ G g, ∑ k ∈ G g, (u1 i) ^ 2 * (u1 k) ^ 2) +
            2 * (∑ i ∈ G g, ∑ k ∈ G g, (u1 i * u2 i) * (u1 k * u2 k)) +
            (∑ i ∈ G g, ∑ k ∈ G g, (u2 i) ^ 2 * (u2 k) ^ 2) := by
          have h1 : ∀ i ∈ G g, ∑ k ∈ G g, (P2 i k) ^ 2 =
              (∑ k ∈ G g, (u1 i) ^ 2 * (u1 k) ^ 2) +
              2 * (∑ k ∈ G g, (u1 i * u2 i) * (u1 k * u2 k)) +
              (∑ k ∈ G g, (u2 i) ^ 2 * (u2 k) ^ 2) := fun i _ => by
            have h2 : ∀ k ∈ G g, (P2 i k) ^ 2 =
                (u1 i) ^ 2 * (u1 k) ^ 2 + 2 * ((u1 i * u2 i) * (u1 k * u2 k)) + (u2 i) ^ 2 * (u2 k) ^ 2 := fun k _ => by
              simp [P2]; ring
            rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
            congr 1; congr 1; exact (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1; congr 1; exact (Finset.mul_sum _ _ _).symm
        have ha2 : ∑ i ∈ G g, ∑ k ∈ G g, (u1 i) ^ 2 * (u1 k) ^ 2 = a ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have hb2 : ∑ i ∈ G g, ∑ k ∈ G g, (u2 i) ^ 2 * (u2 k) ^ 2 = b ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have hc2 : ∑ i ∈ G g, ∑ k ∈ G g, (u1 i * u2 i) * (u1 k * u2 k) = c ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hexp, ha2, hb2, hc2]
      rw [hP_ab, ht_abc]
      nlinarith [sq_nonneg (a - b), sq_nonneg c]
  refine ⟨hP2_symm, hquad, hP2g_sum, hP2g_bd, ht2_sum, ht2_ge, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp
  simp only [hj0, ↓reduceIte]
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have h1 : ∑ i : Fin j, ∑ k : Fin j, (P2 i k - if i = k then (2 : ℝ) / (j : ℝ) else 0) ^ 2 =
      (∑ i : Fin j, ∑ k : Fin j, (P2 i k) ^ 2) -
      2 * ((2 : ℝ) / (j : ℝ)) * (∑ i : Fin j, P2 i i) + (j : ℝ) * ((2 : ℝ) / (j : ℝ)) ^ 2 := by
    have hrow : ∀ i : Fin j, ∑ k : Fin j, (P2 i k - if i = k then (2 : ℝ) / (j : ℝ) else 0) ^ 2 =
        (∑ k : Fin j, (P2 i k) ^ 2) - 2 * ((2 : ℝ) / (j : ℝ)) * P2 i i + ((2 : ℝ) / (j : ℝ)) ^ 2 := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, (P2 i k - if i = k then (2 : ℝ) / (j : ℝ) else 0) ^ 2 =
          ∑ k ∈ Finset.univ.erase i, (P2 i k) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm]
      rw [hrest]; simp; ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr2 : ∑ i : Fin j, P2 i i = 2 := by rw [← hbi, hP2g_sum]
  have hsq2 : ∑ i : Fin j, ∑ k : Fin j, (P2 i k) ^ 2 = 2 := by
    simp_rw [hP2_idem]; exact htr2
  rw [h1, hsq2, htr2]; field_simp [hjne]; ring

/-- **Markov / Diagonal Trace Cap:**
For any nonneg `f : (Fin j → ℤ) → ℝ` with `∑ c ∈ B, f c = B.card * μ`, any `S ⊆ B` with
`∀ c ∈ S, q ≤ f c` satisfies `S.card * q ≤ B.card * μ`. -/
lemma card_markov_le {j : ℕ} {B S : Finset (Fin j → ℤ)} (hSB : S ⊆ B)
    {f : (Fin j → ℤ) → ℝ} (hf_nn : ∀ c ∈ B, 0 ≤ f c)
    {μ q : ℝ} (hsum : ∑ c ∈ B, f c = (B.card : ℝ) * μ)
    (hS : ∀ c ∈ S, q ≤ f c) :
    (S.card : ℝ) * q ≤ (B.card : ℝ) * μ := by
  calc (S.card : ℝ) * q = ∑ _c ∈ S, q := by simp
    _ ≤ ∑ c ∈ S, f c := Finset.sum_le_sum hS
    _ ≤ ∑ c ∈ B, f c := Finset.sum_le_sum_of_subset_of_nonneg hSB fun c hc _ => hf_nn c hc
    _ = (B.card : ℝ) * μ := hsum

/-- **Block-Bessel Cardinality Bound:**
If `∑ c ∈ B, (f c - μ) = 0`, `∑ c ∈ B, (f c - μ)² ≤ B.card * v`, `B.card ≤ N`,
`S ⊆ B`, `∀ c ∈ S, q ≤ f c`, `μ ≤ μ_ub < q`, and `0 ≤ v ≤ v_ub`:
then `S.card * ((q - μ_ub)² + v_ub) ≤ N * v_ub`. -/
lemma card_bb_le {j N : ℕ} {B S : Finset (Fin j → ℤ)} (hSB : S ⊆ B) (hBN : B.card ≤ N)
    {f : (Fin j → ℤ) → ℝ} {μ μ_ub q v v_ub : ℝ}
    (hmean : ∑ c ∈ B, (f c - μ) = 0)
    (hvar : ∑ c ∈ B, (f c - μ) ^ 2 ≤ (B.card : ℝ) * v)
    (hS : ∀ c ∈ S, q ≤ f c)
    (hμ : μ ≤ μ_ub) (hμq : μ_ub < q) (hv : v ≤ v_ub) (hv_nn : 0 ≤ v_ub) :
    (S.card : ℝ) * ((q - μ_ub) ^ 2 + v_ub) ≤ (N : ℝ) * v_ub := by
  classical
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp; positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hB_ge : S.card ≤ B.card := Finset.card_le_card hSB
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : (Fin j → ℤ) → ℝ := fun c => (if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)
  have hx_dot : (S.card : ℝ) * (q - μ) ≤ ∑ c ∈ B, x c * (f c - μ) := by
    have h1 : ∑ c ∈ B, x c * (f c - μ) = ∑ c ∈ S, (f c - μ) := by
      dsimp only [x]
      have hsplit : ∑ c ∈ B, ((if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)) * (f c - μ) =
          (∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) * (f c - μ)) -
          ((S.card : ℝ) / (B.card : ℝ)) * (∑ c ∈ B, (f c - μ)) := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplit, hmean, mul_zero, sub_zero]
      have hfil : ∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) * (f c - μ) = ∑ c ∈ B.filter (· ∈ S), (f c - μ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [hfil, show B.filter (· ∈ S) = S by ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSB h, h⟩⟩]
    rw [h1]
    calc (S.card : ℝ) * (q - μ) = ∑ _c ∈ S, (q - μ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, (f c - μ) := Finset.sum_le_sum fun c hc => by linarith [hS c hc]
  have hx_sq : ∑ c ∈ B, (x c) ^ 2 = (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ) := by
    dsimp only [x]
    have h1 : ∀ c ∈ B, ((if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)) ^ 2 =
        (if c ∈ S then (1 : ℝ) else 0) - 2 * ((S.card : ℝ) / (B.card : ℝ)) * (if c ∈ S then (1 : ℝ) else 0) +
        ((S.card : ℝ) / (B.card : ℝ)) ^ 2 := fun c _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [← Finset.sum_filter]
      have : B.filter (· ∈ S) = S := by ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSB h, h⟩⟩
      rw [this]; simp
    rw [hsum1]; field_simp [ne_of_gt hB_pos]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B x (fun c => f c - μ)
  rw [hx_sq] at hcs
  have hqm_pos : 0 < q - μ := by linarith
  have hsq_ge : ((S.card : ℝ) * (q - μ)) ^ 2 ≤ (∑ c ∈ B, x c * (f c - μ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hx_dot 2
  have hx_sq_nn : 0 ≤ (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ) := by
    have : (S.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge
    exact div_nonneg (mul_nonneg (le_of_lt hS_pos) (by linarith)) (le_of_lt hB_pos)
  have hprod : ((S.card : ℝ) * (q - μ)) ^ 2 ≤
      ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ)) * ((B.card : ℝ) * v) :=
    le_trans hsq_ge (le_trans hcs (mul_le_mul_of_nonneg_left hvar hx_sq_nn))
  have hcancel : ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ)) * ((B.card : ℝ) * v) =
      (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) * v := by
    field_simp [ne_of_gt hB_pos]
  rw [hcancel] at hprod
  have hstep1 : (S.card : ℝ) * ((q - μ) ^ 2 + v) ≤ (B.card : ℝ) * v := by nlinarith
  have hBNR : (B.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
  have hS_le_N : (S.card : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hB_ge) hBNR
  have hqm_le : (q - μ_ub) ^ 2 ≤ (q - μ) ^ 2 := by nlinarith
  have hstep2 : (S.card : ℝ) * (q - μ_ub) ^ 2 ≤ ((N : ℝ) - (S.card : ℝ)) * v_ub := by
    have hv_nn0 : 0 ≤ v := by
      have : 0 ≤ ∑ c ∈ B, (f c - μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have h1 : (S.card : ℝ) * (q - μ_ub) ^ 2 ≤ (S.card : ℝ) * (q - μ) ^ 2 :=
      mul_le_mul_of_nonneg_left hqm_le (le_of_lt hS_pos)
    have h2 : ((B.card : ℝ) - (S.card : ℝ)) * v ≤ ((N : ℝ) - (S.card : ℝ)) * v_ub :=
      mul_le_mul (by linarith) hv hv_nn0 (by linarith)
    linarith
  linarith

/-- **Global Centered Spectral-Frobenius Bound (`card_global_sf_le`):**
Uses the 6-line `P := S_Δ` duality trick inside `sum_B_quad_fluct_sq_le` to prove:
`S.card * ((q - r * ss / j)² + C_r * l_perp - C_r * excess) ≤ N * C_r * l_perp`,
for any rank-`r` orthogonal projector `P_r` (`r ∈ {1, 2}`). -/
theorem card_global_sf_le {j K N r : ℕ} (hj_pos : 0 < j) {s : Fin j → ℕ} {grpOf : Fin j → Fin K}
    {sg ng cg qg : Fin K → ℕ} (hs_grp : ∀ i, s i = sg (grpOf i))
    (hng_card : ∀ g, (Finset.univ.filter fun i : Fin j => grpOf i = g).card = ng g)
    (hng_pos : ∀ g, 0 < ng g)
    {B S : Finset (Fin j → ℤ)} (hSB : S ⊆ B) (hBN : B.card ≤ N)
    (hB_flip : ∀ i : Fin j, ∀ c ∈ B, Function.update c i (-c i) ∈ B)
    (hB_swap : ∀ i k : Fin j, grpOf i = grpOf k → ∀ c ∈ B, (c ∘ Equiv.swap i k) ∈ B)
    (hB_cg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (s i : ℝ) * (c i : ℝ) ^ 2 = (cg g : ℝ))
    (hB_qg : ∀ g : Fin K, ∀ c ∈ B, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), ((s i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = (qg g : ℝ))
    {P : Matrix (Fin j) (Fin j) ℝ} (_hP_symm : ∀ i k, P i k = P k i)
    (hP_tr : ∑ i : Fin j, P i i = (r : ℝ))
    {Cr : ℝ} (hCr_nn : 0 ≤ Cr)
    (hP_frob : ∑ i : Fin j, ∑ k : Fin j, (P i k - if i = k then (r : ℝ) / (j : ℝ) else 0) ^ 2 = Cr)
    {ss : ℕ} (hss_eq : ∑ g : Fin K, (cg g : ℝ) = (ss : ℝ))
    {q l_perp excess : ℝ} (hq_gt : (r : ℝ) * (ss : ℝ) / (j : ℝ) < q)
    (hS : ∀ c ∈ S, q ≤ ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (s i : ℝ) * (c i : ℝ)) * (Real.sqrt (s k : ℝ) * (c k : ℝ)))
    (hl_gg : ∀ g : Fin K,
      (if ng g ≤ 1 then 0 else max (2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) ((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) /
        ((ng g : ℝ) * ((ng g : ℝ) - 1))) ≤ l_perp)
    (hl_off : ∀ g h : Fin K, g < h → 2 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) ≤ l_perp)
    (hl_nn : 0 ≤ l_perp)
    (hexc : (∑ g : Fin K, (cg g : ℝ) ^ 2 / (ng g : ℝ)) - (ss : ℝ) ^ 2 / (j : ℝ) ≤ excess) :
    (S.card : ℝ) * ((q - (r : ℝ) * (ss : ℝ) / (j : ℝ)) ^ 2 + Cr * l_perp - Cr * excess) ≤ (N : ℝ) * Cr * l_perp := by
  classical
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp; positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hB_ge : S.card ≤ B.card := Finset.card_le_card hSB
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  let G : Fin K → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOf i = g
  let y : (Fin j → ℤ) → Fin j → ℝ := fun c i => Real.sqrt (s i : ℝ) * (c i : ℝ)
  let Q : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => P i k - if i = k then (r : ℝ) / (j : ℝ) else 0
  let A : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k =>
    if i = k then (cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ) - (ss : ℝ) / (j : ℝ) else 0
  let Δ : (Fin j → ℤ) → Matrix (Fin j) (Fin j) ℝ := fun c => Matrix.of fun i k =>
    y c i * y c k - if i = k then (cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ) else 0
  let SΔ : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => ∑ c ∈ S, Δ c i k
  let Sy : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => (S.card : ℝ) * A i k + SΔ i k
  have hbi : ∀ F : Fin j → ℝ, ∑ i : Fin j, F i = ∑ g : Fin K, ∑ i ∈ G g, F i := fun F => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [G]
    · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Step 1: `S.card * (q - r*ss/j) ≤ ⟨Q, Sy⟩_F`
  have hinner_ge : (S.card : ℝ) * (q - (r : ℝ) * (ss : ℝ) / (j : ℝ)) ≤
      ∑ i : Fin j, ∑ k : Fin j, Q i k * Sy i k := by
    have hsum_y : ∀ c ∈ B, ∑ i : Fin j, (y c i) ^ 2 = (ss : ℝ) := fun c hc => by
      rw [hbi, ← hss_eq]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← hB_cg g c hc]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpt : ∀ c ∈ S, q - (r : ℝ) * (ss : ℝ) / (j : ℝ) ≤
        ∑ i : Fin j, ∑ k : Fin j, Q i k * (A i k + Δ c i k) := fun c hc => by
      have hAD : ∀ i k : Fin j, A i k + Δ c i k = y c i * y c k - if i = k then (ss : ℝ) / (j : ℝ) else 0 := fun i k => by
        dsimp only [A, Δ]; by_cases hik : i = k <;> simp [hik]
      simp_rw [hAD]
      have hexp : ∑ i : Fin j, ∑ k : Fin j, Q i k * (y c i * y c k - if i = k then (ss : ℝ) / (j : ℝ) else 0) =
          (∑ i : Fin j, ∑ k : Fin j, P i k * y c i * y c k) - (r : ℝ) * (ss : ℝ) / (j : ℝ) := by
        have hQ_tr : ∑ i : Fin j, Q i i = 0 := by
          simp only [Q, Matrix.of_apply, ↓reduceIte, Finset.sum_sub_distrib, hP_tr, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hjR]; ring
        have h1 : ∀ i : Fin j, ∑ k : Fin j, Q i k * (y c i * y c k - if i = k then (ss : ℝ) / (j : ℝ) else 0) =
            (∑ k : Fin j, P i k * y c i * y c k) - ((r : ℝ) / (j : ℝ)) * (y c i) ^ 2 - Q i i * ((ss : ℝ) / (j : ℝ)) := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hrest : ∑ k ∈ Finset.univ.erase i, Q i k * (y c i * y c k - if i = k then (ss : ℝ) / (j : ℝ) else 0) =
              ∑ k ∈ Finset.univ.erase i, P i k * y c i * y c k :=
            Finset.sum_congr rfl fun k hk => by simp [Q, (Finset.ne_of_mem_erase hk).symm]; ring
          rw [hrest]; simp [Q]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_y c (hSB hc), hQ_tr]
        ring
      rw [hexp]; linarith [hS c hc]
    have hsum_Sy : ∑ c ∈ S, ∑ i : Fin j, ∑ k : Fin j, Q i k * (A i k + Δ c i k) =
        ∑ i : Fin j, ∑ k : Fin j, Q i k * Sy i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Sy, SΔ, Matrix.of_apply]
      simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [← hsum_Sy]
    calc (S.card : ℝ) * (q - (r : ℝ) * (ss : ℝ) / (j : ℝ)) = ∑ _c ∈ S, (q - (r : ℝ) * (ss : ℝ) / (j : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, ∑ i : Fin j, ∑ k : Fin j, Q i k * (A i k + Δ c i k) := Finset.sum_le_sum hpt
  -- Step 2: Cauchy-Schwarz `⟨Q, Sy⟩_F² ≤ Cr * ‖Sy‖_F²`
  have hcs_frob : (∑ i : Fin j, ∑ k : Fin j, Q i k * Sy i k) ^ 2 ≤
      Cr * ∑ i : Fin j, ∑ k : Fin j, (Sy i k) ^ 2 := by
    let idx := (Finset.univ : Finset (Fin j × Fin j))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq idx (fun p => Q p.1 p.2) (fun p => Sy p.1 p.2)
    have h1 : ∑ p ∈ idx, Q p.1 p.2 * Sy p.1 p.2 = ∑ i : Fin j, ∑ k : Fin j, Q i k * Sy i k := by
      dsimp only [idx]; rw [← Finset.sum_product']; rfl
    have h2 : ∑ p ∈ idx, (Q p.1 p.2) ^ 2 = Cr := by
      dsimp only [idx]; rw [Fintype.sum_prod_type]; simp only [Q, Matrix.of_apply]; exact hP_frob
    have h3 : ∑ p ∈ idx, (Sy p.1 p.2) ^ 2 = ∑ i : Fin j, ∑ k : Fin j, (Sy i k) ^ 2 := by
      dsimp only [idx]; rw [← Finset.sum_product']; rfl
    rw [h1, h2, h3] at hcs; exact hcs
  -- Step 3: Pythagoras `‖Sy‖_F² = S.card² * ‖A‖_F² + ‖SΔ‖_F²` (since `⟨A, SΔ⟩_F = 0`!)
  have hASΔ_orth : ∑ i : Fin j, ∑ k : Fin j, A i k * SΔ i k = 0 := by
    have h1 : ∑ i : Fin j, ∑ k : Fin j, A i k * SΔ i k = ∑ i : Fin j, A i i * SΔ i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro k _ hki; simp [A, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, hbi]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hconstA : ∀ i ∈ G g, A i i = (cg g : ℝ) / (ng g : ℝ) - (ss : ℝ) / (j : ℝ) := fun i hi => by
      simp [A, (Finset.mem_filter.mp hi).2]
    have hSΔ_tr : ∑ i ∈ G g, SΔ i i = 0 := by
      simp only [SΔ, Matrix.of_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1' : ∀ i ∈ G g, Δ c i i = (s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := fun i hi => by
        dsimp only [Δ, y]; simp only [Matrix.of_apply, ↓reduceIte, (Finset.mem_filter.mp hi).2]
        have hsq : Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ) = (s i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc Real.sqrt (s i : ℝ) * (c i : ℝ) * (Real.sqrt (s i : ℝ) * (c i : ℝ)) - (cg g : ℝ) / (ng g : ℝ)
            = (Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ)) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := by ring
          _ = (s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := by rw [hsq]
      rw [Finset.sum_congr rfl h1', Finset.sum_sub_distrib, hB_cg g c (hSB hc), Finset.sum_const, nsmul_eq_mul, hng_card g]
      have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hng_pos g))
      field_simp [hng_ne]; ring
    calc ∑ i ∈ G g, A i i * SΔ i i
        = ∑ i ∈ G g, ((cg g : ℝ) / (ng g : ℝ) - (ss : ℝ) / (j : ℝ)) * SΔ i i :=
          Finset.sum_congr rfl fun i hi => by rw [hconstA i hi]
      _ = ((cg g : ℝ) / (ng g : ℝ) - (ss : ℝ) / (j : ℝ)) * ∑ i ∈ G g, SΔ i i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hSΔ_tr, mul_zero]
  have hA_frob : ∑ i : Fin j, ∑ k : Fin j, (A i k) ^ 2 ≤ excess := by
    have h1 : ∑ i : Fin j, ∑ k : Fin j, (A i k) ^ 2 = ∑ i : Fin j, (A i i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro k _ hki; simp [A, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, hbi]
    have h2 : ∑ g : Fin K, ∑ i ∈ G g, (A i i) ^ 2 = (∑ g : Fin K, (cg g : ℝ) ^ 2 / (ng g : ℝ)) - (ss : ℝ) ^ 2 / (j : ℝ) := by
      have hg_eq : ∀ g : Fin K, ∑ i ∈ G g, (A i i) ^ 2 =
          (cg g : ℝ) ^ 2 / (ng g : ℝ) - 2 * ((ss : ℝ) / (j : ℝ)) * (cg g : ℝ) + (ng g : ℝ) * ((ss : ℝ) / (j : ℝ)) ^ 2 := fun g => by
        have hpt : ∀ i ∈ G g, (A i i) ^ 2 = ((cg g : ℝ) / (ng g : ℝ) - (ss : ℝ) / (j : ℝ)) ^ 2 := fun i hi => by
          simp [A, (Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hng_card g]
        have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hng_pos g))
        field_simp [hng_ne]; ring
      have hng_sum : ∑ g : Fin K, (ng g : ℝ) = (j : ℝ) := by
        have : ∑ g : Fin K, (ng g : ℝ) = ∑ g : Fin K, ∑ _i ∈ G g, (1 : ℝ) :=
          Finset.sum_congr rfl fun g _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g]
        rw [this, ← hbi]; simp
      simp_rw [hg_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hss_eq, hng_sum]
      field_simp [ne_of_gt hjR]; ring
    rw [h2]; exact hexc
  -- Step 4: Duality trick! Apply `sum_B_quad_fluct_sq_le` to `P := SΔ`!
  have hSΔ_symm : ∀ i k, SΔ i k = SΔ k i := fun i k => by
    dsimp only [SΔ, Δ]; refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hik : i = k
    · subst hik; rfl
    · simp [hik, Ne.symm hik, mul_comm]
  have hSΔ_frob : ∑ i : Fin j, ∑ k : Fin j, (SΔ i k) ^ 2 ≤ l_perp * (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) := by
    let Fnorm := ∑ i : Fin j, ∑ k : Fin j, (SΔ i k) ^ 2
    by_cases hF0 : Fnorm = 0
    · change Fnorm ≤ _; rw [hF0]
      have : (S.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge
      exact mul_nonneg (mul_nonneg hl_nn (Nat.cast_nonneg _)) (by linarith)
    have hF_pos : 0 < Fnorm := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hF0)
    obtain ⟨hmean_SΔ, hvar_SΔ⟩ := sum_B_quad_fluct_sq_le hs_grp hng_card hng_pos hB_flip hB_swap hB_cg hB_qg SΔ hSΔ_symm
    have hPg0 : ∀ g : Fin K, ∑ i ∈ G g, SΔ i i = 0 := fun g => by
      simp only [SΔ, Matrix.of_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1' : ∀ i ∈ G g, Δ c i i = (s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := fun i hi => by
        dsimp only [Δ, y]; simp only [Matrix.of_apply, ↓reduceIte, (Finset.mem_filter.mp hi).2]
        have hsq : Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ) = (s i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc Real.sqrt (s i : ℝ) * (c i : ℝ) * (Real.sqrt (s i : ℝ) * (c i : ℝ)) - (cg g : ℝ) / (ng g : ℝ)
            = (Real.sqrt (s i : ℝ) * Real.sqrt (s i : ℝ)) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := by ring
          _ = (s i : ℝ) * (c i : ℝ) ^ 2 - (cg g : ℝ) / (ng g : ℝ) := by rw [hsq]
      rw [Finset.sum_congr rfl h1', Finset.sum_sub_distrib, hB_cg g c (hSB hc), Finset.sum_const, nsmul_eq_mul, hng_card g]
      have hng_ne : (ng g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hng_pos g))
      field_simp [hng_ne]; ring
    have hμ0 : ∑ g : Fin K, ((cg g : ℝ) / (ng g : ℝ)) * (∑ i ∈ G g, SΔ i i) = 0 :=
      Finset.sum_eq_zero fun g _ => by rw [hPg0 g, mul_zero]
    let fSΔ : (Fin j → ℤ) → ℝ := fun c => ∑ i : Fin j, ∑ k : Fin j, SΔ i k * y c i * y c k
    have hmean0 : ∑ c ∈ B, fSΔ c = 0 := by
      change ∑ c ∈ B, (fSΔ c - ∑ g : Fin K, ((cg g : ℝ) / (ng g : ℝ)) * (∑ i ∈ G g, SΔ i i)) = 0 at hmean_SΔ
      rw [hμ0] at hmean_SΔ; simpa using hmean_SΔ
    -- Clean outer-level proof of `∑ c ∈ S, fSΔ c = Fnorm`:
    have hS_fSΔ' : ∑ c ∈ S, fSΔ c = Fnorm := by
      have hswap : ∑ c ∈ S, fSΔ c = ∑ i : Fin j, ∑ k : Fin j, SΔ i k * (∑ c ∈ S, y c i * y c k) := by
        dsimp only [fSΔ]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hswap]
      have hdiff : ∑ i : Fin j, ∑ k : Fin j, SΔ i k * (∑ c ∈ S, y c i * y c k) - Fnorm =
          ∑ i : Fin j, SΔ i i * ((S.card : ℝ) * ((cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ))) := by
        dsimp only [Fnorm]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, (SΔ i k * (∑ c ∈ S, y c i * y c k) - (SΔ i k) ^ 2) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have heq : ∑ c ∈ S, y c i * y c k = SΔ i k := by
              dsimp only [SΔ, Δ]; exact Finset.sum_congr rfl fun c _ => by simp [(Finset.ne_of_mem_erase hk).symm]
            rw [heq]; ring
        have hdiag_i : ∑ c ∈ S, y c i * y c i = SΔ i i + (S.card : ℝ) * ((cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ)) := by
          dsimp only [SΔ, Δ]; simp only [Matrix.of_apply, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hrest, add_zero, hdiag_i]; ring
      have hzero : ∑ i : Fin j, SΔ i i * ((S.card : ℝ) * ((cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ))) = 0 := by
        rw [hbi]; refine Finset.sum_eq_zero fun g _ => ?_
        calc ∑ i ∈ G g, SΔ i i * ((S.card : ℝ) * ((cg (grpOf i) : ℝ) / (ng (grpOf i) : ℝ)))
            = ∑ i ∈ G g, SΔ i i * ((S.card : ℝ) * ((cg g : ℝ) / (ng g : ℝ))) :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = (∑ i ∈ G g, SΔ i i) * ((S.card : ℝ) * ((cg g : ℝ) / (ng g : ℝ))) := (Finset.sum_mul _ _ _).symm
          _ = 0 := by rw [hPg0 g, zero_mul]
      linarith
    -- Upper bound `∑ c ∈ B, (fSΔ c)^2 ≤ B.card * l_perp * Fnorm`!
    have hvar_ub : ∑ c ∈ B, (fSΔ c) ^ 2 ≤ (B.card : ℝ) * l_perp * Fnorm := by
      have hv1 : ∑ c ∈ B, (fSΔ c) ^ 2 ≤ (B.card : ℝ) * (
          (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
            4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * (∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2)) +
          (∑ g : Fin K, (if ng g ≤ 1 then 0 else max (2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) ((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) /
            ((ng g : ℝ) * ((ng g : ℝ) - 1))) * (∑ i ∈ G g, ∑ k ∈ G g, (SΔ i k) ^ 2))) := by
        simpa [fSΔ, y, hμ0, hPg0, G] using hvar_SΔ
      have hF_split : (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
            2 * (∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2)) +
          (∑ g : Fin K, ∑ i ∈ G g, ∑ k ∈ G g, (SΔ i k) ^ 2) = Fnorm := by
        dsimp only [Fnorm]
        have h1 : ∑ i : Fin j, ∑ k : Fin j, (SΔ i k) ^ 2 =
            ∑ g : Fin K, ∑ h : Fin K, ∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2 := by
          rw [hbi]
          refine Finset.sum_congr rfl fun g _ => ?_
          have : ∑ i ∈ G g, ∑ k : Fin j, (SΔ i k) ^ 2 = ∑ i ∈ G g, ∑ h : Fin K, ∑ k ∈ G h, (SΔ i k) ^ 2 :=
            Finset.sum_congr rfl fun i _ => hbi _
          rw [this, Finset.sum_comm]
        rw [h1]
        let Tgh (g h : Fin K) : ℝ := ∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2
        have hTsymm : ∀ g h, Tgh g h = Tgh h g := fun g h => by
          dsimp only [Tgh]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hSΔ_symm i k]
        change _ = ∑ g : Fin K, ∑ h : Fin K, Tgh g h
        have htri : ∑ g : Fin K, ∑ h : Fin K, Tgh g h =
            (∑ g : Fin K, Tgh g g) +
            (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Tgh g h) +
            (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => h < g), Tgh g h) := by
          have hrow : ∀ g : Fin K, ∑ h : Fin K, Tgh g h =
              Tgh g g + (∑ h ∈ Finset.univ.filter (fun h => g < h), Tgh g h) +
              (∑ h ∈ Finset.univ.filter (fun h => h < g), Tgh g h) := fun g => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
            have hpart : Finset.univ.erase g =
                (Finset.univ.filter fun h : Fin K => g < h) ∪ (Finset.univ.filter fun h : Fin K => h < g) := by
              ext h; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
              constructor; intro hne; exact lt_or_gt_of_ne (Ne.symm hne)
              rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
            have hdisj : Disjoint (Finset.univ.filter fun h : Fin K => g < h) (Finset.univ.filter fun h : Fin K => h < g) := by
              rw [Finset.disjoint_left]; intro h h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [hpart, Finset.sum_union hdisj, add_assoc]
          simp_rw [hrow, Finset.sum_add_distrib]
        have hswap : ∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => h < g), Tgh g h =
            ∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Tgh g h := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
          split_ifs; exact hTsymm h g; rfl
        rw [htri, hswap]
        have h2 : (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Tgh g h) +
            (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), Tgh g h) =
            ∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h), 2 * Tgh g h := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun h _ => by ring
        linarith
      have hterm_le : (∑ g : Fin K, ∑ h ∈ Finset.univ.filter (fun h => g < h),
            4 * ((cg g : ℝ) * (cg h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) * (∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2)) +
          (∑ g : Fin K, (if ng g ≤ 1 then 0 else max (2 * ((cg g : ℝ) ^ 2 - (qg g : ℝ))) ((ng g : ℝ) * (qg g : ℝ) - (cg g : ℝ) ^ 2) /
            ((ng g : ℝ) * ((ng g : ℝ) - 1))) * (∑ i ∈ G g, ∑ k ∈ G g, (SΔ i k) ^ 2)) ≤ l_perp * Fnorm := by
        rw [← hF_split, mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun g _ => ?_) (Finset.sum_le_sum fun g _ => ?_)
        · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h hh => ?_
          have hnn : 0 ≤ ∑ i ∈ G g, ∑ k ∈ G h, (SΔ i k) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hle := hl_off g h (Finset.mem_filter.mp hh).2
          nlinarith
        · have hnn : 0 ≤ ∑ i ∈ G g, ∑ k ∈ G g, (SΔ i k) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_right (hl_gg g) hnn
      have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hterm_le hB_nn
      linarith
    -- Now Cauchy-Schwarz on `x = 1_S - (|S|/|B|) 1_B` and `fSΔ`: `Fnorm² ≤ (|S|(|B|-|S|)/|B|) * |B| * l_perp * Fnorm`!
    let x : (Fin j → ℤ) → ℝ := fun c => (if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)
    have hx_dot : ∑ c ∈ B, x c * fSΔ c = Fnorm := by
      rw [← hS_fSΔ']; dsimp only [x]
      have hsplit : ∑ c ∈ B, ((if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)) * fSΔ c =
          (∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) * fSΔ c) - ((S.card : ℝ) / (B.card : ℝ)) * ∑ c ∈ B, fSΔ c := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplit, hmean0, mul_zero, sub_zero]
      have hfil : ∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) * fSΔ c = ∑ c ∈ B.filter (· ∈ S), fSΔ c := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [hfil, show B.filter (· ∈ S) = S by ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSB h, h⟩⟩]
    have hx_sq : ∑ c ∈ B, (x c) ^ 2 = (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ) := by
      dsimp only [x]
      have h1 : ∀ c ∈ B, ((if c ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (B.card : ℝ)) ^ 2 =
          (if c ∈ S then (1 : ℝ) else 0) - 2 * ((S.card : ℝ) / (B.card : ℝ)) * (if c ∈ S then (1 : ℝ) else 0) +
          ((S.card : ℝ) / (B.card : ℝ)) ^ 2 := fun c _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
      have hsum1 : ∑ c ∈ B, (if c ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
        rw [← Finset.sum_filter]
        have : B.filter (· ∈ S) = S := by ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSB h, h⟩⟩
        rw [this]; simp
      have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt hB_pos
      rw [hsum1]; field_simp [hBne]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B x fSΔ
    rw [hx_dot, hx_sq] at hcs
    have hx_sq_nn : 0 ≤ (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ) := by
      have : (S.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge
      exact div_nonneg (mul_nonneg (le_of_lt hS_pos) (by linarith)) (le_of_lt hB_pos)
    have hF2 : Fnorm ^ 2 ≤ ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ)) * ((B.card : ℝ) * l_perp * Fnorm) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hvar_ub hx_sq_nn)
    have hcancel : ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ)) * ((B.card : ℝ) * l_perp * Fnorm) =
        (l_perp * (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ))) * Fnorm := by
      have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt hB_pos
      calc ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ)) * ((B.card : ℝ) * l_perp * Fnorm)
          = ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) / (B.card : ℝ) * (B.card : ℝ)) * (l_perp * Fnorm) := by ring
        _ = ((S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ))) * (l_perp * Fnorm) := by rw [div_mul_cancel₀ _ hBne]
        _ = (l_perp * (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ))) * Fnorm := by ring
    rw [hcancel, sq] at hF2
    exact le_of_mul_le_mul_right hF2 hF_pos
  -- Step 5: Combine Steps 1, 2, 3, 4!
  have hSy_frob : ∑ i : Fin j, ∑ k : Fin j, (Sy i k) ^ 2 ≤
      (S.card : ℝ) ^ 2 * excess + l_perp * (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ)) := by
    have hexp : ∑ i : Fin j, ∑ k : Fin j, (Sy i k) ^ 2 =
        (S.card : ℝ) ^ 2 * (∑ i : Fin j, ∑ k : Fin j, (A i k) ^ 2) +
        2 * (S.card : ℝ) * (∑ i : Fin j, ∑ k : Fin j, A i k * SΔ i k) +
        ∑ i : Fin j, ∑ k : Fin j, (SΔ i k) ^ 2 := by
      simp only [Sy, Matrix.of_apply]
      have h1 : ∀ i : Fin j, ∑ k : Fin j, ((S.card : ℝ) * A i k + SΔ i k) ^ 2 =
          (S.card : ℝ) ^ 2 * (∑ k : Fin j, (A i k) ^ 2) +
          2 * (S.card : ℝ) * (∑ k : Fin j, A i k * SΔ i k) + ∑ k : Fin j, (SΔ i k) ^ 2 := fun i => by
        have h2 : ∀ k : Fin j, ((S.card : ℝ) * A i k + SΔ i k) ^ 2 =
            (S.card : ℝ) ^ 2 * (A i k) ^ 2 + 2 * (S.card : ℝ) * (A i k * SΔ i k) + (SΔ i k) ^ 2 := fun _ => by ring
        rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hASΔ_orth, mul_zero, add_zero]
    have hA_mul : (S.card : ℝ) ^ 2 * (∑ i : Fin j, ∑ k : Fin j, (A i k) ^ 2) ≤ (S.card : ℝ) ^ 2 * excess :=
      mul_le_mul_of_nonneg_left hA_frob (sq_nonneg _)
    linarith
  have hsq_ge : ((S.card : ℝ) * (q - (r : ℝ) * (ss : ℝ) / (j : ℝ))) ^ 2 ≤
      (∑ i : Fin j, ∑ k : Fin j, Q i k * Sy i k) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (le_of_lt hS_pos) (by linarith)) hinner_ge 2
  have hcomb : ((S.card : ℝ) * (q - (r : ℝ) * (ss : ℝ) / (j : ℝ))) ^ 2 ≤
      Cr * ((S.card : ℝ) ^ 2 * excess + l_perp * (S.card : ℝ) * ((B.card : ℝ) - (S.card : ℝ))) :=
    le_trans hsq_ge (le_trans hcs_frob (mul_le_mul_of_nonneg_left hSy_frob hCr_nn))
  have hBNR : (B.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
  have hBN_mul : (B.card : ℝ) * Cr * l_perp ≤ (N : ℝ) * Cr * l_perp :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBNR hCr_nn) hl_nn
  nlinarith

/-- Elementary 2D triangle inequality for finite sums: `√((∑ a_g)² + (∑ b_g)²) ≤ ∑ √(a_g² + b_g²)`. -/
lemma sqrt_sum_sq_add_sum_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    Real.sqrt ((∑ g ∈ s, a g) ^ 2 + (∑ g ∈ s, b g) ^ 2) ≤
      ∑ g ∈ s, Real.sqrt ((a g) ^ 2 + (b g) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    set X := ∑ g ∈ t, a g
    set Y := ∑ g ∈ t, b g
    have hstep : Real.sqrt ((a x + X) ^ 2 + (b x + Y) ^ 2) ≤
        Real.sqrt ((a x) ^ 2 + (b x) ^ 2) + Real.sqrt (X ^ 2 + Y ^ 2) := by
      have hsq : (a x + X) ^ 2 + (b x + Y) ^ 2 ≤
          (Real.sqrt ((a x) ^ 2 + (b x) ^ 2) + Real.sqrt (X ^ 2 + Y ^ 2)) ^ 2 := by
        rw [add_sq (Real.sqrt ((a x) ^ 2 + (b x) ^ 2)), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hcs : a x * X + b x * Y ≤ Real.sqrt ((a x) ^ 2 + (b x) ^ 2) * Real.sqrt (X ^ 2 + Y ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : (a x * X + b x * Y) ^ 2 ≤ ((a x) ^ 2 + (b x) ^ 2) * (X ^ 2 + Y ^ 2) := by
            nlinarith [sq_nonneg (a x * Y - b x * X)]
          calc a x * X + b x * Y ≤ |a x * X + b x * Y| := le_abs_self _
            _ = Real.sqrt ((a x * X + b x * Y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (((a x) ^ 2 + (b x) ^ 2) * (X ^ 2 + Y ^ 2)) := Real.sqrt_le_sqrt h1
        linarith
      exact le_trans (Real.sqrt_le_sqrt hsq) (le_of_eq (Real.sqrt_sq (by positivity)))
    linarith

/-- **Support-Existence Upper Bound (Rank-1 & Rank-2):**
For `y_i = √(s_i) c_i` with `∑_{i ∈ G g} y_i² = c_g`:
- Rank-1: `(u₁ · y)² ≤ (∑_g √(c_g * min 1 P_{1,g}))²`
- Rank-2: `(u₁ · y)² + (u₂ · y)² ≤ (∑_g √(c_g * min 1 P_{2,g}))²`. -/
lemma proj_support_exist_le {j K : ℕ} {grpOf : Fin j → Fin K} {cg : Fin K → ℕ}
    {y : Fin j → ℝ} (hy_cg : ∀ g : Fin K, ∑ i ∈ Finset.univ.filter (fun i => grpOf i = g), (y i) ^ 2 = (cg g : ℝ))
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0) :
    let G : Fin K → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOf i = g
    let P1g : Fin K → ℝ := fun g => ∑ i ∈ G g, (u1 i) ^ 2
    let P2g : Fin K → ℝ := fun g => ∑ i ∈ G g, ((u1 i) ^ 2 + (u2 i) ^ 2)
    ((∑ i : Fin j, u1 i * y i) ^ 2 ≤ (∑ g : Fin K, Real.sqrt ((cg g : ℝ) * min 1 (P1g g))) ^ 2) ∧
    ((∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2 ≤
      (∑ g : Fin K, Real.sqrt ((cg g : ℝ) * min 1 (P2g g))) ^ 2) := by
  classical
  intro G P1g P2g
  have hbi : ∀ F : Fin j → ℝ, ∑ i : Fin j, F i = ∑ g : Fin K, ∑ i ∈ G g, F i := fun F => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [G]
    · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- For any vector `z : Fin j → ℝ`, `(u1·z)^2 + (u2·z)^2 ≤ ‖z‖²` (Bessel on orthonormal `{u1, u2}`!)
  have hbessel2 : ∀ z : Fin j → ℝ, (∑ i : Fin j, u1 i * z i) ^ 2 + (∑ i : Fin j, u2 i * z i) ^ 2 ≤ ∑ i : Fin j, (z i) ^ 2 := by
    intro z
    let a := ∑ i : Fin j, u1 i * z i
    let b := ∑ i : Fin j, u2 i * z i
    have hnn : 0 ≤ ∑ i : Fin j, (z i - a * u1 i - b * u2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin j, (z i - a * u1 i - b * u2 i) ^ 2 = (∑ i : Fin j, (z i) ^ 2) - a ^ 2 - b ^ 2 := by
      have h1 : ∀ i : Fin j, (z i - a * u1 i - b * u2 i) ^ 2 =
          (z i) ^ 2 - 2 * a * (u1 i * z i) - 2 * b * (u2 i * z i) +
          a ^ 2 * (u1 i) ^ 2 + b ^ 2 * (u2 i) ^ 2 + 2 * (a * b) * (u1 i * u2 i) := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have ha : ∑ i : Fin j, u1 i * z i = a := rfl
      have hb : ∑ i : Fin j, u2 i * z i = b := rfl
      rw [hu1, hu2, hu12, ha, hb]; ring
    linarith
  constructor
  · -- Rank-1
    rw [hbi]
    have habs : |∑ g : Fin K, ∑ i ∈ G g, u1 i * y i| ≤ ∑ g : Fin K, Real.sqrt ((cg g : ℝ) * min 1 (P1g g)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => ?_)
      have hle_P1 : (∑ i ∈ G g, u1 i * y i) ^ 2 ≤ (cg g : ℝ) * P1g g := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G g) u1 y
        rw [hy_cg g] at hcs; change _ ≤ P1g g * (cg g : ℝ) at hcs; linarith
      have hP1_le1 : P1g g ≤ 1 := by
        dsimp only [P1g]; rw [← hu1]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hmin : min 1 (P1g g) = P1g g := min_eq_right hP1_le1
      rw [hmin, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle_P1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  · -- Rank-2
    rw [hbi (fun i => u1 i * y i), hbi (fun i => u2 i * y i)]
    have htri := sqrt_sum_sq_add_sum_sq_le Finset.univ
      (fun g : Fin K => ∑ i ∈ G g, u1 i * y i) (fun g : Fin K => ∑ i ∈ G g, u2 i * y i)
    have hterm : ∀ g : Fin K,
        Real.sqrt ((∑ i ∈ G g, u1 i * y i) ^ 2 + (∑ i ∈ G g, u2 i * y i) ^ 2) ≤
        Real.sqrt ((cg g : ℝ) * min 1 (P2g g)) := fun g => by
      refine Real.sqrt_le_sqrt ?_
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _), mul_one, le_min_iff]
      constructor
      · -- `≤ cg g` via `hbessel2` applied to `z_g := y|_{G g}`!
        let zg : Fin j → ℝ := fun i => if i ∈ G g then y i else 0
        have hb := hbessel2 zg
        have h1' : ∑ i : Fin j, u1 i * zg i = ∑ i ∈ G g, u1 i * y i := by
          dsimp only [zg]; simp_rw [mul_ite, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]
        have h2' : ∑ i : Fin j, u2 i * zg i = ∑ i ∈ G g, u2 i * y i := by
          dsimp only [zg]; simp_rw [mul_ite, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]
        have h3' : ∑ i : Fin j, (zg i) ^ 2 = (cg g : ℝ) := by
          dsimp only [zg]; rw [← hy_cg g]
          have : ∀ i : Fin j, (if i ∈ G g then y i else 0) ^ 2 = if i ∈ G g then (y i) ^ 2 else 0 := fun i => by split_ifs <;> simp
          simp_rw [this]; rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1', h2', h3'] at hb; exact hb
      · -- `≤ cg g * P2g g` via Cauchy-Schwarz on `u1` and `u2` separately!
        have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (G g) u1 y
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (G g) u2 y
        rw [hy_cg g] at hcs1 hcs2
        have hP2_split : P2g g = (∑ i ∈ G g, (u1 i) ^ 2) + (∑ i ∈ G g, (u2 i) ^ 2) := Finset.sum_add_distrib
        rw [hP2_split]; linarith
    have hle : Real.sqrt ((∑ g : Fin K, ∑ i ∈ G g, u1 i * y i) ^ 2 + (∑ g : Fin K, ∑ i ∈ G g, u2 i * y i) ^ 2) ≤
        ∑ g : Fin K, Real.sqrt ((cg g : ℝ) * min 1 (P2g g)) :=
      le_trans htri (Finset.sum_le_sum fun g _ => hterm g)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq

end CorollariesAndProj


/-! ## §4. Pure-`ℕ` Spectral-Cone v2 (`V3`) Certificate Types & Kernel Verifier -/

section V3Verifier

structure Q1DualCert where
  ss : ℕ
  q1 : ℕ
  useHalf : Bool
  mNum : ℕ
  nNum : ℕ
  multDen : ℕ
  deriving DecidableEq

structure Q2DualCert where
  ss : ℕ
  q2 : ℕ
  mode : ℕ
  mNum : ℕ
  nNum : ℕ
  multDen : ℕ
  deriving DecidableEq

inductive BoxPartitionCert where
  | global (r1Groups : List (List ℕ)) : BoxPartitionCert
  | k1 (r1Groups : List (List ℕ)) : BoxPartitionCert
  | k2 (p1Boxes : List (ℕ × ℕ × List (ℕ × ℕ × List (ℕ × ℕ × List (List ℕ))))) : BoxPartitionCert
  | k3 (p0Boxes : List (ℕ × ℕ × List (ℕ × ℕ × List (List ℕ)))) : BoxPartitionCert

inductive L2SliceCert where
  | infeasLow (lo hi nuNum nuDen : ℕ) : L2SliceCert
  | infeasHigh (lo hi nuNum nuDen : ℕ) : L2SliceCert
  | active (lo hi : ℕ) (q1Certs : List Q1DualCert) (q2Certs : List Q2DualCert) (box : BoxPartitionCert) : L2SliceCert

abbrev V3Cert := List L2SliceCert
abbrev ProfileV3Certs := List (List ℕ × List (ℕ × ℕ × V3Cert))

structure SigInfo where
  sig : List (List ℕ)
  N : ℕ
  ss : ℕ
  sk : ℕ
  allUnit : Bool
  cGrp : List ℕ
  qGrp : List ℕ
  mOff : ℕ
  uc : ℕ
  smb : ℕ

/-- Group a sorted nondecreasing list into runs `(value, count)`. -/
def groupRunsAux : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc.reverse
  | x :: xs, [] => groupRunsAux xs [(x, 1)]
  | x :: xs, (v, c) :: rest =>
    if x == v then groupRunsAux xs ((v, c + 1) :: rest)
    else groupRunsAux xs ((x, 1) :: (v, c) :: rest)

def groupRuns (sw : List ℕ) : List (ℕ × ℕ) :=
  groupRunsAux sw []

/-- Count leading copies of `v` in a list and return `(count, tail)`. -/
def countLead (v : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs =>
    if x == v then
      let (c, r) := countLead v xs
      (c + 1, r)
    else (0, x :: xs)

/-- Exact signed-permutation orbit cardinality of a descending tuple `m` of length `rem`. -/
def orbitCardGroupAux : ℕ → List ℕ → ℕ
  | _, [] => 1
  | 0, _ => 1
  | fuel + 1, v :: rest =>
    let (cRest, tail) := countLead v rest
    let mult := cRest + 1
    let rem := rest.length + 1
    let ways := Nat.choose rem mult * (if v == 0 then 1 else 2 ^ mult)
    ways * orbitCardGroupAux fuel tail

def orbitCardGroup (m : List ℕ) : ℕ :=
  orbitCardGroupAux m.length m

/-- Pure-`ℕ` structural enumeration of descending nonnegative tuples of length `n_g` in the `L`-box.
Returns `(m, sum_a, sum_a2, sum_a4, supp_cnt, used_rem, all_unit)`. -/
def enumGroupTuplesLoop (s_g L rem w T p : ℕ)
    (recFn : ℕ → ℕ → List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)) :
    ℕ → ℕ → List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)
  | 0, _, acc => acc
  | fuel + 1, c, acc =>
    let term := L * s_g * c * c
    if term ≤ rem && c * c * T * s_g ≤ w * p then
      let subs := (recFn c (rem - term)).map fun (m, sa, sa2, sa4, sk, used, au) =>
        (c :: m, c + sa, c * c + sa2, c * c * c * c + sa4, sk + 1, term + used, au && (c == 1))
      enumGroupTuplesLoop s_g L rem w T p recFn fuel (c + 1) (acc ++ subs)
    else acc

def enumGroupTuplesAux (s_g L w T p : ℕ) :
    ℕ → ℕ → ℕ → List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)
  | 0, _, _ => [([], 0, 0, 0, 0, 0, true)]
  | n + 1, capC, rem =>
    let zeroTail : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool := (List.replicate (n + 1) 0, 0, 0, 0, 0, 0, true)
    enumGroupTuplesLoop s_g L rem w T p (fun c r' => enumGroupTuplesAux s_g L w T p n c r')
      capC 1 [zeroTail]

/-- Compute minimum nonzero entry in a descending list (returns `0` if all zero). -/
def minNonzeroDesc : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    if x == 0 then 0
    else
      let r := minNonzeroDesc xs
      if r == 0 then x else r

/-- Compute minimum gap between distinct adjacent entries in a descending list (returns `0` if constant). -/
def minGapDesc : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
    let r := minGapDesc (y :: rest)
    if y < x then
      let d := x - y
      if r == 0 then d else min d r
    else r

/-- Exact closed-form `dMin` such that `|y(c1) · y(c2)| ≤ ss - dMin` for `c1 ≠ ±c2` in `B_sig`. -/
def computeDMin : List (ℕ × ℕ) → List (List ℕ) → ℕ → ℕ
  | [], _, cur => cur
  | _, [], cur => cur
  | (s_g, _) :: rs, m_g :: ms, cur =>
    let nz := minNonzeroDesc m_g
    let cur1 := if nz > 0 then min cur (2 * s_g * nz * nz) else cur
    let gap := minGapDesc m_g
    let cur2 := if gap > 0 then min cur1 (s_g * gap * gap) else cur1
    computeDMin rs ms cur2

def computeMOff (runs : List (ℕ × ℕ)) (sig : List (List ℕ)) (ss : ℕ) : ℕ :=
  ss - computeDMin runs sig ss

/-- Compute `(uc, smb)` from `runs` and `cGrp`. -/
def computeUcSmb : List (ℕ × ℕ) → List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | (s_g, n_g) :: rs, c_g :: cs, (uc, smb) =>
    if c_g > 0 then computeUcSmb rs cs (uc + n_g, max smb s_g)
    else computeUcSmb rs cs (uc, smb)

/-- Pure-`ℕ` signature enumeration for `runs`. Returns `(c1, sigList)`. -/
def enumSigsAux (allRuns : List (ℕ × ℕ)) (L w T p : ℕ) :
    List (ℕ × ℕ) → ℕ → List (List ℕ) → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → (ℕ × List SigInfo) →
    ℕ × List SigInfo
  | [], _, revSig, revC, revQ, curN, sa, ss, sk, au, acc =>
    if sa % 2 == 0 then acc
    else if sk == 1 then (acc.1 + curN, acc.2)
    else if !fischerSupportOk sk w ss T p then acc
    else
      let sig := revSig.reverse
      let cGrp := revC.reverse
      let qGrp := revQ.reverse
      let mOff := computeMOff allRuns sig ss
      let uc := ((allRuns.zip cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun a ((_, ng), _) => a + ng) 0
      let smb := ((allRuns.zip cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun a ((sg, _), _) => max a sg) 0
      (acc.1, acc.2 ++ [⟨sig, curN, ss, sk, au, cGrp, qGrp, mOff, uc, smb⟩])
  | (s_g, n_g) :: restRuns, rem, revSig, revC, revQ, curN, sa, ss, sk, au, acc =>
    let tuples := enumGroupTuplesAux s_g L w T p n_g rem rem
    tuples.foldl (fun a (m_g, gSa, gSa2, gSa4, gSk, used, gAu) =>
      let cg := s_g * gSa2
      let qg := s_g * s_g * gSa4
      let ngCard := orbitCardGroup m_g
      enumSigsAux allRuns L w T p restRuns (rem - used)
        (m_g :: revSig) (cg :: revC) (qg :: revQ) (curN * ngCard) (sa + gSa) (ss + cg) (sk + gSk) (au && gAu) a) acc

def enumSigs (runs : List (ℕ × ℕ)) (L w T p : ℕ) : ℕ × List SigInfo :=
  enumSigsAux runs L w T p runs (1000 * w) [] [] [] 1 0 0 0 true (0, [])

/-- Pure-`ℕ` sound upper bound on `1000 * max_{p ∈ [a/1000, b/1000]} (p - p² / m)`. -/
def quadMaxScaled (a b m : ℕ) : ℕ :=
  if m == 0 then 0
  else
    let peak := 500 * m
    if b ≤ peak then b - (b * b) / (1000 * m)
    else if peak ≤ a then a - (a * a) / (1000 * m)
    else 250 * m

def t01MaxK2Scaled (a2 b2 n0 n1 : ℕ) : ℕ :=
  min (quadMaxScaled a2 b2 (min 2 n0)) (quadMaxScaled (2000 - b2) (2000 - a2) (min 2 n1))

def bbCapFromMuV (N qNum muNum muDen vNum vDen : ℕ) : ℕ :=
  if qNum * muDen ≤ 1000 * muNum then N
  else if vNum == 0 then 0
  else
    let dNum := qNum * muDen - 1000 * muNum
    let dDen := 1000 * muDen
    let denom := 2 * (dNum * dNum * vDen + vNum * dDen * dDen)
    let num := N * vNum * dDen * dDen
    min N (2 * (num / denom))

def markovCap (N qNum muNum muDen : ℕ) : ℕ :=
  if qNum == 0 || muDen == 0 then N
  else min N (2 * ((1000 * N * muNum) / (2 * qNum * muDen)))

def hetCsCap (N ss mOff q1 : ℕ) : ℕ :=
  if q1 ≤ 1000 * mOff then N
  else if 1000 * ss < q1 then 0
  else min N (2 * ((1000 * (ss - mOff)) / (q1 - 1000 * mOff)))

def wt3TableCap (b : SigInfo) (q1 : ℕ) : ℕ :=
  if b.sk != 3 || !b.allUnit || q1 == 0 || b.smb == 0 || 11 < b.uc then b.N
  else min b.N (coneWt3Cap b.uc q1 (1000 * b.smb))

def existZeroK2 (c0 c1 hi0 hi1 qNum : ℕ) : Bool :=
  let A := c0 * min 1000 hi0
  let B := c1 * min 1000 hi1
  if qNum ≤ A + B then false
  else
    let diff := qNum - A - B
    decide (4 * A * B < diff * diff)

def existZeroK2ExactR (c0 c1 lo hi r qNum : ℕ) : Bool :=
  if r == 1 then
    if c0 + c1 > 0 && lo * (c0 + c1) ≤ 1000 * c0 && 1000 * c0 ≤ hi * (c0 + c1) then
      decide (1000 * (c0 + c1) < qNum)
    else
      existZeroK2 c0 c1 lo (1000 - lo) qNum && existZeroK2 c0 c1 hi (1000 - hi) qNum
  else
    let pStar := min (max 1000 lo) hi
    existZeroK2 c0 c1 pStar (2000 - pStar) qNum

/-- Pure-`ℕ` ceiling integer square root (`u` such that `x ≤ u * u`) using structural binary search. -/
def ceilSqrtSearch (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then
      if x ≤ lo * lo then lo else hi
    else
      let mid := (lo + hi) / 2
      if x ≤ mid * mid then ceilSqrtSearch x fuel lo mid
      else ceilSqrtSearch x fuel mid hi

def ceilSqrt (x : ℕ) : ℕ :=
  if x == 0 then 0
  else
    let rec bracket : ℕ → ℕ → ℕ
      | 0, h => h
      | f + 1, h => if x ≤ h * h then h else bracket f (h * 2)
    let hi := bracket 32 1
    ceilSqrtSearch x 32 0 hi

def existZeroK3 (c0 c1 c2 hi0 hi1 hi2 qNum : ℕ) : Bool :=
  let a0 := 1000 * c0 * min 1000 hi0
  let a1 := 1000 * c1 * min 1000 hi1
  let a2 := 1000 * c2 * min 1000 hi2
  let u0 := ceilSqrt a0
  let u1 := ceilSqrt a1
  let u2 := ceilSqrt a2
  let s := u0 + u1 + u2
  decide (a0 ≤ u0 * u0) && decide (a1 ≤ u1 * u1) && decide (a2 ≤ u2 * u2) && decide (s * s < 1000 * qNum)

def lggNumDen (n_g c_g q_g : ℕ) : ℕ × ℕ :=
  if n_g ≤ 1 then (0, 1)
  else
    let a := 2 * (c_g * c_g - q_g)
    let b := n_g * q_g - c_g * c_g
    (max a b, n_g * (n_g - 1))

def k3EdgeLpDualInt (s0 s1 s2 w01 w02 w12 : ℕ) : ℕ :=
  let c1 := 2 * w02 * s0 + 2 * max w12 (w01 - w02) * s1
  let c2 := 2 * max w02 (w01 - w12) * s0 + 2 * w12 * s1
  let c3 := 2 * w01 * s0 + 2 * max w12 (w02 - w01) * s2
  let c4 := 2 * max w01 (w02 - w12) * s0 + 2 * w12 * s2
  let c5 := 2 * w01 * s1 + 2 * max w02 (w12 - w01) * s2
  let c6 := 2 * max w01 (w12 - w02) * s1 + 2 * w02 * s2
  let best6 := min (min (min c1 c2) (min c3 c4)) (min c5 c6)
  if w12 ≤ w01 + w02 && w02 ≤ w01 + w12 && w01 ≤ w02 + w12 then
    let c7 := (w01 + w02 - w12) * s0 + (w01 + w12 - w02) * s1 + (w02 + w12 - w01) * s2
    min best6 c7
  else best6

def prodDu (runs : List (ℕ × ℕ)) : ℕ :=
  runs.foldl (fun acc (_, ng) => acc * ng * max 1 (ng - 1)) 1

def maxLpNumOff (Du : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ → ℕ
  | [], _, cur => cur
  | _, [], cur => cur
  | (_, ng) :: rs, cg :: cs, cur =>
    let cur1 := (rs.zip cs).foldl (fun acc ((_, nh), ch) =>
      max acc (2 * cg * ch * (Du / (ng * nh)))) cur
    maxLpNumOff Du rs cs cur1

def globalSfCap (runs : List (ℕ × ℕ)) (b : SigInfo) (r qNum : ℕ) : ℕ :=
  if b.N == 0 || qNum == 0 then b.N
  else
    let j := runs.foldl (fun acc (_, ng) => acc + ng) 0
    if j ≤ r then b.N
    else if 1000 * b.ss < qNum then 0
    else if qNum * j ≤ 1000 * r * b.ss then b.N
    else
      let Du := prodDu runs
      let lp1 := ((runs.zip b.cGrp).zip b.qGrp).foldl (fun acc (((_, ng), cg), qg) =>
        let (ln, ld) := lggNumDen ng cg qg
        max acc (ln * (Du / ld))) 0
      let lpNum := maxLpNumOff Du runs b.cGrp lp1
      let excPos := j * ((runs.zip b.cGrp).foldl (fun acc ((_, ng), cg) =>
        acc + cg * cg * (Du / ng)) 0)
      let excNeg := b.ss * b.ss * Du
      let excNum := excPos - excNeg
      let dNum := qNum * j - 1000 * r * b.ss
      let cNum := r * (j - r)
      let termLhs := dNum * dNum * Du + 1000000 * cNum * j * lpNum
      let termSub := 1000000 * cNum * excNum
      if termLhs ≤ termSub then b.N
      else
        let denom := 2 * (termLhs - termSub)
        let num := b.N * 1000000 * cNum * j * lpNum
        min b.N (2 * (num / denom))

/-- Find `(top1, top2)` of `(cg * (dProd / ng))` repeated `ng` times. -/
def top2Diag (dProd : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | (_, ng) :: rs, cg :: cs, (t1, t2) =>
    let v := cg * (dProd / ng)
    let (t1', t2') :=
      if ng ≥ 2 then
        if v ≥ t1 then (v, v)
        else if v ≥ t2 then (t1, v)
        else (t1, t2)
      else if ng == 1 then
        if v ≥ t1 then (v, t1)
        else if v ≥ t2 then (t1, v)
        else (t1, t2)
      else (t1, t2)
    top2Diag dProd rs cs (t1', t2')

def bucketCapExactGlobal (runs : List (ℕ × ℕ)) (b : SigInfo) (q1 q2 : ℕ) : ℕ :=
  if b.N == 0 then 0
  else
    let dProd := runs.foldl (fun acc (_, ng) => acc * ng) 1
    let (t1, t2) := top2Diag dProd runs b.cGrp (0, 0)
    let c0 := b.N
    let c1 :=
      if q1 == 0 then c0
      else if 1000 * b.ss < q1 then 0
      else
        min (min (min c0 (hetCsCap b.N b.ss b.mOff q1)) (wt3TableCap b q1))
            (min (markovCap b.N q1 t1 dProd) (globalSfCap runs b 1 q1))
    if q2 == 0 then c1
    else if 1000 * b.ss < q2 then 0
    else min c1 (min (markovCap b.N q2 (t1 + t2) dProd) (globalSfCap runs b 2 q2))

def bucketCapExactK1 (runs : List (ℕ × ℕ)) (b : SigInfo) (q1 q2 : ℕ) : ℕ :=
  if b.N == 0 then 0
  else
    let n0 := (runs.getD 0 (1, 1)).2
    let c0 := b.cGrp.getD 0 0
    let q0 := b.qGrp.getD 0 0
    let (lNum, lDen) := lggNumDen n0 c0 q0
    let cap1 :=
      if q1 == 0 then b.N
      else if 1000 * b.ss < q1 then 0
      else
        min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (wt3TableCap b q1))
            (min (markovCap b.N q1 c0 n0) (bbCapFromMuV b.N q1 c0 n0 ((n0 - 1) * lNum) (n0 * lDen)))
    if q2 == 0 || n0 < 3 then cap1
    else if 1000 * b.ss < q2 then 0
    else min cap1 (min (markovCap b.N q2 (2 * c0) n0)
      (bbCapFromMuV b.N q2 (2 * c0) n0 (2 * (n0 - 2) * lNum) (n0 * lDen)))

def bucketCapExactK2 (runs : List (ℕ × ℕ)) (b : SigInfo) (q1 q2 a1 b1 a2 b2 u v : ℕ) : ℕ :=
  if b.N == 0 then 0
  else
    let n0 := (runs.getD 0 (1, 1)).2
    let n1 := (runs.getD 1 (1, 1)).2
    let c0 := b.cGrp.getD 0 0
    let c1 := b.cGrp.getD 1 0
    let qg0 := b.qGrp.getD 0 0
    let qg1 := b.qGrp.getD 1 0
    let m0 := max 1 (n0 - 1)
    let m1 := max 1 (n1 - 1)
    let D := n0 * n1 * m0 * m1
    let (l0n, l0d) := lggNumDen n0 c0 qg0
    let (l1n, l1d) := lggNumDen n1 c1 qg1
    let L0 := l0n * (D / l0d)
    let L1 := l1n * (D / l1d)
    let E01_4 := 4 * c0 * c1 * m0 * m1
    let cap1 :=
      if q1 == 0 then b.N
      else if 1000 * b.ss < q1 || existZeroK2ExactR c0 c1 a1 b1 1 q1 then 0
      else
        let mu1Num := max (c0 * n1 * a1 + c1 * n0 * (1000 - a1)) (c0 * n1 * b1 + c1 * n0 * (1000 - b1))
        let mu1Den := 1000 * n0 * n1
        let pMid := min (max 500 a1) b1
        let t01_1 := pMid * (1000 - pMid)
        let v1Num := E01_4 * t01_1 * n0 * n1 + L0 * b1 * b1 * (n0 - 1) * n1 +
          L1 * (1000 - a1) * (1000 - a1) * n0 * (n1 - 1)
        let v1Den := 1000 * 1000 * D * n0 * n1
        min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (min (wt3TableCap b q1) (globalSfCap runs b 1 q1)))
            (min (markovCap b.N q1 mu1Num mu1Den) (bbCapFromMuV b.N q1 mu1Num mu1Den v1Num v1Den))
    if q2 == 0 then cap1
    else if 1000 * b.ss < q2 || existZeroK2ExactR c0 c1 a2 b2 2 q2 then 0
    else
      let mu2Num := max (c0 * n1 * a2 + c1 * n0 * (2000 - a2)) (c0 * n1 * b2 + c1 * n0 * (2000 - b2))
      let mu2Den := 1000 * n0 * n1
      let g0Max := quadMaxScaled a2 b2 n0
      let g1Max := quadMaxScaled (2000 - b2) (2000 - a2) n1
      let v2Num :=
        if L0 + L1 ≤ E01_4 then (E01_4 - L0 - L1) * v + L0 * g0Max + L1 * g1Max
        else
          let sub := (L0 + L1 - E01_4) * u
          let pos := L0 * g0Max + L1 * g1Max
          pos - sub
      let v2Den := 1000 * D
      min (min cap1 (globalSfCap runs b 2 q2))
          (min (markovCap b.N q2 mu2Num mu2Den) (bbCapFromMuV b.N q2 mu2Num mu2Den v2Num v2Den))

def simplexMeanMaxK3 (c0 c1 c2 n0 n1 n2 a0 b0 a1 b1 a2 b2 r : ℕ) : ℕ × ℕ :=
  let den := 1000 * n0 * n1 * n2
  let w0 := c0 * n1 * n2
  let w1 := c1 * n0 * n2
  let w2 := c2 * n0 * n1
  let d0 := b0 - a0
  let d1 := b1 - a1
  let d2 := b2 - a2
  let base := w0 * a0 + w1 * a1 + w2 * a2
  let rem0 := 1000 * r - (a0 + a1 + a2)
  let step (w d rem acc : ℕ) : ℕ × ℕ :=
    let add := min rem d
    (rem - add, acc + w * add)
  -- Sort the 3 indices descending by weight `(w0, w1, w2)`:
  let run3 (wa da wb db wc dc : ℕ) : ℕ :=
    let (r1, acc1) := step wa da rem0 base
    let (r2, acc2) := step wb db r1 acc1
    (step wc dc r2 acc2).2
  let ans :=
    if w1 ≤ w0 && w2 ≤ w0 then
      if w2 ≤ w1 then run3 w0 d0 w1 d1 w2 d2 else run3 w0 d0 w2 d2 w1 d1
    else if w0 ≤ w1 && w2 ≤ w1 then
      if w2 ≤ w0 then run3 w1 d1 w0 d0 w2 d2 else run3 w1 d1 w2 d2 w0 d0
    else
      if w1 ≤ w0 then run3 w2 d2 w0 d0 w1 d1 else run3 w2 d2 w1 d1 w0 d0
  (ans, den)

def bucketCapExactK3 (runs : List (ℕ × ℕ)) (b : SigInfo) (q1 q2 a0 b0 a1 b1 a2 b2 : ℕ) : ℕ :=
  if b.N == 0 then 0
  else
    let n0 := (runs.getD 0 (1, 1)).2
    let n1 := (runs.getD 1 (1, 1)).2
    let n2 := (runs.getD 2 (1, 1)).2
    let c0 := b.cGrp.getD 0 0
    let c1 := b.cGrp.getD 1 0
    let c2 := b.cGrp.getD 2 0
    let qg0 := b.qGrp.getD 0 0
    let qg1 := b.qGrp.getD 1 0
    let qg2 := b.qGrp.getD 2 0
    let m0 := max 1 (n0 - 1)
    let m1 := max 1 (n1 - 1)
    let m2 := max 1 (n2 - 1)
    let D := n0 * n1 * n2 * m0 * m1 * m2
    let (l0n, l0d) := lggNumDen n0 c0 qg0
    let (l1n, l1d) := lggNumDen n1 c1 qg1
    let (l2n, l2d) := lggNumDen n2 c2 qg2
    let L0 := l0n * (D / l0d)
    let L1 := l1n * (D / l1d)
    let L2 := l2n * (D / l2d)
    let E01_4 := 4 * c0 * c1 * n2 * m0 * m1 * m2
    let E02_4 := 4 * c0 * c2 * n1 * m0 * m1 * m2
    let E12_4 := 4 * c1 * c2 * n0 * m0 * m1 * m2
    let p1_a0 := a0 - 1000; let p1_b0 := min 1000 b0
    let p1_a1 := a1 - 1000; let p1_b1 := min 1000 b1
    let p1_a2 := a2 - 1000; let p1_b2 := min 1000 b2
    let cap1 :=
      if q1 == 0 then b.N
      else if 1000 * b.ss < q1 || existZeroK3 c0 c1 c2 p1_b0 p1_b1 p1_b2 q1 then 0
      else
        let (mu1Num, mu1Den) := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 p1_a0 p1_b0 p1_a1 p1_b1 p1_a2 p1_b2 1
        let Nprod := n0 * n1 * n2
        let v1Num := E01_4 * p1_b0 * p1_b1 * Nprod + E02_4 * p1_b0 * p1_b2 * Nprod +
          E12_4 * p1_b1 * p1_b2 * Nprod +
          L0 * p1_b0 * p1_b0 * (n0 - 1) * n1 * n2 +
          L1 * p1_b1 * p1_b1 * n0 * (n1 - 1) * n2 +
          L2 * p1_b2 * p1_b2 * n0 * n1 * (n2 - 1)
        let v1Den := 1000 * 1000 * D * Nprod
        min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (min (wt3TableCap b q1) (globalSfCap runs b 1 q1)))
            (min (markovCap b.N q1 mu1Num mu1Den) (bbCapFromMuV b.N q1 mu1Num mu1Den v1Num v1Den))
    if q2 == 0 then cap1
    else if 1000 * b.ss < q2 || existZeroK3 c0 c1 c2 b0 b1 b2 q2 then 0
    else
      let (mu2Num, mu2Den) := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 a0 b0 a1 b1 a2 b2 2
      let s0 := quadMaxScaled a0 b0 (min 2 n0)
      let s1 := quadMaxScaled a1 b1 (min 2 n1)
      let s2 := quadMaxScaled a2 b2 (min 2 n2)
      let w01 := E01_4 - (L0 + L1)
      let w02 := E02_4 - (L0 + L2)
      let w12 := E12_4 - (L1 + L2)
      let edge2 := k3EdgeLpDualInt s0 s1 s2 w01 w02 w12
      let g0 := quadMaxScaled a0 b0 n0
      let g1 := quadMaxScaled a1 b1 n1
      let g2 := quadMaxScaled a2 b2 n2
      let v2Num := edge2 + 2 * (L0 * g0 + L1 * g1 + L2 * g2)
      let v2Den := 2 * 1000 * D
      min (min cap1 (globalSfCap runs b 2 q2))
          (min (markovCap b.N q2 mu2Num mu2Den) (bbCapFromMuV b.N q2 mu2Num mu2Den v2Num v2Den))

/-- Exact max `|y(c1) · y(c2)|` across `B1 × B2` by Rearrangement Inequality. -/
def listDotNat : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotNat xs ys

def dpMaxBuckets : List (ℕ × ℕ) → List (List ℕ) → List (List ℕ) → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | (s_g, _) :: rs, m1 :: ms1, m2 :: ms2 => s_g * listDotNat m1 m2 + dpMaxBuckets rs ms1 ms2

def r1BucketsIncompat (runs : List (ℕ × ℕ)) (b1 : SigInfo) (q1a : ℕ) (b2 : SigInfo) (q1b : ℕ) : Bool :=
  if q1a == 0 || q1b == 0 then false
  else if 1000 * b1.ss < q1a || 1000 * b2.ss < q1b then true
  else
    let dp := dpMaxBuckets runs b1.sig b2.sig
    if q1a * q1b ≤ 1000000 * dp * dp then false
    else
      let lhsPos := q1a * b2.ss + q1b * b1.ss + 1000 * dp * dp
      let rhsPos := 1000 * b1.ss * b2.ss
      if lhsPos ≤ rhsPos then false
      else
        let L := lhsPos - rhsPos
        decide (4 * dp * dp * q1a * q1b < L * L)

def lookupQ : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, ss => if k == ss then v else lookupQ rest ss

/-- Check pairwise incompatibility of all distinct indices in `grp`. -/
def checkGroupIncompat (runs : List (ℕ × ℕ)) (sigs : List SigInfo) (caps : List ℕ) (q1Map : List (ℕ × ℕ)) :
    List ℕ → Bool
  | [] => true
  | i :: rest =>
    match sigs[i]?, caps[i]? with
    | some bi, some ci =>
      decide (ci ≤ 2) &&
      (rest.all fun j =>
        match sigs[j]? with
        | some bj =>
          decide (i ≠ j) &&
          r1BucketsIncompat runs bi (lookupQ q1Map bi.ss) bj (lookupQ q1Map bj.ss)
        | none => false) &&
      checkGroupIncompat runs sigs caps q1Map rest
    | _, _ => false

/-- Verify `c1 + sum_with_r1_groups ≤ targetCap` in pure `ℕ`. -/
def checkLeafCap (runs : List (ℕ × ℕ)) (c1 : ℕ) (sigs : List SigInfo) (caps : List ℕ)
    (q1Map : List (ℕ × ℕ)) (r1Groups : List (List ℕ)) (targetCap : ℕ) : Bool :=
  if r1Groups.isEmpty then decide (c1 + caps.sum ≤ targetCap)
  else
    let allFlat := r1Groups.flatten
    -- Verify disjointness (`allFlat` has no duplicates) and each group valid
    let rec listNodup : List ℕ → Bool
      | [] => true
      | x :: xs => !(xs.contains x) && listNodup xs
    if !listNodup allFlat then false
    else if !(r1Groups.all (checkGroupIncompat runs sigs caps q1Map)) then false
    else
      let nonEmptyCnt := (r1Groups.filter (fun g => !g.isEmpty)).length
      let groupedCap := 2 * nonEmptyCnt
      let remCap := ((List.range caps.length).filter (fun i => !allFlat.contains i)).foldl
        (fun acc i => acc + caps.getD i 0) 0
      decide (c1 + groupedCap + remCap ≤ targetCap)

/-- Verify a list of intervals `[(lo, hi, payload)]` covers `[reqLo, reqHi]` contiguously with `b ≤ reqHi`. -/
def checkIntervalCover {α : Type} (reqLo reqHi : ℕ) (checkItem : ℕ → ℕ → α → Bool) :
    List (ℕ × ℕ × α) → Bool
  | [] => decide (reqHi < reqLo)
  | (a, b, x) :: rest =>
    if reqLo < a then false
    else
      let rec go (prevB : ℕ) : List (ℕ × ℕ × α) → Bool
        | [] => decide (reqHi ≤ prevB)
        | (a', b', x') :: xs =>
          if prevB < a' || b' < a' || reqHi < b' then false
          else if !checkItem a' b' x' then false
          else go b' xs
      if b < a || reqHi < b then false
      else if !checkItem a b x then false
      else go b rest

/-- Check a single `λ₂` slice `[lo, hi]` (with `hi = 0` meaning `∞`). -/
def checkL2Slice (runs : List (ℕ × ℕ)) (j w T p c1 targetCap : ℕ) (sigs : List SigInfo) :
    L2SliceCert → Bool
  | .infeasLow _ hi nuNum nuDen => checkInfeasLow j T p hi nuNum nuDen
  | .infeasHigh lo _ nuNum nuDen => checkInfeasHigh j T p lo nuNum nuDen
  | .active lo hi q1Certs q2Certs box =>
    let q1Ok := q1Certs.all fun qc =>
      checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen
    let q2Ok := q2Certs.all fun qc =>
      checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen
    if !q1Ok || !q2Ok then false
    else
      let q1Map := q1Certs.map fun qc => (qc.ss, qc.q1)
      let q2Map := q2Certs.map fun qc => (qc.ss, qc.q2)
      let K := runs.length
      match box with
      | .global r1Groups =>
        let caps := sigs.map fun b => bucketCapExactGlobal runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss)
        checkLeafCap runs c1 sigs caps q1Map r1Groups targetCap
      | .k1 r1Groups =>
        if K != 1 then false
        else
          let caps := sigs.map fun b => bucketCapExactK1 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss)
          checkLeafCap runs c1 sigs caps q1Map r1Groups targetCap
      | .k2 p1Boxes =>
        if K != 2 then false
        else
          let n0 := (runs.getD 0 (1, 1)).2
          let n1 := (runs.getD 1 (1, 1)).2
          let p1Lo := 1000 - 1000 * n1
          let p1Hi := min 1000 (1000 * n0)
          let p2LoG := 2000 - 1000 * n1
          let p2HiG := min 2000 (1000 * n0)
          checkIntervalCover p1Lo p1Hi (fun a1 b1 p2Boxes =>
            let lo2 := max p2LoG a1
            let hi2 := min p2HiG (b1 + 1000)
            if hi2 < lo2 then true
            else
              checkIntervalCover lo2 hi2 (fun a2 b2 tBoxes =>
                let tm := t01MaxK2Scaled a2 b2 n0 n1
                checkIntervalCover 0 tm (fun u v r1Groups =>
                  let caps := sigs.map fun b =>
                    bucketCapExactK2 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss) a1 b1 a2 b2 u v
                  checkLeafCap runs c1 sigs caps q1Map r1Groups targetCap) tBoxes) p2Boxes) p1Boxes
      | .k3 p0Boxes =>
        if K != 3 then false
        else
          let n0 := (runs.getD 0 (1, 1)).2
          let n1 := (runs.getD 1 (1, 1)).2
          let n2 := (runs.getD 2 (1, 1)).2
          let p0HiG := min 2000 (1000 * n0)
          let p1HiG := min 2000 (1000 * n1)
          let p2HiG := min 2000 (1000 * n2)
          checkIntervalCover 0 p0HiG (fun a0 b0 p1Boxes =>
            let lo1 := 2000 - b0 - p2HiG
            let hi1 := min p1HiG (2000 - a0)
            if hi1 < lo1 then true
            else
              checkIntervalCover lo1 hi1 (fun a1 b1 r1Groups =>
                let a2 := 2000 - b0 - b1
                let b2 := min p2HiG (2000 - a0 - a1)
                if b2 < a2 then true
                else
                  let caps := sigs.map fun b =>
                    bucketCapExactK3 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss) a0 b0 a1 b1 a2 b2
                  checkLeafCap runs c1 sigs caps q1Map r1Groups targetCap) p1Boxes) p0Boxes

def sliceLo : L2SliceCert → ℕ
  | .infeasLow lo _ _ _ => lo
  | .infeasHigh lo _ _ _ => lo
  | .active lo _ _ _ _ => lo

def sliceHi : L2SliceCert → ℕ
  | .infeasLow _ hi _ _ => hi
  | .infeasHigh _ hi _ _ => hi
  | .active _ hi _ _ _ => hi

/-- Verify a `λ₂` slice list covers `[0, ∞)` and every slice passes `checkL2Slice`. -/
def checkSliceList (runs : List (ℕ × ℕ)) (j w T p c1 targetCap : ℕ) (sigs : List SigInfo) :
    List L2SliceCert → Bool
  | [] => false
  | sl :: rest =>
    if sliceLo sl != 0 then false
    else
      let rec go (prev : L2SliceCert) : List L2SliceCert → Bool
        | [] => (sliceHi prev == 0) && checkL2Slice runs j w T p c1 targetCap sigs prev
        | nxt :: xs =>
          let h := sliceHi prev
          if h == 0 || h < sliceLo nxt then false
          else if !checkL2Slice runs j w T p c1 targetCap sigs prev then false
          else go nxt xs
      go sl rest

/-- Complete pure-`ℕ` V3 certificate verifier for `(sw, L, w, T, p, targetCap)`. -/
def checkV3Cert (sw : List ℕ) (L w T p targetCap : ℕ) (cert : V3Cert) : Bool :=
  let j := sw.length
  if j < 4 then false
  else
    let runs := groupRuns sw
    let (c1, sigs) := enumSigs runs L w T p
    if targetCap < c1 then false
    else if sigs.isEmpty then true
    else checkSliceList runs j w T p c1 targetCap sigs cert

end V3Verifier

/-! ## §5. Pure-`ℕ` Arithmetic Soundness Helpers & Concrete Signature Orbits -/

section ConcreteOrbitsAndHelpers

lemma min_div_1000 (a b : ℕ) : ((min a b : ℕ) : ℝ) / 1000 = min ((a : ℝ) / 1000) ((b : ℝ) / 1000) := by
  rw [Nat.cast_min]
  by_cases h : (a : ℝ) ≤ (b : ℝ)
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]

lemma linear_le_max_endpoints {m1 m2 x a b c : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    m1 * x + m2 * (c - x) ≤ max (m1 * a + m2 * (c - a)) (m1 * b + m2 * (c - b)) := by
  by_cases h : m1 ≤ m2
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

lemma sum_getD_eq_list_sum {l : List ℕ} {n : ℕ} (h : l.length = n) :
    ∑ g : Fin n, l.getD g.1 0 = l.sum := by
  subst h
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.sum_cons, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

lemma sum_map_getD {α : Type*} {l : List α} {n : ℕ} (d : α) (f : α → ℕ) (h : l.length = n) :
    ∑ g : Fin n, f (l.getD g.1 d) = (l.map f).sum := by
  subst h
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

lemma sum_map_ne_zero_eq_filter_len (m : List ℕ) :
    (m.map fun a => if a ≠ 0 then 1 else 0).sum = (m.filter fun a => decide (a ≠ 0)).length := by
  induction m with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | zero => simpa [List.filter_cons] using ih
    | succ n =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.succ_ne_zero,
        ne_eq, not_false_eq_true, ↓reduceIte, decide_true, List.length_cons, ih]
      omega

lemma map_finRange_eq_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.ofFn_succ]
    congr 1; exact ih (fun i => f i.succ)


lemma quadMaxScaled_sound {a b m : ℕ} (hm : 0 < m)
    {p : ℝ} (hlo : (a : ℝ) / 1000 ≤ p) (hhi : p ≤ (b : ℝ) / 1000) (hpm : p ≤ (m : ℝ)) :
    p - p ^ 2 / (m : ℝ) ≤ (quadMaxScaled a b m : ℝ) / 1000 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  unfold quadMaxScaled
  simp only [hm0, Bool.false_eq_true, ↓reduceIte]
  have hcomplete : ∀ x : ℝ, x - x ^ 2 / (m : ℝ) = (m : ℝ) / 4 - (x - (m : ℝ) / 2) ^ 2 / (m : ℝ) := fun x => by
    field_simp [hm_ne]; ring
  have hdiv_le : ∀ x : ℕ, x ≤ 1000 * m →
      (x : ℝ) / 1000 - ((x : ℝ) / 1000) ^ 2 / (m : ℝ) ≤ ((x - x * x / (1000 * m) : ℕ) : ℝ) / 1000 := fun x hxm => by
    have hq_le : x * x / (1000 * m) ≤ x := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity : 0 < 1000 * m)]
      nlinarith
    have hmul_le : (x * x / (1000 * m)) * (1000 * m) ≤ x * x := Nat.div_mul_le_self _ _
    have hmul_R : ((x * x / (1000 * m) : ℕ) : ℝ) * (1000 * (m : ℝ)) ≤ (x : ℝ) * (x : ℝ) := by
      exact_mod_cast hmul_le
    rw [Nat.cast_sub hq_le]
    have h1 : ((x * x / (1000 * m) : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 / (1000 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [show (x : ℝ) ^ 2 = (x : ℝ) * (x : ℝ) by ring]
    have h2 : ((x : ℝ) / 1000) ^ 2 / (m : ℝ) = ((x : ℝ) ^ 2 / (1000 * (m : ℝ))) / 1000 := by
      field_simp [hm_ne]
    rw [h2, sub_div]
    linarith [div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1000)]
  split_ifs with hb ha
  · have hbR : (b : ℝ) / 1000 ≤ (m : ℝ) / 2 := by
      have : (b : ℝ) ≤ 500 * (m : ℝ) := by exact_mod_cast hb
      linarith
    have hmono : p - p ^ 2 / (m : ℝ) ≤ (b : ℝ) / 1000 - ((b : ℝ) / 1000) ^ 2 / (m : ℝ) := by
      rw [hcomplete p, hcomplete ((b : ℝ) / 1000)]
      have hsq : ((b : ℝ) / 1000 - (m : ℝ) / 2) ^ 2 ≤ (p - (m : ℝ) / 2) ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_right hsq (le_of_lt hmR)]
    exact le_trans hmono (hdiv_le b (by omega))
  · have haR : (m : ℝ) / 2 ≤ (a : ℝ) / 1000 := by
      have : 500 * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have ham : a ≤ 1000 * m := by
      have : (a : ℝ) ≤ ((1000 * m : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hmono : p - p ^ 2 / (m : ℝ) ≤ (a : ℝ) / 1000 - ((a : ℝ) / 1000) ^ 2 / (m : ℝ) := by
      rw [hcomplete p, hcomplete ((a : ℝ) / 1000)]
      have hsq : ((a : ℝ) / 1000 - (m : ℝ) / 2) ^ 2 ≤ (p - (m : ℝ) / 2) ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_right hsq (le_of_lt hmR)]
    exact le_trans hmono (hdiv_le a ham)
  · rw [hcomplete p]
    have hnn : 0 ≤ (p - (m : ℝ) / 2) ^ 2 / (m : ℝ) := div_nonneg (sq_nonneg _) (le_of_lt hmR)
    push_cast; linarith

lemma k3EdgeLpDualInt_sound {s0 s1 s2 w01 w02 w12 : ℕ}
    {r01 r02 r12 t01 t02 t12 : ℝ}
    (ht01 : 0 ≤ t01) (ht02 : 0 ≤ t02) (ht12 : 0 ≤ t12)
    (hr01 : r01 ≤ (w01 : ℝ)) (hr02 : r02 ≤ (w02 : ℝ)) (hr12 : r12 ≤ (w12 : ℝ))
    (hs0 : t01 + t02 ≤ (s0 : ℝ) / 1000) (hs1 : t01 + t12 ≤ (s1 : ℝ) / 1000)
    (hs2 : t02 + t12 ≤ (s2 : ℝ) / 1000) :
    2 * (r01 * t01 + r02 * t02 + r12 * t12) ≤ (k3EdgeLpDualInt s0 s1 s2 w01 w02 w12 : ℝ) / 1000 := by
  have hdual : ∀ (y0 y1 y2 : ℕ), 2 * w01 ≤ y0 + y1 → 2 * w02 ≤ y0 + y2 → 2 * w12 ≤ y1 + y2 →
      2 * (r01 * t01 + r02 * t02 + r12 * t12) ≤ ((y0 * s0 + y1 * s1 + y2 * s2 : ℕ) : ℝ) / 1000 := by
    intro y0 y1 y2 h1 h2 h3
    have h1R : 2 * r01 ≤ (y0 : ℝ) + (y1 : ℝ) := by
      have : (2 * w01 : ℝ) ≤ (y0 : ℝ) + (y1 : ℝ) := by exact_mod_cast h1
      linarith
    have h2R : 2 * r02 ≤ (y0 : ℝ) + (y2 : ℝ) := by
      have : (2 * w02 : ℝ) ≤ (y0 : ℝ) + (y2 : ℝ) := by exact_mod_cast h2
      linarith
    have h3R : 2 * r12 ≤ (y1 : ℝ) + (y2 : ℝ) := by
      have : (2 * w12 : ℝ) ≤ (y1 : ℝ) + (y2 : ℝ) := by exact_mod_cast h3
      linarith
    have hstep1 : 2 * (r01 * t01 + r02 * t02 + r12 * t12) ≤
        (y0 : ℝ) * (t01 + t02) + (y1 : ℝ) * (t01 + t12) + (y2 : ℝ) * (t02 + t12) := by
      nlinarith
    have hstep2 : (y0 : ℝ) * (t01 + t02) + (y1 : ℝ) * (t01 + t12) + (y2 : ℝ) * (t02 + t12) ≤
        (y0 : ℝ) * ((s0 : ℝ) / 1000) + (y1 : ℝ) * ((s1 : ℝ) / 1000) + (y2 : ℝ) * ((s2 : ℝ) / 1000) := by
      have ha := mul_le_mul_of_nonneg_left hs0 (Nat.cast_nonneg (α := ℝ) y0)
      have hb := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α := ℝ) y1)
      have hc := mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg (α := ℝ) y2)
      linarith
    push_cast; linarith
  have h1 := hdual (2 * w02) (2 * max w12 (w01 - w02)) 0 (by omega) (by omega) (by omega)
  have h2 := hdual (2 * max w02 (w01 - w12)) (2 * w12) 0 (by omega) (by omega) (by omega)
  have h3 := hdual (2 * w01) 0 (2 * max w12 (w02 - w01)) (by omega) (by omega) (by omega)
  have h4 := hdual (2 * max w01 (w02 - w12)) 0 (2 * w12) (by omega) (by omega) (by omega)
  have h5 := hdual 0 (2 * w01) (2 * max w02 (w12 - w01)) (by omega) (by omega) (by omega)
  have h6 := hdual 0 (2 * max w01 (w12 - w02)) (2 * w02) (by omega) (by omega) (by omega)
  have hmd : ∀ a b : ℕ, ((min a b : ℕ) : ℝ) / 1000 = min ((a : ℝ) / 1000) ((b : ℝ) / 1000) := fun a b => by
    rw [Nat.cast_min]
    by_cases h : (a : ℝ) ≤ (b : ℝ)
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
  unfold k3EdgeLpDualInt
  simp only [zero_mul, add_zero, zero_add] at h1 h2 h3 h4 h5 h6
  split_ifs with htri
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at htri
    have h7 := hdual (w01 + w02 - w12) (w01 + w12 - w02) (w02 + w12 - w01)
      (by omega) (by omega) (by omega)
    simp only [hmd]
    exact le_min (le_min (le_min (le_min h1 h2) (le_min h3 h4)) (le_min h5 h6)) h7
  · simp only [hmd]
    exact le_min (le_min (le_min h1 h2) (le_min h3 h4)) (le_min h5 h6)

private lemma greedy3_le {wa wb wc da db dc rem0 : ℕ}
    (hwab : wb ≤ wa) (hwbc : wc ≤ wb)
    {xa xb xc : ℝ}
    (_hxa0 : 0 ≤ xa) (hxa : xa ≤ (da : ℝ))
    (hxb0 : 0 ≤ xb) (hxb : xb ≤ (db : ℝ))
    (hxc0 : 0 ≤ xc) (hxc : xc ≤ (dc : ℝ))
    (hsum : xa + xb + xc = (rem0 : ℝ)) :
    let addA := min rem0 da
    let addB := min (rem0 - addA) db
    let addC := min (rem0 - addA - addB) dc
    (wa : ℝ) * xa + (wb : ℝ) * xb + (wc : ℝ) * xc ≤
      (wa : ℝ) * (addA : ℝ) + (wb : ℝ) * (addB : ℝ) + (wc : ℝ) * (addC : ℝ) := by
  intro addA addB addC
  have hwa : (wb : ℝ) ≤ (wa : ℝ) := by exact_mod_cast hwab
  have hwb : (wc : ℝ) ≤ (wb : ℝ) := by exact_mod_cast hwbc
  have h1 : xa ≤ (addA : ℝ) := by
    dsimp only [addA]; rw [Nat.cast_min]; exact le_min (by linarith) hxa
  have h2 : xa + xb ≤ (addA : ℝ) + (addB : ℝ) := by
    have hleA : addA ≤ rem0 := min_le_left _ _
    have hB : (addB : ℝ) = min ((rem0 : ℝ) - (addA : ℝ)) (db : ℝ) := by
      dsimp only [addB]; rw [Nat.cast_min, Nat.cast_sub hleA]
    rw [hB]
    by_cases h : (rem0 : ℝ) - (addA : ℝ) ≤ (db : ℝ)
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  have h3 : (addA : ℝ) + (addB : ℝ) + (addC : ℝ) = (rem0 : ℝ) := by
    have hle : rem0 ≤ da + db + dc := by
      have : (rem0 : ℝ) ≤ (da : ℝ) + (db : ℝ) + (dc : ℝ) := by linarith
      exact_mod_cast this
    have heq : addA + addB + addC = rem0 := by dsimp only [addA, addB, addC]; omega
    exact_mod_cast heq
  have habel1 : (wa : ℝ) * xa + (wb : ℝ) * xb + (wc : ℝ) * xc =
      ((wa : ℝ) - (wb : ℝ)) * xa + ((wb : ℝ) - (wc : ℝ)) * (xa + xb) + (wc : ℝ) * (xa + xb + xc) := by ring
  have habel2 : (wa : ℝ) * (addA : ℝ) + (wb : ℝ) * (addB : ℝ) + (wc : ℝ) * (addC : ℝ) =
      ((wa : ℝ) - (wb : ℝ)) * (addA : ℝ) + ((wb : ℝ) - (wc : ℝ)) * ((addA : ℝ) + (addB : ℝ)) +
      (wc : ℝ) * ((addA : ℝ) + (addB : ℝ) + (addC : ℝ)) := by ring
  rw [habel1, habel2, hsum, h3]
  have t1 : ((wa : ℝ) - (wb : ℝ)) * xa ≤ ((wa : ℝ) - (wb : ℝ)) * (addA : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have t2 : ((wb : ℝ) - (wc : ℝ)) * (xa + xb) ≤ ((wb : ℝ) - (wc : ℝ)) * ((addA : ℝ) + (addB : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

lemma simplexMeanMaxK3_sound {c0 c1 c2 n0 n1 n2 a0 b0 a1 b1 a2 b2 r : ℕ}
    (hn0 : 0 < n0) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    {P0 P1 P2 : ℝ}
    (hP0_lo : (a0 : ℝ) / 1000 ≤ P0) (hP0_hi : P0 ≤ (b0 : ℝ) / 1000)
    (hP1_lo : (a1 : ℝ) / 1000 ≤ P1) (hP1_hi : P1 ≤ (b1 : ℝ) / 1000)
    (hP2_lo : (a2 : ℝ) / 1000 ≤ P2) (hP2_hi : P2 ≤ (b2 : ℝ) / 1000)
    (hsum : P0 + P1 + P2 = (r : ℝ)) :
    let res := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 a0 b0 a1 b1 a2 b2 r
    ((c0 : ℝ) / (n0 : ℝ)) * P0 + ((c1 : ℝ) / (n1 : ℝ)) * P1 + ((c2 : ℝ) / (n2 : ℝ)) * P2 ≤
      (res.1 : ℝ) / (res.2 : ℝ) := by
  intro res
  have hn0R : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
  have hn1R : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr hn1
  have hn2R : (0 : ℝ) < (n2 : ℝ) := Nat.cast_pos.mpr hn2
  have hden_pos : (0 : ℝ) < (1000 * n0 * n1 * n2 : ℕ) := by positivity
  have ha_le : a0 + a1 + a2 ≤ 1000 * r := by
    have : ((a0 + a1 + a2 : ℕ) : ℝ) ≤ ((1000 * r : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let x0 : ℝ := 1000 * P0 - (a0 : ℝ)
  let x1 : ℝ := 1000 * P1 - (a1 : ℝ)
  let x2 : ℝ := 1000 * P2 - (a2 : ℝ)
  have hx0 : 0 ≤ x0 ∧ x0 ≤ ((b0 - a0 : ℕ) : ℝ) := ⟨by linarith, by rw [Nat.cast_sub h0]; linarith⟩
  have hx1 : 0 ≤ x1 ∧ x1 ≤ ((b1 - a1 : ℕ) : ℝ) := ⟨by linarith, by rw [Nat.cast_sub h1]; linarith⟩
  have hx2 : 0 ≤ x2 ∧ x2 ≤ ((b2 - a2 : ℕ) : ℝ) := ⟨by linarith, by rw [Nat.cast_sub h2]; linarith⟩
  have hx_sum : x0 + x1 + x2 = ((1000 * r - (a0 + a1 + a2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha_le]; push_cast; dsimp only [x0, x1, x2]; linarith
  let w0 := c0 * n1 * n2
  let w1 := c1 * n0 * n2
  let w2 := c2 * n0 * n1
  have hscaled : (((c0 : ℝ) / (n0 : ℝ)) * P0 + ((c1 : ℝ) / (n1 : ℝ)) * P1 + ((c2 : ℝ) / (n2 : ℝ)) * P2) *
      ((1000 * n0 * n1 * n2 : ℕ) : ℝ) =
      ((w0 * a0 + w1 * a1 + w2 * a2 : ℕ) : ℝ) + ((w0 : ℝ) * x0 + (w1 : ℝ) * x1 + (w2 : ℝ) * x2) := by
    dsimp only [w0, w1, w2, x0, x1, x2]; push_cast; field_simp [ne_of_gt hn0R, ne_of_gt hn1R, ne_of_gt hn2R]; ring
  dsimp only [res, simplexMeanMaxK3]
  rw [le_div_iff₀ hden_pos, hscaled]
  split_ifs with h_0 h_1 h_2 h_3 h_4
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_0
    have hg := greedy3_le h_0.1 h_1 hx0.1 hx0.2 hx1.1 hx1.2 hx2.1 hx2.2 hx_sum
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_0
    have hg := greedy3_le h_0.2 (by omega : w1 ≤ w2) hx0.1 hx0.2 hx2.1 hx2.2 hx1.1 hx1.2 (by rw [← hx_sum]; ring)
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_2
    have hg := greedy3_le h_2.1 h_3 hx1.1 hx1.2 hx0.1 hx0.2 hx2.1 hx2.2 (by rw [← hx_sum]; ring)
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h_2
    have hg := greedy3_le h_2.2 (by omega : w0 ≤ w2) hx1.1 hx1.2 hx2.1 hx2.2 hx0.1 hx0.2 (by rw [← hx_sum]; ring)
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h_0 h_2
    have hw02 : w0 ≤ w2 := by omega
    have hw12 : w1 ≤ w2 := by omega
    have hg := greedy3_le hw02 h_4 hx2.1 hx2.2 hx0.1 hx0.2 hx1.1 hx1.2 (by rw [← hx_sum]; ring)
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h_0 h_2
    have hw02 : w0 ≤ w2 := by omega
    have hw12 : w1 ≤ w2 := by omega
    have hg := greedy3_le hw12 (by omega : w0 ≤ w1) hx2.1 hx2.2 hx1.1 hx1.2 hx0.1 hx0.2 (by rw [← hx_sum]; ring)
    dsimp only [w0, w1, w2] at hscaled hg ⊢; push_cast at hscaled hg ⊢; linarith

end ConcreteOrbitsAndHelpers

/-! ## §5b. Concrete Signature Orbits (`sortDesc`, Rearrangement, `orbitCardGroup`, `mOff`, `enumSigs_complete`) -/

section ConcreteSignatureOrbits

/-- Insertion sort descending on `List ℕ`. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertDesc; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertDesc_perm x (sortDesc xs)).trans (List.Perm.cons x ih)

lemma insertDesc_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    rw [List.pairwise_cons] at hl
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact h
      · exact le_trans (hl.1 z hmem) h
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      have hmem := (insertDesc_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact hl.1 z hmem'

lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise x ih

lemma sortDesc_eq_of_perm {l1 l2 : List ℕ} (hp : l1.Perm l2) : sortDesc l1 = sortDesc l2 := by
  have h1 := sortDesc_pairwise l1
  have h2 := sortDesc_pairwise l2
  have hperm : (sortDesc l1).Perm (sortDesc l2) := (sortDesc_perm l1).trans (hp.trans (sortDesc_perm l2).symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) h1 h2

lemma sortDesc_eq_self_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) : sortDesc l = l :=
  (sortDesc_perm l).eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (sortDesc_pairwise l) hl

/-- **Rearrangement Inequality for `listDotNat`:**
`∑ i, a_i * b_i ≤ listDotNat (sortDesc a) (sortDesc b)` for equal-length `a, b : List ℕ`. -/
lemma listDotNat_le_sortDesc : ∀ (n : ℕ) (a b : List ℕ), a.length = n → b.length = n →
    listDotNat a b ≤ listDotNat (sortDesc a) (sortDesc b) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb
    cases a with | cons _ _ => simp at ha | nil =>
    cases b with | cons _ _ => simp at hb | nil =>
    rfl
  | succ n ih =>
    intro a b ha hb
    have hdot_fin : ∀ (m : ℕ) (x y : List ℕ) (hx : x.length = m) (hy : y.length = m),
        listDotNat x y = ∑ t : Fin m, x[t.1]'(by omega) * y[t.1]'(by omega) := by
      intro m; induction m with
      | zero =>
        intro x y hx hy
        cases x with | cons _ _ => simp at hx | nil =>
        cases y with | cons _ _ => simp at hy | nil =>
        rfl
      | succ m ihm =>
        intro x y hx hy
        cases x with | nil => simp at hx | cons x0 xr =>
        cases y with | nil => simp at hy | cons y0 yr =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
        simp only [listDotNat, Fin.sum_univ_succ]
        congr 1
        exact ihm xr yr hx hy
    -- Helper: extract element `x` at index `idx` from a list of length `n + 1`
    have hex_max : ∀ (l : List ℕ), l ≠ [] → ∃ i : Fin l.length, ∀ j : Fin l.length, l[j] ≤ l[i] := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons x xs ihx =>
        by_cases hxs : xs = []
        · subst hxs; refine ⟨⟨0, by simp⟩, fun j => by fin_cases j; exact le_rfl⟩
        · obtain ⟨i, hi⟩ := ihx hxs
          by_cases hle : xs[i] ≤ x
          · refine ⟨⟨0, by simp⟩, fun j => ?_⟩
            cases j using Fin.cases with
            | zero => exact le_rfl
            | succ k => exact le_trans (hi k) hle
          · refine ⟨⟨i.1 + 1, by simp⟩, fun j => ?_⟩
            cases j using Fin.cases with
            | zero => change x ≤ xs[i]; omega
            | succ k => exact hi k
    have ha_ne : a ≠ [] := by intro h; rw [h] at ha; simp at ha
    have hb_ne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
    obtain ⟨ia, hia⟩ := hex_max a ha_ne
    obtain ⟨ib, hib⟩ := hex_max b hb_ne
    -- Swap `b[ia]` and `b[ib]` to pair `a[ia]` with `b[ib]`!
    let ia' : Fin (n + 1) := ⟨ia.1, by omega⟩
    let ib' : Fin (n + 1) := ⟨ib.1, by omega⟩
    let aFn : Fin (n + 1) → ℕ := fun t => a[t.1]'(by omega)
    let bFn : Fin (n + 1) → ℕ := fun t => b[t.1]'(by omega)
    let bSwap : Fin (n + 1) → ℕ := bFn ∘ Equiv.swap ia' ib'
    have hswap_le : ∑ t : Fin (n + 1), aFn t * bFn t ≤ ∑ t : Fin (n + 1), aFn t * bSwap t := by
      by_cases heq : ia' = ib'
      · simp [bSwap, heq]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ia'),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ ib'⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ia'),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ ib'⟩)]
        have hrest : ∑ t ∈ (Finset.univ.erase ia').erase ib', aFn t * bFn t =
            ∑ t ∈ (Finset.univ.erase ia').erase ib', aFn t * bSwap t :=
          Finset.sum_congr rfl fun t ht => by
            have h1 : t ≠ ib' := (Finset.mem_erase.mp ht).1
            have h2 : t ≠ ia' := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp [bSwap, Equiv.swap_apply_of_ne_of_ne h2 h1]
        have h1 : aFn ib' ≤ aFn ia' := hia ⟨ib'.1, by omega⟩
        have h2 : bFn ia' ≤ bFn ib' := hib ⟨ia'.1, by omega⟩
        have hba : bSwap ia' = bFn ib' := by simp [bSwap]
        have hbb : bSwap ib' = bFn ia' := by simp [bSwap]
        rw [hrest, hba, hbb]
        have hprod : aFn ia' * bFn ia' + aFn ib' * bFn ib' ≤ aFn ia' * bFn ib' + aFn ib' * bFn ia' := by
          zify; nlinarith
        omega
    -- Peel off index `ia'` from `aFn` and `bSwap`, producing length-`n` lists `aRem` and `bRem`!
    let remIdx : Fin n → Fin (n + 1) := ia'.succAbove
    let aRem : List ℕ := List.ofFn (aFn ∘ remIdx)
    let bRem : List ℕ := List.ofFn (bSwap ∘ remIdx)
    have hpeel : ∑ t : Fin (n + 1), aFn t * bSwap t = aFn ia' * bFn ib' + listDotNat aRem bRem := by
      rw [Fin.sum_univ_succAbove _ ia']
      have hba : bSwap ia' = bFn ib' := by simp [bSwap]
      rw [hba]; congr 1
      -- Prove `listDotNat (List.ofFn f) (List.ofFn g) = ∑ k : Fin n, f k * g k`
      have hof : ∀ (m : ℕ) (f g : Fin m → ℕ), listDotNat (List.ofFn f) (List.ofFn g) = ∑ k : Fin m, f k * g k := by
        intro m; induction m with
        | zero => intro f g; simp [listDotNat]
        | succ m ihm => intro f g; rw [List.ofFn_succ, List.ofFn_succ, listDotNat, Fin.sum_univ_succ, ihm]
      exact (hof n (aFn ∘ remIdx) (bSwap ∘ remIdx)).symm
    -- Show `sortDesc a = aFn ia' :: sortDesc aRem` and `sortDesc b = bFn ib' :: sortDesc bRem`!
    have hperm_a : a.Perm (aFn ia' :: aRem) := by
      have ha_of : a = List.ofFn aFn :=
        List.ext_getElem (by simp [ha]) fun i hi1 hi2 => by simp only [List.getElem_ofFn, aFn]
      rw [ha_of]
      have hperm_fin : (List.finRange (n + 1)).Perm (ia' :: (List.finRange n).map remIdx) := by
        refine (List.perm_iff_count.mpr fun t => ?_)
        have hnd1 : (List.finRange (n + 1)).Nodup := List.nodup_finRange _
        have hnd2 : (ia' :: (List.finRange n).map remIdx).Nodup := by
          rw [List.nodup_cons]
          refine ⟨by simp [remIdx, Fin.succAbove_ne], (List.nodup_finRange n).map (Fin.succAbove_right_injective)⟩
        rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
        have hmem1 : t ∈ List.finRange (n + 1) := List.mem_finRange t
        have hmem2 : t ∈ ia' :: (List.finRange n).map remIdx := by
          by_cases ht : t = ia'
          · simp [ht]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht
            simp [remIdx]
        simp [hmem1, hmem2]
      have hmap := hperm_fin.map aFn
      have h1 : (List.finRange (n + 1)).map aFn = List.ofFn aFn := map_finRange_eq_ofFn aFn
      have h2 : (List.finRange n).map (aFn ∘ remIdx) = aRem := map_finRange_eq_ofFn (aFn ∘ remIdx)
      rw [h1, List.map_cons, List.map_map, h2] at hmap
      exact hmap
    have hperm_b : b.Perm (bFn ib' :: bRem) := by
      have hb_of : b = List.ofFn bFn :=
        List.ext_getElem (by simp [hb]) fun i hi1 hi2 => by simp only [List.getElem_ofFn, bFn]
      have hperm_sw : (List.ofFn bFn).Perm (List.ofFn bSwap) := by
        have h1 : List.ofFn bFn = (List.finRange (n + 1)).map bFn := (map_finRange_eq_ofFn bFn).symm
        have h2 : List.ofFn bSwap = ((List.finRange (n + 1)).map (Equiv.swap ia' ib')).map bFn := by
          rw [List.map_map]; exact (map_finRange_eq_ofFn bSwap).symm
        rw [h1, h2]
        refine List.Perm.map bFn ?_
        refine List.perm_iff_count.mpr fun t => ?_
        have hnd1 := List.nodup_finRange (n + 1)
        have hnd2 := (List.nodup_finRange (n + 1)).map (Equiv.swap ia' ib').injective
        rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
        have hm2 : t ∈ (List.finRange (n + 1)).map (Equiv.swap ia' ib') :=
          List.mem_map.mpr ⟨Equiv.swap ia' ib' t, List.mem_finRange _, by simp⟩
        simp [hm2]
      have hperm_fin : (List.finRange (n + 1)).Perm (ia' :: (List.finRange n).map remIdx) := by
        refine (List.perm_iff_count.mpr fun t => ?_)
        have hnd1 := List.nodup_finRange (n + 1)
        have hnd2 : (ia' :: (List.finRange n).map remIdx).Nodup := by
          rw [List.nodup_cons]
          exact ⟨by simp [remIdx, Fin.succAbove_ne], (List.nodup_finRange n).map Fin.succAbove_right_injective⟩
        rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
        have hmem2 : t ∈ ia' :: (List.finRange n).map remIdx := by
          by_cases ht : t = ia'
          · simp [ht]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht; simp [remIdx]
        simp [hmem2]
      have hmap := hperm_fin.map bSwap
      have h1 : (List.finRange (n + 1)).map bSwap = List.ofFn bSwap := map_finRange_eq_ofFn bSwap
      have h2 : (List.finRange n).map (bSwap ∘ remIdx) = bRem := map_finRange_eq_ofFn (bSwap ∘ remIdx)
      have hba : bSwap ia' = bFn ib' := by simp [bSwap]
      rw [h1, List.map_cons, hba, List.map_map, h2] at hmap
      rw [hb_of]; exact hperm_sw.trans hmap
    have hsort_a : sortDesc a = aFn ia' :: sortDesc aRem := by
      have hp := hperm_a.trans (List.Perm.cons _ (sortDesc_perm aRem).symm)
      have hpw : (aFn ia' :: sortDesc aRem).Pairwise (· ≥ ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, sortDesc_pairwise aRem⟩
        have hmem : z ∈ aRem := (sortDesc_perm aRem).subset hz
        rw [List.mem_ofFn] at hmem; obtain ⟨k, rfl⟩ := hmem
        exact hia ⟨(remIdx k).1, by omega⟩
      exact (sortDesc_eq_of_perm hp).trans (sortDesc_eq_self_of_pairwise hpw)
    have hsort_b : sortDesc b = bFn ib' :: sortDesc bRem := by
      have hp := hperm_b.trans (List.Perm.cons _ (sortDesc_perm bRem).symm)
      have hpw : (bFn ib' :: sortDesc bRem).Pairwise (· ≥ ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, sortDesc_pairwise bRem⟩
        have hmem : z ∈ bRem := (sortDesc_perm bRem).subset hz
        rw [List.mem_ofFn] at hmem; obtain ⟨k, rfl⟩ := hmem
        exact hib ⟨(Equiv.swap ia' ib' (remIdx k)).1, by omega⟩
      exact (sortDesc_eq_of_perm hp).trans (sortDesc_eq_self_of_pairwise hpw)
    rw [hdot_fin (n + 1) a b ha hb, hsort_a, hsort_b, listDotNat]
    have hih := ih aRem bRem (by simp [aRem]) (by simp [bRem])
    change ∑ t : Fin (n + 1), aFn t * bFn t ≤ _
    omega

end ConcreteSignatureOrbits

/-! ## §5c. Concrete Group/Signature Orbit Soundness (`groupOrbit_card_le`, `mOff`, `enumSigs_complete`) -/

section ConcreteOrbitBridge

/-- Cardinality of a single-group signed-permutation orbit `groupOrbit n m`:
all `x : Fin n → ℤ` with `sortDesc (List.ofFn fun i => (x i).natAbs) = m`. -/
def groupOrbit (n : ℕ) (m : List ℕ) : Finset (Fin n → ℤ) :=
  let M : ℤ := (m.foldl max 0 : ℕ)
  (Fintype.piFinset fun _ : Fin n => Finset.Icc (-M) M).filter fun x =>
    sortDesc (List.ofFn fun i : Fin n => (x i).natAbs) = m

private lemma foldl_max_ge_mem_v2 {l : List ℕ} {init x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · have hge : ∀ (xs : List ℕ) (z : ℕ), z ≤ xs.foldl max z := by
        intro xs; induction xs with
        | nil => intro z; exact le_rfl
        | cons a as iha => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left z a) (iha _)
      exact le_trans (le_max_right init x) (hge ys _)
    · exact ih hm

lemma mem_groupOrbit_iff {n : ℕ} {m : List ℕ} {x : Fin n → ℤ} :
    x ∈ groupOrbit n m ↔ sortDesc (List.ofFn fun i : Fin n => (x i).natAbs) = m := by
  unfold groupOrbit
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsort i
  have hmem : (x i).natAbs ∈ m := by
    rw [← hsort]
    exact (sortDesc_perm _).symm.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hle : (x i).natAbs ≤ m.foldl max 0 := foldl_max_ge_mem_v2 hmem
  rcases Int.natAbs_eq (x i) with h | h <;> omega

private lemma countLead_spec (v : ℕ) : ∀ l : List ℕ,
    let (c, tail) := countLead v l
    l = List.replicate c v ++ tail ∧ (∀ h t, tail = h :: t → h ≠ v) := by
  intro l; induction l with
  | nil => simp [countLead]
  | cons x xs ih =>
    unfold countLead
    by_cases hxv : x = v
    · subst hxv; simp only [beq_self_eq_true, ↓reduceIte]
      rcases ih with ⟨heq, hne⟩
      refine ⟨?_, hne⟩
      rw [List.replicate_succ, List.cons_append, ← heq]
    · have hneB : (x == v) = false := beq_false_of_ne hxv
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append]
      refine ⟨trivial, fun h t heq => by injection heq with h1; exact h1 ▸ hxv⟩

/-- Upper bound `(groupOrbit n m).card ≤ orbitCardGroup m` for any descending `m` of length `n`. -/
lemma groupOrbit_card_le : ∀ (fuel n : ℕ) (m : List ℕ),
    m.length = n → n ≤ fuel → m.Pairwise (· ≥ ·) →
    (groupOrbit n m).card ≤ orbitCardGroupAux fuel m := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m hm hn _
    have hn0 : n = 0 := by omega
    subst hn0
    cases m with
    | nil =>
      unfold orbitCardGroupAux
      calc (groupOrbit 0 []).card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card := Finset.card_le_univ _
        _ = 1 := by simp
    | cons _ _ => simp at hm
  | succ fuel ih =>
    intro n m hm hn hpw
    cases m with
    | nil =>
      have hn0 : n = 0 := by simpa using hm.symm
      subst hn0; unfold orbitCardGroupAux
      calc (groupOrbit 0 []).card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card := Finset.card_le_univ _
        _ = 1 := by simp
    | cons v rest =>
      classical
      unfold orbitCardGroupAux
      obtain ⟨hlead_eq, hlead_ne⟩ := countLead_spec v rest
      set cRest := (countLead v rest).1
      set tail := (countLead v rest).2
      set mult := cRest + 1
      have hm_eq : v :: rest = List.replicate mult v ++ tail := by
        dsimp only [mult]; rw [List.replicate_succ, List.cons_append, ← hlead_eq]
      have hlen_sum : mult + tail.length = n := by
        have := congrArg List.length hm_eq; simp only [List.length_append, List.length_replicate] at this; omega
      have htail_pw : tail.Pairwise (· ≥ ·) := by
        rw [hm_eq, List.pairwise_append] at hpw; exact hpw.2.1
      have htail_lt : ∀ u ∈ tail, u ≠ v := by
        intro u hu
        cases ht : tail with
        | nil => rw [ht] at hu; simp at hu
        | cons h t =>
          have hhv : h ≠ v := hlead_ne h t ht
          have hpw' := hpw
          rw [hm_eq, ht, List.pairwise_append] at hpw'
          have hhv_le : h ≤ v := hpw'.2.2 v (List.mem_replicate.mpr ⟨by omega, rfl⟩) h (by simp)
          rw [ht] at hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hhv
          · rw [ht, List.pairwise_cons] at htail_pw
            have huh : u ≤ h := htail_pw.1 u hu'
            omega
      -- Every `x ∈ groupOrbit n (v :: rest)` has `P x := {i | (x i).natAbs = v}` of cardinality `mult`!
      let Pof (x : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => (x i).natAbs = v
      have hP_card : ∀ x ∈ groupOrbit n (v :: rest), (Pof x).card = mult := fun x hx => by
        have hsort := mem_groupOrbit_iff.mp hx
        have hperm : (List.ofFn fun i : Fin n => (x i).natAbs).Perm (List.replicate mult v ++ tail) := by
          rw [← hm_eq, ← hsort]; exact (sortDesc_perm _).symm
        have hcnt := hperm.count_eq v
        have hcnt_rhs : (List.replicate mult v ++ tail).count v = mult := by
          rw [List.count_append, List.count_replicate_self, List.count_eq_zero.mpr (fun hm => htail_lt v hm rfl), add_zero]
        have hcnt_lhs : (List.ofFn fun i : Fin n => (x i).natAbs).count v = (Pof x).card := by
          have hof : (List.ofFn fun i : Fin n => (x i).natAbs) = (List.finRange n).map (fun i => (x i).natAbs) :=
            List.ext_getElem (by simp) fun i _ _ => by simp
          rw [hof, List.count_eq_length_filter, List.filter_map, List.length_map]
          have hnd : ((List.finRange n).filter ((· == v) ∘ fun i => (x i).natAbs)).Nodup := (List.nodup_finRange n).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext i; simp [Pof]
        omega
      -- Partition `groupOrbit n (v :: rest)` by `P ∈ powersetCard mult univ`!
      let G := groupOrbit n (v :: rest)
      have hpart : G.card = ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard mult,
          (G.filter fun x => Pof x = P).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_filter]
          exact ⟨fun hx => ⟨Pof x, hP_card x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
        · intro P1 _ P2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Bound each fiber `G_P := G.filter (fun x => Pof x = P)` by `(if v == 0 then 1 else 2^mult) * (groupOrbit (n - mult) tail).card`!
      have hfib : ∀ P ∈ (Finset.univ : Finset (Fin n)).powersetCard mult,
          (G.filter fun x => Pof x = P).card ≤
          (if v == 0 then 1 else 2 ^ mult) * (groupOrbit (n - mult) tail).card := by
        intro P hP
        have hPcard : P.card = mult := (Finset.mem_powersetCard.mp hP).2
        have hPc_card : (Finset.univ \ P).card = n - mult := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin, hPcard]
        let eqv : Fin (n - mult) ≃ (Finset.univ \ P : Finset (Fin n)) :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPc_card])).symm
        let restOf (x : Fin n → ℤ) : Fin (n - mult) → ℤ := fun k => x (eqv k).1
        let sgnOf (x : Fin n → ℤ) : Finset (Fin n) := if v == 0 then ∅ else P.filter fun i => 0 ≤ x i
        let Tset : Finset (Finset (Fin n) × (Fin (n - mult) → ℤ)) :=
          (if v == 0 then {∅} else P.powerset) ×ˢ groupOrbit (n - mult) tail
        have hTcard : Tset.card = (if v == 0 then 1 else 2 ^ mult) * (groupOrbit (n - mult) tail).card := by
          dsimp only [Tset]; rw [Finset.card_product]
          split_ifs
          · simp
          · rw [Finset.card_powerset, hPcard]
        rw [← hTcard]
        refine Finset.card_le_card_of_injOn (fun x => (sgnOf x, restOf x)) ?_ ?_
        · intro x hx
          have hxG := (Finset.mem_filter.mp hx).1
          have hxP : Pof x = P := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_coe, Finset.mem_product]
          refine ⟨?_, ?_⟩
          · dsimp only [sgnOf]; split_ifs
            · simp
            · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          · rw [mem_groupOrbit_iff]
            have hsort := mem_groupOrbit_iff.mp hxG
            have hperm_all : (List.ofFn fun i : Fin n => (x i).natAbs).Perm (List.replicate mult v ++ tail) := by
              rw [← hm_eq, ← hsort]; exact (sortDesc_perm _).symm
            -- Split `List.ofFn (|x|)` into `P` (`mult` copies of `v`) and `univ \ P` (`restOf x`)!
            have hperm_split : (List.ofFn fun i : Fin n => (x i).natAbs).Perm
                (List.replicate mult v ++ List.ofFn fun k : Fin (n - mult) => (restOf x k).natAbs) := by
              refine List.perm_iff_count.mpr fun a => ?_
              have hcnt_all : (List.ofFn fun i : Fin n => (x i).natAbs).count a =
                  (Finset.univ.filter fun i : Fin n => (x i).natAbs = a).card := by
                have hof : (List.ofFn fun i : Fin n => (x i).natAbs) = (List.finRange n).map (fun i => (x i).natAbs) :=
                  List.ext_getElem (by simp) fun i _ _ => by simp
                rw [hof, List.count_eq_length_filter, List.filter_map, List.length_map]
                have hnd := (List.nodup_finRange n).filter ((· == a) ∘ fun i => (x i).natAbs)
                rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext i; simp
              have hcnt_rest : (List.ofFn fun k : Fin (n - mult) => (restOf x k).natAbs).count a =
                  ((Finset.univ \ P).filter fun i : Fin n => (x i).natAbs = a).card := by
                have hof : (List.ofFn fun k : Fin (n - mult) => (restOf x k).natAbs) =
                    (List.finRange (n - mult)).map (fun k => (restOf x k).natAbs) :=
                  List.ext_getElem (by simp) fun i _ _ => by simp
                rw [hof, List.count_eq_length_filter, List.filter_map, List.length_map]
                have hnd := (List.nodup_finRange (n - mult)).filter ((· == a) ∘ fun k => (restOf x k).natAbs)
                rw [← List.toFinset_card_of_nodup hnd]
                refine Finset.card_bij (fun k _ => (eqv k).1) ?_ ?_ ?_
                · intro k hk
                  have hka : (x (eqv k).1).natAbs = a := by simpa [restOf] using (List.mem_toFinset.mp hk)
                  exact Finset.mem_filter.mpr ⟨(eqv k).2, hka⟩
                · intro k1 _ k2 _ heq; exact eqv.injective (Subtype.ext heq)
                · intro i hi
                  have hi1 := (Finset.mem_filter.mp hi).1
                  have hi2 := (Finset.mem_filter.mp hi).2
                  refine ⟨eqv.symm ⟨i, hi1⟩, ?_, by simp⟩
                  rw [List.mem_toFinset, List.mem_filter]
                  exact ⟨List.mem_finRange _, by simp [restOf, hi2]⟩
              rw [List.count_append, hcnt_all, hcnt_rest]
              by_cases hav : a = v
              · subst hav
                rw [List.count_replicate_self]
                have hfilP : (Finset.univ.filter fun i : Fin n => (x i).natAbs = a) = P := by rw [← hxP]
                have hfilC : ((Finset.univ \ P).filter fun i : Fin n => (x i).natAbs = a) = ∅ := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, not_and]
                  intro hnot ha; apply hnot; rw [← hxP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
                rw [hfilP, hPcard, hfilC, Finset.card_empty, add_zero]
              · have hrep0 : (List.replicate mult v).count a = 0 := by simp [List.count_replicate, Ne.symm hav]
                rw [hrep0, zero_add]
                congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                constructor
                · intro ha; refine ⟨fun hiP => hav ?_, ha⟩
                  rw [← hxP] at hiP; exact ha.symm.trans (Finset.mem_filter.mp hiP).2
                · exact fun h => h.2
            have hperm_tail : (List.ofFn fun k : Fin (n - mult) => (restOf x k).natAbs).Perm tail :=
              (List.perm_append_left_iff _).mp (hperm_split.symm.trans hperm_all)
            exact (sortDesc_eq_of_perm hperm_tail).trans (sortDesc_eq_self_of_pairwise htail_pw)
        · intro x1 hx1 x2 hx2 heq
          have h1P : Pof x1 = P := (Finset.mem_filter.mp hx1).2
          have h2P : Pof x2 = P := (Finset.mem_filter.mp hx2).2
          have hsgn : sgnOf x1 = sgnOf x2 := congrArg Prod.fst heq
          have hrest : restOf x1 = restOf x2 := congrArg Prod.snd heq
          funext i
          by_cases hiP : i ∈ P
          · have hi1 : i ∈ Pof x1 := by rwa [h1P]
            have hi2 : i ∈ Pof x2 := by rwa [h2P]
            have ha1 : (x1 i).natAbs = v := (Finset.mem_filter.mp hi1).2
            have ha2 : (x2 i).natAbs = v := (Finset.mem_filter.mp hi2).2
            by_cases hv0 : v = 0
            · omega
            · have hv0b : (v == 0) = false := beq_false_of_ne hv0
              simp only [sgnOf, hv0b, Bool.false_eq_true, ↓reduceIte] at hsgn
              have hiff : 0 ≤ x1 i ↔ 0 ≤ x2 i := by
                have := Finset.ext_iff.mp hsgn i
                simpa [hiP] using this
              rcases Int.natAbs_eq (x1 i) with h1 | h1 <;> rcases Int.natAbs_eq (x2 i) with h2 | h2 <;> omega
          · have hiC : i ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiP⟩
            have hk := congrFun hrest (eqv.symm ⟨i, hiC⟩)
            dsimp only [restOf] at hk
            have heqv : (eqv (eqv.symm ⟨i, hiC⟩)).1 = i := by simp
            rwa [heqv] at hk
      -- Combine fiber bounds and apply IH!
      have hih := ih (n - mult) tail (by omega) (by omega) htail_pw
      have hrem_eq : rest.length + 1 = n := by simpa using hm
      rw [hrem_eq]
      calc G.card = ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard mult, (G.filter fun x => Pof x = P).card := hpart
        _ ≤ ∑ _P ∈ (Finset.univ : Finset (Fin n)).powersetCard mult,
              (if v == 0 then 1 else 2 ^ mult) * (groupOrbit (n - mult) tail).card := Finset.sum_le_sum hfib
        _ = Nat.choose n mult * ((if v == 0 then 1 else 2 ^ mult) * (groupOrbit (n - mult) tail).card) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (Nat.choose n mult * (if v == 0 then 1 else 2 ^ mult)) * (groupOrbit (n - mult) tail).card := by ring
        _ ≤ (Nat.choose n mult * (if v == 0 then 1 else 2 ^ mult)) * orbitCardGroupAux fuel tail :=
              Nat.mul_le_mul_left _ hih

end ConcreteOrbitBridge

/-! ## §6. Complete Signature-Orbit Construction, `mOff`, `dpMax` & `enumSigs_complete` -/

section SigOrbitAndEnum

lemma groupRunsAux_spec : ∀ (xs : List ℕ) (acc : List (ℕ × ℕ)),
    (∀ p ∈ acc, 0 < p.2) →
    let res := groupRunsAux xs acc
    (∀ p ∈ res, 0 < p.2) ∧
    res.flatMap (fun p => List.replicate p.2 p.1) =
      acc.reverse.flatMap (fun p => List.replicate p.2 p.1) ++ xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc hpos; simp only [groupRunsAux, List.append_nil]
    exact ⟨fun p hp => hpos p (List.mem_reverse.mp hp), trivial⟩
  | cons x xs ih =>
    intro acc hpos
    cases acc with
    | nil =>
      unfold groupRunsAux
      have h := ih [(x, 1)] (by simp)
      simpa using h
    | cons hd rest =>
      rcases hd with ⟨v, c⟩
      unfold groupRunsAux
      by_cases hxv : x = v
      · subst hxv; simp only [beq_self_eq_true, ↓reduceIte]
        have hpos' : ∀ p ∈ (x, c + 1) :: rest, 0 < p.2 := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · exact hpos p (by simp [hp'])
        obtain ⟨h1, h2⟩ := ih ((x, c + 1) :: rest) hpos'
        refine ⟨h1, ?_⟩
        rw [h2]
        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.replicate_succ', List.append_assoc, List.singleton_append]
      · have hneB : (x == v) = false := beq_false_of_ne hxv
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        have hpos' : ∀ p ∈ (x, 1) :: (v, c) :: rest, 0 < p.2 := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · exact hpos p hp'
        obtain ⟨h1, h2⟩ := ih ((x, 1) :: (v, c) :: rest) hpos'
        refine ⟨h1, ?_⟩
        rw [h2]
        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.replicate_one, List.append_assoc, List.singleton_append]

lemma groupRuns_spec (sw : List ℕ) :
    let runs := groupRuns sw
    (∀ p ∈ runs, 0 < p.2) ∧
    runs.flatMap (fun p => List.replicate p.2 p.1) = sw ∧
    (runs.map Prod.snd).sum = sw.length := by
  obtain ⟨h1, h2⟩ := groupRunsAux_spec sw [] (by simp)
  simp only [List.reverse_nil, List.flatMap_nil, List.nil_append] at h2
  refine ⟨h1, h2, ?_⟩
  have hlen := congrArg List.length h2
  have hfm : ∀ l : List (ℕ × ℕ), (l.flatMap fun p => List.replicate p.2 p.1).length = (l.map Prod.snd).sum := by
    intro l; induction l with
    | nil => simp
    | cons p ps ih => simp [ih]
  rw [hfm] at hlen; exact hlen

/-- Starting offset of group `g` in the flat coordinate space `Fin j`. -/
def grpStart (runs : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  ((runs.take g).map Prod.snd).sum

lemma grpStart_zero (runs : List (ℕ × ℕ)) : grpStart runs 0 = 0 := by simp [grpStart]

lemma grpStart_succ {runs : List (ℕ × ℕ)} {g : ℕ} (hg : g < runs.length) :
    grpStart runs (g + 1) = grpStart runs g + runs[g].2 := by
  unfold grpStart
  rw [List.take_add_one, List.getElem?_eq_getElem hg, Option.toList_some, List.map_append, List.sum_append]
  simp

lemma grpStart_mono (runs : List (ℕ × ℕ)) {g1 g2 : ℕ} (h : g1 ≤ g2) :
    grpStart runs g1 ≤ grpStart runs g2 := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hlt : m < runs.length
    · rw [grpStart_succ hlt]; omega
    · unfold grpStart at ih ⊢
      have h1 : runs.take (m + 1) = runs := List.take_of_length_le (by omega)
      have h2 : runs.take m = runs := List.take_of_length_le (by omega)
      rw [h1]
      rw [h2] at ih
      exact ih

lemma grpStart_end (runs : List (ℕ × ℕ)) : grpStart runs runs.length = (runs.map Prod.snd).sum := by
  simp [grpStart]

/-- Locate the unique group index `g < runs.length` containing coordinate `i < (runs.map Prod.snd).sum`. -/
def grpOfAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, g => g
  | (_, n) :: rest, i, g => if i < n then g else grpOfAux rest (i - n) (g + 1)

lemma grpOfAux_spec : ∀ (runs : List (ℕ × ℕ)) (i g : ℕ),
    i < (runs.map Prod.snd).sum →
    let idx := grpOfAux runs i g
    ∃ hlt : idx - g < runs.length,
      g ≤ idx ∧ idx < g + runs.length ∧
      grpStart runs (idx - g) ≤ i ∧ i < grpStart runs (idx - g) + (runs[idx - g]'hlt).2 := by
  intro runs
  induction runs with
  | nil => intro i _ hi; simp at hi
  | cons p rest ih =>
    rcases p with ⟨s0, n0⟩
    intro i g hi
    simp only [List.map_cons, List.sum_cons] at hi
    dsimp only
    unfold grpOfAux
    split_ifs with hlt
    · refine ⟨by simp, le_rfl, by simp, by simp [grpStart], by simp [grpStart, hlt]⟩
    · set idx := grpOfAux rest (i - n0) (g + 1)
      obtain ⟨hlt', h1, h2, h3, h4⟩ := ih (i - n0) (g + 1) (by omega)
      change g + 1 ≤ idx at h1
      change idx < g + 1 + rest.length at h2
      change grpStart rest (idx - (g + 1)) ≤ i - n0 at h3
      change i - n0 < grpStart rest (idx - (g + 1)) + (rest[idx - (g + 1)]'hlt').2 at h4
      have hsub : idx - g = (idx - (g + 1)) + 1 := by omega
      have hgs : grpStart ((s0, n0) :: rest) (idx - g) = n0 + grpStart rest (idx - (g + 1)) := by
        rw [hsub]; unfold grpStart; simp
      refine ⟨by simp; omega, by omega, by simp; omega, by rw [hgs]; omega, ?_⟩
      rw [hgs]
      have hget : (((s0, n0) :: rest)[idx - g]'(by simp; omega)).2 = (rest[idx - (g + 1)]'hlt').2 := by
        simp [hsub]
      rw [hget]; omega

/-- Entry `i` of `runs.flatMap (fun p => List.replicate p.2 p.1)` equals `runs[g].1` for `grpStart g ≤ i < grpStart g + runs[g].2`. -/
lemma flatMap_replicate_getElem : ∀ (runs : List (ℕ × ℕ)) (g : ℕ) (hg : g < runs.length) (t : ℕ) (ht : t < runs[g].2),
    (runs.flatMap fun p => List.replicate p.2 p.1)[grpStart runs g + t]'(by
      have hlen : (runs.flatMap fun p => List.replicate p.2 p.1).length = (runs.map Prod.snd).sum := by
        clear hg ht; induction runs with | nil => simp | cons p ps ih => simp [ih]
      have hle : grpStart runs (g + 1) ≤ grpStart runs runs.length := grpStart_mono runs (by omega)
      rw [grpStart_succ hg, grpStart_end] at hle; omega) = runs[g].1 := by
  intro runs
  induction runs with
  | nil => intro g hg; simp at hg
  | cons p rest ih =>
    rcases p with ⟨s0, n0⟩
    intro g hg t ht
    cases g with
    | zero =>
      simp only [List.flatMap_cons, grpStart_zero, zero_add]
      rw [List.getElem_append_left (by simpa using ht)]
      simp
    | succ g' =>
      have hg' : g' < rest.length := by simpa using hg
      have hgs : grpStart ((s0, n0) :: rest) (g' + 1) = n0 + grpStart rest g' := by
        unfold grpStart; simp
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by simp only [List.length_replicate, hgs]; omega)]
      have hsub : grpStart ((s0, n0) :: rest) (g' + 1) + t - (List.replicate n0 s0).length = grpStart rest g' + t := by
        simp only [List.length_replicate, hgs]; omega
      simp_rw [hsub]
      exact ih g' hg' t (by simpa using ht)

/-- Construct the group assignment `grpOf : Fin j → Fin runs.length` from `runs`. -/
def grpOfRunsRaw {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j) (i : Fin j) : Fin runs.length :=
  ⟨grpOfAux runs i.1 0, by
    obtain ⟨hlt, _, h2, _, _⟩ := grpOfAux_spec runs i.1 0 (by omega)
    omega⟩

lemma grpOfRunsRaw_iff {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j)
    (i : Fin j) (g : Fin runs.length) :
    grpOfRunsRaw runs hsum i = g ↔ grpStart runs g.1 ≤ i.1 ∧ i.1 < grpStart runs g.1 + runs[g.1].2 := by
  obtain ⟨hlt, _, h2, hlo_k, hhi_k⟩ := grpOfAux_spec runs i.1 0 (by omega)
  dsimp only [grpOfRunsRaw]
  constructor
  · intro heq
    have hv : grpOfAux runs i.1 0 = g.1 := congrArg Fin.val heq
    simp only [Nat.sub_zero] at hlo_k hhi_k
    have h1 : grpStart runs g.1 ≤ i.1 := by rwa [← hv]
    have h2' : i.1 < grpStart runs g.1 + runs[g.1].2 := by
      simp only [hv] at hhi_k; exact hhi_k
    exact ⟨h1, h2'⟩
  · rintro ⟨hlo, hhi⟩
    set k := grpOfAux runs i.1 0
    have hk_lt : k < runs.length := by omega
    have hk_lo : grpStart runs k ≤ i.1 := by simpa [k] using hlo_k
    have hk_hi : i.1 < grpStart runs k + runs[k].2 := by simpa [k] using hhi_k
    apply Fin.ext
    change k = g.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 := grpStart_mono runs (show k + 1 ≤ g.1 by omega)
      rw [grpStart_succ hk_lt] at h1; omega
    · have h1 := grpStart_mono runs (show g.1 + 1 ≤ k by omega)
      rw [grpStart_succ g.2] at h1; omega

lemma grpOfRunsRaw_card {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j) (g : Fin runs.length) :
    (Finset.univ.filter fun i : Fin j => grpOfRunsRaw runs hsum i = g).card = runs[g.1].2 := by
  have hle : grpStart runs g.1 + runs[g.1].2 ≤ j := by
    have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
    rw [grpStart_succ g.2, grpStart_end, hsum] at this; exact this
  have hbij : (Finset.univ.filter fun i : Fin j => grpOfRunsRaw runs hsum i = g).card =
      (Finset.univ : Finset (Fin runs[g.1].2)).card :=
    Finset.card_bij (fun i hi =>
        (⟨i.1 - grpStart runs g.1, by
          have h := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2; omega⟩ : Fin runs[g.1].2))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha' := (grpOfRunsRaw_iff runs hsum a g).mp (Finset.mem_filter.mp ha).2
        have hb' := (grpOfRunsRaw_iff runs hsum b g).mp (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun t _ => ⟨⟨grpStart runs g.1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (grpOfRunsRaw_iff runs hsum _ g).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
  simpa using hbij

/-- Extract the coordinates of `c : Fin j → ℤ` in group `g`. -/
def grpSliceRaw {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j)
    (c : Fin j → ℤ) (g : Fin runs.length) : Fin runs[g.1].2 → ℤ :=
  fun t => c ⟨grpStart runs g.1 + t.1, by
    have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
    rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩

/-- Signature `List (List ℕ)` of `c : Fin j → ℤ`: per-group descending sorted `|c_i|`. -/
def sigOfVecRaw {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j) (c : Fin j → ℤ) :
    List (List ℕ) :=
  List.ofFn fun g : Fin runs.length => sortDesc (List.ofFn fun t => (grpSliceRaw runs hsum c g t).natAbs)

/-- Concrete finite signature orbit `sigOrbitRaw runs hsum sig : Finset (Fin j → ℤ)`. -/
def sigOrbitRaw {j : ℕ} (runs : List (ℕ × ℕ)) (hsum : (runs.map Prod.snd).sum = j)
    (sig : List (List ℕ)) : Finset (Fin j → ℤ) :=
  let M : ℤ := (sig.flatten.foldl max 0 : ℕ)
  (Fintype.piFinset fun _ : Fin j => Finset.Icc (-M) M).filter fun c =>
    sigOfVecRaw runs hsum c = sig

lemma mem_sigOrbitRaw_iff {j : ℕ} {runs : List (ℕ × ℕ)} {hsum : (runs.map Prod.snd).sum = j}
    {sig : List (List ℕ)} {c : Fin j → ℤ} :
    c ∈ sigOrbitRaw runs hsum sig ↔ sigOfVecRaw runs hsum c = sig := by
  unfold sigOrbitRaw
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsig i
  let g := grpOfRunsRaw runs hsum i
  have hg := (grpOfRunsRaw_iff runs hsum i g).mp rfl
  let t : Fin runs[g.1].2 := ⟨i.1 - grpStart runs g.1, by omega⟩
  have hi_eq : c i = grpSliceRaw runs hsum c g t := by
    dsimp only [grpSliceRaw, t]; congr 1; exact Fin.ext (by dsimp; omega)
  have hmem_g : (c i).natAbs ∈ sortDesc (List.ofFn fun k => (grpSliceRaw runs hsum c g k).natAbs) := by
    rw [hi_eq]; exact (sortDesc_perm _).symm.subset (List.mem_ofFn.mpr ⟨t, rfl⟩)
  have hmem_sig : sortDesc (List.ofFn fun k => (grpSliceRaw runs hsum c g k).natAbs) ∈ sig := by
    rw [← hsig]; exact List.mem_ofFn.mpr ⟨g, rfl⟩
  have hmem_flat : (c i).natAbs ∈ sig.flatten := List.mem_flatten.mpr ⟨_, hmem_sig, hmem_g⟩
  have hle : (c i).natAbs ≤ sig.flatten.foldl max 0 := foldl_max_ge_mem_v2 hmem_flat
  rcases Int.natAbs_eq (c i) with h | h <;> omega

lemma sigOrbitRaw_flip {j : ℕ} {runs : List (ℕ × ℕ)} {hsum : (runs.map Prod.snd).sum = j}
    {sig : List (List ℕ)} (i : Fin j) {c : Fin j → ℤ} (hc : c ∈ sigOrbitRaw runs hsum sig) :
    Function.update c i (-c i) ∈ sigOrbitRaw runs hsum sig := by
  rw [mem_sigOrbitRaw_iff] at hc ⊢
  rw [← hc]; unfold sigOfVecRaw
  congr 1; funext g; congr 1; congr 1; funext t
  dsimp only [grpSliceRaw]
  set idx : Fin j := ⟨grpStart runs g.1 + t.1, by
    have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
    rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩
  by_cases h : idx = i
  · rw [h, Function.update_self, Int.natAbs_neg]
  · rw [Function.update_of_ne h]

lemma sigOrbitRaw_swap {j : ℕ} {runs : List (ℕ × ℕ)} {hsum : (runs.map Prod.snd).sum = j}
    {sig : List (List ℕ)} {i k : Fin j} (hik : grpOfRunsRaw runs hsum i = grpOfRunsRaw runs hsum k)
    {c : Fin j → ℤ} (hc : c ∈ sigOrbitRaw runs hsum sig) :
    (c ∘ Equiv.swap i k) ∈ sigOrbitRaw runs hsum sig := by
  rw [mem_sigOrbitRaw_iff] at hc ⊢
  rw [← hc]; unfold sigOfVecRaw
  congr 1; funext g
  by_cases hgi : g = grpOfRunsRaw runs hsum i
  · -- Within group `g`, `Equiv.swap i k` induces a permutation of `Fin runs[g.1].2`!
    have hi_in := (grpOfRunsRaw_iff runs hsum i g).mp hgi.symm
    have hk_in := (grpOfRunsRaw_iff runs hsum k g).mp (hik.symm.trans hgi.symm)
    let ti : Fin runs[g.1].2 := ⟨i.1 - grpStart runs g.1, by omega⟩
    let tk : Fin runs[g.1].2 := ⟨k.1 - grpStart runs g.1, by omega⟩
    refine sortDesc_eq_of_perm ?_
    have hfn : (fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum (c ∘ Equiv.swap i k) g t).natAbs) =
        (fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g (Equiv.swap ti tk t)).natAbs) := by
      funext t; dsimp only [grpSliceRaw, Function.comp_apply]
      set idx : Fin j := ⟨grpStart runs g.1 + t.1, by
        have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
        rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩
      have hidx_eq : Equiv.swap i k idx = ⟨grpStart runs g.1 + (Equiv.swap ti tk t).1, by
          have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
          rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ := by
        by_cases h1 : t = ti
        · subst h1
          have hi_eq : idx = i := Fin.ext (by dsimp [idx, ti]; omega)
          apply Fin.ext; simp only [hi_eq, Equiv.swap_apply_left]; dsimp [tk]; omega
        · by_cases h2 : t = tk
          · subst h2
            have hk_eq : idx = k := Fin.ext (by dsimp [idx, tk]; omega)
            apply Fin.ext; simp only [hk_eq, Equiv.swap_apply_right]; dsimp [ti]; omega
          · have hni : idx ≠ i := fun h => h1 (Fin.ext (by have := congrArg Fin.val h; dsimp [idx, ti] at this ⊢; omega))
            have hnk : idx ≠ k := fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp [idx, tk] at this ⊢; omega))
            apply Fin.ext; simp only [Equiv.swap_apply_of_ne_of_ne hni hnk, Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl
      rw [hidx_eq]
    rw [hfn]
    -- `List.ofFn (f ∘ σ)` is a permutation of `List.ofFn f`!
    let f := fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs
    have h1 : List.ofFn (f ∘ Equiv.swap ti tk) = ((List.finRange runs[g.1].2).map (Equiv.swap ti tk)).map f := by
      apply List.ext_getElem (by simp); intro a _ _; simp [f]
    have h2 : List.ofFn f = (List.finRange runs[g.1].2).map f := by
      apply List.ext_getElem (by simp); intro a _ _; simp [f]
    change (List.ofFn (f ∘ Equiv.swap ti tk)).Perm (List.ofFn f)
    rw [h1, h2]
    refine List.Perm.map f (List.perm_iff_count.mpr fun t => ?_)
    have hnd1 := (List.nodup_finRange runs[g.1].2).map (Equiv.swap ti tk).injective
    have hnd2 := List.nodup_finRange runs[g.1].2
    rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
    have hm : t ∈ (List.finRange runs[g.1].2).map (Equiv.swap ti tk) :=
      List.mem_map.mpr ⟨Equiv.swap ti tk t, List.mem_finRange _, by simp⟩
    simp [hm]
  · -- Outside group `g`, `Equiv.swap i k` is the identity!
    congr 1; congr 1; funext t; dsimp only [grpSliceRaw, Function.comp_apply]
    set idx : Fin j := ⟨grpStart runs g.1 + t.1, by
      have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
      rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩
    have hidx_g : grpOfRunsRaw runs hsum idx = g := (grpOfRunsRaw_iff runs hsum idx g).mpr ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
    have hni : idx ≠ i := fun h => hgi (hidx_g.symm.trans (h ▸ rfl))
    have hnk : idx ≠ k := fun h => hgi (hidx_g.symm.trans (h ▸ hik.symm))
    rw [Equiv.swap_apply_of_ne_of_ne hni hnk]

end SigOrbitAndEnum

/-! ## §6b. `sigOrbitRaw` Card, `cg`/`qg`, `mOff`, `dpMax`, and `enumSigs_complete` -/

section SigOrbitProps

/-- Cardinality bound `(sigOrbitRaw runs hsum sig).card ≤ (sig.map orbitCardGroup).prod`. -/
lemma sigOrbitRaw_card_le {j : ℕ} {runs : List (ℕ × ℕ)} {hsum : (runs.map Prod.snd).sum = j}
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    (hmg : ∀ g : Fin runs.length, (sig[g.1]'(by omega)).length = runs[g.1].2 ∧ (sig[g.1]'(by omega)).Pairwise (· ≥ ·)) :
    (sigOrbitRaw runs hsum sig).card ≤ (sig.map orbitCardGroup).prod := by
  classical
  let T : Finset (∀ g : Fin runs.length, Fin runs[g.1].2 → ℤ) :=
    Fintype.piFinset fun g : Fin runs.length => groupOrbit runs[g.1].2 (sig[g.1]'(by omega))
  have hT_card : T.card = ∏ g : Fin runs.length, (groupOrbit runs[g.1].2 (sig[g.1]'(by omega))).card :=
    Fintype.card_piFinset _
  have hle_T : (sigOrbitRaw runs hsum sig).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun c g => grpSliceRaw runs hsum c g) ?_ ?_
    · intro c hc
      have hsig := mem_sigOrbitRaw_iff.mp hc
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro g
      rw [mem_groupOrbit_iff]
      have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) hsig
      simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by omega : g.1 < sig.length)] at hget
      exact Option.some.inj hget
    · intro c1 _ c2 _ heq
      funext i
      let g := grpOfRunsRaw runs hsum i
      have hg := (grpOfRunsRaw_iff runs hsum i g).mp rfl
      let t : Fin runs[g.1].2 := ⟨i.1 - grpStart runs g.1, by omega⟩
      have h1 := congrFun (congrFun heq g) t
      dsimp only [grpSliceRaw, t] at h1
      have hi : (⟨grpStart runs g.1 + (i.1 - grpStart runs g.1), by omega⟩ : Fin j) = i :=
        Fin.ext (by dsimp; omega)
      simpa [hi] using h1
  have hprod_le : ∏ g : Fin runs.length, (groupOrbit runs[g.1].2 (sig[g.1]'(by omega))).card ≤
      ∏ g : Fin runs.length, orbitCardGroup (sig[g.1]'(by omega)) :=
    Finset.prod_le_prod fun g _ => by
      have hg := hmg g
      unfold orbitCardGroup
      exact groupOrbit_card_le _ _ _ hg.1 (by omega) hg.2
  have hprod_eq : ∏ g : Fin runs.length, orbitCardGroup (sig[g.1]'(by omega)) = (sig.map orbitCardGroup).prod := by
    have h1 : sig.map orbitCardGroup = List.ofFn fun g : Fin runs.length => orbitCardGroup (sig[g.1]'(by omega)) :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
    rw [h1, List.prod_ofFn]
  exact le_trans hle_T (hT_card ▸ hprod_eq ▸ hprod_le)

/-- Sum of `f (c i).natAbs` over `G g` equals `(sig[g].map f).sum`. -/
lemma sigOrbitRaw_grp_sum {j : ℕ} {runs : List (ℕ × ℕ)} {hsum : (runs.map Prod.snd).sum = j}
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    {c : Fin j → ℤ} (hc : c ∈ sigOrbitRaw runs hsum sig) (g : Fin runs.length) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRunsRaw runs hsum i = g), f (c i).natAbs =
      ((sig[g.1]'(by omega)).map f).sum := by
  have hsig := mem_sigOrbitRaw_iff.mp hc
  have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) hsig
  simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
  rw [List.getElem?_eq_getElem (by omega : g.1 < sig.length)] at hget
  have hsort : sortDesc (List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs) = sig[g.1]'(by omega) :=
    Option.some.inj hget
  have hle : grpStart runs g.1 + runs[g.1].2 ≤ j := by
    have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
    rw [grpStart_succ g.2, grpStart_end, hsum] at this; exact this
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRunsRaw runs hsum i = g), f (c i).natAbs =
      ∑ t : Fin runs[g.1].2, f (grpSliceRaw runs hsum c g t).natAbs := by
    refine Finset.sum_bij (fun i hi =>
        (⟨i.1 - grpStart runs g.1, by
          have h := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2; omega⟩ : Fin runs[g.1].2))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha' := (grpOfRunsRaw_iff runs hsum a g).mp (Finset.mem_filter.mp ha).2
        have hb' := (grpOfRunsRaw_iff runs hsum b g).mp (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun t _ => ⟨⟨grpStart runs g.1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (grpOfRunsRaw_iff runs hsum _ g).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have h := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2
        have hi_eq : (⟨grpStart runs g.1 + (i.1 - grpStart runs g.1), by omega⟩ : Fin j) = i := Fin.ext (by dsimp; omega)
        simp only [grpSliceRaw, hi_eq])
  rw [hbij, ← List.sum_ofFn]
  have hmap : (List.ofFn fun t : Fin runs[g.1].2 => f (grpSliceRaw runs hsum c g t).natAbs) =
      (List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs).map f := by
    apply List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hmap, ← hsort]
  exact ((sortDesc_perm _).map f).sum_eq.symm

/-- Helper: `minNonzeroDesc` lower-bounds every nonzero element of a descending list. -/
lemma minNonzeroDesc_le : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, x ≠ 0 → 0 < minNonzeroDesc l ∧ minNonzeroDesc l ≤ x) := by
  intro l; induction l with
  | nil => intro _ x hx; simp at hx
  | cons a rest ih =>
    intro hpw x hx hxz
    rw [List.pairwise_cons] at hpw
    unfold minNonzeroDesc
    by_cases ha0 : a = 0
    · subst ha0
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hxz
      · have hle := hpw.1 x hmem; omega
    · have ha0b : (a == 0) = false := beq_false_of_ne ha0
      simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hr0
      · simp only [beq_iff_eq] at hr0
        rcases List.mem_cons.mp hx with rfl | hmem
        · omega
        · have h := ih hpw.2 x hmem hxz; omega
      · simp only [beq_iff_eq] at hr0
        have hr_pos : 0 < minNonzeroDesc rest := by omega
        rcases List.mem_cons.mp hx with rfl | hmem
        · -- Need `minNonzeroDesc rest ≤ a`!
          have hmem_r : minNonzeroDesc rest ∈ rest := by
            clear ih hpw x hx hxz ha0 ha0b hr0
            induction rest with
            | nil => simp [minNonzeroDesc] at hr_pos
            | cons y ys ihy =>
              unfold minNonzeroDesc at hr_pos ⊢
              by_cases hy0 : y = 0
              · subst hy0; simp at hr_pos
              · have hy0b : (y == 0) = false := beq_false_of_ne hy0
                simp only [hy0b, Bool.false_eq_true, ↓reduceIte] at hr_pos ⊢
                split_ifs with hys
                · simp
                · exact List.mem_cons_of_mem y (ihy (by simp only [beq_iff_eq] at hys; omega))
          exact ⟨hr_pos, hpw.1 _ hmem_r⟩
        · exact ih hpw.2 x hmem hxz

/-- Helper: `minGapDesc` lower-bounds `|x - y|` for any two distinct elements `x, y` of a descending list. -/
lemma minGapDesc_le : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
    ∀ x ∈ l, ∀ y ∈ l, y < x → 0 < minGapDesc l ∧ minGapDesc l ≤ x - y := by
  intro l; induction l with
  | nil => intro _ x hx; simp at hx
  | cons a rest ih =>
    intro hpw x hx y hy hyx
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx hy; omega
    | cons b bs =>
      rw [List.pairwise_cons] at hpw
      have hba : b ≤ a := hpw.1 b (by simp)
      have hpw_b := hpw.2
      unfold minGapDesc
      by_cases hlt : b < a
      · simp only [hlt, ↓reduceIte]
        have hgap_pos : 0 < (if minGapDesc (b :: bs) == 0 then a - b else min (a - b) (minGapDesc (b :: bs))) := by
          split_ifs with h0
          · omega
          · simp only [beq_iff_eq] at h0; omega
        refine ⟨hgap_pos, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · rcases List.mem_cons.mp hy with rfl | hym
          · omega
          · have hyb : y ≤ b := by
              rcases List.mem_cons.mp hym with rfl | hybs
              · exact le_rfl
              · exact (List.pairwise_cons.mp hpw_b).1 y hybs
            split_ifs
            · omega
            · exact le_trans (min_le_left _ _) (by omega)
        · rcases List.mem_cons.mp hy with rfl | hym
          · have hxy : x ≤ y := hpw.1 x hxm; omega
          · have hrec := ih hpw_b x hxm y hym hyx
            split_ifs with h0
            · simp only [beq_iff_eq] at h0; omega
            · exact le_trans (min_le_right _ _) hrec.2
      · simp only [hlt, ↓reduceIte]
        have hab : a = b := by omega
        subst hab
        have hx' : x ∈ a :: bs := by rcases List.mem_cons.mp hx with rfl | h; exact List.mem_cons_self; exact h
        have hy' : y ∈ a :: bs := by rcases List.mem_cons.mp hy with rfl | h; exact List.mem_cons_self; exact h
        exact ih hpw_b x hx' y hy' hyx

/-- `computeDMin` is monotone decreasing and lower-bounds every group's nonzero & gap terms. -/
private lemma computeDMin_le_cur : ∀ (rs : List (ℕ × ℕ)) (ms : List (List ℕ)) (cur : ℕ),
    computeDMin rs ms cur ≤ cur := by
  intro rs; induction rs with
  | nil => intro ms cur; simp [computeDMin]
  | cons p rs ih =>
    intro ms cur
    cases ms with
    | nil => simp [computeDMin]
    | cons m ms =>
      unfold computeDMin
      refine le_trans (ih ms _) ?_
      split_ifs <;> omega

private lemma computeDMin_le_grp : ∀ (rs : List (ℕ × ℕ)) (ms : List (List ℕ)) (cur g : ℕ)
    (hg1 : g < rs.length) (hg2 : g < ms.length),
    let s_g := rs[g].1
    let m_g := ms[g]
    (minNonzeroDesc m_g > 0 → computeDMin rs ms cur ≤ 2 * s_g * (minNonzeroDesc m_g) * (minNonzeroDesc m_g)) ∧
    (minGapDesc m_g > 0 → computeDMin rs ms cur ≤ s_g * (minGapDesc m_g) * (minGapDesc m_g)) := by
  intro rs; induction rs with
  | nil => intro ms cur g hg1; simp at hg1
  | cons p rs ih =>
    rcases p with ⟨s0, n0⟩
    intro ms cur g hg1 hg2
    cases ms with
    | nil => simp at hg2
    | cons m0 ms =>
      cases g with
      | zero =>
        unfold computeDMin
        constructor
        · intro hnz
          refine le_trans (computeDMin_le_cur rs ms _) ?_
          simp only [List.getElem_cons_zero] at hnz ⊢
          split_ifs <;> omega
        · intro hgap
          refine le_trans (computeDMin_le_cur rs ms _) ?_
          simp only [List.getElem_cons_zero] at hgap ⊢
          split_ifs <;> omega
      | succ g' =>
        unfold computeDMin
        simpa using ih ms _ g' (by simpa using hg1) (by simpa using hg2)

/-- **Closed-Form Off-Diagonal Bound (`sigOrbitRaw_mOff_le`):**
For any `c1, c2 ∈ sigOrbitRaw runs hsum sig` with `c2 ≠ c1` and `c2 ≠ -c1`,
`|∑ i, s_i * c1_i * c2_i| ≤ computeMOff runs sig ss`! -/
lemma sigOrbitRaw_mOff_le {j ss : ℕ} {s : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    {hsum : (runs.map Prod.snd).sum = j}
    (hs_grp : ∀ i : Fin j, s i = (runs[(grpOfRunsRaw runs hsum i).1]).1)
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    (hpw : ∀ g : Fin runs.length, (sig[g.1]'(by omega)).Pairwise (· ≥ ·))
    (hss : ∀ c ∈ sigOrbitRaw runs hsum sig, ∑ i : Fin j, s i * (c i).natAbs ^ 2 = ss)
    {c1 c2 : Fin j → ℤ} (hc1 : c1 ∈ sigOrbitRaw runs hsum sig) (hc2 : c2 ∈ sigOrbitRaw runs hsum sig)
    (hne1 : c2 ≠ c1) (hne2 : c2 ≠ -c1) :
    |∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (computeMOff runs sig ss : ℝ) := by
  classical
  have hstep : ∀ x y : Fin j → ℤ, x ∈ sigOrbitRaw runs hsum sig → y ∈ sigOrbitRaw runs hsum sig → x ≠ y →
      2 * computeDMin runs sig ss ≤ ∑ i : Fin j, s i * (x i - y i).natAbs ^ 2 := by
    intro x y hx hy hne
    -- Pick a coordinate `i0` where `x i0 ≠ y i0`, and let `g = grpOfRunsRaw i0`!
    have hex : ∃ i0 : Fin j, x i0 ≠ y i0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    let g := grpOfRunsRaw runs hsum i0
    let Gg := Finset.univ.filter fun i : Fin j => grpOfRunsRaw runs hsum i = g
    have hsub_sum : ∑ i ∈ Gg, s i * (x i - y i).natAbs ^ 2 ≤ ∑ i : Fin j, s i * (x i - y i).natAbs ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    refine le_trans ?_ hsub_sum
    have hsg : ∀ i ∈ Gg, s i = runs[g.1].1 := fun i hi => by
      have hg := (Finset.mem_filter.mp hi).2
      simp only [hs_grp i, hg]
    have hmem_mg : ∀ (z : Fin j → ℤ), z ∈ sigOrbitRaw runs hsum sig → ∀ i ∈ Gg, (z i).natAbs ∈ sig[g.1]'(by omega) := by
      intro z hz i hi
      have hsig := mem_sigOrbitRaw_iff.mp hz
      have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) hsig
      simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by omega : g.1 < sig.length)] at hget
      have hsort := Option.some.inj hget
      have hig := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2
      let t : Fin runs[g.1].2 := ⟨i.1 - grpStart runs g.1, by omega⟩
      have hi_eq : z i = grpSliceRaw runs hsum z g t := by
        dsimp only [grpSliceRaw, t]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hsort, hi_eq]
      exact (sortDesc_perm _).symm.subset (List.mem_ofFn.mpr ⟨t, rfl⟩)
    obtain ⟨hd_nz, hd_gap⟩ := computeDMin_le_grp runs sig ss g.1 g.2 (by omega)
    by_cases habs_eq : ∀ i ∈ Gg, (x i).natAbs = (y i).natAbs
    · -- Same magnitudes on `Gg`, so `x i0 = -y i0 ≠ 0`, giving `(x i0 - y i0)^2 = 4 * |x i0|^2`!
      have hi0_mem : i0 ∈ Gg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hax : (x i0).natAbs = (y i0).natAbs := habs_eq i0 hi0_mem
      have hnz_x : (x i0).natAbs ≠ 0 := by intro h0; have : x i0 = 0 := Int.natAbs_eq_zero.mp h0; have : y i0 = 0 := Int.natAbs_eq_zero.mp (by omega); exact hi0 (by omega)
      have hdiff : (x i0 - y i0).natAbs = 2 * (x i0).natAbs := by
        rcases Int.natAbs_eq (x i0) with h1 | h1 <;> rcases Int.natAbs_eq (y i0) with h2 | h2 <;> omega
      have hmin_nz := minNonzeroDesc_le (sig[g.1]'(by omega)) (hpw g) (x i0).natAbs (hmem_mg x hx i0 hi0_mem) hnz_x
      have h1 : 2 * computeDMin runs sig ss ≤ 4 * runs[g.1].1 * (minNonzeroDesc (sig[g.1]'(by omega))) ^ 2 := by
        have := hd_nz hmin_nz.1; nlinarith
      have h2 : 4 * runs[g.1].1 * (minNonzeroDesc (sig[g.1]'(by omega))) ^ 2 ≤ s i0 * (x i0 - y i0).natAbs ^ 2 := by
        rw [hsg i0 hi0_mem, hdiff]
        have hsq : (minNonzeroDesc (sig[g.1]'(by omega))) ^ 2 ≤ (x i0).natAbs ^ 2 :=
          Nat.pow_le_pow_left hmin_nz.2 2
        nlinarith
      exact le_trans (le_trans h1 h2) (Finset.single_le_sum (f := fun i => s i * (x i - y i).natAbs ^ 2) (fun _ _ => Nat.zero_le _) hi0_mem)
    · -- Magnitudes differ at some `i1 ∈ Gg`; since `∑_{Gg} |x i| = ∑_{Gg} |y i|`, they MUST differ at ≥ 2 indices!
      push Not at habs_eq
      obtain ⟨i1, hi1_mem, hi1_ne⟩ := habs_eq
      have hsum_abs : ∑ i ∈ Gg, (x i).natAbs = ∑ i ∈ Gg, (y i).natAbs := by
        have hxS := sigOrbitRaw_grp_sum hlen hx g id
        have hyS := sigOrbitRaw_grp_sum hlen hy g id
        simpa [Gg] using hxS.trans hyS.symm
      have hex2 : ∃ i2 ∈ Gg, i2 ≠ i1 ∧ (x i2).natAbs ≠ (y i2).natAbs := by
        by_contra hall; push Not at hall
        have heq_er : ∑ i ∈ Gg.erase i1, (x i).natAbs = ∑ i ∈ Gg.erase i1, (y i).natAbs :=
          Finset.sum_congr rfl fun i hi => hall i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
        rw [← Finset.add_sum_erase _ _ hi1_mem, ← Finset.add_sum_erase _ _ hi1_mem, heq_er] at hsum_abs
        omega
      obtain ⟨i2, hi2_mem, hi2_ne, hi2_abs⟩ := hex2
      have hgap_of : ∀ i ∈ Gg, (x i).natAbs ≠ (y i).natAbs →
          0 < minGapDesc (sig[g.1]'(by omega)) ∧ minGapDesc (sig[g.1]'(by omega)) ≤ (x i - y i).natAbs := fun i hi hne_i => by
        have hmx := hmem_mg x hx i hi
        have hmy := hmem_mg y hy i hi
        have htri : (x i).natAbs - (y i).natAbs ≤ (x i - y i).natAbs ∧ (y i).natAbs - (x i).natAbs ≤ (x i - y i).natAbs := by
          rcases Int.natAbs_eq (x i) with h1 | h1 <;> rcases Int.natAbs_eq (y i) with h2 | h2 <;> omega
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · have hg := minGapDesc_le _ (hpw g) (y i).natAbs hmy (x i).natAbs hmx hlt
          exact ⟨hg.1, le_trans hg.2 htri.2⟩
        · have hg := minGapDesc_le _ (hpw g) (x i).natAbs hmx (y i).natAbs hmy hgt
          exact ⟨hg.1, le_trans hg.2 htri.1⟩
      obtain ⟨hgp, hg1⟩ := hgap_of i1 hi1_mem hi1_ne
      obtain ⟨_, hg2⟩ := hgap_of i2 hi2_mem hi2_abs
      have hd1 : computeDMin runs sig ss ≤ runs[g.1].1 * (minGapDesc (sig[g.1]'(by omega))) ^ 2 := by
        have := hd_gap hgp; nlinarith
      have hterm1 : runs[g.1].1 * (minGapDesc (sig[g.1]'(by omega))) ^ 2 ≤ s i1 * (x i1 - y i1).natAbs ^ 2 := by
        rw [hsg i1 hi1_mem]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg1 2)
      have hterm2 : runs[g.1].1 * (minGapDesc (sig[g.1]'(by omega))) ^ 2 ≤ s i2 * (x i2 - y i2).natAbs ^ 2 := by
        rw [hsg i2 hi2_mem]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg2 2)
      have htwo : s i1 * (x i1 - y i1).natAbs ^ 2 + s i2 * (x i2 - y i2).natAbs ^ 2 ≤
          ∑ i ∈ Gg, s i * (x i - y i).natAbs ^ 2 := by
        have hsub2 : ({i1, i2} : Finset (Fin j)) ⊆ Gg := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl; exact hi1_mem; exact hi2_mem
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => s i * (x i - y i).natAbs ^ 2)
          hsub2 (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hi2_ne.symm] at this
      omega
  have hc2_neg : (-c2) ∈ sigOrbitRaw runs hsum sig := by
    rw [mem_sigOrbitRaw_iff] at hc2 ⊢
    rw [← hc2]; unfold sigOfVecRaw; congr 1; funext g; congr 1; congr 1; funext t; simp [grpSliceRaw]
  have hd_le_ss : computeDMin runs sig ss ≤ ss := computeDMin_le_cur runs sig ss
  have h1 := hstep c1 c2 hc1 hc2 hne1.symm
  have h2 := hstep c1 (-c2) hc1 hc2_neg (fun h => hne2 (by rw [h, neg_neg]))
  have hss1 : ∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) ^ 2 = (ss : ℝ) := by
    have := hss c1 hc1
    have hcast : ((∑ i : Fin j, s i * (c1 i).natAbs ^ 2 : ℕ) : ℝ) = (ss : ℝ) := by exact_mod_cast this
    rw [← hcast]; push_cast; refine Finset.sum_congr rfl fun i _ => by
      congr 1; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hss2 : ∑ i : Fin j, (s i : ℝ) * (c2 i : ℝ) ^ 2 = (ss : ℝ) := by
    have := hss c2 hc2
    have hcast : ((∑ i : Fin j, s i * (c2 i).natAbs ^ 2 : ℕ) : ℝ) = (ss : ℝ) := by exact_mod_cast this
    rw [← hcast]; push_cast; refine Finset.sum_congr rfl fun i _ => by
      congr 1; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hexp_sub : ((∑ i : Fin j, s i * (c1 i - c2 i).natAbs ^ 2 : ℕ) : ℝ) =
      2 * (ss : ℝ) - 2 * ∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) := by
    push_cast
    have hpt : ∀ i : Fin j, (s i : ℝ) * ((c1 i - c2 i).natAbs : ℝ) ^ 2 =
        (s i : ℝ) * (c1 i : ℝ) ^ 2 + (s i : ℝ) * (c2 i : ℝ) ^ 2 - 2 * ((s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)) := fun i => by
      have hsq : ((c1 i - c2 i).natAbs : ℝ) ^ 2 = ((c1 i : ℝ) - (c2 i : ℝ)) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]; push_cast; rfl
      rw [hsq]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hss1, hss2]; ring
  have hexp_add : ((∑ i : Fin j, s i * (c1 i - (-c2) i).natAbs ^ 2 : ℕ) : ℝ) =
      2 * (ss : ℝ) + 2 * ∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) := by
    push_cast
    have hpt : ∀ i : Fin j, (s i : ℝ) * ((c1 i - (-c2) i).natAbs : ℝ) ^ 2 =
        (s i : ℝ) * (c1 i : ℝ) ^ 2 + (s i : ℝ) * (c2 i : ℝ) ^ 2 + 2 * ((s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)) := fun i => by
      have hsq : ((c1 i - (-c2) i).natAbs : ℝ) ^ 2 = ((c1 i : ℝ) + (c2 i : ℝ)) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]; simp only [Pi.neg_apply, sub_neg_eq_add]; push_cast; rfl
      rw [hsq]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hss1, hss2]; ring
  have h1R : 2 * (computeDMin runs sig ss : ℝ) ≤ 2 * (ss : ℝ) - 2 * ∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) := by
    rw [← hexp_sub]; exact_mod_cast h1
  have h2R : 2 * (computeDMin runs sig ss : ℝ) ≤ 2 * (ss : ℝ) + 2 * ∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) := by
    rw [← hexp_add]; exact_mod_cast h2
  unfold computeMOff
  rw [Nat.cast_sub hd_le_ss, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Rearrangement Cross-Bucket Dot Bound (`sigOrbitRaw_dpMax_le`):**
For any `c1 ∈ sigOrbitRaw sig1` and `c2 ∈ sigOrbitRaw sig2`,
`|∑ i, s_i * c1_i * c2_i| ≤ dpMaxBuckets runs sig1 sig2`! -/
lemma sigOrbitRaw_dpMax_le {j : ℕ} {s : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    {hsum : (runs.map Prod.snd).sum = j}
    (hs_grp : ∀ i : Fin j, s i = (runs[(grpOfRunsRaw runs hsum i).1]).1)
    {sig1 sig2 : List (List ℕ)} (hlen1 : sig1.length = runs.length) (hlen2 : sig2.length = runs.length)
    {c1 c2 : Fin j → ℤ} (hc1 : c1 ∈ sigOrbitRaw runs hsum sig1) (hc2 : c2 ∈ sigOrbitRaw runs hsum sig2) :
    |∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (dpMaxBuckets runs sig1 sig2 : ℝ) := by
  classical
  have htri : |∑ i : Fin j, (s i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤
      ((∑ i : Fin j, s i * (c1 i).natAbs * (c2 i).natAbs : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Int.cast_abs, ← Int.cast_abs,
        ← Int.natCast_natAbs, ← Int.natCast_natAbs]; simp
  refine le_trans htri ?_
  suffices hnat : ∑ i : Fin j, s i * (c1 i).natAbs * (c2 i).natAbs ≤ dpMaxBuckets runs sig1 sig2 by
    exact_mod_cast hnat
  let G : Fin runs.length → Finset (Fin j) := fun g => Finset.univ.filter fun i => grpOfRunsRaw runs hsum i = g
  have hbi : ∑ i : Fin j, s i * (c1 i).natAbs * (c2 i).natAbs =
      ∑ g : Fin runs.length, ∑ i ∈ G g, s i * (c1 i).natAbs * (c2 i).natAbs := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [G]
    · intro g1 _ g2 _ hne; change Disjoint (G g1) (G g2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi]
  have hdp_sum : dpMaxBuckets runs sig1 sig2 =
      ∑ g : Fin runs.length, runs[g.1].1 * listDotNat (sig1[g.1]'(by omega)) (sig2[g.1]'(by omega)) := by
    have haux : ∀ (rs : List (ℕ × ℕ)) (s1 s2 : List (List ℕ))
        (h1 : s1.length = rs.length) (h2 : s2.length = rs.length),
        dpMaxBuckets rs s1 s2 =
          ∑ g : Fin rs.length, rs[g.1].1 * listDotNat (s1[g.1]'(by omega)) (s2[g.1]'(by omega)) := by
      intro rs; induction rs with
      | nil => intro s1 s2 _ _; simp [dpMaxBuckets]
      | cons p rs ih =>
        intro s1 s2 h1 h2
        cases s1 with | nil => simp at h1 | cons m1 ms1 =>
        cases s2 with | nil => simp at h2 | cons m2 ms2 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        simp only [dpMaxBuckets, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1; exact ih ms1 ms2 h1 h2
    exact haux runs sig1 sig2 hlen1 hlen2
  rw [hdp_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have hle : grpStart runs g.1 + runs[g.1].2 ≤ j := by
    have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
    rw [grpStart_succ g.2, grpStart_end, hsum] at this; exact this
  have hbij : ∑ i ∈ G g, s i * (c1 i).natAbs * (c2 i).natAbs =
      runs[g.1].1 * ∑ t : Fin runs[g.1].2, (grpSliceRaw runs hsum c1 g t).natAbs * (grpSliceRaw runs hsum c2 g t).natAbs := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i hi =>
        (⟨i.1 - grpStart runs g.1, by
          have h := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2; omega⟩ : Fin runs[g.1].2))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha' := (grpOfRunsRaw_iff runs hsum a g).mp (Finset.mem_filter.mp ha).2
        have hb' := (grpOfRunsRaw_iff runs hsum b g).mp (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun t _ => ⟨⟨grpStart runs g.1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (grpOfRunsRaw_iff runs hsum _ g).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hg := (Finset.mem_filter.mp hi).2
        have h := (grpOfRunsRaw_iff runs hsum i g).mp hg
        have hi_eq : (⟨grpStart runs g.1 + (i.1 - grpStart runs g.1), by omega⟩ : Fin j) = i := Fin.ext (by dsimp; omega)
        simp only [hs_grp i, hg, grpSliceRaw, hi_eq, mul_assoc])
  rw [hbij]
  refine Nat.mul_le_mul_left _ ?_
  let a := List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c1 g t).natAbs
  let b := List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c2 g t).natAbs
  have hof : ∀ (m : ℕ) (f1 f2 : Fin m → ℕ), listDotNat (List.ofFn f1) (List.ofFn f2) = ∑ t : Fin m, f1 t * f2 t := by
    intro m; induction m with
    | zero => intro f1 f2; simp [listDotNat]
    | succ m ihm => intro f1 f2; rw [List.ofFn_succ, List.ofFn_succ, listDotNat, Fin.sum_univ_succ, ihm]
  rw [← hof]
  have hsort1 : sortDesc a = sig1[g.1]'(by omega) := by
    have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) (mem_sigOrbitRaw_iff.mp hc1)
    simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem (by omega : g.1 < sig1.length)] at hget
    exact Option.some.inj hget
  have hsort2 : sortDesc b = sig2[g.1]'(by omega) := by
    have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) (mem_sigOrbitRaw_iff.mp hc2)
    simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem (by omega : g.1 < sig2.length)] at hget
    exact Option.some.inj hget
  rw [← hsort1, ← hsort2]
  exact listDotNat_le_sortDesc runs[g.1].2 a b (by simp [a]) (by simp [b])

end SigOrbitProps

/-! ## §6c. `hs_runs`-Indexed `SigOrbit` API Adapter -/

section SigOrbitAPI

lemma runs_sum_of_ofFn {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g) :
    (runs.map Prod.snd).sum = j := by
  have hlen := congrArg List.length hs_runs
  rw [List.length_ofFn] at hlen
  have hfm : ∀ l : List (ℕ × ℕ), (l.flatMap fun (s_g, n_g) => List.replicate n_g s_g).length = (l.map Prod.snd).sum := by
    intro l; induction l with | nil => simp | cons p ps ih => simp [ih]
  rw [hfm] at hlen; exact hlen.symm

def grpOfRuns {j : ℕ} {sFn : Fin j → ℕ} (runs : List (ℕ × ℕ))
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g) (i : Fin j) :
    Fin runs.length :=
  grpOfRunsRaw runs (runs_sum_of_ofFn hs_runs) i

lemma grpOfRuns_iff {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (i : Fin j) (g : Fin runs.length) :
    grpOfRuns runs hs_runs i = g ↔
      (grpStart runs g.1 ≤ i.1 ∧ i.1 < grpStart runs g.1 + runs[g.1].2) ∧ sFn i = runs[g.1].1 := by
  unfold grpOfRuns
  constructor
  · intro h
    have hb := (grpOfRunsRaw_iff runs (runs_sum_of_ofFn hs_runs) i g).mp h
    refine ⟨hb, ?_⟩
    have hget := flatMap_replicate_getElem runs g.1 g.2 (i.1 - grpStart runs g.1) (by omega)
    have hidx : grpStart runs g.1 + (i.1 - grpStart runs g.1) = i.1 := by omega
    have hof := congrArg (fun l : List ℕ => l[i.1]?) hs_runs
    simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at hof
    have hlen_fm : i.1 < (runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g).length := by
      have := congrArg List.length hs_runs; rw [List.length_ofFn] at this; omega
    rw [List.getElem?_eq_getElem hlen_fm] at hof
    have hs_eq := Option.some.inj hof
    rw [hs_eq]; convert hget using 2; exact hidx.symm
  · rintro ⟨hb, _⟩
    exact (grpOfRunsRaw_iff runs (runs_sum_of_ofFn hs_runs) i g).mpr hb

lemma grpOfRuns_card {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (g : Fin runs.length) :
    (Finset.univ.filter fun i : Fin j => grpOfRuns runs hs_runs i = g).card = runs[g.1].2 :=
  grpOfRunsRaw_card runs (runs_sum_of_ofFn hs_runs) g

def grpSlice {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (c : Fin j → ℤ) (g : Fin runs.length) : List ℕ :=
  List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs (runs_sum_of_ofFn hs_runs) c g t).natAbs

def sigOfVec {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (c : Fin j → ℤ) : List (List ℕ) :=
  List.ofFn fun g : Fin runs.length => sortDesc (grpSlice hs_runs c g)

def sigOrbit {j : ℕ} (runs : List (ℕ × ℕ)) (_sFn : Fin j → ℕ) (sig : List (List ℕ)) : Finset (Fin j → ℤ) :=
  if hsum : (runs.map Prod.snd).sum = j then sigOrbitRaw runs hsum sig else ∅

lemma sigOrbit_eq_raw {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (sig : List (List ℕ)) :
    sigOrbit runs sFn sig = sigOrbitRaw runs (runs_sum_of_ofFn hs_runs) sig := by
  unfold sigOrbit; simp only [runs_sum_of_ofFn hs_runs, ↓reduceDIte]

lemma mem_sigOrbit_iff {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig : List (List ℕ)} (hlen : sig.length = runs.length) {c : Fin j → ℤ} :
    c ∈ sigOrbit runs sFn sig ↔ ∀ g : Fin runs.length, sortDesc (grpSlice hs_runs c g) = sig.getD g.1 [] := by
  rw [sigOrbit_eq_raw hs_runs, mem_sigOrbitRaw_iff]
  constructor
  · intro heq g
    have hget := congrArg (fun l : List (List ℕ) => l[g.1]?) heq
    simp only [sigOfVecRaw, List.getElem?_ofFn, g.2, ↓reduceDIte] at hget
    rw [List.getD_eq_getElem?_getD, ← hget]; rfl
  · intro hall
    apply List.ext_getElem (by simp [sigOfVecRaw, hlen])
    intro i hi1 hi2
    have hi_r : i < runs.length := by simpa [sigOfVecRaw] using hi1
    have h1 := hall ⟨i, hi_r⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < sig.length), Option.getD_some] at h1
    simpa only [sigOfVecRaw, List.getElem_ofFn, grpSlice] using h1

lemma sigOrbit_flip {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig : List (List ℕ)} (_hlen : sig.length = runs.length)
    {c : Fin j → ℤ} (hc : c ∈ sigOrbit runs sFn sig) (i : Fin j) :
    Function.update c i (-c i) ∈ sigOrbit runs sFn sig := by
  rw [sigOrbit_eq_raw hs_runs] at hc ⊢
  exact sigOrbitRaw_flip i hc

lemma sigOrbit_swap {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig : List (List ℕ)} (_hlen : sig.length = runs.length)
    {c : Fin j → ℤ} (hc : c ∈ sigOrbit runs sFn sig)
    (i k : Fin j) (hik : grpOfRuns runs hs_runs i = grpOfRuns runs hs_runs k) :
    (c ∘ Equiv.swap i k) ∈ sigOrbit runs sFn sig := by
  rw [sigOrbit_eq_raw hs_runs] at hc ⊢
  exact sigOrbitRaw_swap hik hc

lemma sigOrbit_card_le {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    (hmg_len : ∀ g (hg : g < runs.length), (sig.getD g []).length = (runs[g]'hg).2) :
    (sigOrbit runs sFn sig).card ≤ (sig.map orbitCardGroup).prod := by
  rw [sigOrbit_eq_raw hs_runs]
  by_cases hpw : ∀ g : Fin runs.length, (sig[g.1]'(by omega)).Pairwise (· ≥ ·)
  · refine sigOrbitRaw_card_le hlen fun g => ⟨?_, hpw g⟩
    have h1 := hmg_len g.1 g.2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g.1 < sig.length), Option.getD_some] at h1
  · have hemp : sigOrbitRaw runs (runs_sum_of_ofFn hs_runs) sig = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      apply hpw; intro g
      have h1 := (mem_sigOrbit_iff hs_runs hlen).mp (by rw [sigOrbit_eq_raw hs_runs]; exact hc) g
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g.1 < sig.length), Option.getD_some] at h1
      rw [← h1]; exact sortDesc_pairwise _
    rw [hemp]; simp

lemma sigOrbit_grp_sum {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    (_hmg_len : ∀ g (hg : g < runs.length), (sig.getD g []).length = (runs[g]'hg).2)
    {c : Fin j → ℤ} (hc : c ∈ sigOrbit runs sFn sig) (f : ℕ → ℕ) (g : Fin runs.length) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), f (c i).natAbs =
      ((sig.getD g.1 []).map f).sum := by
  rw [sigOrbit_eq_raw hs_runs] at hc
  have h1 := sigOrbitRaw_grp_sum hlen hc g f
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g.1 < sig.length), Option.getD_some]
  exact h1

lemma sigOrbit_mOff_le {j ss : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (_hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {sig : List (List ℕ)} (hlen : sig.length = runs.length)
    (hmg_len : ∀ g (hg : g < runs.length), (sig.getD g []).length = (runs[g]'hg).2)
    (hmg_pw : ∀ g (_hg : g < runs.length), (sig.getD g []).Pairwise (· ≥ ·))
    {c1 c2 : Fin j → ℤ} (hc1 : c1 ∈ sigOrbit runs sFn sig) (hc2 : c2 ∈ sigOrbit runs sFn sig)
    (hne1 : c1 ≠ c2) (hne2 : c1 ≠ -c2)
    (hss_c1 : ∑ i : Fin j, sFn i * (c1 i).natAbs ^ 2 = ss) :
    |∑ i : Fin j, (sFn i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (computeMOff runs sig ss : ℝ) := by
  have hs_grp : ∀ i : Fin j, sFn i = runs[(grpOfRunsRaw runs (runs_sum_of_ofFn hs_runs) i).1].1 := fun i =>
    (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2
  have hpw' : ∀ g : Fin runs.length, (sig[g.1]'(by omega)).Pairwise (· ≥ ·) := fun g => by
    have := hmg_pw g.1 g.2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g.1 < sig.length), Option.getD_some] at this
  have hss_all : ∀ c ∈ sigOrbitRaw runs (runs_sum_of_ofFn hs_runs) sig, ∑ i : Fin j, sFn i * (c i).natAbs ^ 2 = ss := by
    intro c hc
    rw [← hss_c1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hsg : ∀ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), sFn i = runs[g.1].1 :=
      fun i hi => (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
    have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), sFn i * (c i).natAbs ^ 2 =
        runs[g.1].1 * ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (c i).natAbs ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [hsg i hi]
    have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), sFn i * (c1 i).natAbs ^ 2 =
        runs[g.1].1 * ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (c1 i).natAbs ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [hsg i hi]
    rw [hL, hR]
    congr 1
    rw [sigOrbit_grp_sum hs_runs hlen hmg_len (by rw [sigOrbit_eq_raw hs_runs]; exact hc) (fun a => a ^ 2) g,
        sigOrbit_grp_sum hs_runs hlen hmg_len hc1 (fun a => a ^ 2) g]
  rw [sigOrbit_eq_raw hs_runs] at hc1 hc2
  exact sigOrbitRaw_mOff_le hs_grp hlen hpw' hss_all hc1 hc2 hne1.symm (fun h => hne2 (by rw [h, neg_neg]))

lemma sigOrbit_dpMax_le {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    {sig1 sig2 : List (List ℕ)} (hlen1 : sig1.length = runs.length) (hlen2 : sig2.length = runs.length)
    (_hmg1_len : ∀ g (hg : g < runs.length), (sig1.getD g []).length = (runs[g]'hg).2)
    (_hmg2_len : ∀ g (hg : g < runs.length), (sig2.getD g []).length = (runs[g]'hg).2)
    (_hmg1_pw : ∀ g (_hg : g < runs.length), (sig1.getD g []).Pairwise (· ≥ ·))
    (_hmg2_pw : ∀ g (_hg : g < runs.length), (sig2.getD g []).Pairwise (· ≥ ·))
    {c1 c2 : Fin j → ℤ} (hc1 : c1 ∈ sigOrbit runs sFn sig1) (hc2 : c2 ∈ sigOrbit runs sFn sig2) :
    |∑ i : Fin j, (sFn i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (dpMaxBuckets runs sig1 sig2 : ℝ) := by
  have hs_grp : ∀ i : Fin j, sFn i = runs[(grpOfRunsRaw runs (runs_sum_of_ofFn hs_runs) i).1].1 := fun i =>
    (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2
  rw [sigOrbit_eq_raw hs_runs] at hc1 hc2
  exact sigOrbitRaw_dpMax_le hs_grp hlen1 hlen2 hc1 hc2

end SigOrbitAPI


/-! ## §7. `enumSigs_spec`, Bucket Cap Soundness & `checkV3Cert_sound` -/

section V3Soundness

/-- Well-formedness and completeness of `enumGroupTuplesAux`. -/
lemma enumGroupTuplesAux_spec (s_g L w T p : ℕ) (_hs : 0 < s_g) (_hL : 0 < L) :
    ∀ (n capC rem : ℕ),
      (∀ t ∈ enumGroupTuplesAux s_g L w T p n capC rem,
        let (m, sa, sa2, sa4, sk, used, au) := t
        m.length = n ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a ≤ capC) ∧
        sa = m.sum ∧
        sa2 = (m.map fun a => a * a).sum ∧
        sa4 = (m.map fun a => a * a * a * a).sum ∧
        sk = (m.filter fun a => decide (a ≠ 0)).length ∧
        used = L * s_g * sa2 ∧ used ≤ rem ∧
        (au = true ↔ ∀ a ∈ m, a ≤ 1)) ∧
      (∀ m : List ℕ, m.length = n → m.Pairwise (· ≥ ·) →
        (∀ a ∈ m, a ≤ capC) →
        (∀ a ∈ m, a * a * T * s_g ≤ w * p) →
        L * s_g * (m.map fun a => a * a).sum ≤ rem →
        (m, m.sum, (m.map fun a => a * a).sum, (m.map fun a => a * a * a * a).sum,
         (m.filter fun a => decide (a ≠ 0)).length, L * s_g * (m.map fun a => a * a).sum,
         m.all fun a => decide (a ≤ 1)) ∈ enumGroupTuplesAux s_g L w T p n capC rem) := by
  intro n
  induction n with
  | zero =>
    intro capC rem
    unfold enumGroupTuplesAux
    constructor
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
    · intro m hm _ _ _ _; cases m with | nil => simp | cons _ _ => simp at hm
  | succ n ih =>
    intro capC rem
    unfold enumGroupTuplesAux
    have hloop : ∀ (fuel c : ℕ) (acc : List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)),
        1 ≤ c →
        (∀ t ∈ acc,
          let (m, sa, sa2, sa4, sk, used, au) := t
          m.length = n + 1 ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a < c) ∧
          sa = m.sum ∧ sa2 = (m.map fun a => a * a).sum ∧
          sa4 = (m.map fun a => a * a * a * a).sum ∧
          sk = (m.filter fun a => decide (a ≠ 0)).length ∧
          used = L * s_g * sa2 ∧ used ≤ rem ∧
          (au = true ↔ ∀ a ∈ m, a ≤ 1)) →
        (∀ m : List ℕ, m.length = n + 1 → m.Pairwise (· ≥ ·) →
          (∀ a ∈ m, a < c) →
          (∀ a ∈ m, a * a * T * s_g ≤ w * p) →
          L * s_g * (m.map fun a => a * a).sum ≤ rem →
          (m, m.sum, (m.map fun a => a * a).sum, (m.map fun a => a * a * a * a).sum,
           (m.filter fun a => decide (a ≠ 0)).length, L * s_g * (m.map fun a => a * a).sum,
           m.all fun a => decide (a ≤ 1)) ∈ acc) →
        let res := enumGroupTuplesLoop s_g L rem w T p (fun c' r' => enumGroupTuplesAux s_g L w T p n c' r') fuel c acc
        (∀ t ∈ res,
          let (m, sa, sa2, sa4, sk, used, au) := t
          m.length = n + 1 ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a < c + fuel) ∧
          sa = m.sum ∧ sa2 = (m.map fun a => a * a).sum ∧
          sa4 = (m.map fun a => a * a * a * a).sum ∧
          sk = (m.filter fun a => decide (a ≠ 0)).length ∧
          used = L * s_g * sa2 ∧ used ≤ rem ∧
          (au = true ↔ ∀ a ∈ m, a ≤ 1)) ∧
        (∀ m : List ℕ, m.length = n + 1 → m.Pairwise (· ≥ ·) →
          (∀ a ∈ m, a < c + fuel) →
          (∀ a ∈ m, a * a * T * s_g ≤ w * p) →
          L * s_g * (m.map fun a => a * a).sum ≤ rem →
          (m, m.sum, (m.map fun a => a * a).sum, (m.map fun a => a * a * a * a).sum,
           (m.filter fun a => decide (a ≠ 0)).length, L * s_g * (m.map fun a => a * a).sum,
           m.all fun a => decide (a ≤ 1)) ∈ res) := by
      intro fuel
      induction fuel with
      | zero =>
        intro c acc _ hwf hcomp
        unfold enumGroupTuplesLoop; exact ⟨hwf, by simpa using hcomp⟩
      | succ fuel ihL =>
        intro c acc hc1 hwf hcomp
        unfold enumGroupTuplesLoop
        by_cases hcond : L * s_g * c * c ≤ rem ∧ c * c * T * s_g ≤ w * p
        · have hcondB : (decide (L * s_g * c * c ≤ rem) && decide (c * c * T * s_g ≤ w * p)) = true := by
            simp [hcond.1, hcond.2]
          simp only [hcondB, ↓reduceIte]
          obtain ⟨hsub_wf, hsub_comp⟩ := ih c (rem - L * s_g * c * c)
          have hadd : c + (fuel + 1) = (c + 1) + fuel := by omega
          rw [hadd]
          refine ihL (c + 1) _ (by omega) ?_ ?_
          · intro t ht
            rcases List.mem_append.mp ht with ht1 | ht2
            · obtain ⟨h1, h2, hlt', h3, h4, h5, h6, h7, h8, h9⟩ := hwf t ht1
              exact ⟨h1, h2, fun a ha => by have := hlt' a ha; omega, h3, h4, h5, h6, h7, h8, h9⟩
            · obtain ⟨⟨m', sa', sa2', sa4', sk', used', au'⟩, hmem, rfl⟩ := List.mem_map.mp ht2
              obtain ⟨hl', hpw', hle_c, hsa', hsa2', hsa4', hsk', hused', hule', hau'⟩ := hsub_wf _ hmem
              refine ⟨by simp [hl'], List.pairwise_cons.mpr ⟨hle_c, hpw'⟩,
                fun a ha => by rcases List.mem_cons.mp ha with rfl | h'; omega; have := hle_c a h'; omega,
                by simp [hsa'], by simp [hsa2'],
                by simp [hsa4'], by simp [hsk', show c ≠ 0 by omega], ?_, ?_, ?_⟩
              · simp only [mul_add, hused', hsa2']; ring
              · rw [add_comm]; exact Nat.add_le_of_le_sub hcond.1 hule'
              · simp only [Bool.and_eq_true, beq_iff_eq, hau', List.mem_cons]
                constructor
                · rintro ⟨hall, rfl⟩ a (rfl | ha); exact le_rfl; exact hall a ha
                · intro hall; exact ⟨fun a ha => hall a (Or.inr ha), by have := hall c (Or.inl rfl); omega⟩
          · intro m hm hpw hlt hcoord hrem
            cases m with
            | nil => simp at hm
            | cons x xs =>
              rw [List.pairwise_cons] at hpw
              by_cases hxc : x < c
              · refine List.mem_append_left _ (hcomp (x :: xs) hm (List.pairwise_cons.mpr hpw) ?_ hcoord hrem)
                intro a ha; rcases List.mem_cons.mp ha with rfl | hax
                · exact hxc
                · exact lt_of_le_of_lt (hpw.1 a hax) hxc
              · have hxeqc : x = c := by have := hlt x (by simp); omega
                subst x
                refine List.mem_append_right _ (List.mem_map.mpr ?_)
                have hxs_rem : L * s_g * (xs.map fun a => a * a).sum ≤ rem - L * s_g * c * c := by
                  simp only [List.map_cons, List.sum_cons] at hrem
                  have : L * s_g * (c * c + (xs.map fun a => a * a).sum) = L * s_g * c * c + L * s_g * (xs.map fun a => a * a).sum := by ring
                  omega
                have hmem_xs := hsub_comp xs (by simpa using hm) hpw.2 hpw.1
                  (fun a ha => hcoord a (by simp [ha])) hxs_rem
                refine ⟨_, hmem_xs, ?_⟩
                have hcnz : decide (c ≠ 0) = true := by simp [show c ≠ 0 by omega]
                have hau_eq : ((xs.all fun a => decide (a ≤ 1)) && (c == 1)) = ((c :: xs).all fun a => decide (a ≤ 1)) := by
                  simp only [List.all_cons, Bool.and_comm]
                  congr 1; by_cases hc1' : c = 1
                  · subst hc1'; rfl
                  · have hne : ¬ (c ≤ 1) := by omega
                    have hb : (c == 1) = false := beq_false_of_ne hc1'
                    simp [hb, hne]
                simp only [List.sum_cons, List.map_cons, List.filter_cons, hcnz, ↓reduceIte, List.length_cons, hau_eq, Prod.mk.injEq]
                refine ⟨trivial, trivial, trivial, trivial, trivial, by ring, trivial⟩
        · have hcondF : (decide (L * s_g * c * c ≤ rem) && decide (c * c * T * s_g ≤ w * p)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun t ht => by
              obtain ⟨h1, h2, hlt', h3, h4, h5, h6, h7, h8, h9⟩ := hwf t ht
              exact ⟨h1, h2, fun a ha => by have := hlt' a ha; omega, h3, h4, h5, h6, h7, h8, h9⟩,
            fun m hm hpw _ hcoord hrem => hcomp m hm hpw ?_ hcoord hrem⟩
          intro a ha
          by_contra hge; push Not at hge
          have h1 : a * a ≤ (m.map fun x => x * x).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) (a * a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
          have hterm_a : L * s_g * a * a ≤ rem := by
            have := Nat.mul_le_mul_left (L * s_g) h1
            have : L * s_g * (a * a) = L * s_g * a * a := by ring
            omega
          have hcoord_a : a * a * T * s_g ≤ w * p := hcoord a ha
          have hsq : c * c ≤ a * a := Nat.mul_le_mul hge hge
          have hc_term : L * s_g * c * c ≤ rem := by
            have : L * s_g * (c * c) ≤ L * s_g * (a * a) := Nat.mul_le_mul_left _ hsq
            have : L * s_g * c * c = L * s_g * (c * c) := by ring
            have : L * s_g * a * a = L * s_g * (a * a) := by ring
            omega
          have hc_coord : c * c * T * s_g ≤ w * p := by
            have : c * c * (T * s_g) ≤ a * a * (T * s_g) := Nat.mul_le_mul_right _ hsq
            have : c * c * T * s_g = c * c * (T * s_g) := by ring
            have : a * a * T * s_g = a * a * (T * s_g) := by ring
            omega
          exact hcond ⟨hc_term, hc_coord⟩
    -- Apply `hloop` with `fuel = capC`, `c = 1`, `acc = [zeroTail]`!
    have hzero_wf : ∀ t ∈ [(List.replicate (n + 1) 0, 0, 0, 0, 0, 0, true)],
        let (m, sa, sa2, sa4, sk, used, au) := t
        m.length = n + 1 ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a < 1) ∧
        sa = m.sum ∧ sa2 = (m.map fun a => a * a).sum ∧
        sa4 = (m.map fun a => a * a * a * a).sum ∧
        sk = (m.filter fun a => decide (a ≠ 0)).length ∧
        used = L * s_g * sa2 ∧ used ≤ rem ∧
        (au = true ↔ ∀ a ∈ m, a ≤ 1) := by
      intro t ht; simp only [List.mem_singleton] at ht; subst ht
      refine ⟨by simp, by simp [List.pairwise_replicate], fun a ha => by rw [(List.mem_replicate.mp ha).2]; omega,
        by simp, by simp, by simp, ?_, by simp, Nat.zero_le _, ?_⟩
      · have : (List.replicate (n + 1) 0).filter (fun a => decide (a ≠ 0)) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by rw [(List.mem_replicate.mp ha).2]; simp
        simp only [this, List.length_nil]
      · simp only [true_iff]; intro a ha; rw [(List.mem_replicate.mp ha).2]; omega
    have hzero_comp : ∀ m : List ℕ, m.length = n + 1 → m.Pairwise (· ≥ ·) →
        (∀ a ∈ m, a < 1) →
        (∀ a ∈ m, a * a * T * s_g ≤ w * p) →
        L * s_g * (m.map fun a => a * a).sum ≤ rem →
        (m, m.sum, (m.map fun a => a * a).sum, (m.map fun a => a * a * a * a).sum,
         (m.filter fun a => decide (a ≠ 0)).length, L * s_g * (m.map fun a => a * a).sum,
         m.all fun a => decide (a ≤ 1)) ∈ [(List.replicate (n + 1) 0, 0, 0, 0, 0, 0, true)] := by
      intro m hm _ hlt _ _
      have hm_eq : m = List.replicate (n + 1) 0 := List.eq_replicate_iff.mpr ⟨hm, fun a ha => by have := hlt a ha; omega⟩
      subst hm_eq
      have hfil : (List.replicate (n + 1) 0).filter (fun a => decide (a ≠ 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by rw [(List.mem_replicate.mp ha).2]; simp
      have hall : (List.replicate (n + 1) 0).all (fun a => decide (a ≤ 1)) = true :=
        List.all_eq_true.mpr fun a ha => by rw [(List.mem_replicate.mp ha).2]; simp
      simp only [hfil, hall, List.sum_replicate, smul_zero, List.map_replicate, mul_zero, List.length_nil, List.mem_singleton]
    obtain ⟨h1, h2⟩ := hloop capC 1 _ (by omega) hzero_wf hzero_comp
    exact ⟨fun t ht => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1 t ht
        exact ⟨a1, a2, fun a ha => by have := a3 a ha; omega, a4, a5, a6, a7, a8, a9, a10⟩,
      fun m hm hpw hle hcoord hrem => h2 m hm hpw (fun a ha => by have := hle a ha; omega) hcoord hrem⟩

end V3Soundness

/-! ## §7b. `enumSigs_spec`, `checkLeafCap_sound`, `checkIntervalCover_sound`, and `checkV3Cert_sound` -/

section V3Bridge

/-- Helper: `bbCapFromMuV` soundness for even-cardinality `S`. -/
lemma bbCapFromMuV_sound {N qNum muNum muDen vNum vDen cardS : ℕ}
    (hcardN : cardS ≤ N) (heven : ∃ m : ℕ, cardS = 2 * m)
    (hmuDen : 0 < muDen) (hvDen : 0 < vDen)
    (hbb : (muNum : ℝ) / (muDen : ℝ) < (qNum : ℝ) / 1000 →
      (cardS : ℝ) * (((qNum : ℝ) / 1000 - (muNum : ℝ) / (muDen : ℝ)) ^ 2 + (vNum : ℝ) / (vDen : ℝ)) ≤
      (N : ℝ) * ((vNum : ℝ) / (vDen : ℝ))) :
    cardS ≤ bbCapFromMuV N qNum muNum muDen vNum vDen := by
  unfold bbCapFromMuV
  split_ifs with hq hv0
  · exact hcardN
  · simp only [beq_iff_eq] at hv0; subst hv0
    have hlt : (muNum : ℝ) / (muDen : ℝ) < (qNum : ℝ) / 1000 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hmuDen) (by norm_num : (0 : ℝ) < 1000)]
      have : muNum * 1000 < qNum * muDen := by omega
      exact_mod_cast this
    have h1 := hbb hlt
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero] at h1
    have hpos : 0 < ((qNum : ℝ) / 1000 - (muNum : ℝ) / (muDen : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
    have hc0 : (cardS : ℝ) ≤ 0 := by nlinarith
    have : cardS = 0 := by exact_mod_cast le_antisymm hc0 (Nat.cast_nonneg _)
    omega
  · simp only [beq_iff_eq] at hv0
    refine le_min hcardN ?_
    obtain ⟨m, rfl⟩ := heven
    have hlt : (muNum : ℝ) / (muDen : ℝ) < (qNum : ℝ) / 1000 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hmuDen) (by norm_num : (0 : ℝ) < 1000)]
      have : muNum * 1000 < qNum * muDen := by omega
      exact_mod_cast this
    have h1 := hbb hlt
    set dNum := qNum * muDen - 1000 * muNum
    set dDen := 1000 * muDen
    have hdDen_pos : 0 < dDen := by positivity
    have hdNum_pos : 0 < dNum := by omega
    have hdenom_pos : 0 < 2 * (dNum * dNum * vDen + vNum * dDen * dDen) := by positivity
    have hdiff : (qNum : ℝ) / 1000 - (muNum : ℝ) / (muDen : ℝ) = (dNum : ℝ) / (dDen : ℝ) := by
      dsimp only [dNum, dDen]; rw [Nat.cast_sub (by omega : 1000 * muNum ≤ qNum * muDen)]
      push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hmuDen)]
    rw [hdiff, div_pow] at h1
    have hscale : (0 : ℝ) < (dDen : ℝ) ^ 2 * (vDen : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hscale)
    have hL : ((2 * m : ℕ) : ℝ) * ((dNum : ℝ) ^ 2 / (dDen : ℝ) ^ 2 + (vNum : ℝ) / (vDen : ℝ)) *
        ((dDen : ℝ) ^ 2 * (vDen : ℝ)) =
        (m : ℝ) * ((2 * (dNum * dNum * vDen + vNum * dDen * dDen) : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hdDen_pos), ne_of_gt (Nat.cast_pos.mpr hvDen)]
    have hR : (N : ℝ) * ((vNum : ℝ) / (vDen : ℝ)) * ((dDen : ℝ) ^ 2 * (vDen : ℝ)) =
        ((N * vNum * dDen * dDen : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hvDen)]
    rw [hL, hR] at hmul
    have hnat : m * (2 * (dNum * dNum * vDen + vNum * dDen * dDen)) ≤ N * vNum * dDen * dDen := by
      exact_mod_cast hmul
    have hm_le := (Nat.le_div_iff_mul_le hdenom_pos).mpr hnat
    omega

/-- Helper: `markovCap` soundness for even-cardinality `S`. -/
lemma markovCap_sound {N qNum muNum muDen cardS : ℕ}
    (hcardN : cardS ≤ N) (heven : ∃ m : ℕ, cardS = 2 * m)
    (hmk : 0 < qNum → 0 < muDen → (cardS : ℝ) * ((qNum : ℝ) / 1000) ≤ (N : ℝ) * ((muNum : ℝ) / (muDen : ℝ))) :
    cardS ≤ markovCap N qNum muNum muDen := by
  unfold markovCap
  split_ifs with h0
  · exact hcardN
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
    refine le_min hcardN ?_
    obtain ⟨m, rfl⟩ := heven
    have h1 := hmk (by omega) (by omega)
    have hden_pos : 0 < 2 * qNum * muDen := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hnat : m * (2 * qNum * muDen) ≤ 1000 * N * muNum := by
      have hscale := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1000 * (muDen : ℝ))
      have hmu_ne : (muDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : ((2 * m : ℕ) : ℝ) * ((qNum : ℝ) / 1000) * (1000 * (muDen : ℝ)) =
          ((m * (2 * qNum * muDen) : ℕ) : ℝ) := by push_cast; ring
      have hR : (N : ℝ) * ((muNum : ℝ) / (muDen : ℝ)) * (1000 * (muDen : ℝ)) =
          ((1000 * N * muNum : ℕ) : ℝ) := by push_cast; field_simp [hmu_ne]
      rw [hL, hR] at hscale; exact_mod_cast hscale
    have hm_le := (Nat.le_div_iff_mul_le hden_pos).mpr hnat
    omega

/-- Helper: `existZeroK2` soundness. -/
lemma existZeroK2_sound {c0 c1 hi0 hi1 qNum : ℕ}
    (hchk : existZeroK2 c0 c1 hi0 hi1 qNum = true)
    {p0 p1 : ℝ} (_hp0_nn : 0 ≤ p0) (_hp1_nn : 0 ≤ p1)
    (hp0 : p0 ≤ (hi0 : ℝ) / 1000) (hp1 : p1 ≤ (hi1 : ℝ) / 1000) :
    (Real.sqrt ((c0 : ℝ) * min 1 p0) + Real.sqrt ((c1 : ℝ) * min 1 p1)) ^ 2 < (qNum : ℝ) / 1000 := by
  unfold existZeroK2 at hchk; dsimp only at hchk
  by_cases hle : qNum ≤ c0 * min 1000 hi0 + c1 * min 1000 hi1
  · simp [hle] at hchk
  simp only [hle, ↓reduceIte, decide_eq_true_eq] at hchk
  set A := c0 * min 1000 hi0
  set B := c1 * min 1000 hi1
  have h1 : (c0 : ℝ) * min 1 p0 ≤ (A : ℝ) / 1000 := by
    dsimp only [A]; rw [Nat.cast_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [min_div_1000]; exact min_le_min (by norm_num) hp0
  have h2 : (c1 : ℝ) * min 1 p1 ≤ (B : ℝ) / 1000 := by
    dsimp only [B]; rw [Nat.cast_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [min_div_1000]; exact min_le_min (by norm_num) hp1
  have hsq_le : (Real.sqrt ((c0 : ℝ) * min 1 p0) + Real.sqrt ((c1 : ℝ) * min 1 p1)) ^ 2 ≤
      (Real.sqrt ((A : ℝ) / 1000) + Real.sqrt ((B : ℝ) / 1000)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)) 2
  refine lt_of_le_of_lt hsq_le ?_
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hdiff_pos : 0 < (qNum : ℝ) - (A : ℝ) - (B : ℝ) := by
    have : ((A + B : ℕ) : ℝ) < (qNum : ℝ) := by exact_mod_cast (by omega : A + B < qNum)
    push_cast at this; linarith
  have h4AB : 4 * (A : ℝ) * (B : ℝ) < ((qNum : ℝ) - (A : ℝ) - (B : ℝ)) ^ 2 := by
    have hsub_eq : ((qNum - A - B : ℕ) : ℝ) = (qNum : ℝ) - (A : ℝ) - (B : ℝ) := by
      rw [Nat.cast_sub (by omega : B ≤ qNum - A), Nat.cast_sub (by omega : A ≤ qNum)]
    have hL : (4 : ℝ) * (A : ℝ) * (B : ℝ) = ((4 * A * B : ℕ) : ℝ) := by
      push_cast; rfl
    have hR : ((qNum - A - B : ℕ) : ℝ) ^ 2 = (((qNum - A - B) * (qNum - A - B) : ℕ) : ℝ) := by
      rw [sq, Nat.cast_mul]
    rw [hL, ← hsub_eq, hR]
    exact_mod_cast hchk
  have hrt : 2 * Real.sqrt ((A : ℝ) / 1000) * Real.sqrt ((B : ℝ) / 1000) <
      ((qNum : ℝ) - (A : ℝ) - (B : ℝ)) / 1000 := by
    have hsq1 : (2 * Real.sqrt ((A : ℝ) / 1000) * Real.sqrt ((B : ℝ) / 1000)) ^ 2 =
        4 * (A : ℝ) * (B : ℝ) / 1000000 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hsq2 : (((qNum : ℝ) - (A : ℝ) - (B : ℝ)) / 1000) ^ 2 =
        ((qNum : ℝ) - (A : ℝ) - (B : ℝ)) ^ 2 / 1000000 := by ring
    nlinarith [show 0 ≤ 2 * Real.sqrt ((A : ℝ) / 1000) * Real.sqrt ((B : ℝ) / 1000) by positivity]
  linarith

/-- Helper: `existZeroK2ExactR` soundness for `r ∈ {1, 2}` and `p ∈ [lo/1000, hi/1000]`. -/
lemma existZeroK2ExactR_sound {c0 c1 lo hi r qNum : ℕ} (hr : r = 1 ∨ r = 2)
    (hlo_hi : lo ≤ hi) (hhi_r : hi ≤ 1000 * r)
    (hchk : existZeroK2ExactR c0 c1 lo hi r qNum = true)
    {p : ℝ} (hlo : (lo : ℝ) / 1000 ≤ p) (hhi : p ≤ (hi : ℝ) / 1000) :
    (Real.sqrt ((c0 : ℝ) * min 1 p) + Real.sqrt ((c1 : ℝ) * min 1 ((r : ℝ) - p))) ^ 2 < (qNum : ℝ) / 1000 := by
  have hp_nn : 0 ≤ p := le_trans (by positivity) hlo
  have hrp_nn : 0 ≤ (r : ℝ) - p := by
    have : (hi : ℝ) / 1000 ≤ (r : ℝ) := by
      have : (hi : ℝ) ≤ 1000 * (r : ℝ) := by exact_mod_cast hhi_r
      linarith
    linarith
  rcases hr with rfl | rfl
  · -- `r = 1`
    unfold existZeroK2ExactR at hchk
    simp only [beq_self_eq_true, ↓reduceIte] at hchk
    have hp_le1 : p ≤ 1 := by
      have : (hi : ℝ) ≤ 1000 := by exact_mod_cast hhi_r
      linarith
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    rw [Nat.cast_one, min_eq_right hp_le1, min_eq_right h1p_le1]
    split_ifs at hchk with hpeak
    · simp only [decide_eq_true_eq] at hchk
      have hcs : (Real.sqrt ((c0 : ℝ) * p) + Real.sqrt ((c1 : ℝ) * (1 - p))) ^ 2 ≤ (c0 : ℝ) + (c1 : ℝ) := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h1 : 2 * Real.sqrt ((c0 : ℝ) * p) * Real.sqrt ((c1 : ℝ) * (1 - p)) ≤
            (c0 : ℝ) * (1 - p) + (c1 : ℝ) * p := by
          have hsq : (2 * Real.sqrt ((c0 : ℝ) * p) * Real.sqrt ((c1 : ℝ) * (1 - p))) ^ 2 ≤
              ((c0 : ℝ) * (1 - p) + (c1 : ℝ) * p) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            nlinarith [sq_nonneg ((c0 : ℝ) * (1 - p) - (c1 : ℝ) * p)]
          nlinarith [show 0 ≤ 2 * Real.sqrt ((c0 : ℝ) * p) * Real.sqrt ((c1 : ℝ) * (1 - p)) by positivity,
            show 0 ≤ (c0 : ℝ) * (1 - p) + (c1 : ℝ) * p by positivity]
        linarith
      have hq : (c0 : ℝ) + (c1 : ℝ) < (qNum : ℝ) / 1000 := by
        have : ((1000 * (c0 + c1) : ℕ) : ℝ) < (qNum : ℝ) := by exact_mod_cast hchk
        push_cast at this; linarith
      linarith
    · simp only [Bool.and_eq_true] at hchk
      have hlo_lt := existZeroK2_sound hchk.1 (by positivity : (0 : ℝ) ≤ (lo : ℝ) / 1000)
        (by have : (lo : ℝ) ≤ 1000 := by exact_mod_cast (le_trans hlo_hi hhi_r)
            rw [Nat.cast_sub (le_trans hlo_hi hhi_r)]; push_cast; linarith) le_rfl le_rfl
      have hhi_lt := existZeroK2_sound hchk.2 (by positivity : (0 : ℝ) ≤ (hi : ℝ) / 1000)
        (by have : (hi : ℝ) ≤ 1000 := by exact_mod_cast hhi_r
            rw [Nat.cast_sub hhi_r]; push_cast; linarith) le_rfl le_rfl
      have hmin_lo : min 1 ((lo : ℝ) / 1000) = (lo : ℝ) / 1000 ∧ min 1 (((1000 - lo : ℕ) : ℝ) / 1000) = 1 - (lo : ℝ) / 1000 := by
        have hle1 : lo ≤ 1000 := le_trans hlo_hi hhi_r
        have hlo1 : (lo : ℝ) / 1000 ≤ 1 := by
          have : (lo : ℝ) ≤ 1000 := by exact_mod_cast hle1
          linarith
        rw [Nat.cast_sub hle1]; push_cast
        exact ⟨min_eq_right hlo1, by rw [show (1000 - (lo : ℝ)) / 1000 = 1 - (lo : ℝ) / 1000 by ring]; exact min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) lo])⟩
      have hmin_hi : min 1 ((hi : ℝ) / 1000) = (hi : ℝ) / 1000 ∧ min 1 (((1000 - hi : ℕ) : ℝ) / 1000) = 1 - (hi : ℝ) / 1000 := by
        have hhi1 : (hi : ℝ) / 1000 ≤ 1 := by
          have : (hi : ℝ) ≤ 1000 := by exact_mod_cast hhi_r
          linarith
        rw [Nat.cast_sub hhi_r]; push_cast
        exact ⟨min_eq_right hhi1, by rw [show (1000 - (hi : ℝ)) / 1000 = 1 - (hi : ℝ) / 1000 by ring]; exact min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) hi])⟩
      rw [hmin_lo.1, hmin_lo.2] at hlo_lt
      rw [hmin_hi.1, hmin_hi.2] at hhi_lt
      -- Zero-calculus monotonicity of `g(x) = √(c0 x) + √(c1 (1 - x))` away from `c0 / (c0 + c1)`!
      by_cases hc01 : c0 + c1 = 0
      · have hc0 : c0 = 0 := by omega
        have hc1 : c1 = 0 := by omega
        subst hc0; subst hc1; simpa using hlo_lt
      have hcases : hi * (c0 + c1) < 1000 * c0 ∨ 1000 * c0 < lo * (c0 + c1) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hpeak
        omega
      -- Helper: if `0 ≤ x ≤ y ≤ 1` and `v * y ≤ u * (1 - y)`, then `√(u x) + √(v (1 - x)) ≤ √(u y) + √(v (1 - y))`.
      have hinc : ∀ (u v : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ 1 → (v : ℝ) * y ≤ (u : ℝ) * (1 - y) →
          Real.sqrt ((u : ℝ) * x) + Real.sqrt ((v : ℝ) * (1 - x)) ≤
          Real.sqrt ((u : ℝ) * y) + Real.sqrt ((v : ℝ) * (1 - y)) := by
        intro u v x y hx hxy hy hslope
        by_cases hxy_eq : x = y
        · subst hxy_eq; exact le_rfl
        have h1 : Real.sqrt ((v : ℝ) * (1 - x)) - Real.sqrt ((v : ℝ) * (1 - y)) ≤
            Real.sqrt ((u : ℝ) * y) - Real.sqrt ((u : ℝ) * x) := by
          set A := Real.sqrt ((u : ℝ) * y) + Real.sqrt ((u : ℝ) * x)
          set B := Real.sqrt ((v : ℝ) * (1 - x)) + Real.sqrt ((v : ℝ) * (1 - y))
          have hpos_den : 0 ≤ A * B := by dsimp only [A, B]; positivity
          have hy0 : 0 ≤ y := le_trans hx hxy
          have h1y0 : 0 ≤ 1 - y := by linarith
          have h1x0 : 0 ≤ 1 - x := by linarith
          have hmul_u : (Real.sqrt ((u : ℝ) * y) - Real.sqrt ((u : ℝ) * x)) * A = (u : ℝ) * (y - x) := by
            have s1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hy0)
            have s2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hx)
            dsimp only [A]; nlinarith
          have hmul_v : (Real.sqrt ((v : ℝ) * (1 - x)) - Real.sqrt ((v : ℝ) * (1 - y))) * B = (v : ℝ) * (y - x) := by
            have s1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) v) h1x0)
            have s2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) v) h1y0)
            dsimp only [B]; nlinarith
          have hge1 : Real.sqrt ((v : ℝ) * y) ≤ Real.sqrt ((u : ℝ) * (1 - y)) := Real.sqrt_le_sqrt hslope
          have hge2 : Real.sqrt ((v : ℝ) * x) ≤ Real.sqrt ((u : ℝ) * (1 - x)) :=
            Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v])
          have hcomp : (v : ℝ) * A ≤ (u : ℝ) * B := by
            dsimp only [A, B]
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
                Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
            have ha : Real.sqrt (v : ℝ) * Real.sqrt y ≤ Real.sqrt (u : ℝ) * Real.sqrt (1 - y) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]; exact hge1
            have hb : Real.sqrt (v : ℝ) * Real.sqrt x ≤ Real.sqrt (u : ℝ) * Real.sqrt (1 - x) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]; exact hge2
            have hu_sq : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
            have hv_sq : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
            have h1' : (v : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt y) ≤ (u : ℝ) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - y)) := by
              have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ) by positivity)
              have hL : (Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (v : ℝ) * Real.sqrt y) =
                  (v : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt y) := by
                calc _ = (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (u : ℝ) * Real.sqrt y) := by ring
                  _ = _ := by rw [hv_sq]
              have hR : (Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (u : ℝ) * Real.sqrt (1 - y)) =
                  (u : ℝ) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - y)) := by
                calc _ = (Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ)) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - y)) := by ring
                  _ = _ := by rw [hu_sq]
              rwa [hL, hR] at hm
            have h2' : (v : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt x) ≤ (u : ℝ) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - x)) := by
              have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ) by positivity)
              have hL : (Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (v : ℝ) * Real.sqrt x) =
                  (v : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt x) := by
                calc _ = (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (u : ℝ) * Real.sqrt x) := by ring
                  _ = _ := by rw [hv_sq]
              have hR : (Real.sqrt (u : ℝ) * Real.sqrt (v : ℝ)) * (Real.sqrt (u : ℝ) * Real.sqrt (1 - x)) =
                  (u : ℝ) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - x)) := by
                calc _ = (Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ)) * (Real.sqrt (v : ℝ) * Real.sqrt (1 - x)) := by ring
                  _ = _ := by rw [hu_sq]
              rwa [hL, hR] at hm
            linarith
          by_cases hden0 : A * B = 0
          · rcases mul_eq_zero.mp hden0 with h0a | h0b
            · have h0y : Real.sqrt ((u : ℝ) * y) = 0 := by
                dsimp only [A] at h0a
                linarith [Real.sqrt_nonneg ((u : ℝ) * y), Real.sqrt_nonneg ((u : ℝ) * x)]
              have hy_pos : 0 < y := lt_of_le_of_lt hx (lt_of_le_of_ne hxy hxy_eq)
              have hu_0 : (u : ℝ) = 0 :=
                (mul_eq_zero.mp ((Real.sqrt_eq_zero (mul_nonneg (Nat.cast_nonneg _) hy0)).mp h0y)).resolve_right (ne_of_gt hy_pos)
              have hv_0 : (v : ℝ) = 0 := by
                rw [hu_0, zero_mul] at hslope
                have hnn : 0 ≤ (v : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy0
                exact (mul_eq_zero.mp (le_antisymm hslope hnn)).resolve_right (ne_of_gt hy_pos)
              simp [hu_0, hv_0]
            · have h0x : Real.sqrt ((v : ℝ) * (1 - x)) = 0 := by
                dsimp only [B] at h0b
                linarith [Real.sqrt_nonneg ((v : ℝ) * (1 - x)), Real.sqrt_nonneg ((v : ℝ) * (1 - y))]
              have h0y : Real.sqrt ((v : ℝ) * (1 - y)) = 0 := by
                dsimp only [B] at h0b
                linarith [Real.sqrt_nonneg ((v : ℝ) * (1 - x)), Real.sqrt_nonneg ((v : ℝ) * (1 - y))]
              rw [h0x, h0y, sub_self]
              exact sub_nonneg.mpr (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)))
          · have hden_pos : 0 < A * B := lt_of_le_of_ne hpos_den (Ne.symm hden0)
            have hprod : (Real.sqrt ((v : ℝ) * (1 - x)) - Real.sqrt ((v : ℝ) * (1 - y))) * (A * B) ≤
                (Real.sqrt ((u : ℝ) * y) - Real.sqrt ((u : ℝ) * x)) * (A * B) := by
              calc (Real.sqrt ((v : ℝ) * (1 - x)) - Real.sqrt ((v : ℝ) * (1 - y))) * (A * B)
                  = ((Real.sqrt ((v : ℝ) * (1 - x)) - Real.sqrt ((v : ℝ) * (1 - y))) * B) * A := by ring
                _ = (y - x) * ((v : ℝ) * A) := by rw [hmul_v]; ring
                _ ≤ (y - x) * ((u : ℝ) * B) := mul_le_mul_of_nonneg_left hcomp (by linarith)
                _ = ((Real.sqrt ((u : ℝ) * y) - Real.sqrt ((u : ℝ) * x)) * A) * B := by rw [hmul_u]; ring
                _ = (Real.sqrt ((u : ℝ) * y) - Real.sqrt ((u : ℝ) * x)) * (A * B) := by ring
            exact le_of_mul_le_mul_right hprod hden_pos
        linarith
      rcases hcases with hlt_peak | hgt_peak
      · -- Increasing on `[lo/1000, hi/1000]`: `g(p) ≤ g(hi/1000)`!
        have hslope : (c1 : ℝ) * ((hi : ℝ) / 1000) ≤ (c0 : ℝ) * (1 - (hi : ℝ) / 1000) := by
          have : ((hi * (c0 + c1) : ℕ) : ℝ) < ((1000 * c0 : ℕ) : ℝ) := by exact_mod_cast hlt_peak
          push_cast at this; linarith
        have hhi_le1000 : hi ≤ 1000 := by omega
        have hhiR : (hi : ℝ) ≤ 1000 := by exact_mod_cast hhi_le1000
        have hle := hinc c0 c1 p ((hi : ℝ) / 1000) hp_nn hhi (by linarith) hslope
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        linarith
      · -- Decreasing on `[lo/1000, hi/1000]`: substitute `q = 1 - p` (`c0 ↔ c1`), `g(p) ≤ g(lo/1000)`!
        have hslope' : (c0 : ℝ) * (1 - (lo : ℝ) / 1000) ≤ (c1 : ℝ) * (1 - (1 - (lo : ℝ) / 1000)) := by
          have : ((1000 * c0 : ℕ) : ℝ) < ((lo * (c0 + c1) : ℕ) : ℝ) := by exact_mod_cast hgt_peak
          push_cast at this; linarith
        have hle_sym := hinc c1 c0 (1 - p) (1 - (lo : ℝ) / 1000) (by linarith) (by linarith)
          (by linarith [show (0 : ℝ) ≤ (lo : ℝ) / 1000 by positivity]) hslope'
        have h1m1 : (1 : ℝ) - (1 - p) = p := by ring
        have h1m2 : (1 : ℝ) - (1 - (lo : ℝ) / 1000) = (lo : ℝ) / 1000 := by ring
        rw [h1m1, h1m2] at hle_sym
        have hsq := pow_le_pow_left₀ (by positivity) hle_sym 2
        linarith
  · -- `r = 2`: `min 1 p` is increasing on `[0, 1]` (`min 1 (2-p) = 1`), `min 1 (2-p)` is decreasing on `[1, 2]` (`min 1 p = 1`)!
    unfold existZeroK2ExactR at hchk
    simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
    set pStar := min (max 1000 lo) hi
    have hpStar_le : pStar ≤ 2000 := le_trans (min_le_right _ _) hhi_r
    have h1 : min 1 p ≤ ((min 1000 pStar : ℕ) : ℝ) / 1000 ∧
        min 1 ((2 : ℝ) - p) ≤ ((min 1000 (2000 - pStar) : ℕ) : ℝ) / 1000 := by
      dsimp only [pStar]
      by_cases hhi1 : hi ≤ 1000
      · have hpS : min (max 1000 lo) hi = hi := min_eq_right (le_trans hhi1 (le_max_left _ _))
        rw [hpS, min_div_1000, min_div_1000]
        exact ⟨min_le_min (by norm_num) hhi, le_trans (min_le_left _ _) (by rw [le_min_iff]; exact ⟨by norm_num, by rw [Nat.cast_sub (by omega)]; push_cast; linarith [show (hi : ℝ) ≤ 1000 by exact_mod_cast hhi1]⟩)⟩
      · by_cases hlo1 : 1000 ≤ lo
        · have hpS : min (max 1000 lo) hi = lo := by rw [max_eq_right hlo1, min_eq_left hlo_hi]
          rw [hpS, min_div_1000, min_div_1000]
          refine ⟨le_trans (min_le_left _ _) (by rw [le_min_iff]; exact ⟨by norm_num, by linarith [show (1000 : ℝ) ≤ (lo : ℝ) by exact_mod_cast hlo1]⟩),
            min_le_min (by norm_num) (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)⟩
        · have hpS : min (max 1000 lo) hi = 1000 := by rw [max_eq_left (by omega), min_eq_left (by omega)]
          rw [hpS]; constructor <;> [exact le_trans (min_le_left _ _) (by norm_num); exact le_trans (min_le_left _ _) (by norm_num)]
    have hex := existZeroK2_sound hchk (by positivity : (0 : ℝ) ≤ (pStar : ℝ) / 1000)
      (by positivity : (0 : ℝ) ≤ ((2000 - pStar : ℕ) : ℝ) / 1000) le_rfl le_rfl
    have hle_min : min 1 ((pStar : ℝ) / 1000) = ((min 1000 pStar : ℕ) : ℝ) / 1000 ∧
        min 1 (((2000 - pStar : ℕ) : ℝ) / 1000) = ((min 1000 (2000 - pStar) : ℕ) : ℝ) / 1000 := by
      have h1000 : ((1000 : ℕ) : ℝ) / 1000 = 1 := by norm_num
      constructor
      · conv_rhs => rw [min_div_1000, h1000]
      · conv_rhs => rw [min_div_1000, h1000]
    rw [hle_min.1, hle_min.2] at hex
    have hle : Real.sqrt ((c0 : ℝ) * min 1 p) + Real.sqrt ((c1 : ℝ) * min 1 ((2 : ℝ) - p)) ≤
        Real.sqrt ((c0 : ℝ) * (((min 1000 pStar : ℕ) : ℝ) / 1000)) +
        Real.sqrt ((c1 : ℝ) * (((min 1000 (2000 - pStar) : ℕ) : ℝ) / 1000)) :=
      add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg _)))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg _)))
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    linarith

end V3Bridge

/-! ## §7c. `enumSigs_spec`, `wt3TableCap_sound`, `globalSfCap_sound` & `bucketCapExact*_sound` -/

section V3BucketSoundness

/-- `checkIntervalCover` soundness (exact contiguous interval cover of `[reqLo/1000, reqHi/1000]` with `b ≤ reqHi`). -/
lemma checkIntervalCover_sound {α : Type} {reqLo reqHi : ℕ} {checkItem : ℕ → ℕ → α → Bool}
    {boxes : List (ℕ × ℕ × α)} (hchk : checkIntervalCover reqLo reqHi checkItem boxes = true)
    {x : ℝ} (hlo : (reqLo : ℝ) / 1000 ≤ x) (hhi : x ≤ (reqHi : ℝ) / 1000) :
    ∃ a b item, (a, b, item) ∈ boxes ∧ a ≤ b ∧ b ≤ reqHi ∧
      (a : ℝ) / 1000 ≤ x ∧ x ≤ (b : ℝ) / 1000 ∧ checkItem a b item = true := by
  have hgo : ∀ (prevB : ℕ) (xs : List (ℕ × ℕ × α)),
      checkIntervalCover.go reqHi checkItem prevB xs = true →
      (prevB : ℝ) / 1000 < x →
      ∃ a b item, (a, b, item) ∈ xs ∧ a ≤ b ∧ b ≤ reqHi ∧
        (a : ℝ) / 1000 ≤ x ∧ x ≤ (b : ℝ) / 1000 ∧ checkItem a b item = true := by
    intro prevB xs
    induction xs generalizing prevB with
    | nil =>
      intro h hlt
      unfold checkIntervalCover.go at h
      simp only [decide_eq_true_eq] at h
      have : (reqHi : ℝ) / 1000 ≤ (prevB : ℝ) / 1000 := by
        have : (reqHi : ℝ) ≤ (prevB : ℝ) := by exact_mod_cast h
        linarith
      linarith
    | cons hd tl ih =>
      rcases hd with ⟨a', b', x'⟩
      intro h hlt
      unfold checkIntervalCover.go at h
      by_cases hbad1 : (prevB < a' || b' < a' || reqHi < b') = true
      · simp [hbad1] at h
      · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at h
        have hba : a' ≤ prevB ∧ a' ≤ b' ∧ b' ≤ reqHi := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad1; omega
        by_cases hit : checkItem a' b' x' = true
        · simp only [hit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hxb : x ≤ (b' : ℝ) / 1000
          · refine ⟨a', b', x', by simp, hba.2.1, hba.2.2, ?_, hxb, hit⟩
            have : (a' : ℝ) / 1000 ≤ (prevB : ℝ) / 1000 := by
              have : (a' : ℝ) ≤ (prevB : ℝ) := by exact_mod_cast hba.1
              linarith
            linarith
          · obtain ⟨a, b, item, hmem, hab, hbhi, hax, hbx, hci⟩ := ih b' h (lt_of_not_ge hxb)
            exact ⟨a, b, item, by simp [hmem], hab, hbhi, hax, hbx, hci⟩
        · have hitf : checkItem a' b' x' = false := Bool.eq_false_iff.mpr hit
          simp [hitf] at h
  cases boxes with
  | nil =>
    unfold checkIntervalCover at hchk
    simp only [decide_eq_true_eq] at hchk
    have : (reqHi : ℝ) < (reqLo : ℝ) := by exact_mod_cast hchk
    linarith
  | cons hd tl =>
    rcases hd with ⟨a, b, item⟩
    unfold checkIntervalCover at hchk
    by_cases h1 : reqLo < a
    · simp [h1] at hchk
    · simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : (b < a || reqHi < b) = true
      · simp [h2] at hchk
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
        have hba : a ≤ b ∧ b ≤ reqHi := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h2; omega
        by_cases hit : checkItem a b item = true
        · simp only [hit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hxb : x ≤ (b : ℝ) / 1000
          · refine ⟨a, b, item, by simp, hba.1, hba.2, ?_, hxb, hit⟩
            have : (a : ℝ) / 1000 ≤ (reqLo : ℝ) / 1000 := by
              have : (a : ℝ) ≤ (reqLo : ℝ) := by exact_mod_cast (show a ≤ reqLo by omega)
              linarith
            linarith
          · obtain ⟨a', b', it', hmem, hab, hbhi, hax, hbx, hci⟩ := hgo b tl hchk (lt_of_not_ge hxb)
            exact ⟨a', b', it', by simp [hmem], hab, hbhi, hax, hbx, hci⟩
        · have hitf : checkItem a b item = false := Bool.eq_false_iff.mpr hit
          simp [hitf] at hchk

/-- Soundness of `existZeroK3` (with explicit `a_g ≤ u_g * u_g` checks). -/
lemma existZeroK3_sound {c0 c1 c2 hi0 hi1 hi2 qNum : ℕ}
    (hchk : existZeroK3 c0 c1 c2 hi0 hi1 hi2 qNum = true)
    {p0 p1 p2 : ℝ} (hp0_nn : 0 ≤ p0) (hp1_nn : 0 ≤ p1) (hp2_nn : 0 ≤ p2)
    (hp0_le : p0 ≤ (hi0 : ℝ) / 1000) (hp1_le : p1 ≤ (hi1 : ℝ) / 1000) (hp2_le : p2 ≤ (hi2 : ℝ) / 1000) :
    (Real.sqrt ((c0 : ℝ) * min 1 p0) + Real.sqrt ((c1 : ℝ) * min 1 p1) +
      Real.sqrt ((c2 : ℝ) * min 1 p2)) ^ 2 < (qNum : ℝ) / 1000 := by
  unfold existZeroK3 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hu0, hu1⟩, hu2⟩, hsq⟩ := hchk
  set u0 := ceilSqrt (1000 * c0 * min 1000 hi0)
  set u1 := ceilSqrt (1000 * c1 * min 1000 hi1)
  set u2 := ceilSqrt (1000 * c2 * min 1000 hi2)
  have hle_u : ∀ (c hi u : ℕ) (p : ℝ), 0 ≤ p → p ≤ (hi : ℝ) / 1000 →
      1000 * c * min 1000 hi ≤ u * u →
      Real.sqrt ((c : ℝ) * min 1 p) ≤ (u : ℝ) / 1000 := by
    intro c hi u p _ hp hu
    have hmin : min 1 p ≤ ((min 1000 hi : ℕ) : ℝ) / 1000 := by
      rw [min_div_1000]
      exact min_le_min (by norm_num) hp
    have h1 : (c : ℝ) * min 1 p ≤ ((u : ℝ) / 1000) ^ 2 := by
      have huR : (1000 : ℝ) * (c : ℝ) * ((min 1000 hi : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by
        have hL : (1000 : ℝ) * (c : ℝ) * ((min 1000 hi : ℕ) : ℝ) = ((1000 * c * min 1000 hi : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul]; norm_num
        have hR : (u : ℝ) ^ 2 = ((u * u : ℕ) : ℝ) := by rw [sq, Nat.cast_mul]
        rw [hL, hR]; exact_mod_cast hu
      have h2 : (c : ℝ) * min 1 p ≤ (c : ℝ) * (((min 1000 hi : ℕ) : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)
      have h3 : (c : ℝ) * (((min 1000 hi : ℕ) : ℝ) / 1000) ≤ ((u : ℝ) / 1000) ^ 2 := by
        rw [div_pow]; linarith
      exact le_trans h2 h3
    calc Real.sqrt ((c : ℝ) * min 1 p) ≤ Real.sqrt (((u : ℝ) / 1000) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (u : ℝ) / 1000 := Real.sqrt_sq (by positivity)
  have h0 := hle_u c0 hi0 u0 p0 hp0_nn hp0_le hu0
  have h1 := hle_u c1 hi1 u1 p1 hp1_nn hp1_le hu1
  have h2 := hle_u c2 hi2 u2 p2 hp2_nn hp2_le hu2
  have hsum : Real.sqrt ((c0 : ℝ) * min 1 p0) + Real.sqrt ((c1 : ℝ) * min 1 p1) +
      Real.sqrt ((c2 : ℝ) * min 1 p2) ≤ ((u0 + u1 + u2 : ℕ) : ℝ) / 1000 := by
    push_cast; linarith
  have hsqR : ((u0 + u1 + u2 : ℕ) : ℝ) ^ 2 < 1000 * (qNum : ℝ) := by
    have : (((u0 + u1 + u2) * (u0 + u1 + u2) : ℕ) : ℝ) < ((1000 * qNum : ℕ) : ℝ) := by exact_mod_cast hsq
    rw [Nat.cast_mul, ← sq, Nat.cast_mul] at this
    have h1000 : ((1000 : ℕ) : ℝ) = (1000 : ℝ) := by norm_num
    rw [h1000] at this; exact this
  have hp2' := pow_le_pow_left₀ (by positivity) hsum 2
  have hdiv : (((u0 + u1 + u2 : ℕ) : ℝ) / 1000) ^ 2 < (qNum : ℝ) / 1000 := by
    rw [div_pow]; linarith
  exact lt_of_le_of_lt hp2' hdiv

/-- Well-formedness predicate for a `SigInfo` relative to `runs`. -/
def SigInfoWF (runs : List (ℕ × ℕ)) (b : SigInfo) : Prop :=
  b.sig.length = runs.length ∧
  b.cGrp.length = runs.length ∧
  b.qGrp.length = runs.length ∧
  b.N = (b.sig.map orbitCardGroup).prod ∧
  b.ss = b.cGrp.sum ∧
  (∀ g (hg : g < runs.length),
    let s_g := (runs[g]'hg).1
    let n_g := (runs[g]'hg).2
    let m_g := b.sig.getD g []
    m_g.length = n_g ∧ m_g.Pairwise (· ≥ ·) ∧
    b.cGrp.getD g 0 = s_g * (m_g.map fun a => a * a).sum ∧
    b.qGrp.getD g 0 = s_g * s_g * (m_g.map fun a => a * a * a * a).sum) ∧
  b.sk = (b.sig.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum ∧
  (b.allUnit = true ↔ ∀ m ∈ b.sig, ∀ a ∈ m, a ≤ 1) ∧
  b.mOff = computeMOff runs b.sig b.ss ∧
  b.uc = ((runs.zip b.cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun acc ((_, ng), _) => acc + ng) 0 ∧
  b.smb = ((runs.zip b.cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun acc ((sg, _), _) => max acc sg) 0

/-- Helper: `foldl (fun acc x => acc + f x) init l = init + (l.map f).sum`. -/
lemma foldl_add_eq {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- Helper: `foldl (fun acc x => max acc (f x)) init l` dominates every `f x` for `x ∈ l`. -/
lemma foldl_max_ge_mem {α : Type} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l) (init : ℕ) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hmono : ∀ (xs : List α) (z : ℕ), z ≤ xs.foldl (fun acc u => max acc (f u)) z := by
        intro xs; induction xs with
        | nil => intro z; exact le_rfl
        | cons u us ihu => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left z (f u)) (ihu _)
      exact le_trans (le_max_right init (f x)) (hmono ys _)
    · exact ih hmem _

/-- Soundness of `hetCsCap` on any subset `C_b ⊆ sigOrbit runs sFn b.sig`. -/
lemma hetCsCap_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (_hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    {q1 : ℕ}
    {C_b : Finset (Fin j → ℤ)}
    (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ hetCsCap b.N b.ss b.mOff q1 := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold hetCsCap
  split_ifs with hq_le hq_gt
  · exact hcard_N
  · -- `1000 * b.ss < q1`: Cauchy-Schwarz shows `C_b = ∅`!
    have hemp : C_b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hss_eq : ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.ss : ℝ) := by
        have hsum := sigOrbit_grp_sum hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1) (hC_sub hc)
          (fun a => a * a)
        -- Sum over groups `g : Fin runs.length`:
        have htot : ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 =
            ∑ g : Fin runs.length, ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              (sFn i : ℝ) * (c i : ℝ) ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        rw [htot]
        have hgrp_val : ∀ g : Fin runs.length,
            ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.cGrp.getD g.1 0 : ℝ) := fun g => by
          have hs_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              sFn i = (runs[g.1]'g.2).1 := fun i hi => (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
          have hsq : ∀ i : Fin j, (c i : ℝ) ^ 2 = ((c i).natAbs * (c i).natAbs : ℕ) := fun i => by
            push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← sq, sq_abs]
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (sFn i : ℝ) * (c i : ℝ) ^ 2
              = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
                  ((runs[g.1]'g.2).1 : ℝ) * (((c i).natAbs * (c i).natAbs : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun i hi => by rw [hs_eq i hi, hsq i]
            _ = ((runs[g.1]'g.2).1 : ℝ) * (((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
                  (c i).natAbs * (c i).natAbs : ℕ) : ℝ)) := by rw [← Finset.mul_sum]; push_cast; rfl
            _ = ((runs[g.1]'g.2).1 * ((b.sig.getD g.1 []).map fun a => a * a).sum : ℕ) := by
                rw [hsum g]; push_cast; rfl
            _ = (b.cGrp.getD g.1 0 : ℝ) := by rw [(hwf.2.2.2.2.2.1 g.1 g.2).2.2.1]
        simp_rw [hgrp_val, hwf.2.2.2.2.1, ← Nat.cast_sum]
        congr 1
        exact sum_getD_eq_list_sum hwf.2.1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 (fun i => Real.sqrt (sFn i) * (c i : ℝ))
      have hnorm : ∑ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (b.ss : ℝ) := by
        rw [← hss_eq]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hdot : ∑ i : Fin j, u1 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
          ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hdot, hu1, hnorm, one_mul] at hcs
      have hq := hC_q1 c hc
      have hlt : (b.ss : ℝ) < (q1 : ℝ) / 1000 := by
        have : ((1000 * b.ss : ℕ) : ℝ) < (q1 : ℝ) := by exact_mod_cast hq_gt
        push_cast at this; linarith
      linarith
    rw [hemp]; simp
  · push Not at hq_le hq_gt
    refine le_min hcard_N ?_
    have hss_ge : b.mOff ≤ b.ss := by
      rw [hwf.2.2.2.2.2.2.2.2.1]; unfold computeMOff; exact Nat.sub_le _ _
    have hq_sub : (q1 : ℝ) / 1000 - (b.mOff : ℝ) > 0 := by
      have : ((1000 * b.mOff : ℕ) : ℝ) < (q1 : ℝ) := by exact_mod_cast hq_le
      push_cast at this; linarith
    -- Symmetrize `C_b` into negation-closed `S ⊆ sigOrbit`:
    let S : Finset (Fin j → ℤ) := C_b ∪ C_b.image Neg.neg
    have hC_le_S : C_b.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
    have hS_sub : S ⊆ sigOrbit runs sFn b.sig := by
      intro c hc
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact hC_sub h1
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        -- `-c'` has identical `natAbs` everywhere, hence identical `sigOfVec`!
        have hmem := hC_sub hc'
        rw [mem_sigOrbit_iff hs_runs hwf.1] at hmem ⊢
        intro g
        have hneg : ∀ i : Fin j, ((-c') i).natAbs = (c' i).natAbs := fun i => by simp
        simpa [grpSlice, grpSliceRaw] using hmem g
    have hS_neg : ∀ c ∈ S, -c ∈ S := fun c hc => by
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        rw [neg_neg]; exact Finset.mem_union_left _ hc'
    have hS_q1 : ∀ c ∈ S, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := by
      intro c hc
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact hC_q1 c h1
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        have hneg : ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * ((-c' : Fin j → ℤ) i : ℝ) =
            -(∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c' i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by simp
        rw [hneg, neg_sq]; exact hC_q1 c' hc'
    -- Every `c ∈ S` has norm^2 = `b.ss` and `0 ∉ S` (since `q1 > 1000 * mOff ≥ 0`, so `q1 > 0`!):
    have hS_nz : (0 : Fin j → ℤ) ∉ S := fun h0 => by
      have hq := hS_q1 0 h0; simp at hq
      have : (0 : ℝ) < (q1 : ℝ) / 1000 := by
        have : 0 < q1 := by omega
        positivity
      linarith
    have hS_even : ∃ m : ℕ, S.card = 2 * m := even_card_of_neg_closed S (fun c hc h0 => hS_nz (h0 ▸ hc)) hS_neg
    obtain ⟨m, hm_card⟩ := hS_even
    -- Apply `card_het_cone_le`!
    have hnorm_S : ∀ c ∈ S, ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.ss : ℝ) := by
      intro c hc
      have hsum := sigOrbit_grp_sum hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1) (hS_sub hc) (fun a => a * a)
      have htot : ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 =
          ∑ g : Fin runs.length, ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            (sFn i : ℝ) * (c i : ℝ) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [htot]
      have hgrp_val : ∀ g : Fin runs.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.cGrp.getD g.1 0 : ℝ) := fun g => by
        have hs_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            sFn i = (runs[g.1]'g.2).1 := fun i hi => (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
        have hsq : ∀ i : Fin j, (c i : ℝ) ^ 2 = ((c i).natAbs * (c i).natAbs : ℕ) := fun i => by
          push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← sq, sq_abs]
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (sFn i : ℝ) * (c i : ℝ) ^ 2
            = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
                ((runs[g.1]'g.2).1 : ℝ) * (((c i).natAbs * (c i).natAbs : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun i hi => by rw [hs_eq i hi, hsq i]
          _ = ((runs[g.1]'g.2).1 : ℝ) * (((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
                (c i).natAbs * (c i).natAbs : ℕ) : ℝ)) := by rw [← Finset.mul_sum]; push_cast; rfl
          _ = ((runs[g.1]'g.2).1 * ((b.sig.getD g.1 []).map fun a => a * a).sum : ℕ) := by
              rw [hsum g]; push_cast; rfl
          _ = (b.cGrp.getD g.1 0 : ℝ) := by rw [(hwf.2.2.2.2.2.1 g.1 g.2).2.2.1]
      simp_rw [hgrp_val, hwf.2.2.2.2.1, ← Nat.cast_sum]
      congr 1
      exact sum_getD_eq_list_sum hwf.2.1
    have hmoff_S : ∀ c1 ∈ S, ∀ c2 ∈ S, c1 ≠ c2 → c1 ≠ -c2 →
        |∑ i : Fin j, (sFn i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ)| ≤ (b.mOff : ℝ) := by
      intro c1 hc1 c2 hc2 hne1 hne2
      rw [hwf.2.2.2.2.2.2.2.2.1]
      have hss_z : ∑ i : Fin j, sFn i * (c1 i).natAbs ^ 2 = b.ss := by
        have hR := hnorm_S c1 hc1
        have hcast : ((∑ i : Fin j, sFn i * (c1 i).natAbs ^ 2 : ℕ) : ℝ) = (b.ss : ℝ) := by
          rw [← hR]; push_cast; refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact_mod_cast hcast
      exact sigOrbit_mOff_le hs_runs hruns_pos hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1)
        (fun g hg => (hwf.2.2.2.2.2.1 g hg).2.1) (hS_sub hc1) (hS_sub hc2) hne1 hne2 hss_z
    have hhet := (card_het_cone_le (le_of_eq hu1) S hnorm_S (fun c1 hc1 c2 hc2 h1 h2 => hmoff_S c1 hc1 c2 hc2 h1.symm (fun h => h2 (by rw [h, neg_neg]))) hS_q1).2
      (by omega) hss_ge
    exact le_trans hC_le_S hhet

/-- Soundness of `wt3TableCap` reusing `RelationCapsSpecCone.card_wt3_cone_le_coneWt3Cap`. -/
lemma wt3TableCap_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    {q1 : ℕ}
    {C_b : Finset (Fin j → ℤ)}
    (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ wt3TableCap b q1 := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold wt3TableCap
  split_ifs with hskip
  · exact hcard_N
  · simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hskip
    push Not at hskip
    obtain ⟨⟨⟨⟨hsk3, hau⟩, hq1_nz⟩, hsmb_nz⟩, huc11⟩ := hskip
    have hauT : b.allUnit = true := by cases h : b.allUnit <;> simp_all
    refine le_min hcard_N ?_
    -- Active coordinate set `U := {i : Fin j | 0 < b.cGrp.getD (grpOfRuns runs hs_runs i).1 0}`:
    let U : Finset (Fin j) := Finset.univ.filter fun i => 0 < b.cGrp.getD (grpOfRuns runs hs_runs i).1 0
    have hU_card : U.card = b.uc := by
      have hpart : U.card = ∑ g : Fin runs.length,
          (U.filter fun i => grpOfRuns runs hs_runs i = g).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp
        · intro g1 _ g2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      have hfib : ∀ g : Fin runs.length,
          (U.filter fun i => grpOfRuns runs hs_runs i = g).card =
            if 0 < b.cGrp.getD g.1 0 then (runs[g.1]'g.2).2 else 0 := fun g => by
        by_cases hcg : 0 < b.cGrp.getD g.1 0
        · simp only [hcg, ↓reduceIte]
          have heq : U.filter (fun i => grpOfRuns runs hs_runs i = g) =
              Finset.univ.filter (fun i => grpOfRuns runs hs_runs i = g) := by
            ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor; · exact fun h => h.2
            · intro hg; exact ⟨by rw [hg]; exact hcg, hg⟩
          rw [heq, grpOfRuns_card hs_runs g]
        · simp only [hcg, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h2 := (Finset.mem_filter.mp hi).2
          rw [h2] at h1; exact hcg h1
      simp_rw [hfib, hwf.2.2.2.2.2.2.2.2.2.1, foldl_add_eq, zero_add]
      -- Match `∑ g : Fin runs.length, if 0 < b.cGrp.getD g.1 0 then runs[g].2 else 0` with `((runs.zip b.cGrp).filter ...).map ... .sum`
      have hlen : runs.length = b.cGrp.length := hwf.2.1.symm
      have hzip : ∀ (l1 : List (ℕ × ℕ)) (l2 : List ℕ), l1.length = l2.length →
          (((l1.zip l2).filter fun (_, cg) => decide (0 < cg)).map fun ((_, ng), _) => ng).sum =
            ∑ g : Fin l1.length, if 0 < l2.getD g.1 0 then (l1[g.1]'g.2).2 else 0 := by
        intro l1; induction l1 with
        | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
        | cons x xs ih =>
          intro l2 h; cases l2 with
          | nil => simp at h
          | cons y ys =>
            simp only [List.zip_cons_cons, List.filter_cons, List.length_cons, Fin.sum_univ_succ]
            have ih' := ih ys (by simpa using h)
            by_cases hy : 0 < y
            · simp [hy, ih']
            · simp [hy, ih']
      exact (hzip runs b.cGrp hlen).symm
    -- Every `i ∈ U` has `sFn i ≤ b.smb`:
    have hU_smb : ∀ i ∈ U, sFn i ≤ b.smb := fun i hi => by
      set g := grpOfRuns runs hs_runs i
      have hcg : 0 < b.cGrp.getD g.1 0 := (Finset.mem_filter.mp hi).2
      have hsi : sFn i = (runs[g.1]'g.2).1 := (grpOfRuns_iff hs_runs i g).mp rfl |>.2
      rw [hsi, hwf.2.2.2.2.2.2.2.2.2.2]
      have hmem : (runs[g.1]'g.2, b.cGrp.getD g.1 0) ∈ (runs.zip b.cGrp).filter (fun (_, cg) => decide (0 < cg)) := by
        rw [List.mem_filter]; refine ⟨?_, decide_eq_true hcg⟩
        rw [List.mem_iff_getElem]
        have hg2 : g.1 < b.cGrp.length := by rw [hwf.2.1]; exact g.2
        refine ⟨g.1, by simp [g.2, hg2], ?_⟩
        rw [List.getElem_zip]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg2]
      exact foldl_max_ge_mem (fun ((sg, _), _) => sg) hmem 0
    -- Every `c ∈ C_b` vanishes outside `U`, is ternary (`-1, 0, 1`), and has L1 weight 3!
    have hC_props : ∀ c ∈ C_b, (∀ i : Fin j, i ∉ U → c i = 0) ∧
        (∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧
        (∑ i : Fin j, (c i).natAbs = 3) := by
      intro c hc
      have hmem := (mem_sigOrbit_iff hs_runs hwf.1).mp (hC_sub hc)
      have hunit : ∀ i : Fin j, (c i).natAbs ≤ 1 := fun i => by
        set g := grpOfRuns runs hs_runs i
        have hperm := sortDesc_perm (grpSlice hs_runs c g)
        rw [show sortDesc (grpSlice hs_runs c g) = b.sig.getD g.1 [] from hmem g] at hperm
        have hin : (c i).natAbs ∈ b.sig.getD g.1 [] := by
          rw [hperm.mem_iff]
          unfold grpSlice
          rw [List.mem_ofFn]
          have hbounds := (grpOfRuns_iff hs_runs i g).mp rfl |>.1
          refine ⟨⟨i.1 - grpStart runs g.1, by omega⟩, ?_⟩
          simp only [grpSliceRaw]
          congr 2; exact Fin.ext (by dsimp; omega)
        have hbg_mem : b.sig.getD g.1 [] ∈ b.sig := by
          have hg' : g.1 < b.sig.length := by rw [hwf.1]; exact g.2
          simp [List.getD_eq_getElem?_getD, hg']
        exact hwf.2.2.2.2.2.2.2.1.mp hauT _ hbg_mem _ hin
      refine ⟨fun i hiU => ?_, fun i => by have := hunit i; omega, ?_⟩
      · -- `i ∉ U` means `cGrp[g] = 0`, so `∑_{i' ∈ g} (c i')^2 = 0`, hence `c i = 0`!
        set g := grpOfRuns runs hs_runs i
        have hcg0 : b.cGrp.getD g.1 0 = 0 := by
          have hnot : ¬ (0 < b.cGrp.getD g.1 0) := fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        have hsg_pos : 0 < (runs[g.1]'g.2).1 := by
          have := hs_pos i; rw [(grpOfRuns_iff hs_runs i g).mp rfl |>.2] at this; exact this
        have hsum_g := sigOrbit_grp_sum hs_runs hwf.1 (fun g' hg' => (hwf.2.2.2.2.2.1 g' hg').1) (hC_sub hc) (fun a => a * a) g
        have hcg_eq := (hwf.2.2.2.2.2.1 g.1 g.2).2.2.1
        rw [hcg0] at hcg_eq
        have hmap0 : ((b.sig.getD g.1 []).map fun a => a * a).sum = 0 := by nlinarith
        rw [hmap0] at hsum_g
        have hle := Finset.single_le_sum (f := fun k : Fin j => (c k).natAbs * (c k).natAbs)
          (s := Finset.univ.filter fun k : Fin j => grpOfRuns runs hs_runs k = g)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
        rw [hsum_g] at hle
        exact Int.natAbs_eq_zero.mp (by nlinarith)
      · -- `∑ i, (c i).natAbs = b.sk = 3` (since `natAbs ≤ 1`, `(c i).natAbs = if c i ≠ 0 then 1 else 0`)!
        have hsum_nz : ∑ i : Fin j, (c i).natAbs = ∑ g : Fin runs.length,
            ((b.sig.getD g.1 []).filter fun a => decide (a ≠ 0)).length := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun g _ => ?_
          have h1 := sigOrbit_grp_sum hs_runs hwf.1 (fun g' hg' => (hwf.2.2.2.2.2.1 g' hg').1)
            (hC_sub hc) (fun a => if a ≠ 0 then 1 else 0) g
          have hLHS : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (c i).natAbs =
              ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
                if (c i).natAbs ≠ 0 then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by have := hunit i; split_ifs <;> omega
          have hRHS : ((b.sig.getD g.1 []).map fun a => if a ≠ 0 then 1 else 0).sum =
              ((b.sig.getD g.1 []).filter fun a => decide (a ≠ 0)).length :=
            sum_map_ne_zero_eq_filter_len _
          rw [hLHS, h1, hRHS]
        rw [hsum_nz, ← hsk3, hwf.2.2.2.2.2.2.1]
        exact sum_map_getD [] (fun m => (m.filter fun a => decide (a ≠ 0)).length) hwf.1
    -- Transfer to `Fin b.uc` via `e : Fin b.uc ≃ U`:
    let e : Fin b.uc ≃ {i : Fin j // i ∈ U} := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
    let u' : Fin b.uc → ℝ := fun k => u1 (e k).1 * Real.sqrt (sFn (e k).1) / Real.sqrt (b.smb : ℝ)
    have hsmb_pos : (0 : ℝ) < (b.smb : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu'_norm : ∑ k : Fin b.uc, (u' k) ^ 2 ≤ 1 := by
      have h1 : ∀ k : Fin b.uc, (u' k) ^ 2 ≤ (u1 (e k).1) ^ 2 := fun k => by
        dsimp only [u']; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        have hle : (sFn (e k).1 : ℝ) ≤ (b.smb : ℝ) := by exact_mod_cast hU_smb (e k).1 (e k).2
        rw [div_le_iff₀ hsmb_pos]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      calc ∑ k : Fin b.uc, (u' k) ^ 2 ≤ ∑ k : Fin b.uc, (u1 (e k).1) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
        _ = ∑ i ∈ U, (u1 i) ^ 2 := by
            rw [← Finset.sum_coe_sort U (fun i => (u1 i) ^ 2)]
            exact Equiv.sum_comp e (fun x : {i : Fin j // i ∈ U} => (u1 x.1) ^ 2)
        _ ≤ ∑ i : Fin j, (u1 i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = 1 := hu1
    let proj : (Fin j → ℤ) → (Fin b.uc → ℤ) := fun c k => c (e k).1
    have hproj_inj : Set.InjOn proj C_b := fun c1 hc1 c2 hc2 heq => by
      funext i
      by_cases hi : i ∈ U
      · have hk := congrFun heq (e.symm ⟨i, hi⟩)
        dsimp only [proj] at hk; rw [Equiv.apply_symm_apply] at hk; exact hk
      · rw [(hC_props c1 hc1).1 i hi, (hC_props c2 hc2).1 i hi]
    let D : Finset (Fin b.uc → ℤ) := C_b.image proj
    rw [← Finset.card_image_of_injOn hproj_inj]
    refine RelationCapsSpecCone.card_wt3_cone_le_coneWt3Cap huc11 u' hu'_norm (by omega) D ?_ ?_ ?_
    · intro d hd k; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd; exact (hC_props c hc).2.1 (e k).1
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have h1 : ∑ k : Fin b.uc, (proj c k).natAbs = ∑ i ∈ U, (c i).natAbs := by
        rw [← Finset.sum_coe_sort U (fun i => (c i).natAbs)]
        exact Equiv.sum_comp e (fun x : {i : Fin j // i ∈ U} => (c x.1).natAbs)
      have h2 : ∑ i ∈ U, (c i).natAbs = ∑ i : Fin j, (c i).natAbs :=
        Finset.sum_subset (Finset.subset_univ U) fun i _ hi => by rw [(hC_props c hc).1 i hi]; simp
      rw [h1, h2, (hC_props c hc).2.2]
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hdot : ∑ k : Fin b.uc, u' k * (proj c k : ℝ) =
          (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) / Real.sqrt (b.smb : ℝ) := by
        have h1 : ∑ k : Fin b.uc, u' k * (proj c k : ℝ) =
            (∑ k : Fin b.uc, u1 (e k).1 * Real.sqrt (sFn (e k).1) * (c (e k).1 : ℝ)) / Real.sqrt (b.smb : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by dsimp only [u', proj]; ring
        rw [h1]; congr 1
        have h2 : ∑ k : Fin b.uc, u1 (e k).1 * Real.sqrt (sFn (e k).1) * (c (e k).1 : ℝ) =
            ∑ i ∈ U, u1 i * Real.sqrt (sFn i) * (c i : ℝ) := by
          rw [← Finset.sum_coe_sort U (fun i => u1 i * Real.sqrt (sFn i) * (c i : ℝ))]
          exact Equiv.sum_comp e (fun x : {i : Fin j // i ∈ U} => u1 x.1 * Real.sqrt (sFn x.1) * (c x.1 : ℝ))
        rw [h2]
        exact Finset.sum_subset (Finset.subset_univ U) fun i _ hi => by rw [(hC_props c hc).1 i hi]; simp
      rw [hdot, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hq := hC_q1 c hc
      rw [show ((1000 * b.smb : ℕ) : ℝ) = 1000 * (b.smb : ℝ) by push_cast; rfl, ← div_div]
      exact div_le_div_of_nonneg_right hq (le_of_lt hsmb_pos)

/-- Helper: `prodDu` is positive when all `n_g > 0`, and divisible by `n_g * max 1 (n_g - 1)` and `n_g * n_h`. -/
lemma prodDu_pos {runs : List (ℕ × ℕ)} (hpos : ∀ p ∈ runs, 0 < p.2) : 0 < prodDu runs := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ), 0 < init → (∀ p ∈ l, 0 < p.2) →
      0 < l.foldl (fun acc (_, ng) => acc * ng * max 1 (ng - 1)) init := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hl
      rw [List.foldl_cons]
      refine ih _ ?_ (fun p hp => hl p (by simp [hp]))
      have hx : 0 < x.2 := hl x (by simp)
      have hm : 0 < max 1 (x.2 - 1) := by omega
      exact Nat.mul_pos (Nat.mul_pos hi hx) hm
  exact hgen runs 1 Nat.zero_lt_one hpos

lemma prodDu_eq_prod (runs : List (ℕ × ℕ)) :
    prodDu runs = (runs.map fun (_, ng) => ng * max 1 (ng - 1)).prod := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc (_, ng) => acc * ng * max 1 (ng - 1)) init =
        init * (l.map fun (_, ng) => ng * max 1 (ng - 1)).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring
  rw [prodDu, hgen, one_mul]

lemma prodDu_dvd_pair {runs : List (ℕ × ℕ)} {g h : Fin runs.length} (hgh : g ≠ h) :
    (runs[g.1]'g.2).2 * (runs[h.1]'h.2).2 ∣ prodDu runs := by
  rw [prodDu_eq_prod]
  have hprod : (runs.map fun (_, ng) => ng * max 1 (ng - 1)).prod =
      ∏ k : Fin runs.length, (runs[k.1]'k.2).2 * max 1 ((runs[k.1]'k.2).2 - 1) := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi1 _; simp
  rw [hprod]
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin runs.length))
    (fun k => (runs[k.1]'k.2).2 * max 1 ((runs[k.1]'k.2).2 - 1)) (Finset.mem_univ g)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase g)
    (fun k => (runs[k.1]'k.2).2 * max 1 ((runs[k.1]'k.2).2 - 1)) (Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_univ h⟩)
  rw [← h1, ← h2]
  exact ⟨max 1 ((runs[g.1]'g.2).2 - 1) * max 1 ((runs[h.1]'h.2).2 - 1) *
    ∏ k ∈ (Finset.univ.erase g).erase h, (runs[k.1]'k.2).2 * max 1 ((runs[k.1]'k.2).2 - 1), by ring⟩

lemma prodDu_dvd_self {runs : List (ℕ × ℕ)} (g : Fin runs.length) :
    (runs[g.1]'g.2).2 * max 1 ((runs[g.1]'g.2).2 - 1) ∣ prodDu runs := by
  rw [prodDu_eq_prod]
  have hprod : (runs.map fun (_, ng) => ng * max 1 (ng - 1)).prod =
      ∏ k : Fin runs.length, (runs[k.1]'k.2).2 * max 1 ((runs[k.1]'k.2).2 - 1) := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi1 _; simp
  rw [hprod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g)

/-- Key algebraic lemma: `lggNumDen n_g c_g q_g` accurately computes `max(2(c_g^2 - q_g), n_g q_g - c_g^2) / (n_g(n_g - 1))`
and dominates both `2(c_g^2 - q_g)/(n_g(n_g-1))` and `(n_g q_g - c_g^2)/(n_g(n_g-1))` in `ℝ`. -/
lemma lggNumDen_ge {n_g c_g q_g : ℕ} (hn : 2 ≤ n_g) :
    (lggNumDen n_g c_g q_g).2 = n_g * (n_g - 1) ∧
    (2 * ((c_g : ℝ) ^ 2 - (q_g : ℝ)) / ((n_g : ℝ) * ((n_g : ℝ) - 1)) ≤
      ((lggNumDen n_g c_g q_g).1 : ℝ) / ((lggNumDen n_g c_g q_g).2 : ℝ)) ∧
    (((n_g : ℝ) * (q_g : ℝ) - (c_g : ℝ) ^ 2) / ((n_g : ℝ) * ((n_g : ℝ) - 1)) ≤
      ((lggNumDen n_g c_g q_g).1 : ℝ) / ((lggNumDen n_g c_g q_g).2 : ℝ)) := by
  unfold lggNumDen
  have hnot : ¬ n_g ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  have hden : ((n_g * (n_g - 1) : ℕ) : ℝ) = (n_g : ℝ) * ((n_g : ℝ) - 1) := by
    push_cast; rw [Nat.cast_sub (by omega)]; simp
  have hden_pos : (0 : ℝ) < (n_g : ℝ) * ((n_g : ℝ) - 1) := by
    have h2R : (2 : ℝ) ≤ (n_g : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) < (n_g : ℝ) - 1 := by linarith
    positivity
  refine ⟨trivial, ?_, ?_⟩
  · rw [hden]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    have h1 : 2 * (c_g * c_g - q_g) ≤ max (2 * (c_g * c_g - q_g)) (n_g * q_g - c_g * c_g) := le_max_left _ _
    have h2 : (2 : ℝ) * ((c_g : ℝ) ^ 2 - (q_g : ℝ)) ≤ ((2 * (c_g * c_g - q_g) : ℕ) : ℝ) := by
      by_cases hle : q_g ≤ c_g * c_g
      · rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring_nf; exact le_rfl
      · have : (c_g : ℝ) ^ 2 < (q_g : ℝ) := by
          have : ((c_g * c_g : ℕ) : ℝ) < (q_g : ℝ) := by exact_mod_cast (show c_g * c_g < q_g by omega)
          push_cast at this; linarith
        linarith [Nat.cast_nonneg (α := ℝ) (2 * (c_g * c_g - q_g))]
    exact le_trans h2 (by exact_mod_cast h1)
  · rw [hden]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    have h1 : n_g * q_g - c_g * c_g ≤ max (2 * (c_g * c_g - q_g)) (n_g * q_g - c_g * c_g) := le_max_right _ _
    have h2 : (n_g : ℝ) * (q_g : ℝ) - (c_g : ℝ) ^ 2 ≤ ((n_g * q_g - c_g * c_g : ℕ) : ℝ) := by
      by_cases hle : c_g * c_g ≤ n_g * q_g
      · rw [Nat.cast_sub hle]; push_cast; ring_nf; exact le_rfl
      · have : (n_g : ℝ) * (q_g : ℝ) < (c_g : ℝ) ^ 2 := by
          have : ((n_g * q_g : ℕ) : ℝ) < ((c_g * c_g : ℕ) : ℝ) := by exact_mod_cast (show n_g * q_g < c_g * c_g by omega)
          push_cast at this; linarith
        linarith [Nat.cast_nonneg (α := ℝ) (n_g * q_g - c_g * c_g)]
    exact le_trans h2 (by exact_mod_cast h1)

/-- Helper: `sigOrbit` satisfies all hypotheses of `sum_B_quad_fluct_sq_le` with `cg g = b.cGrp.getD g 0` and `qg g = b.qGrp.getD g 0`. -/
lemma sigOrbit_var_params {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b) :
    let B := sigOrbit runs sFn b.sig
    let grp := grpOfRuns runs hs_runs
    let ng : Fin runs.length → ℕ := fun g => (runs[g.1]'g.2).2
    let cg : Fin runs.length → ℝ := fun g => (b.cGrp.getD g.1 0 : ℝ)
    let qg : Fin runs.length → ℝ := fun g => (b.qGrp.getD g.1 0 : ℝ)
    (∀ g, (Finset.univ.filter fun i : Fin j => grp i = g).card = ng g) ∧
    (∀ g, 0 < ng g) ∧
    (∀ c ∈ B, ∀ i : Fin j, Function.update c i (-c i) ∈ B) ∧
    (∀ c ∈ B, ∀ i k : Fin j, grp i = grp k → c ∘ Equiv.swap i k ∈ B) ∧
    (∀ c ∈ B, ∀ g : Fin runs.length,
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => grp i = g), (sFn i : ℝ) * (c i : ℝ) ^ 2 = cg g) ∧
    (∀ c ∈ B, ∀ g : Fin runs.length,
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => grp i = g), ((sFn i : ℝ) * (c i : ℝ) ^ 2) ^ 2 = qg g) := by
  refine ⟨fun g => grpOfRuns_card hs_runs g,
    fun g => (hruns_pos _ (List.getElem_mem g.2)).2,
    fun c hc i => sigOrbit_flip hs_runs hwf.1 hc i,
    fun c hc i k hik => sigOrbit_swap hs_runs hwf.1 hc i k hik,
    fun c hc g => ?_, fun c hc g => ?_⟩
  · have hsum := sigOrbit_grp_sum hs_runs hwf.1 (fun g' hg' => (hwf.2.2.2.2.2.1 g' hg').1) hc (fun a => a * a) g
    have hs_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
        sFn i = (runs[g.1]'g.2).1 := fun i hi => (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
    have hsq : ∀ i : Fin j, (c i : ℝ) ^ 2 = ((c i).natAbs * (c i).natAbs : ℕ) := fun i => by
      push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← sq, sq_abs]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (sFn i : ℝ) * (c i : ℝ) ^ 2
        = ((runs[g.1]'g.2).1 : ℝ) * (((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            (c i).natAbs * (c i).natAbs : ℕ) : ℝ)) := by
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [hs_eq i hi, hsq i]; push_cast; rfl
      _ = ((runs[g.1]'g.2).1 * ((b.sig.getD g.1 []).map fun a => a * a).sum : ℕ) := by rw [hsum]; push_cast; rfl
      _ = (b.cGrp.getD g.1 0 : ℝ) := by rw [(hwf.2.2.2.2.2.1 g.1 g.2).2.2.1]
  · have hsum := sigOrbit_grp_sum hs_runs hwf.1 (fun g' hg' => (hwf.2.2.2.2.2.1 g' hg').1) hc (fun a => a * a * a * a) g
    have hs_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
        sFn i = (runs[g.1]'g.2).1 := fun i hi => (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
    have h4 : ∀ i : Fin j, ((sFn i : ℝ) * (c i : ℝ) ^ 2) ^ 2 =
        (((sFn i) * (sFn i) : ℕ) : ℝ) * (((c i).natAbs * (c i).natAbs * (c i).natAbs * (c i).natAbs : ℕ) : ℝ) := fun i => by
      have hsq : (c i : ℝ) ^ 2 = ((c i).natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      push_cast; rw [hsq]; ring
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), ((sFn i : ℝ) * (c i : ℝ) ^ 2) ^ 2
        = (((runs[g.1]'g.2).1 * (runs[g.1]'g.2).1 : ℕ) : ℝ) *
          (((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              (c i).natAbs * (c i).natAbs * (c i).natAbs * (c i).natAbs : ℕ) : ℝ)) := by
          push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [h4 i, hs_eq i hi]; push_cast; rfl
      _ = (((runs[g.1]'g.2).1 * (runs[g.1]'g.2).1) * ((b.sig.getD g.1 []).map fun a => a * a * a * a).sum : ℕ) := by
          rw [hsum]; push_cast; rfl
      _ = (b.qGrp.getD g.1 0 : ℝ) := by rw [(hwf.2.2.2.2.2.1 g.1 g.2).2.2.2]

/-- Soundness of `globalSfCap` via `card_global_sf_le`! -/
lemma globalSfCap_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {P : Matrix (Fin j) (Fin j) ℝ} (hP_symm : ∀ i k, P i k = P k i)
    {r : ℕ} (hP_tr : ∑ i : Fin j, P i i = (r : ℝ))
    (hP_frob : r < j → ∑ i : Fin j, ∑ k : Fin j,
      (P i k - if i = k then (r : ℝ) / (j : ℝ) else 0) ^ 2 = (r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ))
    (hP_le_norm : ∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P i k * y i * y k ≤ ∑ i : Fin j, (y i) ^ 2)
    {qNum : ℕ}
    {C_b : Finset (Fin j → ℤ)}
    (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q : ∀ c ∈ C_b, (qNum : ℝ) / 1000 ≤
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ))) :
    C_b.card ≤ globalSfCap runs b r qNum := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold globalSfCap
  by_cases hskip : (b.N == 0 || qNum == 0) = true
  · simp [hskip]; exact hcard_N
  simp only [hskip, Bool.false_eq_true, ↓reduceIte]
  have hN_pos : 0 < b.N := by simp at hskip; omega
  have hq_pos : 0 < qNum := by simp at hskip; omega
  set jRuns := runs.foldl (fun acc (_, ng) => acc + ng) 0
  have hjRuns : jRuns = j := by
    dsimp only [jRuns]; rw [foldl_add_eq, zero_add]
    have hlen := congrArg List.length hs_runs
    simp only [List.length_ofFn, List.length_flatMap, List.length_replicate] at hlen
    exact hlen.symm
  by_cases hjr : jRuns ≤ r
  · simp [hjr]; exact hcard_N
  simp only [hjr, ↓reduceIte]
  have hr_lt_j : r < j := by omega
  have hj_pos : 0 < j := by omega
  by_cases hq_gt_ss : 1000 * b.ss < qNum
  · simp only [hq_gt_ss, ↓reduceIte]
    have hemp : C_b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have h1 := hP_le_norm (fun i => Real.sqrt (sFn i) * (c i : ℝ))
      obtain ⟨_, _, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
      have hss_eq : ∑ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (b.ss : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        simp_rw [hpt, hcg c (hC_sub hc), hwf.2.2.2.2.1, ← Nat.cast_sum]
        congr 1
        exact sum_getD_eq_list_sum hwf.2.1
      have hq := hC_q c hc
      have hlt : (b.ss : ℝ) < (qNum : ℝ) / 1000 := by
        have : ((1000 * b.ss : ℕ) : ℝ) < (qNum : ℝ) := by exact_mod_cast hq_gt_ss
        push_cast at this; linarith
      linarith
    rw [hemp]; simp
  simp only [hq_gt_ss, ↓reduceIte]
  by_cases hq_mu : qNum * jRuns ≤ 1000 * r * b.ss
  · simp [hq_mu]; exact hcard_N
  simp only [hq_mu, ↓reduceIte]
  set Du := prodDu runs
  have hDu_pos : 0 < Du := prodDu_pos (fun p hp => (hruns_pos p hp).2)
  set lp1 := ((runs.zip b.cGrp).zip b.qGrp).foldl (fun acc (((_, ng), cg), qg) =>
      let (ln, ld) := lggNumDen ng cg qg
      max acc (ln * (Du / ld))) 0
  set lpNum := maxLpNumOff Du runs b.cGrp lp1
  set excPos := jRuns * ((runs.zip b.cGrp).foldl (fun acc ((_, ng), cg) => acc + cg * cg * (Du / ng)) 0)
  set excNeg := b.ss * b.ss * Du
  set excNum := excPos - excNeg
  set dNum := qNum * jRuns - 1000 * r * b.ss
  set cNum := r * (jRuns - r)
  set termLhs := dNum * dNum * Du + 1000000 * cNum * jRuns * lpNum
  set termSub := 1000000 * cNum * excNum
  by_cases hterm : termLhs ≤ termSub
  · simp [hterm]; exact hcard_N
  simp only [hterm, ↓reduceIte]
  refine le_min hcard_N ?_
  -- Build all parameters for `card_global_sf_le`!
  set sg : Fin runs.length → ℕ := fun g => (runs[g.1]'g.2).1
  set ng : Fin runs.length → ℕ := fun g => (runs[g.1]'g.2).2
  set cgN : Fin runs.length → ℕ := fun g => b.cGrp.getD g.1 0
  set qgN : Fin runs.length → ℕ := fun g => b.qGrp.getD g.1 0
  have hlp_ge_lp1 : lp1 ≤ lpNum := by
    have hmono : ∀ (rs : List (ℕ × ℕ)) (cs : List ℕ) (cur : ℕ), cur ≤ maxLpNumOff Du rs cs cur := by
      intro rs; induction rs with
      | nil => intro _ cur; unfold maxLpNumOff; exact le_rfl
      | cons r' rs ih =>
        intro cs cur; cases cs with
        | nil => unfold maxLpNumOff; exact le_rfl
        | cons c' cs =>
          unfold maxLpNumOff
          have h1 : ∀ (l : List ((ℕ × ℕ) × ℕ)) (z : ℕ),
              z ≤ l.foldl (fun acc ((_, nh), ch) => max acc (2 * c' * ch * (Du / (r'.2 * nh)))) z := by
            intro l; induction l with
            | nil => intro z; exact le_rfl
            | cons x xs ihx => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihx _)
          exact le_trans (h1 _ cur) (ih cs _)
    exact hmono runs b.cGrp lp1
  have hl_gg : ∀ g : Fin runs.length,
      (if ng g ≤ 1 then 0 else max (2 * ((cgN g : ℝ) ^ 2 - (qgN g : ℝ))) ((ng g : ℝ) * (qgN g : ℝ) - (cgN g : ℝ) ^ 2) /
        ((ng g : ℝ) * ((ng g : ℝ) - 1))) ≤ (lpNum : ℝ) / (Du : ℝ) := fun g => by
    by_cases hg1 : ng g ≤ 1
    · simp only [hg1, ↓reduceIte]; positivity
    simp only [hg1, ↓reduceIte]
    have hg2 : 2 ≤ ng g := by omega
    obtain ⟨hld, h1, h2⟩ := lggNumDen_ge (c_g := cgN g) (q_g := qgN g) hg2
    set p_lgg := lggNumDen (ng g) (cgN g) (qgN g)
    have hmem : ((runs[g.1]'g.2, cgN g), qgN g) ∈ (runs.zip b.cGrp).zip b.qGrp := by
      rw [List.mem_iff_getElem]
      have hg1' : g.1 < b.cGrp.length := by rw [hwf.2.1]; exact g.2
      have hg2' : g.1 < b.qGrp.length := by rw [hwf.2.2.1]; exact g.2
      refine ⟨g.1, by simp [g.2, hg1', hg2'], ?_⟩
      simp [cgN, qgN, List.getD_eq_getElem?_getD, hg1', hg2']
    have hle_lp1 : p_lgg.1 * (Du / p_lgg.2) ≤ lp1 :=
      foldl_max_ge_mem (fun (((_, n_), c_), q_) => let (ln, ld) := lggNumDen n_ c_ q_; ln * (Du / ld)) hmem 0
    have hdvd : p_lgg.2 ∣ Du := by
      have : p_lgg.2 = ng g * max 1 (ng g - 1) := by rw [hld, max_eq_right (by omega)]
      rw [this]; exact prodDu_dvd_self g
    have hld_pos : 0 < p_lgg.2 := by rw [hld]; exact Nat.mul_pos (by omega) (by omega)
    have hfrac : (p_lgg.1 : ℝ) / (p_lgg.2 : ℝ) ≤ (lpNum : ℝ) / (Du : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hld_pos) (Nat.cast_pos.mpr hDu_pos)]
      have hmul : p_lgg.1 * Du = p_lgg.1 * (Du / p_lgg.2) * p_lgg.2 := by rw [mul_assoc, Nat.div_mul_cancel hdvd]
      have hnat : p_lgg.1 * Du ≤ lpNum * p_lgg.2 := by rw [hmul]; exact Nat.mul_le_mul_right _ (le_trans hle_lp1 hlp_ge_lp1)
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (ng g : ℝ) * ((ng g : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (ng g : ℝ) := by exact_mod_cast hg2
      have : (0 : ℝ) < (ng g : ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden_pos, max_le_iff]
    exact ⟨(div_le_iff₀ hden_pos).mp (le_trans h1 hfrac), (div_le_iff₀ hden_pos).mp (le_trans h2 hfrac)⟩
  have hl_off : ∀ g h : Fin runs.length, g < h →
      2 * ((cgN g : ℝ) * (cgN h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) ≤ (lpNum : ℝ) / (Du : ℝ) := by
    intro g h hgh
    have hmem_off : ∀ (rs : List (ℕ × ℕ)) (cs : List ℕ) (cur : ℕ), rs.length = cs.length →
        ∀ (i k : ℕ) (hi : i < rs.length) (hk : k < rs.length), i < k →
          2 * cs.getD i 0 * cs.getD k 0 * (Du / ((rs[i]'hi).2 * (rs[k]'hk).2)) ≤ maxLpNumOff Du rs cs cur := by
      intro rs; induction rs with
      | nil => intro _ _ _ i _ hi; simp at hi
      | cons r0 rs ih =>
        intro cs cur hlen i k hi hk hik
        cases cs with
        | nil => simp at hlen
        | cons c0 cs =>
          unfold maxLpNumOff
          cases i with
          | zero =>
            cases k with
            | zero => omega
            | succ k' =>
              have hk' : k' < rs.length := by simpa using hk
              have hk'c : k' < cs.length := by simp at hlen; omega
              have hpair_mem : (rs[k']'hk', cs.getD k' 0) ∈ rs.zip cs := by
                rw [List.mem_iff_getElem]
                exact ⟨k', by simp [hk', hk'c], by simp [List.getD_eq_getElem?_getD, hk'c]⟩
              have hstep := foldl_max_ge_mem (fun ((_, nh), ch) => 2 * c0 * ch * (Du / (r0.2 * nh))) hpair_mem cur
              have hmono : ∀ (rs' : List (ℕ × ℕ)) (cs' : List ℕ) (z : ℕ), z ≤ maxLpNumOff Du rs' cs' z := by
                intro rs'; induction rs' with
                | nil => intro _ z; unfold maxLpNumOff; exact le_rfl
                | cons r' rs'' ih' =>
                  intro cs' z; cases cs' with
                  | nil => unfold maxLpNumOff; exact le_rfl
                  | cons c' cs'' =>
                    unfold maxLpNumOff
                    have h1 : ∀ (l : List ((ℕ × ℕ) × ℕ)) (z0 : ℕ),
                        z0 ≤ l.foldl (fun acc ((_, nh), ch) => max acc (2 * c' * ch * (Du / (r'.2 * nh)))) z0 := by
                      intro l; induction l with
                      | nil => intro z0; exact le_rfl
                      | cons x xs ihx => intro z0; rw [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihx _)
                    exact le_trans (h1 _ z) (ih' cs'' _)
              exact le_trans hstep (hmono rs cs _)
          | succ i' =>
            cases k with
            | zero => omega
            | succ k' =>
              exact ih cs _ (by simpa using hlen) i' k' (by simpa using hi) (by simpa using hk) (by omega)
    have hnat_le := hmem_off runs b.cGrp lp1 hwf.2.1.symm g.1 h.1 g.2 h.2 hgh
    have hdvd : ng g * ng h ∣ Du := prodDu_dvd_pair (ne_of_lt hgh)
    have hpos_gh : 0 < ng g * ng h := Nat.mul_pos (hruns_pos _ (List.getElem_mem g.2)).2 (hruns_pos _ (List.getElem_mem h.2)).2
    rw [show 2 * ((cgN g : ℝ) * (cgN h : ℝ) / ((ng g : ℝ) * (ng h : ℝ))) =
        (2 * (cgN g : ℝ) * (cgN h : ℝ)) / ((ng g : ℝ) * (ng h : ℝ)) by ring]
    rw [div_le_div_iff₀ (by exact_mod_cast hpos_gh) (Nat.cast_pos.mpr hDu_pos)]
    have hmul : 2 * cgN g * cgN h * Du = 2 * cgN g * cgN h * (Du / (ng g * ng h)) * (ng g * ng h) := by
      rw [mul_assoc (2 * cgN g * cgN h), Nat.div_mul_cancel hdvd]
    have hnat : 2 * cgN g * cgN h * Du ≤ lpNum * (ng g * ng h) := by rw [hmul]; exact Nat.mul_le_mul_right _ hnat_le
    have hR : ((2 * cgN g * cgN h * Du : ℕ) : ℝ) ≤ ((lpNum * (ng g * ng h) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hexc : (∑ g : Fin runs.length, (cgN g : ℝ) ^ 2 / (ng g : ℝ)) - (b.ss : ℝ) ^ 2 / (j : ℝ) ≤
      (excNum : ℝ) / ((Du : ℝ) * (j : ℝ)) := by
    have hsum_zip : ((runs.zip b.cGrp).foldl (fun acc ((_, ng), cg) => acc + cg * cg * (Du / ng)) 0 : ℕ) =
        ∑ g : Fin runs.length, cgN g * cgN g * (Du / ng g) := by
      rw [foldl_add_eq, zero_add]
      have hgen : ∀ (l1 : List (ℕ × ℕ)) (l2 : List ℕ), l1.length = l2.length →
          ((l1.zip l2).map fun ((_, ng), cg) => cg * cg * (Du / ng)).sum =
            ∑ g : Fin l1.length, l2.getD g.1 0 * l2.getD g.1 0 * (Du / (l1[g.1]'g.2).2) := by
        intro l1; induction l1 with
        | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
        | cons x xs ih =>
          intro l2 h; cases l2 with
          | nil => simp at h
          | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
            rw [ih ys (by simpa using h)]; rfl
      exact hgen runs b.cGrp hwf.2.1.symm
    have hterm_eq : ∀ g : Fin runs.length,
        (cgN g : ℝ) ^ 2 / (ng g : ℝ) = ((cgN g * cgN g * (Du / ng g) : ℕ) : ℝ) / (Du : ℝ) := fun g => by
      have hdvd : ng g ∣ Du := dvd_trans (dvd_mul_right (ng g) (max 1 (ng g - 1))) (prodDu_dvd_self g)
      have hng_pos : (0 : ℝ) < (ng g : ℝ) := Nat.cast_pos.mpr (hruns_pos _ (List.getElem_mem g.2)).2
      rw [div_eq_div_iff (ne_of_gt hng_pos) (ne_of_gt (Nat.cast_pos.mpr hDu_pos))]
      have hnat : cgN g * cgN g * Du = cgN g * cgN g * (Du / ng g) * ng g := by rw [mul_assoc (cgN g * cgN g), Nat.div_mul_cancel hdvd]
      have hR : ((cgN g * cgN g * Du : ℕ) : ℝ) = ((cgN g * cgN g * (Du / ng g) * ng g : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, ← sq] at hR; push_cast at hR ⊢; linarith
    have hsum_R : ∑ g : Fin runs.length, (cgN g : ℝ) ^ 2 / (ng g : ℝ) =
        (((runs.zip b.cGrp).foldl (fun acc ((_, ng), cg) => acc + cg * cg * (Du / ng)) 0 : ℕ) : ℝ) / (Du : ℝ) := by
      simp_rw [hterm_eq, ← Finset.sum_div, ← Nat.cast_sum, hsum_zip]
    rw [hsum_R]
    set Szip := ((runs.zip b.cGrp).foldl (fun acc ((_, ng), cg) => acc + cg * cg * (Du / ng)) 0 : ℕ)
    have hdiff : (Szip : ℝ) / (Du : ℝ) - (b.ss : ℝ) ^ 2 / (j : ℝ) =
        ((j : ℝ) * (Szip : ℝ) - (b.ss : ℝ) ^ 2 * (Du : ℝ)) / ((Du : ℝ) * (j : ℝ)) := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr hDu_pos), ne_of_gt (Nat.cast_pos.mpr hj_pos)]
    rw [hdiff]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [excNum, excPos, excNeg]; rw [hjRuns]
    by_cases hle : b.ss * b.ss * Du ≤ j * Szip
    · rw [Nat.cast_sub hle]; push_cast; ring_nf; exact le_rfl
    · have : ((j * Szip : ℕ) : ℝ) < ((b.ss * b.ss * Du : ℕ) : ℝ) := by exact_mod_cast (show j * Szip < b.ss * b.ss * Du by omega)
      push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) (j * Szip - b.ss * b.ss * Du)]
  -- Symmetrize `C_b` into negation-closed `S`:
  let S : Finset (Fin j → ℤ) := C_b ∪ C_b.image Neg.neg
  have hC_le_S : C_b.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
  have hS_sub : S ⊆ sigOrbit runs sFn b.sig := by
    intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
    · exact hC_sub h1
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
      have hmem := (mem_sigOrbit_iff hs_runs hwf.1).mp (hC_sub hc')
      rw [mem_sigOrbit_iff hs_runs hwf.1]
      intro g; have hneg : ∀ i : Fin j, ((-c') i).natAbs = (c' i).natAbs := fun i => by simp
      simpa [grpSlice, grpSliceRaw] using hmem g
  have hS_q : ∀ c ∈ S, (qNum : ℝ) / 1000 ≤
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) := by
    intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
    · exact hC_q c h1
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
      convert hC_q c' hc' using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp
  have hS_neg : ∀ c ∈ S, -c ∈ S := fun c hc => by
    rcases Finset.mem_union.mp hc with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2; rw [neg_neg]; exact Finset.mem_union_left _ hc'
  have hS_nz : (0 : Fin j → ℤ) ∉ S := fun h0 => by
    have hq := hS_q 0 h0; simp at hq
    have hqposR : (0 : ℝ) < (qNum : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (qNum : ℝ) / 1000 := by positivity
    linarith
  obtain ⟨m, hm_card⟩ := even_card_of_neg_closed S (fun c hc h0 => hS_nz (h0 ▸ hc)) hS_neg
  obtain ⟨hng_card, hng_pos, hflip, hswap, hcg, hqg⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  have hB_le_N : (sigOrbit runs sFn b.sig).card ≤ b.N := by
    rw [hwf.2.2.2.1]; exact sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1)
  have hss_eq : ∑ g : Fin runs.length, (cgN g : ℝ) = (b.ss : ℝ) := by
    rw [hwf.2.2.2.2.1, ← Nat.cast_sum]; congr 1
    exact sum_getD_eq_list_sum hwf.2.1
  have hq_gt : (r : ℝ) * (b.ss : ℝ) / (j : ℝ) < (qNum : ℝ) / 1000 := by
    have : ((1000 * r * b.ss : ℕ) : ℝ) < ((qNum * jRuns : ℕ) : ℝ) := by exact_mod_cast (show 1000 * r * b.ss < qNum * jRuns by omega)
    rw [hjRuns] at this; push_cast at this
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hj_pos) (by norm_num : (0 : ℝ) < 1000)]; linarith
  have hCr_nn : 0 ≤ (r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ) := by
    have : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt hr_lt_j)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)
  have hsf := card_global_sf_le hj_pos (sg := sg) (ng := ng) (cg := cgN) (qg := qgN)
    (fun i => (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2)
    hng_card hng_pos hS_sub hB_le_N
    (fun i c hc => hflip c hc i) (fun i k hik c hc => hswap c hc i k hik)
    (fun g c hc => hcg c hc g) (fun g c hc => hqg c hc g)
    hP_symm hP_tr hCr_nn (hP_frob hr_lt_j) hss_eq hq_gt hS_q hl_gg hl_off (by positivity) hexc
  -- Multiply `hsf` by `1000000 * j^2 * Du` to clear all denominators and recover `m * denom ≤ num`!
  have hscale_pos : (0 : ℝ) < (1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hsf (le_of_lt hscale_pos)
  have hjne : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj_pos)
  have hDune : (Du : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hDu_pos)
  have hcNum_R : (cNum : ℝ) = (r : ℝ) * ((j : ℝ) - (r : ℝ)) := by
    dsimp only [cNum]; rw [hjRuns, Nat.cast_mul, Nat.cast_sub (le_of_lt hr_lt_j)]
  have hdNum_R : (dNum : ℝ) = (qNum : ℝ) * (j : ℝ) - 1000 * (r : ℝ) * (b.ss : ℝ) := by
    dsimp only [dNum]; rw [Nat.cast_sub (by omega : 1000 * r * b.ss ≤ qNum * jRuns), hjRuns]; push_cast; rfl
  have hL_eq : ((qNum : ℝ) / 1000 - (r : ℝ) * (b.ss : ℝ) / (j : ℝ)) ^ 2 * ((1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ)) +
      ((r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ)) * ((lpNum : ℝ) / (Du : ℝ)) * ((1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ)) -
      ((r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ)) * ((excNum : ℝ) / ((Du : ℝ) * (j : ℝ))) * ((1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ)) =
      ((termLhs - termSub : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : termSub ≤ termLhs)]
    dsimp only [termLhs, termSub]; rw [hjRuns]; push_cast; rw [hcNum_R, hdNum_R]
    field_simp [hjne, hDune]; ring
  have hR_eq : (b.N : ℝ) * ((r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ)) * ((lpNum : ℝ) / (Du : ℝ)) *
      ((1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ)) = ((b.N * 1000000 * cNum * jRuns * lpNum : ℕ) : ℝ) := by
    rw [hjRuns]; push_cast; rw [hcNum_R]; field_simp [hjne, hDune]
  have hnat_ineq : m * (2 * (termLhs - termSub)) ≤ b.N * 1000000 * cNum * jRuns * lpNum := by
    have hR : ((m * (2 * (termLhs - termSub)) : ℕ) : ℝ) ≤ ((b.N * 1000000 * cNum * jRuns * lpNum : ℕ) : ℝ) := by
      have hL' : (S.card : ℝ) * (((qNum : ℝ) / 1000 - (r : ℝ) * (b.ss : ℝ) / (j : ℝ)) ^ 2 +
            (r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ) * ((lpNum : ℝ) / (Du : ℝ)) -
            (r : ℝ) * ((j : ℝ) - (r : ℝ)) / (j : ℝ) * ((excNum : ℝ) / ((Du : ℝ) * (j : ℝ)))) *
            ((1000000 : ℝ) * (j : ℝ) ^ 2 * (Du : ℝ)) =
          (S.card : ℝ) * ((termLhs - termSub : ℕ) : ℝ) := by
        rw [← hL_eq]; ring
      rw [hL', hR_eq, hm_card] at hscaled
      have hLHS_eq : ((m * (2 * (termLhs - termSub)) : ℕ) : ℝ) =
          ((2 * m : ℕ) : ℝ) * ((termLhs - termSub : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hLHS_eq]; exact hscaled
    exact_mod_cast hR
  have hm_le : m ≤ (b.N * 1000000 * cNum * jRuns * lpNum) / (2 * (termLhs - termSub)) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hnat_ineq
  omega

/-- Completeness & well-formedness of `enumSigs`. -/
lemma enumSigs_spec {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {L w T p : ℕ} (hL : 0 < L)
    (C : Finset (Fin j → ℤ))
    (hC : ∀ c ∈ C,
      (∑ i : Fin j, (c i).natAbs) % 2 = 1 ∧
      L * (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) ≤ 1000 * w ∧
      (∀ i : Fin j, (c i).natAbs ^ 2 * T * sFn i ≤ w * p) ∧
      ((Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 ∨
       fischerSupportOk (Finset.univ.filter fun i : Fin j => c i ≠ 0).card w
         (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) T p = true)) :
    let (c1, sigs) := enumSigs runs L w T p
    (∀ b ∈ sigs, SigInfoWF runs b) ∧
    (C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1).card ≤ c1 ∧
    (∀ c ∈ C, (Finset.univ.filter fun i : Fin j => c i ≠ 0).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig) := by
  classical
  -- First prove the recursive invariant on `enumSigsAux`:
  have haux : ∀ (rs : List (ℕ × ℕ)) (rem : ℕ) (rSig : List (List ℕ)) (rC rQ : List ℕ)
      (curN sa ss sk : ℕ) (au : Bool) (acc : ℕ × List SigInfo),
      (∀ x ∈ rs, 0 < x.1 ∧ 0 < x.2) →
      (hlen_rs : rSig.length + rs.length = runs.length) →
      rC.length = rSig.length → rQ.length = rSig.length →
      curN = (rSig.reverse.map orbitCardGroup).prod →
      ss = rC.reverse.sum →
      sk = (rSig.reverse.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum →
      (au = true ↔ ∀ m ∈ rSig.reverse, ∀ a ∈ m, a ≤ 1) →
      (∀ g (hg : g < rSig.length),
        let hg' : g < runs.length := by omega
        let m_g := rSig.reverse.getD g []
        m_g.length = (runs[g]'hg').2 ∧ m_g.Pairwise (· ≥ ·) ∧
        rC.reverse.getD g 0 = (runs[g]'hg').1 * (m_g.map fun a => a * a).sum ∧
        rQ.reverse.getD g 0 = (runs[g]'hg').1 * (runs[g]'hg').1 * (m_g.map fun a => a * a * a * a).sum) →
      (∀ idx (hidx : idx < rs.length), rs[idx]'hidx = runs[rSig.length + idx]'(by omega)) →
      (∀ b ∈ acc.2, SigInfoWF runs b) →
      let res := enumSigsAux runs L w T p rs rem rSig rC rQ curN sa ss sk au acc
      -- 1. All emitted `SigInfo`s are `SigInfoWF runs`
      (∀ b ∈ res.2, SigInfoWF runs b) ∧
      -- 2. Monotonicity of `acc.1` and `acc.2`
      acc.1 ≤ res.1 ∧ (∀ b ∈ acc.2, b ∈ res.2) ∧
      -- 3. For any valid completion `ms : List (List ℕ)` of `rs` (matching `rSig.reverse ++ ms`):
      (∀ ms : List (List ℕ),
        ∀ (hms_l : ms.length = rs.length),
        (∀ idx (hidx : idx < rs.length),
          let m := ms[idx]'(by omega)
          let (s_g, n_g) := rs[idx]'hidx
          m.length = n_g ∧ m.Pairwise (· ≥ ·) ∧
          (∀ a ∈ m, a * a * T * s_g ≤ w * p)) →
        ((rs.zip ms).map fun ((s_g, _), m) => L * s_g * (m.map fun a => a * a).sum).sum ≤ rem →
        (sa + (ms.map List.sum).sum) % 2 = 1 →
        sk + (ms.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum ≠ 1 →
        fischerSupportOk (sk + (ms.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum) w
          (ss + ((rs.zip ms).map fun ((s_g, _), m) => s_g * (m.map fun a => a * a).sum).sum) T p = true →
        ∃ b ∈ res.2, b.sig = rSig.reverse ++ ms) ∧
      -- 4. Support-1 count: `acc.1 + (sum of curN * prod_{m in ms} orbitCardGroup m over all valid skTot=1 completions) ≤ res.1`!
      -- Even simpler: for any `F : Finset (List (List ℕ))` of distinct valid `skTot = 1` completions `ms`:
      (∀ F : Finset (List (List ℕ)),
        (∀ ms ∈ F,
          ∃ (hms_l : ms.length = rs.length),
          (∀ idx (hidx : idx < rs.length),
            let m := ms[idx]'(by omega)
            let (s_g, n_g) := rs[idx]'hidx
            m.length = n_g ∧ m.Pairwise (· ≥ ·) ∧
            (∀ a ∈ m, a * a * T * s_g ≤ w * p)) ∧
          ((rs.zip ms).map fun ((s_g, _), m) => L * s_g * (m.map fun a => a * a).sum).sum ≤ rem ∧
          (sa + (ms.map List.sum).sum) % 2 = 1 ∧
          sk + (ms.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum = 1) →
        acc.1 + ∑ ms ∈ F, curN * (ms.map orbitCardGroup).prod ≤ res.1) := by
    intro rs
    induction rs with
    | nil =>
      intro rem rSig rC rQ curN sa ss sk au acc _ hlen hrC hrQ hcurN hss hsk hau hpref _ hacc_wf
      unfold enumSigsAux
      simp only [List.length_nil, add_zero] at hlen
      by_cases hpar : (sa % 2 == 0) = true
      · simp only [hpar, ↓reduceIte]
        refine ⟨hacc_wf, le_rfl, fun _ h => h, fun ms hms _ _ hsa _ _ => by
            cases ms with | nil => simp at hpar; simp at hsa; omega | cons _ _ => simp at hms,
          fun F hF => ?_⟩
        have hF0 : F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro ms hms
          have h := hF ms hms; cases ms with | nil => simp at hpar; simp at h; omega | cons _ _ => rcases h with ⟨h1, _⟩; simp at h1
        rw [hF0]; simp
      simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      by_cases hsk1 : (sk == 1) = true
      · simp only [hsk1, ↓reduceIte]
        refine ⟨hacc_wf, by omega, fun _ h => h, fun ms hms _ _ _ hne _ => by
            cases ms with | nil => simp at hsk1; simp at hne; omega | cons _ _ => simp at hms,
          fun F hF => ?_⟩
        have hFsub : F ⊆ {[]} := fun ms hms => by
          rcases hF ms hms with ⟨h1, _⟩; cases ms with | nil => simp | cons _ _ => simp at h1
        calc acc.1 + ∑ ms ∈ F, curN * (ms.map orbitCardGroup).prod
            ≤ acc.1 + ∑ ms ∈ ({[]} : Finset (List (List ℕ))), curN * (ms.map orbitCardGroup).prod :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset hFsub) _
          _ = acc.1 + curN := by simp
      simp only [hsk1, Bool.false_eq_true, ↓reduceIte]
      by_cases hfisch : fischerSupportOk sk w ss T p = true
      · simp only [hfisch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set sig := rSig.reverse
        set cGrp := rC.reverse
        set qGrp := rQ.reverse
        have hwf_new : SigInfoWF runs ⟨sig, curN, ss, sk, au, cGrp, qGrp, computeMOff runs sig ss,
            ((runs.zip cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun acc ((_, ng), _) => acc + ng) 0,
            ((runs.zip cGrp).filter fun (_, cg) => decide (0 < cg)).foldl (fun acc ((sg, _), _) => max acc sg) 0⟩ := by
          refine ⟨by simp [sig, hlen], by simp [cGrp, hrC, hlen], by simp [qGrp, hrQ, hlen],
            hcurN, hss, fun g hg => hpref g (by omega), hsk, hau, rfl, rfl, rfl⟩
        refine ⟨fun b hb => by rcases List.mem_append.mp hb with hb' | hb'; exact hacc_wf b hb'; rw [List.mem_singleton.mp hb']; exact hwf_new,
          le_rfl, fun b hb => List.mem_append_left _ hb,
          fun ms hms _ _ _ _ _ => by cases ms with | nil => exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [sig]⟩ | cons _ _ => simp at hms,
          fun F hF => ?_⟩
        have hF0 : F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro ms hms
          have h := hF ms hms; cases ms with | nil => simp at hsk1; simp at h; omega | cons _ _ => rcases h with ⟨h1, _⟩; simp at h1
        rw [hF0]; simp
      · have hfischF : (!fischerSupportOk sk w ss T p) = true := by simp [hfisch]
        simp only [hfischF, ↓reduceIte]
        refine ⟨hacc_wf, le_rfl, fun _ h => h, fun ms hms _ _ _ _ hf => by
            cases ms with | nil => simp at hf; exact absurd hf hfisch | cons _ _ => simp at hms,
          fun F hF => ?_⟩
        have hF0 : F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro ms hms
          have h := hF ms hms; cases ms with | nil => simp at hsk1; simp at h; omega | cons _ _ => rcases h with ⟨h1, _⟩; simp at h1
        rw [hF0]; simp
    | cons r0 rs' ih =>
      intro rem rSig rC rQ curN sa ss sk au acc hrs_pos hlen hrC hrQ hcurN hss hsk hau hpref hmatch hacc_wf
      rcases r0 with ⟨s_g, n_g⟩
      have hs_g_pos : 0 < s_g := (hrs_pos (s_g, n_g) (by simp)).1
      have hn_g_pos : 0 < n_g := (hrs_pos (s_g, n_g) (by simp)).2
      unfold enumSigsAux
      set tuples := enumGroupTuplesAux s_g L w T p n_g rem rem
      obtain ⟨ht_wf, ht_comp⟩ := enumGroupTuplesAux_spec s_g L w T p hs_g_pos hL n_g rem rem
      -- Fold induction over `tuples`:
      have hfold : ∀ (ts : List (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)) (a0 : ℕ × List SigInfo),
          (∀ t ∈ ts, t ∈ tuples) →
          (∀ b ∈ a0.2, SigInfoWF runs b) →
          let step := fun (a : ℕ × List SigInfo) (t : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) =>
            let (m_g, g_sa, g_sa2, g_sa4, g_sk, used, g_au) := t
            let cg := s_g * g_sa2
            let qg := s_g * s_g * g_sa4
            let ngCard := orbitCardGroup m_g
            enumSigsAux runs L w T p rs' (rem - used)
              (m_g :: rSig) (cg :: rC) (qg :: rQ)
              (curN * ngCard) (sa + g_sa) (ss + cg) (sk + g_sk) (au && g_au) a
          let res := ts.foldl step a0
          (∀ b ∈ res.2, SigInfoWF runs b) ∧
          a0.1 ≤ res.1 ∧ (∀ b ∈ a0.2, b ∈ res.2) ∧
          (∀ t ∈ ts, ∀ ms' : List (List ℕ),
            ∀ (hms'_l : ms'.length = rs'.length),
            (∀ idx (hidx : idx < rs'.length),
              let m := ms'[idx]'(by omega)
              let (s_g', n_g') := rs'[idx]'hidx
              m.length = n_g' ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a * a * T * s_g' ≤ w * p)) →
            ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem - t.2.2.2.2.2.1 →
            (sa + t.2.1 + (ms'.map List.sum).sum) % 2 = 1 →
            sk + t.2.2.2.2.1 + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum ≠ 1 →
            fischerSupportOk (sk + t.2.2.2.2.1 + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum) w
              (ss + s_g * t.2.2.1 + ((rs'.zip ms').map fun ((s_g', _), m) => s_g' * (m.map fun a => a * a).sum).sum) T p = true →
            ∃ b ∈ res.2, b.sig = rSig.reverse ++ (t.1 :: ms')) ∧
          (∀ F : Finset (List (List ℕ)),
            (∀ ms ∈ F,
              ∃ t ∈ ts, ∃ ms' : List (List ℕ), ms = t.1 :: ms' ∧
              ∃ (hms'_l : ms'.length = rs'.length),
              (∀ idx (hidx : idx < rs'.length),
                let m := ms'[idx]'(by omega)
                let (s_g', n_g') := rs'[idx]'hidx
                m.length = n_g' ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a * a * T * s_g' ≤ w * p)) ∧
              ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem - t.2.2.2.2.2.1 ∧
              (sa + t.2.1 + (ms'.map List.sum).sum) % 2 = 1 ∧
              sk + t.2.2.2.2.1 + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum = 1) →
            a0.1 + ∑ ms ∈ F, curN * (ms.map orbitCardGroup).prod ≤ res.1) := by
        -- Prove by induction on `ts` using `ih` on each step!
        intro ts; induction ts with
        | nil =>
          intro a0 _ ha0
          refine ⟨ha0, le_rfl, fun _ h => h, fun _ ht => by simp at ht, fun F hF => ?_⟩
          have hF0 : F = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro ms hms
            obtain ⟨_, ht, _⟩ := hF ms hms; simp at ht
          rw [hF0]; simp
        | cons t0 ts' ihts =>
          intro a0 hts ha0
          dsimp only; rw [List.foldl_cons]
          rcases t0 with ⟨m_g, g_sa, g_sa2, g_sa4, g_sk, used, g_au⟩
          obtain ⟨hm_len, hm_pw, _, hgsa, hgsa2, hgsa4, hgsk, hused, _, hgau⟩ := ht_wf _ (hts _ List.mem_cons_self)
          have hmatch0 : (s_g, n_g) = runs[rSig.length]'(by simp at hlen; omega) := by
            have := hmatch 0 (by simp)
            simpa only [List.getElem_cons_zero, add_zero] using this
          -- Apply `ih` to the first step `a1 := step a0 t0`:
          have hstep_ih := ih (rem - used) (m_g :: rSig) (s_g * g_sa2 :: rC) (s_g * s_g * g_sa4 :: rQ)
            (curN * orbitCardGroup m_g) (sa + g_sa) (ss + s_g * g_sa2) (sk + g_sk) (au && g_au) a0
            (fun x hx => hrs_pos x (by simp [hx]))
            (by simp at hlen ⊢; omega) (by simp [hrC]) (by simp [hrQ])
            (by simp [List.reverse_cons, hcurN])
            (by simp [List.reverse_cons, hss])
            (by simp only [List.reverse_cons, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hsk, hgsk])
            (by
              rw [Bool.and_eq_true, hau, hgau]
              simp only [List.reverse_cons, List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨h1, h2⟩ m (hm1 | rfl) a ha; exact h1 m hm1 a ha; exact h2 a ha
              · intro hall; exact ⟨fun m hm a ha => hall m (Or.inl hm) a ha, fun a ha => hall m_g (Or.inr rfl) a ha⟩)
            (fun g hg => by
              simp only [List.length_cons] at hg
              by_cases hlt : g < rSig.length
              · have hget_r : ∀ {α : Type} (x : α) (l : List α) (d : α), g < l.length → (x :: l).reverse.getD g d = l.reverse.getD g d := by
                  intro α x l d hgl; rw [List.reverse_cons]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hgl]
                rw [hget_r m_g rSig [] hlt, hget_r (s_g * g_sa2) rC 0 (by omega), hget_r (s_g * s_g * g_sa4) rQ 0 (by omega)]
                exact hpref g hlt
              · have hgeq : g = rSig.length := by omega
                subst hgeq
                have hget_last : ∀ {α : Type} (x : α) (l : List α) (n : ℕ) (d : α), l.length = n → (x :: l).reverse.getD n d = x := by
                  intro α x l n d hln; subst hln; rw [List.reverse_cons]; simp [List.getD_eq_getElem?_getD]
                rw [hget_last m_g rSig rSig.length [] rfl, hget_last (s_g * g_sa2) rC rSig.length 0 hrC,
                    hget_last (s_g * s_g * g_sa4) rQ rSig.length 0 hrQ]
                have hsg_eq : (runs[rSig.length]'(by simp at hlen; omega)).1 = s_g := (congrArg Prod.fst hmatch0).symm
                have hng_eq : (runs[rSig.length]'(by simp at hlen; omega)).2 = n_g := (congrArg Prod.snd hmatch0).symm
                dsimp only; rw [hsg_eq, hng_eq, hgsa2, hgsa4]; exact ⟨hm_len, hm_pw, rfl, rfl⟩)
            (fun idx hidx => by
              have := hmatch (idx + 1) (by simp; exact hidx)
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
            ha0
          obtain ⟨ha1_wf, ha1_c1, ha1_sub, ha1_comp, ha1_s1⟩ := hstep_ih
          obtain ⟨hres_wf, hres_c1, hres_sub, hres_comp, hres_s1⟩ := ihts _ (fun t ht => hts t (by simp [ht])) ha1_wf
          refine ⟨hres_wf, le_trans ha1_c1 hres_c1, fun b hb => hres_sub b (ha1_sub b hb), ?_, ?_⟩
          · intro t ht ms' hms' hms'_w hrem' hsa' hsk' hfisch'
            rcases List.mem_cons.mp ht with rfl | ht'
            · obtain ⟨b, hb1, hbeq⟩ := ha1_comp ms' hms' hms'_w hrem' hsa' hsk' hfisch'
              exact ⟨b, hres_sub b hb1, by simpa [List.reverse_cons, List.append_assoc] using hbeq⟩
            · exact hres_comp t ht' ms' hms' hms'_w hrem' hsa' hsk' hfisch'
          · intro F hF
            -- Partition `F` into `F0 := {ms ∈ F | ms.head? = some m_g}` and `F1 := {ms ∈ F | ms.head? ≠ some m_g}`!
            let F0 := F.filter fun ms => ms.head? = some m_g
            let F1 := F.filter fun ms => ms.head? ≠ some m_g
            have hF_sum : ∑ ms ∈ F, curN * (ms.map orbitCardGroup).prod =
                (∑ ms ∈ F0, curN * (ms.map orbitCardGroup).prod) +
                (∑ ms ∈ F1, curN * (ms.map orbitCardGroup).prod) :=
              (Finset.sum_filter_add_sum_filter_not F (fun ms => ms.head? = some m_g) _).symm
            -- Bound `F0` via `ha1_s1` on `F0.image List.tail`!
            let F0' : Finset (List (List ℕ)) := F0.image List.tail
            have hF0_eq : ∑ ms ∈ F0, curN * (ms.map orbitCardGroup).prod =
                ∑ ms' ∈ F0', (curN * orbitCardGroup m_g) * (ms'.map orbitCardGroup).prod := by
              refine Finset.sum_bij (fun ms _ => ms.tail)
                (fun ms hms => Finset.mem_image_of_mem _ hms)
                (fun ms1 hms1 ms2 hms2 heq => by
                  have h1 := (Finset.mem_filter.mp hms1).2
                  have h2 := (Finset.mem_filter.mp hms2).2
                  cases ms1 with | nil => simp at h1 | cons x1 xs1 =>
                  cases ms2 with | nil => simp at h2 | cons x2 xs2 =>
                  simp only [List.head?_cons, Option.some.injEq] at h1 h2
                  simp only [List.tail_cons] at heq
                  rw [h1, h2, heq])
                (fun ms' hms' => by
                  obtain ⟨ms, hms, rfl⟩ := Finset.mem_image.mp hms'
                  exact ⟨ms, hms, rfl⟩)
                (fun ms hms => by
                  have h1 := (Finset.mem_filter.mp hms).2
                  cases ms with | nil => simp at h1 | cons x xs =>
                  simp only [List.head?_cons, Option.some.injEq] at h1
                  rw [h1]; simp [List.map_cons, List.prod_cons, mul_assoc])
            have hF0_ok : a0.1 + ∑ ms' ∈ F0', (curN * orbitCardGroup m_g) * (ms'.map orbitCardGroup).prod ≤
                (enumSigsAux runs L w T p rs' (rem - used) (m_g :: rSig) (s_g * g_sa2 :: rC)
                  (s_g * s_g * g_sa4 :: rQ) (curN * orbitCardGroup m_g) (sa + g_sa) (ss + s_g * g_sa2)
                  (sk + g_sk) (au && g_au) a0).1 := by
              refine ha1_s1 F0' fun ms' hms' => ?_
              obtain ⟨ms, hms0, rfl⟩ := Finset.mem_image.mp hms'
              have hmsF := (Finset.mem_filter.mp hms0).1
              have hmsHd := (Finset.mem_filter.mp hms0).2
              obtain ⟨t, ht, ms2, hms_eq, h2len, h2w, h2rem, h2sa, h2sk⟩ := hF ms hmsF
              subst hms_eq
              simp only [List.head?_cons, Option.some.injEq] at hmsHd
              simp only [List.tail_cons]
              -- Since `t.1 = m_g` and `t ∈ tuples`, all fields of `t` match `(m_g, g_sa, ..., g_au)`!
              obtain ⟨_, _, _, ht_sa, ht_sa2, _, ht_sk, ht_used, _, _⟩ := ht_wf t (hts t ht)
              rw [hmsHd] at ht_sa ht_sa2 ht_sk
              have h_sa_eq : t.2.1 = g_sa := by rw [ht_sa, hgsa]
              have h_sk_eq : t.2.2.2.2.1 = g_sk := by rw [ht_sk, hgsk]
              have h_used_eq : t.2.2.2.2.2.1 = used := by rw [ht_used, ht_sa2, ← hgsa2, hused]
              rw [h_used_eq] at h2rem
              rw [h_sa_eq] at h2sa
              rw [h_sk_eq] at h2sk
              exact ⟨h2len, h2w, h2rem, h2sa, h2sk⟩
            -- Bound `F1` via `hres_s1`!
            have hF1_ok := hres_s1 F1 fun ms hms1 => by
              have hmsF := (Finset.mem_filter.mp hms1).1
              have hmsHd := (Finset.mem_filter.mp hms1).2
              obtain ⟨t, ht, ms2, hms_eq, h2len, h2w, h2rem, h2sa, h2sk⟩ := hF ms hmsF
              rcases List.mem_cons.mp ht with rfl | ht'
              · rw [hms_eq] at hmsHd; simp at hmsHd
              · exact ⟨t, ht', ms2, hms_eq, h2len, h2w, h2rem, h2sa, h2sk⟩
            calc a0.1 + ∑ ms ∈ F, curN * (ms.map orbitCardGroup).prod
                = (a0.1 + ∑ ms' ∈ F0', (curN * orbitCardGroup m_g) * (ms'.map orbitCardGroup).prod) +
                    ∑ ms ∈ F1, curN * (ms.map orbitCardGroup).prod := by rw [hF_sum, hF0_eq, add_assoc]
              _ ≤ (enumSigsAux runs L w T p rs' (rem - used) (m_g :: rSig) (s_g * g_sa2 :: rC)
                    (s_g * s_g * g_sa4 :: rQ) (curN * orbitCardGroup m_g) (sa + g_sa) (ss + s_g * g_sa2)
                    (sk + g_sk) (au && g_au) a0).1 + ∑ ms ∈ F1, curN * (ms.map orbitCardGroup).prod :=
                  Nat.add_le_add_right hF0_ok _
              _ ≤ _ := hF1_ok
      obtain ⟨hwf_f, hc1_f, hsub_f, hcomp_f, hs1_f⟩ := hfold tuples acc (fun _ h => h) hacc_wf
      refine ⟨hwf_f, hc1_f, hsub_f, ?_, ?_⟩
      · intro ms hms hms_w hrem hsa hsk hfisch
        cases ms with
        | nil => simp at hms
        | cons m0 ms' =>
          have hm0_w := hms_w 0 (by simp)
          simp only [List.getElem_cons_zero] at hm0_w
          have hrem0 : L * s_g * (m0.map fun a => a * a).sum ≤ rem := by
            change L * s_g * (m0.map fun a => a * a).sum +
              ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem at hrem
            omega
          have hm0_le : ∀ a ∈ m0, a ≤ rem := fun a ha => by
            have h1 : a * a ≤ (m0.map fun x => x * x).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) (a * a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
            have h2 : a ≤ a * a := Nat.le_mul_self a
            have h3 : 1 ≤ L * s_g := Nat.mul_pos hL hs_g_pos
            nlinarith
          have ht_mem := ht_comp m0 hm0_w.1 hm0_w.2.1 hm0_le hm0_w.2.2 hrem0
          refine hcomp_f _ ht_mem ms' (by simpa using hms)
            (fun idx hidx => hms_w (idx + 1) (Nat.succ_lt_succ hidx))
            (by
              change L * s_g * (m0.map fun a => a * a).sum +
                ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem at hrem
              exact Nat.le_sub_of_add_le' hrem)
            (by
              change (sa + (m0.sum + (ms'.map List.sum).sum)) % 2 = 1 at hsa
              dsimp only; omega)
            (by
              change sk + ((m0.filter fun a => decide (a ≠ 0)).length + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum) ≠ 1 at hsk
              dsimp only; omega)
            (by
              change fischerSupportOk
                (sk + ((m0.filter fun a => decide (a ≠ 0)).length + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum)) w
                (ss + (s_g * (m0.map fun a => a * a).sum + ((rs'.zip ms').map fun ((s_g', _), m) => s_g' * (m.map fun a => a * a).sum).sum)) T p = true at hfisch
              dsimp only; rw [add_assoc, add_assoc]; exact hfisch)
      · intro F hF
        refine hs1_f F fun ms hms => ?_
        obtain ⟨hms_len, hms_w, hrem, hsa, hsk⟩ := hF ms hms
        cases ms with
        | nil => simp at hms_len
        | cons m0 ms' =>
          have hm0_w := hms_w 0 (by simp); simp only [List.getElem_cons_zero] at hm0_w
          have hrem0 : L * s_g * (m0.map fun a => a * a).sum ≤ rem := by
            change L * s_g * (m0.map fun a => a * a).sum +
              ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem at hrem
            omega
          have hm0_le : ∀ a ∈ m0, a ≤ rem := fun a ha => by
            have h1 : a * a ≤ (m0.map fun x => x * x).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) (a * a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
            have h2 : a ≤ a * a := Nat.le_mul_self a
            have h3 : 1 ≤ L * s_g := Nat.mul_pos hL hs_g_pos
            nlinarith
          have ht_mem := ht_comp m0 hm0_w.1 hm0_w.2.1 hm0_le hm0_w.2.2 hrem0
          exact ⟨_, ht_mem, ms', rfl, by simpa using hms_len,
            fun idx hidx => hms_w (idx + 1) (Nat.succ_lt_succ hidx),
            by
              change L * s_g * (m0.map fun a => a * a).sum +
                ((rs'.zip ms').map fun ((s_g', _), m) => L * s_g' * (m.map fun a => a * a).sum).sum ≤ rem at hrem
              exact Nat.le_sub_of_add_le' hrem,
            by
              change (sa + (m0.sum + (ms'.map List.sum).sum)) % 2 = 1 at hsa
              dsimp only; omega,
            by
              change sk + ((m0.filter fun a => decide (a ≠ 0)).length + (ms'.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum) = 1 at hsk
              dsimp only; omega⟩
  -- Instantiate `haux` at top level!
  unfold enumSigs
  obtain ⟨hwf, _, _, hcomp, hs1⟩ := haux runs (1000 * w) [] [] [] 1 0 0 0 true (0, [])
    hruns_pos (by simp) rfl rfl (by simp) (by simp) (by simp) (by simp)
    (fun _ hg => by simp at hg) (fun _ _ => by simp) (fun _ h => by simp at h)
  -- Helper: every `c ∈ C` produces a valid `ms := sigOfVec hs_runs c`!
  have hsig_props : ∀ c ∈ C,
      let ms := sigOfVec hs_runs c
      ms.length = runs.length ∧
      (∀ idx (hidx : idx < runs.length),
        let m := ms[idx]'(by simp [ms, sigOfVec]; exact hidx)
        let (s_g, n_g) := runs[idx]'hidx
        m.length = n_g ∧ m.Pairwise (· ≥ ·) ∧ (∀ a ∈ m, a * a * T * s_g ≤ w * p)) ∧
      ((runs.zip ms).map fun ((s_g, _), m) => L * s_g * (m.map fun a => a * a).sum).sum =
        L * ∑ i : Fin j, sFn i * (c i).natAbs ^ 2 ∧
      ((runs.zip ms).map fun ((s_g, _), m) => s_g * (m.map fun a => a * a).sum).sum =
        ∑ i : Fin j, sFn i * (c i).natAbs ^ 2 ∧
      (ms.map List.sum).sum = ∑ i : Fin j, (c i).natAbs ∧
      (ms.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum =
        (Finset.univ.filter fun i : Fin j => c i ≠ 0).card := by
    intro c hc ms
    have hms_len : ms.length = runs.length := by simp [ms, sigOfVec]
    have hmem_orb : c ∈ sigOrbit runs sFn ms :=
      (mem_sigOrbit_iff hs_runs hms_len).mpr fun g => by
        simp [ms, sigOfVec, List.getD_eq_getElem?_getD, g.2]
    have hms_g : ∀ g (hg : g < runs.length), (ms.getD g []).length = (runs[g]'hg).2 ∧
        (ms.getD g []).Pairwise (· ≥ ·) := fun g hg => by
      have hge : ms.getD g [] = sortDesc (grpSlice hs_runs c ⟨g, hg⟩) := by
        simp [ms, sigOfVec, List.getD_eq_getElem?_getD, hg]
      rw [hge]
      refine ⟨?_, sortDesc_pairwise _⟩
      rw [(sortDesc_perm _).length_eq]; unfold grpSlice; simp
    have hsum_fn : ∀ f : ℕ → ℕ,
        (ms.map fun m => (m.map f).sum).sum = ∑ i : Fin j, f (c i).natAbs := fun f => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have h1 := sigOrbit_grp_sum hs_runs hms_len (fun g hg => (hms_g g hg).1) hmem_orb f
      simp_rw [h1]
      exact (sum_map_getD [] (fun m => (m.map f).sum) hms_len).symm
    have hsum_wt : ∀ (k : ℕ),
        ((runs.zip ms).map fun ((s_g, _), m) => k * s_g * (m.map fun a => a * a).sum).sum =
          k * ∑ i : Fin j, sFn i * (c i).natAbs ^ 2 := fun k => by
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have h1 := sigOrbit_grp_sum hs_runs hms_len (fun g hg => (hms_g g hg).1) hmem_orb (fun a => a * a)
      have hgrp_eq : ∀ g : Fin runs.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), k * (sFn i * (c i).natAbs ^ 2) =
            k * (runs[g.1]'g.2).1 * ((ms.getD g.1 []).map fun a => a * a).sum := fun g => by
        rw [← h1 g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hsi := (grpOfRuns_iff hs_runs i g).mp (Finset.mem_filter.mp hi).2 |>.2
        rw [hsi]; ring
      simp_rw [hgrp_eq]
      have hzip : ∀ (l1 : List (ℕ × ℕ)) (l2 : List (List ℕ)), l1.length = l2.length →
          ((l1.zip l2).map fun ((s_g, _), m) => k * s_g * (m.map fun a => a * a).sum).sum =
            ∑ g : Fin l1.length, k * (l1[g.1]'g.2).1 * ((l2.getD g.1 []).map fun a => a * a).sum := by
        intro l1; induction l1 with
        | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
        | cons x xs ih =>
          intro l2 h; cases l2 with
          | nil => simp at h
          | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
            rw [ih ys (by simpa using h)]; rfl
      exact hzip runs ms hms_len.symm
    refine ⟨hms_len, fun idx hidx => ?_, hsum_wt L, by simpa using hsum_wt 1, ?_, ?_⟩
    · have hget : ms[idx]'(by omega) = ms.getD idx [] := by simp [List.getD_eq_getElem?_getD, show idx < ms.length by omega]
      rw [hget]
      refine ⟨(hms_g idx hidx).1, (hms_g idx hidx).2, fun a ha => ?_⟩
      have hge : ms.getD idx [] = sortDesc (grpSlice hs_runs c ⟨idx, hidx⟩) := by
        simp [ms, sigOfVec, List.getD_eq_getElem?_getD, hidx]
      rw [hge, (sortDesc_perm _).mem_iff] at ha
      unfold grpSlice at ha; rw [List.mem_ofFn] at ha
      obtain ⟨o, rfl⟩ := ha
      have hstart_lt : grpStart runs idx + o.1 < j := by
        have hlen' : j = (runs.map fun x => x.2).sum := by
          have h := congrArg List.length hs_runs
          simp only [List.length_ofFn, List.length_flatMap] at h
          rw [h]; congr 1
          exact List.map_congr_left fun ⟨_, _⟩ _ => List.length_replicate
        have h1 := grpStart_succ hidx
        have h2 := grpStart_mono runs (show idx + 1 ≤ runs.length by omega)
        have h3 : grpStart runs runs.length = (runs.map fun x => x.2).sum := grpStart_end runs
        have ho : o.1 < (runs[idx]'hidx).2 := o.2
        omega
      simp only [grpSliceRaw]
      set i0 : Fin j := ⟨grpStart runs idx + o.1, hstart_lt⟩
      have hsi0 : sFn i0 = (runs[idx]'hidx).1 := by
        have hget := flatMap_replicate_getElem runs idx hidx o.1 o.2
        have hq := congrArg (fun l => l[grpStart runs idx + o.1]?) hs_runs
        have hL' : (List.ofFn sFn)[grpStart runs idx + o.1]? = some (sFn i0) := by
          rw [List.getElem?_eq_getElem (by simp; exact hstart_lt)]; simp [i0]
        have hR' : (runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)[grpStart runs idx + o.1]? =
            some (runs[idx]'hidx).1 := by
          rw [List.getElem?_eq_getElem (by rw [← hs_runs, List.length_ofFn]; exact hstart_lt)]
          exact congrArg some hget
        rw [hL', hR'] at hq; exact Option.some.inj hq
      have hc0 := (hC c hc).2.2.1 i0; rw [hsi0] at hc0
      simpa [sq, i0] using hc0
    · simpa using hsum_fn id
    · have h1 := hsum_fn (fun a => if a ≠ 0 then 1 else 0)
      have hL : (ms.map fun m => (m.filter fun a => decide (a ≠ 0)).length).sum =
          (ms.map fun m => (m.map fun a => if a ≠ 0 then 1 else 0).sum).sum := by
        congr 1; exact List.map_congr_left fun m _ => (sum_map_ne_zero_eq_filter_len m).symm
      have hR : (Finset.univ.filter fun i : Fin j => c i ≠ 0).card =
          ∑ i : Fin j, if (c i).natAbs ≠ 0 then 1 else 0 := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp
      rw [hL, h1, hR]
  refine ⟨hwf, ?_, ?_⟩
  · -- Support-1 count bound `C1.card ≤ c1`:
    let C1 := C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1
    let F := C1.image (sigOfVec hs_runs)
    have hpart : C1.card ≤ ∑ ms ∈ F, (sigOrbit runs sFn ms).card := by
      calc C1.card = ∑ ms ∈ F, (C1.filter fun c => sigOfVec hs_runs c = ms).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext c; constructor
              · intro hc; exact Finset.mem_biUnion.mpr ⟨sigOfVec hs_runs c, Finset.mem_image_of_mem _ hc, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
              · intro hc; obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hc; exact (Finset.mem_filter.mp h).1
            · intro m1 _ m2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro c h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ ms ∈ F, (sigOrbit runs sFn ms).card := Finset.sum_le_sum fun ms hms => by
            obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hms
            have hlen : (sigOfVec hs_runs c0).length = runs.length := by simp [sigOfVec]
            exact Finset.card_le_card fun c hc => (mem_sigOrbit_iff hs_runs hlen).mpr fun g => by
              have heq := (Finset.mem_filter.mp hc).2
              rw [← heq]; simp [sigOfVec, List.getD_eq_getElem?_getD, g.2]
    have hF_bd : ∑ ms ∈ F, (sigOrbit runs sFn ms).card ≤ ∑ ms ∈ F, 1 * (ms.map orbitCardGroup).prod :=
      Finset.sum_le_sum fun ms hms => by
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hms
        have hp := hsig_props c0 (Finset.mem_filter.mp hc0).1
        rw [one_mul]
        exact sigOrbit_card_le hs_runs hp.1 fun g hg => by
          have := (hp.2.1 g hg).1
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    have hs1' := hs1 F fun ms hms => by
      obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hms
      have hcC := (Finset.mem_filter.mp hc0).1
      have hc1 := (Finset.mem_filter.mp hc0).2
      obtain ⟨h1, h2, h3, _, h5, h6⟩ := hsig_props c0 hcC
      obtain ⟨hpar, hquad, _, _⟩ := hC c0 hcC
      exact ⟨h1, h2, by rw [h3]; exact hquad, by rw [zero_add, h5]; exact hpar, by rw [zero_add, h6]; exact hc1⟩
    calc C1.card ≤ ∑ ms ∈ F, (sigOrbit runs sFn ms).card := hpart
      _ ≤ ∑ ms ∈ F, 1 * (ms.map orbitCardGroup).prod := hF_bd
      _ ≤ (enumSigsAux runs L w T p runs (1000 * w) [] [] [] 1 0 0 0 true (0, [])).1 := by simpa using hs1'
  · -- Support ≥ 2 completeness:
    intro c hc hne1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsig_props c hc
    obtain ⟨hpar, hquad, _, hfisch⟩ := hC c hc
    have hfisch' := hfisch.resolve_left hne1
    obtain ⟨b, hb, hbeq⟩ := hcomp (sigOfVec hs_runs c) h1 h2 (by rw [h3]; exact hquad)
      (by rw [zero_add, h5]; exact hpar) (by rw [zero_add, h6]; exact hne1)
      (by rw [zero_add, h6, zero_add, h4]; exact hfisch')
    refine ⟨b, hb, ?_⟩
    rw [List.reverse_nil, List.nil_append] at hbeq
    rw [hbeq, mem_sigOrbit_iff hs_runs h1]
    intro g; simp [sigOfVec, List.getD_eq_getElem?_getD, g.2]

end V3BucketSoundness

/-! ## §7d. `bucketCapExact*_sound`, `checkLeafCap_sound`, `checkL2Slice_sound` & `checkV3Cert_sound` -/

section V3CertSoundness

/-- Shared helper: symmetrizing `C_b ⊆ sigOrbit runs sFn b.sig` into negation-closed `S`
gives `C_b.card ≤ markovCap` and `C_b.card ≤ bbCapFromMuV` whenever `μ ≤ muNum/muDen` and `V ≤ vNum/vDen`. -/
lemma bucket_symm_markov_bb {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {P : Matrix (Fin j) (Fin j) ℝ} (hP_symm : ∀ i k, P i k = P k i)
    {qNum muNum muDen vNum vDen : ℕ} (hq_pos : 0 < qNum) (hmuDen : 0 < muDen) (hvDen : 0 < vDen)
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q : ∀ c ∈ C_b, (qNum : ℝ) / 1000 ≤
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)))
    (hP_nn : ∀ c ∈ sigOrbit runs sFn b.sig,
      0 ≤ ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)))
    (hmu_le :
      (∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P i i)) ≤
      (muNum : ℝ) / (muDen : ℝ))
    (hv_le :
      (∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h : Fin runs.length => g < h),
        4 * (((b.cGrp.getD g.1 0 : ℝ) * (b.cGrp.getD h.1 0 : ℝ)) /
          (((runs[g.1]'g.2).2 : ℝ) * ((runs[h.1]'h.2).2 : ℝ))) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
           ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P i k) ^ 2)) +
      (∑ g : Fin runs.length,
        (if (runs[g.1]'g.2).2 ≤ 1 then 0 else
          max (2 * ((b.cGrp.getD g.1 0 : ℝ) ^ 2 - (b.qGrp.getD g.1 0 : ℝ)))
              (((runs[g.1]'g.2).2 : ℝ) * (b.qGrp.getD g.1 0 : ℝ) - (b.cGrp.getD g.1 0 : ℝ) ^ 2) /
            (((runs[g.1]'g.2).2 : ℝ) * (((runs[g.1]'g.2).2 : ℝ) - 1))) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P i k) ^ 2) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P i i) ^ 2 /
            ((runs[g.1]'g.2).2 : ℝ))) ≤
      (vNum : ℝ) / (vDen : ℝ)) :
    C_b.card ≤ markovCap b.N qNum muNum muDen ∧
    C_b.card ≤ bbCapFromMuV b.N qNum muNum muDen vNum vDen := by
  classical
  let B := sigOrbit runs sFn b.sig
  let S : Finset (Fin j → ℤ) := C_b ∪ C_b.image Neg.neg
  have hC_le_S : C_b.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
  have hS_sub : S ⊆ B := by
    intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
    · exact hC_sub h1
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
      have hmem := (mem_sigOrbit_iff hs_runs hwf.1).mp (hC_sub hc')
      rw [mem_sigOrbit_iff hs_runs hwf.1]
      intro g; have hneg : ∀ i : Fin j, ((-c') i).natAbs = (c' i).natAbs := fun i => by simp
      simpa [grpSlice, grpSliceRaw] using hmem g
  have hS_q : ∀ c ∈ S, (qNum : ℝ) / 1000 ≤
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) := by
    intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
    · exact hC_q c h1
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
      convert hC_q c' hc' using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp
  have hS_neg : ∀ c ∈ S, -c ∈ S := fun c hc => by
    rcases Finset.mem_union.mp hc with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2; rw [neg_neg]; exact Finset.mem_union_left _ hc'
  have hS_nz : (0 : Fin j → ℤ) ∉ S := fun h0 => by
    have hq := hS_q 0 h0; simp at hq
    have hqposR : (0 : ℝ) < (qNum : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (qNum : ℝ) / 1000 := by positivity
    linarith
  have hS_even : ∃ m : ℕ, S.card = 2 * m := even_card_of_neg_closed S (fun c hc h0 => hS_nz (h0 ▸ hc)) hS_neg
  have hB_le_N : B.card ≤ b.N := by
    rw [hwf.2.2.2.1]; exact sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1)
  have hS_le_N : S.card ≤ b.N := le_trans (Finset.card_le_card hS_sub) hB_le_N
  obtain ⟨hng_card, hng_pos, hflip, hswap, hcg, hqg⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  set sg : Fin runs.length → ℕ := fun g => (runs[g.1]'g.2).1
  set ng : Fin runs.length → ℕ := fun g => (runs[g.1]'g.2).2
  set cgN : Fin runs.length → ℕ := fun g => b.cGrp.getD g.1 0
  set qgN : Fin runs.length → ℕ := fun g => b.qGrp.getD g.1 0
  obtain ⟨hmean, hvar⟩ := sum_B_quad_fluct_sq_le (sg := sg) (ng := ng) (cg := cgN) (qg := qgN)
    (fun i => (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2)
    hng_card hng_pos (fun i c hc => hflip c hc i) (fun i k hik c hc => hswap c hc i k hik)
    (fun g c hc => hcg c hc g) (fun g c hc => hqg c hc g) P hP_symm
  let f : (Fin j → ℤ) → ℝ := fun c =>
    ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ))
  let μ : ℝ := ∑ g : Fin runs.length, ((cgN g : ℝ) / (ng g : ℝ)) *
    (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P i i)
  have hmean_eq : ∑ c ∈ B, f c = (B.card : ℝ) * μ := by
    have h1 : ∑ c ∈ B, (f c - μ) = 0 := hmean
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  constructor
  · refine le_trans hC_le_S (markovCap_sound hS_le_N hS_even fun _ _ => ?_)
    by_cases hB0 : B.card = 0
    · have hS0 : S.card = 0 := by have := Finset.card_le_card hS_sub; omega
      rw [hS0]; simp; positivity
    · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
      have hμ_nn : 0 ≤ μ := by
        have hsum_nn : 0 ≤ ∑ c ∈ B, f c := Finset.sum_nonneg fun c hc => hP_nn c hc
        rw [hmean_eq] at hsum_nn; nlinarith
      exact le_trans (card_markov_le hS_sub (fun c hc => hP_nn c hc) hmean_eq hS_q)
        (mul_le_mul (Nat.cast_le.mpr hB_le_N) hmu_le hμ_nn (Nat.cast_nonneg _))
  · refine le_trans hC_le_S (bbCapFromMuV_sound hS_le_N hS_even hmuDen hvDen ?_)
    intro hlt
    have hv_full : ∑ c ∈ B, (f c - μ) ^ 2 ≤ (B.card : ℝ) * ((vNum : ℝ) / (vDen : ℝ)) :=
      le_trans hvar (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg _))
    exact card_bb_le hS_sub hB_le_N hmean hv_full hS_q hmu_le hlt le_rfl (by positivity)

/-- Helper: `P1` and `P2` from orthonormal `u1, u2` satisfy `0 ≤ y^T P y ≤ ‖y‖^2`. -/
lemma proj_quad_nn_le_norm {j : ℕ} {u1 u2 : Fin j → ℝ}
    (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1) (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1)
    (hu12 : ∑ i : Fin j, u1 i * u2 i = 0) (y : Fin j → ℝ) :
    (0 ≤ (∑ i : Fin j, u1 i * y i) ^ 2 ∧ (∑ i : Fin j, u1 i * y i) ^ 2 ≤ ∑ i : Fin j, (y i) ^ 2) ∧
    (0 ≤ (∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2 ∧
      (∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2 ≤ ∑ i : Fin j, (y i) ^ 2) := by
  have h2 : (∑ i : Fin j, u1 i * y i) ^ 2 + (∑ i : Fin j, u2 i * y i) ^ 2 ≤ ∑ i : Fin j, (y i) ^ 2 := by
    let a := ∑ i : Fin j, u1 i * y i
    let b := ∑ i : Fin j, u2 i * y i
    have hnn : 0 ≤ ∑ i : Fin j, (y i - a * u1 i - b * u2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin j, (y i - a * u1 i - b * u2 i) ^ 2 = (∑ i : Fin j, (y i) ^ 2) - a ^ 2 - b ^ 2 := by
      have h1 : ∀ i : Fin j, (y i - a * u1 i - b * u2 i) ^ 2 =
          (y i) ^ 2 - 2 * a * (u1 i * y i) - 2 * b * (u2 i * y i) +
          a ^ 2 * (u1 i) ^ 2 + b ^ 2 * (u2 i) ^ 2 + 2 * (a * b) * (u1 i * u2 i) := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hu1, hu2, hu12]; dsimp only [a, b]; ring
    linarith
  exact ⟨⟨sq_nonneg _, by nlinarith [sq_nonneg (∑ i : Fin j, u2 i * y i)]⟩, ⟨by positivity, h2⟩⟩

/-- Helper: `C_b = ∅` whenever `1000 * b.ss < qNum` and every `c ∈ C_b` has `qNum/1000 ≤ y^T P y ≤ ‖y‖^2`. -/
lemma bucket_empty_of_gt_ss {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {P : Matrix (Fin j) (Fin j) ℝ}
    (hP_le_norm : ∀ y : Fin j → ℝ, ∑ i : Fin j, ∑ k : Fin j, P i k * y i * y k ≤ ∑ i : Fin j, (y i) ^ 2)
    {qNum : ℕ} (hq : 1000 * b.ss < qNum)
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q : ∀ c ∈ C_b, (qNum : ℝ) / 1000 ≤
      ∑ i : Fin j, ∑ k : Fin j, P i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ))) :
    C_b.card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨_, _, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  have h1 := hP_le_norm (fun i => Real.sqrt (sFn i) * (c i : ℝ))
  have hss : ∑ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (b.ss : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hpt, hcg c (hC_sub hc), hwf.2.2.2.2.1, ← Nat.cast_sum]
    congr 1
    exact sum_getD_eq_list_sum hwf.2.1
  have hlt : (b.ss : ℝ) < (qNum : ℝ) / 1000 := by
    have : ((1000 * b.ss : ℕ) : ℝ) < (qNum : ℝ) := by exact_mod_cast hq
    push_cast at this; linarith
  linarith [hC_q c hc]

/-- Helper: `top2Diag` upper bounds `μ_1` (`≤ t1 / dProd`) and `μ_2` (`≤ (t1 + t2) / dProd`). -/
lemma top2Diag_sound {runs : List (ℕ × ℕ)}
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {P1g P2g : Fin runs.length → ℝ}
    (hP1_nn : ∀ g, 0 ≤ P1g g) (hP1_sum : ∑ g, P1g g = 1)
    (hP2_nn : ∀ g, 0 ≤ P2g g) (hP2_le : ∀ g, P2g g ≤ ((runs[g.1]'g.2).2 : ℝ)) (hP2_sum : ∑ g, P2g g = 2) :
    let dProd := runs.foldl (fun acc (_, ng) => acc * ng) 1
    let (t1, t2) := top2Diag dProd runs b.cGrp (0, 0)
    0 < dProd ∧
    (∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) * P1g g ≤ (t1 : ℝ) / (dProd : ℝ)) ∧
    (∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) * P2g g ≤ ((t1 + t2 : ℕ) : ℝ) / (dProd : ℝ)) := by
  set dProd := runs.foldl (fun acc (_, ng) => acc * ng) 1
  have hdProd_eq : dProd = (runs.map fun (_, ng) => ng).prod := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ), l.foldl (fun acc (_, ng) => acc * ng) init = init * (l.map Prod.snd).prod := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring
    dsimp only [dProd]; rw [hgen, one_mul]
  have hdProd_pos : 0 < dProd := by
    rw [hdProd_eq]; exact List.prod_pos fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hruns_pos p hp).2
  have hdvd : ∀ g : Fin runs.length, (runs[g.1]'g.2).2 ∣ dProd := fun g => by
    rw [hdProd_eq]; exact List.dvd_prod (List.mem_map.mpr ⟨runs[g.1]'g.2, List.getElem_mem g.2, rfl⟩)
  have htop : ∀ (rs : List (ℕ × ℕ)) (cs : List ℕ) (a1 a2 : ℕ),
      rs.length = cs.length → (∀ p ∈ rs, 0 < p.2) → a2 ≤ a1 →
      let (t1, t2) := top2Diag dProd rs cs (a1, a2)
      a1 ≤ t1 ∧ a2 ≤ t2 ∧ t2 ≤ t1 ∧
      (∀ idx (hi : idx < rs.length),
        cs.getD idx 0 * (dProd / (rs[idx]'hi).2) ≤ t1 ∧
        (2 ≤ (rs[idx]'hi).2 → cs.getD idx 0 * (dProd / (rs[idx]'hi).2) ≤ t2) ∧
        (a1 ≤ t2 ∨ cs.getD idx 0 * (dProd / (rs[idx]'hi).2) ≤ t2)) ∧
      (∀ idx1 idx2 (h1 : idx1 < rs.length) (h2 : idx2 < rs.length), idx1 ≠ idx2 →
        cs.getD idx1 0 * (dProd / (rs[idx1]'h1).2) ≤ t2 ∨
        cs.getD idx2 0 * (dProd / (rs[idx2]'h2).2) ≤ t2) := by
    intro rs; induction rs with
    | nil => intro cs a1 a2 _ _ ha; cases cs <;> simp [top2Diag, ha]
    | cons r0 rs ih =>
      intro cs a1 a2 hlen hpos ha
      cases cs with
      | nil => simp at hlen
      | cons c0 cs =>
        unfold top2Diag
        set v0 := c0 * (dProd / r0.2)
        have hr0 : 0 < r0.2 := hpos r0 (by simp)
        set p' := if r0.2 ≥ 2 then (if v0 ≥ a1 then (v0, v0) else if v0 ≥ a2 then (a1, v0) else (a1, a2))
          else if r0.2 == 1 then (if v0 ≥ a1 then (v0, a1) else if v0 ≥ a2 then (a1, v0) else (a1, a2))
          else (a1, a2)
        have hp' : a1 ≤ p'.1 ∧ a2 ≤ p'.2 ∧ p'.2 ≤ p'.1 ∧ v0 ≤ p'.1 ∧ (2 ≤ r0.2 → v0 ≤ p'.2) ∧
            (a1 ≤ p'.2 ∨ v0 ≤ p'.2) := by
          dsimp only [p']
          by_cases h2 : r0.2 ≥ 2
          · simp only [h2, ↓reduceIte]; split_ifs <;> simp <;> omega
          · have h1 : r0.2 = 1 := by omega
            simp only [h1]; norm_num; split_ifs <;> simp <;> omega
        obtain ⟨ht1, ht2, h21, hall, hpair⟩ := ih cs p'.1 p'.2 (by simpa using hlen)
          (fun p hp => hpos p (by simp [hp])) hp'.2.2.1
        refine ⟨le_trans hp'.1 ht1, le_trans hp'.2.1 ht2, h21, ?_, ?_⟩
        · intro idx hi
          cases idx with
          | zero =>
            refine ⟨le_trans hp'.2.2.2.1 ht1, fun h2 => le_trans (hp'.2.2.2.2.1 h2) ht2, ?_⟩
            rcases hp'.2.2.2.2.2 with hA | hV
            · exact Or.inl (le_trans hA ht2)
            · exact Or.inr (le_trans hV ht2)
          | succ idx' =>
            obtain ⟨ha1, ha2, ha3⟩ := hall idx' (by simpa using hi)
            refine ⟨ha1, ha2, ha3.imp (fun h => le_trans hp'.1 h) id⟩
        · intro idx1 idx2 h1 h2 hne
          cases idx1 with
          | zero =>
            cases idx2 with
            | zero => exact absurd rfl hne
            | succ idx2' =>
              exact ((hall idx2' (by simpa using h2)).2.2).imp (fun h => le_trans hp'.2.2.2.1 h) id
          | succ idx1' =>
            cases idx2 with
            | zero =>
              exact (((hall idx1' (by simpa using h1)).2.2).imp (fun h => le_trans hp'.2.2.2.1 h) id).symm
            | succ idx2' =>
              exact hpair idx1' idx2' (by simpa using h1) (by simpa using h2) (by omega)
  have htop0 := htop runs b.cGrp 0 0 hwf.2.1.symm (fun p hp => (hruns_pos p hp).2) le_rfl
  dsimp only; rcases hres : top2Diag dProd runs b.cGrp (0, 0) with ⟨t1, t2⟩
  rw [hres] at htop0
  obtain ⟨_, _, ht21, hall, hpair⟩ := htop0
  have hval : ∀ g : Fin runs.length,
      (b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ) =
        ((b.cGrp.getD g.1 0 * (dProd / (runs[g.1]'g.2).2) : ℕ) : ℝ) / (dProd : ℝ) := fun g => by
    have hng_pos : (0 : ℝ) < ((runs[g.1]'g.2).2 : ℝ) := Nat.cast_pos.mpr (hruns_pos _ (List.getElem_mem g.2)).2
    rw [div_eq_div_iff (ne_of_gt hng_pos) (ne_of_gt (Nat.cast_pos.mpr hdProd_pos))]
    have hnat : b.cGrp.getD g.1 0 * dProd = b.cGrp.getD g.1 0 * (dProd / (runs[g.1]'g.2).2) * (runs[g.1]'g.2).2 := by
      rw [mul_assoc, Nat.div_mul_cancel (hdvd g)]
    exact_mod_cast hnat
  refine ⟨hdProd_pos, ?_, ?_⟩
  · calc ∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) * P1g g
        ≤ ∑ g : Fin runs.length, ((t1 : ℝ) / (dProd : ℝ)) * P1g g := Finset.sum_le_sum fun g _ => by
          rw [hval g]
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hP1_nn g)
          exact_mod_cast (hall g.1 g.2).1
      _ = ((t1 : ℝ) / (dProd : ℝ)) * ∑ g : Fin runs.length, P1g g := (Finset.mul_sum _ _ _).symm
      _ = (t1 : ℝ) / (dProd : ℝ) := by rw [hP1_sum, mul_one]
  · set v : Fin runs.length → ℕ := fun g => b.cGrp.getD g.1 0 * (dProd / (runs[g.1]'g.2).2)
    by_cases hex : ∃ g0 : Fin runs.length, t2 < v g0
    · obtain ⟨g0, hg0⟩ := hex
      have hng0 : (runs[g0.1]'g0.2).2 = 1 := by
        have hpos := (hruns_pos _ (List.getElem_mem g0.2)).2
        by_contra hne; have := (hall g0.1 g0.2).2.1 (by omega); dsimp only [v] at hg0; omega
      have hP2_g0 : P2g g0 ≤ 1 := by simpa [hng0] using hP2_le g0
      have hother : ∀ g : Fin runs.length, g ≠ g0 → v g ≤ t2 := fun g hne => by
        rcases hpair g.1 g0.1 g.2 g0.2 (Fin.val_ne_of_ne hne) with h1 | h2
        · exact h1
        · dsimp only [v] at hg0; omega
      have hsplit : ∑ g : Fin runs.length, (v g : ℝ) * P2g g ≤ ((t1 + t2 : ℕ) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g0)]
        have hrest : ∑ g ∈ Finset.univ.erase g0, (v g : ℝ) * P2g g ≤
            ∑ g ∈ Finset.univ.erase g0, (t2 : ℝ) * P2g g :=
          Finset.sum_le_sum fun g hg =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hother g (Finset.ne_of_mem_erase hg)) (hP2_nn g)
        have hrest_eq : ∑ g ∈ Finset.univ.erase g0, (t2 : ℝ) * P2g g = (t2 : ℝ) * (2 - P2g g0) := by
          rw [← Finset.mul_sum]
          have hsum := Finset.add_sum_erase Finset.univ P2g (Finset.mem_univ g0)
          have hsub : ∑ g ∈ Finset.univ.erase g0, P2g g = 2 - P2g g0 := by linarith
          rw [hsub]
        have h1 : (v g0 : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast (hall g0.1 g0.2).1
        have h2 : (t2 : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast ht21
        have hdiff : ((t1 : ℝ) - (t2 : ℝ)) * P2g g0 ≤ (t1 : ℝ) - (t2 : ℝ) := by nlinarith
        push_cast; nlinarith [hP2_nn g0]
      calc ∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) * P2g g
          = (∑ g : Fin runs.length, (v g : ℝ) * P2g g) / (dProd : ℝ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun g _ => by rw [hval g]; ring
        _ ≤ ((t1 + t2 : ℕ) : ℝ) / (dProd : ℝ) := div_le_div_of_nonneg_right hsplit (Nat.cast_nonneg _)
    · push Not at hex
      calc ∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) * P2g g
          ≤ ∑ g : Fin runs.length, ((t2 : ℝ) / (dProd : ℝ)) * P2g g := Finset.sum_le_sum fun g _ => by
            rw [hval g]
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hP2_nn g)
            exact_mod_cast hex g
        _ = ((t2 : ℝ) / (dProd : ℝ)) * ∑ g : Fin runs.length, P2g g := (Finset.mul_sum _ _ _).symm
        _ = 2 * (t2 : ℝ) / (dProd : ℝ) := by rw [hP2_sum]; ring
        _ ≤ ((t1 + t2 : ℕ) : ℝ) / (dProd : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have : (t2 : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast ht21
            push_cast; linarith

/-- Soundness of `bucketCapExactGlobal`! -/
lemma bucketCapExactGlobal_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {q1 q2 : ℕ}
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : q1 ≠ 0 → ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_q2 : q2 ≠ 0 → ∀ c ∈ C_b, (q2 : ℝ) / 1000 ≤
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ bucketCapExactGlobal runs b q1 q2 := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold bucketCapExactGlobal
  by_cases hN0 : (b.N == 0) = true
  · simp only [hN0, ↓reduceIte]; simp at hN0; omega
  simp only [hN0, Bool.false_eq_true, ↓reduceIte]
  let P1 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
  let P2 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k + u2 i * u2 k
  obtain ⟨hng_card, hng_pos, _, _, _, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  obtain ⟨hP1_symm, hP1_quad, hP1_sum, hP1_bd, _, _, _, hP1_frob⟩ := proj_rank1_props hng_card hu1
  obtain ⟨hP2_symm, hP2_quad, hP2_sum, hP2_bd, _, _, hP2_frob⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
  obtain ⟨hdProd_pos, hmu1_top, hmu2_top⟩ := top2Diag_sound hruns_pos hwf
    (fun g => (hP1_bd g).1) hP1_sum (fun g => (hP2_bd g).2.2.1) (fun g => (hP2_bd g).2.2.2.2) hP2_sum
  have hP1_tr : ∑ i : Fin j, P1 i i = (1 : ℝ) := by simpa [P1, sq] using hu1
  have hP2_tr : ∑ i : Fin j, P2 i i = (2 : ℝ) := by
    have : ∑ i : Fin j, P2 i i = (∑ i : Fin j, (u1 i) ^ 2) + (∑ i : Fin j, (u2 i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [P2, sq]
    rw [this, hu1, hu2]; norm_num
  have hdot1 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP1_quad]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hdot2 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP2_quad]; congr 1 <;> (congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
  set dProd := runs.foldl (fun acc (_, ng) => acc * ng) 1
  rcases htop_eq : top2Diag dProd runs b.cGrp (0, 0) with ⟨t1, t2⟩
  rw [htop_eq] at hmu1_top hmu2_top
  -- First prove `C_b.card ≤ c1`:
  have hc1 : C_b.card ≤
      (if q1 == 0 then b.N else if 1000 * b.ss < q1 then 0
       else min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (wt3TableCap b q1))
                (min (markovCap b.N q1 t1 dProd) (globalSfCap runs b 1 q1))) := by
    by_cases hq1 : q1 = 0
    · simp [hq1]; exact hcard_N
    have hq1b : (q1 == 0) = false := beq_false_of_ne hq1
    simp only [hq1b, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : 1000 * b.ss < q1
    · simp only [hgt, ↓reduceIte]
      have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
        (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
        hgt hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
      omega
    simp only [hgt, ↓reduceIte]
    refine le_min (le_min (le_min hcard_N
      (hetCsCap_sound hs_runs hs_pos hruns_pos hwf hu1 hC_sub (hC_q1 hq1)))
      (wt3TableCap_sound hs_runs hs_pos hwf hu1 hC_sub (hC_q1 hq1)))
      (le_min ?_ ?_)
    · -- `markovCap` via `bucket_symm_markov_bb` (with dummy `vNum, vDen`, we only use `.1`!)
      -- Actually prove Markov directly using `card_markov_le` + `markovCap_sound`!
      -- Wait: `bucket_symm_markov_bb` needs `hv_le` — let's avoid needing `hv_le` by writing `bucket_symm_markov`?
      -- Even simpler: call `markovCap_sound` directly (10 lines)!
      let B := sigOrbit runs sFn b.sig
      let S : Finset (Fin j → ℤ) := C_b ∪ C_b.image Neg.neg
      have hS_sub : S ⊆ B := fun c hc => by
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact hC_sub h1
        · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
          rw [mem_sigOrbit_iff hs_runs hwf.1]; intro g
          have := (mem_sigOrbit_iff hs_runs hwf.1).mp (hC_sub hc') g
          have hneg : ∀ i : Fin j, ((-c') i).natAbs = (c' i).natAbs := fun i => by simp
          simpa [grpSlice, grpSliceRaw] using this
      have hS_q : ∀ c ∈ S, (q1 : ℝ) / 1000 ≤
          ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) := by
        intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
        · rw [hdot1]; exact hC_q1 hq1 c h1
        · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
          rw [hdot1]; convert hC_q1 hq1 c' hc' using 1
          have : ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * ((-c' : Fin j → ℤ) i : ℝ) =
              -(∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c' i : ℝ)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
          rw [this, neg_sq]
      have hS_even : ∃ m : ℕ, S.card = 2 * m := even_card_of_neg_closed S
        (fun c hc h0 => by
          have := hS_q 0 (h0 ▸ hc); simp at this
          have hq1R : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < (q1 : ℝ) / 1000 := by positivity
          linarith)
        (fun c hc => by
          rcases Finset.mem_union.mp hc with h1 | h2
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
          · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2; rw [neg_neg]; exact Finset.mem_union_left _ hc')
      have hB_le : B.card ≤ b.N := by rw [hwf.2.2.2.1]; exact sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1)
      obtain ⟨_, _, hflip, hswap, hcg, hqg⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
      have hmean := (sum_B_quad_fluct_sq_le
        (sg := fun g : Fin runs.length => (runs[g.1]'g.2).1)
        (ng := fun g : Fin runs.length => (runs[g.1]'g.2).2)
        (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
        (qg := fun g : Fin runs.length => b.qGrp.getD g.1 0)
        (fun i => (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2)
        hng_card hng_pos (fun i c hc => hflip c hc i) (fun i k hik c hc => hswap c hc i k hik)
        (fun g c hc => hcg c hc g) (fun g c hc => hqg c hc g) P1 hP1_symm).1
      refine le_trans (Finset.card_le_card Finset.subset_union_left)
        (markovCap_sound (le_trans (Finset.card_le_card hS_sub) hB_le) hS_even fun _ _ => ?_)
      have hmean_eq : ∑ c ∈ B, ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
        (B.card : ℝ) * (∑ g : Fin runs.length, (b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hmean; linarith
      have hm1 := card_markov_le hS_sub (fun c _ => by rw [hdot1]; positivity) hmean_eq hS_q
      have hμ_nn : 0 ≤ ∑ g : Fin runs.length, (b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i :=
        Finset.sum_nonneg fun g _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => by simp only [P1, Matrix.of_apply, ← sq]; exact sq_nonneg _)
      exact le_trans hm1 (mul_le_mul (Nat.cast_le.mpr hB_le) (by simpa [P1] using hmu1_top) hμ_nn (Nat.cast_nonneg _))
    · exact globalSfCap_sound hs_runs hruns_pos hwf hP1_symm (by simpa only [Nat.cast_one] using hP1_tr)
        (fun hj => by rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hP1_frob]; simp [show j ≠ 0 by omega])
        (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
        hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
  -- Now handle `q2`:
  by_cases hq2 : q2 = 0
  · simp only [hq2, beq_self_eq_true, ↓reduceIte]; exact hc1
  have hq2b : (q2 == 0) = false := beq_false_of_ne hq2
  simp only [hq2b, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt2 : 1000 * b.ss < q2
  · simp only [hgt2, ↓reduceIte]
    have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
      (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
      hgt2 hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc)
    omega
  simp only [hgt2, ↓reduceIte]
  refine le_min hc1 (le_min ?_ ?_)
  · -- Markov for `P2`
    let B := sigOrbit runs sFn b.sig
    let S : Finset (Fin j → ℤ) := C_b ∪ C_b.image Neg.neg
    have hS_sub : S ⊆ B := fun c hc => by
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact hC_sub h1
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        rw [mem_sigOrbit_iff hs_runs hwf.1]; intro g
        have := (mem_sigOrbit_iff hs_runs hwf.1).mp (hC_sub hc') g
        have hneg : ∀ i : Fin j, ((-c') i).natAbs = (c' i).natAbs := fun i => by simp
        simpa [grpSlice, grpSliceRaw] using this
    have hS_q : ∀ c ∈ S, (q2 : ℝ) / 1000 ≤
        ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) := by
      intro c hc; rcases Finset.mem_union.mp hc with h1 | h2
      · rw [hdot2]; exact hC_q2 hq2 c h1
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        rw [hdot2]; convert hC_q2 hq2 c' hc' using 1
        have h1' : ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * ((-c' : Fin j → ℤ) i : ℝ) =
            -(∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c' i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
        have h2' : ∑ i : Fin j, u2 i * Real.sqrt (sFn i) * ((-c' : Fin j → ℤ) i : ℝ) =
            -(∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c' i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
        rw [h1', h2', neg_sq, neg_sq]
    have hS_even : ∃ m : ℕ, S.card = 2 * m := even_card_of_neg_closed S
      (fun c hc h0 => by
        have := hS_q 0 (h0 ▸ hc); simp at this
        have hq2R : (0 : ℝ) < (q2 : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (0 : ℝ) < (q2 : ℝ) / 1000 := by positivity
        linarith)
      (fun c hc => by
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
        · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2; rw [neg_neg]; exact Finset.mem_union_left _ hc')
    have hB_le : B.card ≤ b.N := by rw [hwf.2.2.2.1]; exact sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1)
    obtain ⟨_, _, hflip, hswap, hcg, hqg⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
    have hmean := (sum_B_quad_fluct_sq_le
      (sg := fun g : Fin runs.length => (runs[g.1]'g.2).1)
      (ng := fun g : Fin runs.length => (runs[g.1]'g.2).2)
      (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
      (qg := fun g : Fin runs.length => b.qGrp.getD g.1 0)
      (fun i => (grpOfRuns_iff hs_runs i (grpOfRuns runs hs_runs i)).mp rfl |>.2)
      hng_card hng_pos (fun i c hc => hflip c hc i) (fun i k hik c hc => hswap c hc i k hik)
      (fun g c hc => hcg c hc g) (fun g c hc => hqg c hc g) P2 hP2_symm).1
    refine le_trans (Finset.card_le_card Finset.subset_union_left)
      (markovCap_sound (le_trans (Finset.card_le_card hS_sub) hB_le) hS_even fun _ _ => ?_)
    have hmean_eq : ∑ c ∈ B, ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (B.card : ℝ) * (∑ g : Fin runs.length, (b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hmean; linarith
    have hm2 := card_markov_le hS_sub (fun c _ => by rw [hdot2]; positivity) hmean_eq hS_q
    have hμ_nn : 0 ≤ ∑ g : Fin runs.length, (b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i :=
      Finset.sum_nonneg fun g _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => by simp only [P2, Matrix.of_apply, ← sq]; positivity)
    exact le_trans hm2 (mul_le_mul (Nat.cast_le.mpr hB_le) (by simpa [P2] using hmu2_top) hμ_nn (Nat.cast_nonneg _))
  · exact globalSfCap_sound hs_runs hruns_pos hwf hP2_symm (by simpa only [Nat.cast_ofNat] using hP2_tr)
      (fun hj => by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hP2_frob]; simp [show j ≠ 0 by omega])
      (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
      hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc)

end V3CertSoundness

/-! ## §7e. `bucketCapExactK1/K2/K3_sound`, `checkLeafCap_sound`, `checkL2Slice_sound` & `checkV3Cert_sound` -/

section V3CertSoundnessPart2

/-- Soundness of `bucketCapExactK1` (`runs.length = 1`). -/
lemma bucketCapExactK1_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    (hK1 : runs.length = 1)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {q1 q2 : ℕ}
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : q1 ≠ 0 → ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_q2 : q2 ≠ 0 → ∀ c ∈ C_b, (q2 : ℝ) / 1000 ≤
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ bucketCapExactK1 runs b q1 q2 := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold bucketCapExactK1
  by_cases hN0 : (b.N == 0) = true
  · simp only [hN0, ↓reduceIte]; simp at hN0; omega
  simp only [hN0, Bool.false_eq_true, ↓reduceIte]
  let g0 : Fin runs.length := ⟨0, by omega⟩
  have huniv1 : (Finset.univ : Finset (Fin runs.length)) = {g0} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
  set n0 := (runs.getD 0 (1, 1)).2
  have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
  have hn0_pos : 0 < n0 := by rw [← hn0_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  set c0 := b.cGrp.getD 0 0
  set q0 := b.qGrp.getD 0 0
  rcases hlgg_eq : lggNumDen n0 c0 q0 with ⟨lNum, lDen⟩
  have hlDen_pos : 0 < lDen := by
    unfold lggNumDen at hlgg_eq; split_ifs at hlgg_eq
    · cases hlgg_eq; omega
    · cases hlgg_eq; exact Nat.mul_pos (by omega) (by omega)
  let P1 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
  let P2 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k + u2 i * u2 k
  obtain ⟨hng_card, hng_pos, _, _, _, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  obtain ⟨hP1_symm, hP1_quad, hP1_sum, _, _, hP1_tsum, _, _⟩ := proj_rank1_props hng_card hu1
  obtain ⟨hP2_symm, hP2_quad, hP2_sum, _, hP2_tsum, _, _⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
  dsimp only at hP1_sum hP1_tsum hP2_sum hP2_tsum
  have hP1g0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), P1 i i = 1 := by
    rw [huniv1, Finset.sum_singleton] at hP1_sum; exact hP1_sum
  have hP2g0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), P2 i i = 2 := by
    rw [huniv1, Finset.sum_singleton] at hP2_sum; exact hP2_sum
  have ht1g0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
      ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P1 i k) ^ 2 = 1 := by
    have := hP1_tsum g0; rw [huniv1, Finset.sum_singleton, hP1g0] at this; exact this
  have ht2g0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
      ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i k) ^ 2 = 2 := by
    have := hP2_tsum g0; rw [huniv1, Finset.sum_singleton, hP2g0] at this; exact this
  have hdot1 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP1_quad]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hdot2 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP2_quad]; congr 1 <;> (congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
  have hlgg_bound : (if n0 ≤ 1 then (0 : ℝ) else
      max (2 * ((c0 : ℝ) ^ 2 - (q0 : ℝ))) ((n0 : ℝ) * (q0 : ℝ) - (c0 : ℝ) ^ 2) / ((n0 : ℝ) * ((n0 : ℝ) - 1))) ≤
      (lNum : ℝ) / (lDen : ℝ) := by
    by_cases h1 : n0 ≤ 1
    · simp only [h1, ↓reduceIte]; positivity
    · simp only [h1, ↓reduceIte]
      have h2 : 2 ≤ n0 := by omega
      obtain ⟨_, ha, hb⟩ := lggNumDen_ge (c_g := c0) (q_g := q0) h2
      rw [hlgg_eq] at ha hb
      have hden_pos : (0 : ℝ) < (n0 : ℝ) * ((n0 : ℝ) - 1) := by
        have h2R : (2 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast h2
        have : (0 : ℝ) < (n0 : ℝ) - 1 := by linarith
        positivity
      rw [div_le_iff₀ hden_pos, max_le_iff]
      exact ⟨(div_le_iff₀ hden_pos).mp ha, (div_le_iff₀ hden_pos).mp hb⟩
  have hno_lt : ∀ g : Fin runs.length, (Finset.univ.filter fun h : Fin runs.length => g < h) = ∅ := fun g => by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.mk_le_mk.mpr (by omega)
  -- Step 1: `C_b.card ≤ cap1`
  have hcap1 : C_b.card ≤
      (if q1 == 0 then b.N else if 1000 * b.ss < q1 then 0
       else min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (wt3TableCap b q1))
                (min (markovCap b.N q1 c0 n0) (bbCapFromMuV b.N q1 c0 n0 ((n0 - 1) * lNum) (n0 * lDen)))) := by
    by_cases hq1 : q1 = 0
    · simp [hq1]; exact hcard_N
    have hq1b : (q1 == 0) = false := beq_false_of_ne hq1
    simp only [hq1b, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : 1000 * b.ss < q1
    · simp only [hgt, ↓reduceIte]
      have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
        (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
        hgt hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
      omega
    simp only [hgt, ↓reduceIte]
    have hmb := bucket_symm_markov_bb hs_runs hruns_pos hwf hP1_symm (by omega : 0 < q1) hn0_pos (Nat.mul_pos hn0_pos hlDen_pos)
      hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
      (fun c _ => by rw [hdot1]; positivity)
      (by rw [huniv1, Finset.sum_singleton, hP1g0, mul_one, hn0_eq])
      (by
        simp only [hno_lt, Finset.sum_empty, Finset.sum_const_zero, zero_add]
        rw [huniv1, Finset.sum_singleton, ht1g0, hP1g0, hn0_eq]
        have hfac : (1 : ℝ) - 1 ^ 2 / (n0 : ℝ) = ((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ) := by
          rw [Nat.cast_sub hn0_pos]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos)]; ring
        rw [hfac]
        calc _ * (((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ)) ≤ ((lNum : ℝ) / (lDen : ℝ)) * (((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ)) :=
              mul_le_mul_of_nonneg_right hlgg_bound (by positivity)
          _ = (((n0 - 1) * lNum : ℕ) : ℝ) / ((n0 * lDen : ℕ) : ℝ) := by push_cast; ring)
    exact le_min (le_min (le_min hcard_N (hetCsCap_sound hs_runs hs_pos hruns_pos hwf hu1 hC_sub (hC_q1 hq1)))
      (wt3TableCap_sound hs_runs hs_pos hwf hu1 hC_sub (hC_q1 hq1))) (le_min hmb.1 hmb.2)
  -- Step 2: `q2`
  by_cases hskip2 : (q2 == 0 || n0 < 3) = true
  · simp only [hskip2, ↓reduceIte]; exact hcap1
  simp only [hskip2, Bool.false_eq_true, ↓reduceIte]
  have hq2_nz : q2 ≠ 0 := by simp at hskip2; exact hskip2.1
  have hn0_ge3 : 3 ≤ n0 := by simp at hskip2; omega
  by_cases hgt2 : 1000 * b.ss < q2
  · simp only [hgt2, ↓reduceIte]
    have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
      (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
      hgt2 hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2_nz c hc)
    omega
  simp only [hgt2, ↓reduceIte]
  have hmb2 := bucket_symm_markov_bb hs_runs hruns_pos hwf hP2_symm (by omega : 0 < q2) hn0_pos (Nat.mul_pos hn0_pos hlDen_pos)
    hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2_nz c hc)
    (fun c _ => by rw [hdot2]; positivity)
    (by rw [huniv1, Finset.sum_singleton, hP2g0, hn0_eq]; change ((c0 : ℝ) / (n0 : ℝ)) * 2 ≤ ((2 * c0 : ℕ) : ℝ) / (n0 : ℝ); push_cast; ring_nf; exact le_rfl)
    (by
      simp only [hno_lt, Finset.sum_empty, Finset.sum_const_zero, zero_add]
      rw [huniv1, Finset.sum_singleton, ht2g0, hP2g0, hn0_eq]
      have hfac : (2 : ℝ) - 2 ^ 2 / (n0 : ℝ) = (2 * ((n0 - 2 : ℕ) : ℝ)) / (n0 : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n0)]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos)]; ring
      rw [hfac]
      calc _ * ((2 * ((n0 - 2 : ℕ) : ℝ)) / (n0 : ℝ)) ≤ ((lNum : ℝ) / (lDen : ℝ)) * ((2 * ((n0 - 2 : ℕ) : ℝ)) / (n0 : ℝ)) :=
            mul_le_mul_of_nonneg_right hlgg_bound (by positivity)
        _ = ((2 * (n0 - 2) * lNum : ℕ) : ℝ) / ((n0 * lDen : ℕ) : ℝ) := by push_cast; ring)
  exact le_min hcap1 (le_min hmb2.1 hmb2.2)

end V3CertSoundnessPart2

/-! ## §7f. `bucketCapExactK2_sound`, `bucketCapExactK3_sound`, `checkLeafCap_sound` & `checkV3Cert_sound` -/

section V3CertSoundnessPart3

set_option maxHeartbeats 400000 in
/-- Soundness of `bucketCapExactK2` (`runs.length = 2`, coupled `P₁ ≤ P₂` + `t₀₁ ∈ [u/1000, v/1000]`). -/
lemma bucketCapExactK2_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    (hK2 : runs.length = 2)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {q1 q2 a1 b1 a2 b2 u v : ℕ}
    (ha1b1 : a1 ≤ b1) (hb1_le : b1 ≤ 1000)
    (ha2b2 : a2 ≤ b2) (hb2_le : b2 ≤ 2000)
    (_huv : u ≤ v)
    (hp1_lo : (a1 : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), (u1 i) ^ 2)
    (hp1_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), (u1 i) ^ 2 ≤ (b1 : ℝ) / 1000)
    (hp2_lo : (a2 : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2))
    (hp2_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2) ≤ (b2 : ℝ) / 1000)
    (ht01_lo : (u : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩),
      ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨1, by omega⟩), (u1 i * u1 k + u2 i * u2 k) ^ 2)
    (ht01_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩),
      ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨1, by omega⟩), (u1 i * u1 k + u2 i * u2 k) ^ 2 ≤ (v : ℝ) / 1000)
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : q1 ≠ 0 → ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_q2 : q2 ≠ 0 → ∀ c ∈ C_b, (q2 : ℝ) / 1000 ≤
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ bucketCapExactK2 runs b q1 q2 a1 b1 a2 b2 u v := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold bucketCapExactK2
  by_cases hN0 : (b.N == 0) = true
  · simp only [hN0, ↓reduceIte]; simp at hN0; omega
  simp only [hN0, Bool.false_eq_true, ↓reduceIte]
  let g0 : Fin runs.length := ⟨0, by omega⟩
  let g1 : Fin runs.length := ⟨1, by omega⟩
  have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
  have huniv2 : (Finset.univ : Finset (Fin runs.length)) = {g0, g1} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : g.1 = 0
    · left; exact Fin.ext h
    · right; exact Fin.ext (by dsimp only [g1]; have := g.2; omega)
  set n0 := (runs.getD 0 (1, 1)).2
  set n1 := (runs.getD 1 (1, 1)).2
  have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
  have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
  have hn0_pos : 0 < n0 := by rw [← hn0_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  have hn1_pos : 0 < n1 := by rw [← hn1_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  set c0 := b.cGrp.getD 0 0
  set c1 := b.cGrp.getD 1 0
  set qg0 := b.qGrp.getD 0 0
  set qg1 := b.qGrp.getD 1 0
  set m0 := max 1 (n0 - 1)
  set m1 := max 1 (n1 - 1)
  set D := n0 * n1 * m0 * m1
  have hm0_pos : 0 < m0 := by omega
  have hm1_pos : 0 < m1 := by omega
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  rcases hl0_eq : lggNumDen n0 c0 qg0 with ⟨l0n, l0d⟩
  rcases hl1_eq : lggNumDen n1 c1 qg1 with ⟨l1n, l1d⟩
  set L0 := l0n * (D / l0d)
  set L1 := l1n * (D / l1d)
  set E01_4 := 4 * c0 * c1 * m0 * m1
  -- Exact rational bounds for `lgg 0 ≤ L0 / D`, `lgg 1 ≤ L1 / D`, and `4 * c0 * c1 / (n0 * n1) = E01_4 / D`:
  have hlgg_D : ∀ (nk ck qk ln ld : ℕ), 0 < nk → lggNumDen nk ck qk = (ln, ld) → ld ∣ D →
      (if nk ≤ 1 then (0 : ℝ) else
        max (2 * ((ck : ℝ) ^ 2 - (qk : ℝ))) ((nk : ℝ) * (qk : ℝ) - (ck : ℝ) ^ 2) / ((nk : ℝ) * ((nk : ℝ) - 1))) ≤
      ((ln * (D / ld) : ℕ) : ℝ) / (D : ℝ) := by
    intro nk ck qk ln ld hnk hl_eq hdvd
    by_cases h1 : nk ≤ 1
    · simp only [h1, ↓reduceIte]; positivity
    simp only [h1, ↓reduceIte]
    have h2 : 2 ≤ nk := by omega
    obtain ⟨hld, ha, hb⟩ := lggNumDen_ge (c_g := ck) (q_g := qk) h2
    rw [hl_eq] at hld ha hb; dsimp only at hld ha hb
    have hld_pos : 0 < ld := by rw [hld]; exact Nat.mul_pos (by omega) (by omega)
    have hden_pos : (0 : ℝ) < (nk : ℝ) * ((nk : ℝ) - 1) := by
      have h2R : (2 : ℝ) ≤ (nk : ℝ) := by exact_mod_cast h2
      have : (0 : ℝ) < (nk : ℝ) - 1 := by linarith
      positivity
    have hfrac : (ln : ℝ) / (ld : ℝ) = ((ln * (D / ld) : ℕ) : ℝ) / (D : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt (Nat.cast_pos.mpr hld_pos)) (ne_of_gt (Nat.cast_pos.mpr hD_pos))]
      have hnat : ln * D = ln * (D / ld) * ld := by rw [mul_assoc, Nat.div_mul_cancel hdvd]
      exact_mod_cast hnat
    rw [← hfrac, div_le_iff₀ hden_pos, max_le_iff]
    exact ⟨(div_le_iff₀ hden_pos).mp ha, (div_le_iff₀ hden_pos).mp hb⟩
  have hl0_dvd : l0d ∣ D := by
    unfold lggNumDen at hl0_eq; split_ifs at hl0_eq
    · cases hl0_eq; exact one_dvd D
    · cases hl0_eq; dsimp only [D, m0]; rw [max_eq_right (by omega : 1 ≤ n0 - 1)]
      exact ⟨n1 * m1, by ring⟩
  have hl1_dvd : l1d ∣ D := by
    unfold lggNumDen at hl1_eq; split_ifs at hl1_eq
    · cases hl1_eq; exact one_dvd D
    · cases hl1_eq; dsimp only [D, m1]; rw [max_eq_right (by omega : 1 ≤ n1 - 1)]
      exact ⟨n0 * m0, by ring⟩
  have hL0_ge := hlgg_D n0 c0 qg0 l0n l0d hn0_pos hl0_eq hl0_dvd
  have hL1_ge := hlgg_D n1 c1 qg1 l1n l1d hn1_pos hl1_eq hl1_dvd
  have hL0_def : l0n * (D / l0d) = L0 := rfl
  have hL1_def : l1n * (D / l1d) = L1 := rfl
  rw [hL0_def] at hL0_ge
  rw [hL1_def] at hL1_ge
  have hE01_eq : 4 * ((c0 : ℝ) * (c1 : ℝ) / ((n0 : ℝ) * (n1 : ℝ))) = (E01_4 : ℝ) / (D : ℝ) := by
    dsimp only [E01_4, D]; push_cast
    have hn0R : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn0_pos)
    have hn1R : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn1_pos)
    have hm0R : (m0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm0_pos)
    have hm1R : (m1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm1_pos)
    field_simp [hn0R, hn1R, hm0R, hm1R]
  let P1 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
  let P2 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k + u2 i * u2 k
  obtain ⟨hng_card, hng_pos, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  obtain ⟨hP1_symm, hP1_quad, hP1_sum, hP1_bd, hP1_teq, _, _, hP1_frob⟩ := proj_rank1_props hng_card hu1
  obtain ⟨hP2_symm, hP2_quad, hP2_sum, hP2_bd, hP2_tsum, _, hP2_frob⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
  dsimp only at hP1_sum hP1_bd hP1_teq hP2_sum hP2_bd hP2_tsum
  have hP1_tr : ∑ i : Fin j, P1 i i = (1 : ℝ) := by simpa [P1, sq] using hu1
  have hP2_tr : ∑ i : Fin j, P2 i i = (2 : ℝ) := by
    have : ∑ i : Fin j, P2 i i = (∑ i : Fin j, (u1 i) ^ 2) + (∑ i : Fin j, (u2 i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [P2, sq]
    rw [this, hu1, hu2]; norm_num
  have hdot1 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP1_quad]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hdot2 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP2_quad]; congr 1 <;> (congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
  set p1 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), P1 i i
  set p2 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), P2 i i
  set t01 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
    ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i k) ^ 2
  have hp1_eq_u : p1 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u1 i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp [P1, sq]
  have hp2_eq_u : p2 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp [P2, sq]
  have hp1_g1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), P1 i i = 1 - p1 := by
    rw [huniv2, Finset.sum_pair hg01] at hP1_sum; linarith
  have hp2_g1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), P2 i i = 2 - p2 := by
    rw [huniv2, Finset.sum_pair hg01] at hP2_sum; linarith
  have hp1_lo' : (a1 : ℝ) / 1000 ≤ p1 := by rw [hp1_eq_u]; exact hp1_lo
  have hp1_hi' : p1 ≤ (b1 : ℝ) / 1000 := by rw [hp1_eq_u]; exact hp1_hi
  have hp2_lo' : (a2 : ℝ) / 1000 ≤ p2 := by rw [hp2_eq_u]; exact hp2_lo
  have hp2_hi' : p2 ≤ (b2 : ℝ) / 1000 := by rw [hp2_eq_u]; exact hp2_hi
  have ht01_lo' : (u : ℝ) / 1000 ≤ t01 := by simpa [t01, P2] using ht01_lo
  have ht01_hi' : t01 ≤ (v : ℝ) / 1000 := by simpa [t01, P2] using ht01_hi
  have hlt_filter : ∀ (f : Fin runs.length → Fin runs.length → ℝ),
      ∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h), f g h = f g0 g1 := fun f => by
    conv_lhs => arg 1; rw [huniv2]
    rw [Finset.sum_pair hg01]
    have h0 : Finset.univ.filter (fun h : Fin runs.length => g0 < h) = {g1} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt; exact Fin.ext (by have := hlt; have := h.2; dsimp [g0] at *; omega)
      · rintro rfl; exact Fin.mk_lt_mk.mpr (by omega)
    have h1 : Finset.univ.filter (fun h : Fin runs.length => g1 < h) = ∅ := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.mk_le_mk.mpr (by have := h.2; omega)
    rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  -- Step 1: `C_b.card ≤ cap1`
  have hcap1 : C_b.card ≤
      (if q1 == 0 then b.N
       else if 1000 * b.ss < q1 || existZeroK2ExactR c0 c1 a1 b1 1 q1 then 0
       else
         let mu1Num := max (c0 * n1 * a1 + c1 * n0 * (1000 - a1)) (c0 * n1 * b1 + c1 * n0 * (1000 - b1))
         let mu1Den := 1000 * n0 * n1
         let pMid := min (max 500 a1) b1
         let t01_1 := pMid * (1000 - pMid)
         let v1Num := E01_4 * t01_1 * n0 * n1 + L0 * b1 * b1 * (n0 - 1) * n1 +
           L1 * (1000 - a1) * (1000 - a1) * n0 * (n1 - 1)
         let v1Den := 1000 * 1000 * D * n0 * n1
         min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (min (wt3TableCap b q1) (globalSfCap runs b 1 q1)))
             (min (markovCap b.N q1 mu1Num mu1Den) (bbCapFromMuV b.N q1 mu1Num mu1Den v1Num v1Den))) := by
    by_cases hq1 : q1 = 0
    · simp [hq1]; exact hcard_N
    have hq1b : (q1 == 0) = false := beq_false_of_ne hq1
    simp only [hq1b, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (decide (1000 * b.ss < q1) || existZeroK2ExactR c0 c1 a1 b1 1 q1) = true
    · simp only [hzero, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hzero
      rcases hzero with hgt | hex
      · have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
          (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
          hgt hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
        omega
      · -- `existZeroK2ExactR`: contradiction with `proj_support_exist_le`!
        have hemp : C_b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hsup := (proj_support_exist_le (grpOf := grpOfRuns runs hs_runs)
            (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
            (y := fun i => Real.sqrt (sFn i) * (c i : ℝ))
            (fun g => by
              have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              simp_rw [hpt]; exact hcg c (hC_sub hc) g) hu1 hu2 hu12).1
          rw [huniv2, Finset.sum_pair hg01] at hsup
          have hP1g1_u : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (u1 i) ^ 2 = 1 - p1 := by
            rw [← hp1_g1]; exact Finset.sum_congr rfl fun i _ => by simp [P1, sq]
          dsimp only at hsup; rw [← hp1_eq_u, hP1g1_u] at hsup
          have hstrict := existZeroK2ExactR_sound (Or.inl rfl) ha1b1 (by omega) hex hp1_lo' hp1_hi'
          have hq := hC_q1 hq1 c hc
          have hdot_eq : ∑ i : Fin j, u1 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
              ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
          rw [hdot_eq] at hsup
          linarith
        rw [hemp]; simp
    simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    set mu1Num := max (c0 * n1 * a1 + c1 * n0 * (1000 - a1)) (c0 * n1 * b1 + c1 * n0 * (1000 - b1))
    set mu1Den := 1000 * n0 * n1
    set pMid := min (max 500 a1) b1
    set t01_1 := pMid * (1000 - pMid)
    set v1Num := E01_4 * t01_1 * n0 * n1 + L0 * b1 * b1 * (n0 - 1) * n1 +
      L1 * (1000 - a1) * (1000 - a1) * n0 * (n1 - 1)
    set v1Den := 1000 * 1000 * D * n0 * n1
    -- Bound `μ_1 ≤ mu1Num / mu1Den` (linear in `p1 ∈ [a1/1000, b1/1000]`!) and `V_1 ≤ v1Num / v1Den`!
    have hmu1_le : ∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i) ≤
        (mu1Num : ℝ) / (mu1Den : ℝ) := by
      rw [huniv2, Finset.sum_pair hg01, hp1_g1, hn0_eq, hn1_eq]
      have hlin : (c0 : ℝ) / (n0 : ℝ) * p1 + (c1 : ℝ) / (n1 : ℝ) * (1 - p1) ≤
          max ((c0 : ℝ) / (n0 : ℝ) * ((a1 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (1 - (a1 : ℝ) / 1000))
              ((c0 : ℝ) / (n0 : ℝ) * ((b1 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (1 - (b1 : ℝ) / 1000)) :=
        linear_le_max_endpoints hp1_lo' hp1_hi'
      have ha1_eq : (c0 : ℝ) / (n0 : ℝ) * ((a1 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (1 - (a1 : ℝ) / 1000) =
          ((c0 * n1 * a1 + c1 * n0 * (1000 - a1) : ℕ) : ℝ) / (mu1Den : ℝ) := by
        dsimp only [mu1Den]
        have hsub : ((1000 - a1 : ℕ) : ℝ) = 1000 - (a1 : ℝ) := by rw [Nat.cast_sub (by omega : a1 ≤ 1000)]; norm_num
        push_cast; rw [hsub]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos)]
      have hb1_eq : (c0 : ℝ) / (n0 : ℝ) * ((b1 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (1 - (b1 : ℝ) / 1000) =
          ((c0 * n1 * b1 + c1 * n0 * (1000 - b1) : ℕ) : ℝ) / (mu1Den : ℝ) := by
        dsimp only [mu1Den]
        have hsub : ((1000 - b1 : ℕ) : ℝ) = 1000 - (b1 : ℝ) := by rw [Nat.cast_sub hb1_le]; norm_num
        push_cast; rw [hsub]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos)]
      rw [ha1_eq, hb1_eq] at hlin
      exact le_trans hlin (max_le (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (Nat.cast_nonneg _)))
    have hv1_le : (∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h),
          4 * ((b.cGrp.getD g.1 0 : ℝ) * (b.cGrp.getD h.1 0 : ℝ) /
            (((runs[g.1]'g.2).2 : ℝ) * ((runs[h.1]'h.2).2 : ℝ))) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P1 i k) ^ 2) +
        (∑ g : Fin runs.length,
          (if (runs[g.1]'g.2).2 ≤ 1 then (0 : ℝ)
           else max (2 * ((b.cGrp.getD g.1 0 : ℝ) ^ 2 - (b.qGrp.getD g.1 0 : ℝ)))
              (((runs[g.1]'g.2).2 : ℝ) * (b.qGrp.getD g.1 0 : ℝ) - (b.cGrp.getD g.1 0 : ℝ) ^ 2) /
              (((runs[g.1]'g.2).2 : ℝ) * (((runs[g.1]'g.2).2 : ℝ) - 1))) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P1 i k) ^ 2) -
            (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i) ^ 2 /
              ((runs[g.1]'g.2).2 : ℝ))) ≤ (v1Num : ℝ) / (v1Den : ℝ) := by
      rw [hlt_filter, huniv2, Finset.sum_pair hg01, hP1_teq g0 g1, hP1_teq g0 g0, hP1_teq g1 g1, hp1_g1, hn0_eq, hn1_eq]
      -- `p1 * (1 - p1) ≤ pMid * (1000 - pMid) / 1000^2`:
      have ht01_bd : p1 * (1 - p1) ≤ (t01_1 : ℝ) / (1000 * 1000 : ℝ) := by
        dsimp only [t01_1, pMid]
        have hpM_le : min (max 500 a1) b1 ≤ 1000 := le_trans (min_le_right _ _) hb1_le
        rw [Nat.cast_mul, Nat.cast_sub hpM_le]
        by_cases h500 : b1 ≤ 500
        · rw [min_eq_right (le_trans h500 (le_max_left _ _))]
          have hb500 : (b1 : ℝ) ≤ 500 := by exact_mod_cast h500
          have hfact : ((b1 : ℝ) * (1000 - (b1 : ℝ))) / (1000 * 1000 : ℝ) - p1 * (1 - p1) =
              ((b1 : ℝ) / 1000 - p1) * (1 - (b1 : ℝ) / 1000 - p1) := by ring
          have hnn : 0 ≤ ((b1 : ℝ) / 1000 - p1) * (1 - (b1 : ℝ) / 1000 - p1) :=
            mul_nonneg (by linarith) (by linarith)
          norm_num at hfact ⊢; linarith
        · by_cases h500' : 500 ≤ a1
          · rw [max_eq_right h500', min_eq_left ha1b1]
            have ha500 : (500 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast h500'
            have hfact : ((a1 : ℝ) * (1000 - (a1 : ℝ))) / (1000 * 1000 : ℝ) - p1 * (1 - p1) =
                (p1 - (a1 : ℝ) / 1000) * (p1 + (a1 : ℝ) / 1000 - 1) := by ring
            have hnn : 0 ≤ (p1 - (a1 : ℝ) / 1000) * (p1 + (a1 : ℝ) / 1000 - 1) :=
              mul_nonneg (by linarith) (by linarith)
            norm_num at hfact ⊢; linarith
          · have hmax : max 500 a1 = 500 := max_eq_left (by omega)
            have hmin : min 500 b1 = 500 := min_eq_left (by omega)
            rw [hmax, hmin]
            have hsq := sq_nonneg (p1 - 1 / 2)
            norm_num; linarith
      have hfac1 : p1 * p1 - p1 ^ 2 / (n0 : ℝ) = p1 ^ 2 * (((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ)) := by
        rw [Nat.cast_sub hn0_pos]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos)]; ring
      have hp1_sq : p1 * p1 - p1 ^ 2 / (n0 : ℝ) ≤ ((b1 * b1 * (n0 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n0 : ℝ)) := by
        rw [hfac1]
        have hsq : p1 ^ 2 ≤ ((b1 : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ (hP1_bd g0).1 hp1_hi' 2
        have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ))
        simp only [Nat.cast_mul]
        linarith [show ((b1 : ℝ) / 1000) ^ 2 * (((n0 - 1 : ℕ) : ℝ) / (n0 : ℝ)) =
          (b1 : ℝ) * (b1 : ℝ) * ((n0 - 1 : ℕ) : ℝ) / (1000 * 1000 * (n0 : ℝ)) by ring]
      have hfac2 : (1 - p1) * (1 - p1) - (1 - p1) ^ 2 / (n1 : ℝ) = (1 - p1) ^ 2 * (((n1 - 1 : ℕ) : ℝ) / (n1 : ℝ)) := by
        rw [Nat.cast_sub hn1_pos]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn1_pos)]; ring
      have h1p1_sq : (1 - p1) * (1 - p1) - (1 - p1) ^ 2 / (n1 : ℝ) ≤
          (((1000 - a1) * (1000 - a1) * (n1 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n1 : ℝ)) := by
        rw [hfac2]
        have hle : 1 - p1 ≤ ((1000 - a1 : ℕ) : ℝ) / 1000 := by
          rw [Nat.cast_sub (by omega : a1 ≤ 1000)]; norm_num; linarith
        have hsq : (1 - p1) ^ 2 ≤ (((1000 - a1 : ℕ) : ℝ) / 1000) ^ 2 :=
          pow_le_pow_left₀ (by linarith [(hP1_bd g0).2.1]) hle 2
        have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((n1 - 1 : ℕ) : ℝ) / (n1 : ℝ))
        simp only [Nat.cast_mul]
        linarith [show (((1000 - a1 : ℕ) : ℝ) / 1000) ^ 2 * (((n1 - 1 : ℕ) : ℝ) / (n1 : ℝ)) =
          ((1000 - a1 : ℕ) : ℝ) * ((1000 - a1 : ℕ) : ℝ) * ((n1 - 1 : ℕ) : ℝ) / (1000 * 1000 * (n1 : ℝ)) by ring]
      have hterm0 : 4 * ((c0 : ℝ) * (c1 : ℝ) / ((n0 : ℝ) * (n1 : ℝ))) * (p1 * (1 - p1)) ≤
          (E01_4 : ℝ) / (D : ℝ) * ((t01_1 : ℝ) / (1000 * 1000 : ℝ)) := by
        rw [hE01_eq]; exact mul_le_mul_of_nonneg_left ht01_bd (by positivity)
      have hnn1 : 0 ≤ p1 * p1 - p1 ^ 2 / (n0 : ℝ) := by rw [hfac1]; positivity
      have hterm1 := le_trans (mul_le_mul_of_nonneg_right hL0_ge hnn1)
        (mul_le_mul_of_nonneg_left hp1_sq (show 0 ≤ (L0 : ℝ) / (D : ℝ) by positivity))
      have hnn2 : 0 ≤ (1 - p1) * (1 - p1) - (1 - p1) ^ 2 / (n1 : ℝ) := by rw [hfac2]; positivity
      have hterm2 := le_trans (mul_le_mul_of_nonneg_right hL1_ge hnn2)
        (mul_le_mul_of_nonneg_left h1p1_sq (show 0 ≤ (L1 : ℝ) / (D : ℝ) by positivity))
      have hsum_eq : (E01_4 : ℝ) / (D : ℝ) * ((t01_1 : ℝ) / (1000 * 1000 : ℝ)) +
          (L0 : ℝ) / (D : ℝ) * (((b1 * b1 * (n0 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n0 : ℝ))) +
          (L1 : ℝ) / (D : ℝ) * ((((1000 - a1) * (1000 - a1) * (n1 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n1 : ℝ))) =
          (v1Num : ℝ) / (v1Den : ℝ) := by
        dsimp only [v1Num, v1Den]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [ne_of_gt (Nat.cast_pos.mpr hD_pos), ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos)]
      linarith [hterm0, hterm1, hterm2, hsum_eq]
    have hmb1 := bucket_symm_markov_bb hs_runs hruns_pos hwf hP1_symm (by omega : 0 < q1)
      (by dsimp only [mu1Den]; positivity) (by dsimp only [v1Den]; positivity)
      hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc) (fun c _ => by rw [hdot1]; positivity) hmu1_le hv1_le
    exact le_min (le_min (le_min hcard_N (hetCsCap_sound hs_runs hs_pos hruns_pos hwf hu1 hC_sub (hC_q1 hq1)))
      (le_min (wt3TableCap_sound hs_runs hs_pos hwf hu1 hC_sub (hC_q1 hq1))
        (globalSfCap_sound hs_runs hruns_pos hwf hP1_symm (by simpa only [Nat.cast_one] using hP1_tr)
          (fun hj => by rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hP1_frob]; simp [show j ≠ 0 by omega])
          (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
          hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc))))
      (le_min hmb1.1 hmb1.2)
  -- Step 2: `q2`
  by_cases hq2 : q2 = 0
  · simp only [hq2, beq_self_eq_true, ↓reduceIte]; exact hcap1
  have hq2b : (q2 == 0) = false := beq_false_of_ne hq2
  simp only [hq2b, Bool.false_eq_true, ↓reduceIte]
  by_cases hzero2 : (decide (1000 * b.ss < q2) || existZeroK2ExactR c0 c1 a2 b2 2 q2) = true
  · simp only [hzero2, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hzero2
    rcases hzero2 with hgt | hex
    · have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
        (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
        hgt hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc)
      omega
    · have hemp : C_b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hsup := (proj_support_exist_le (grpOf := grpOfRuns runs hs_runs)
          (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
          (y := fun i => Real.sqrt (sFn i) * (c i : ℝ))
          (fun g => by
            have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            simp_rw [hpt]; exact hcg c (hC_sub hc) g) hu1 hu2 hu12).2
        rw [huniv2, Finset.sum_pair hg01] at hsup
        have hP2g1_u : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) = 2 - p2 := by
          rw [← hp2_g1]; exact Finset.sum_congr rfl fun i _ => by simp [P2, sq]
        dsimp only at hsup; rw [← hp2_eq_u, hP2g1_u] at hsup
        have hstrict := existZeroK2ExactR_sound (Or.inr rfl) ha2b2 (by omega) hex hp2_lo' hp2_hi'
        have hq := hC_q2 hq2 c hc
        have hdot1_eq : ∑ i : Fin j, u1 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
            ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
        have hdot2_eq : ∑ i : Fin j, u2 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
            ∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
        rw [hdot1_eq, hdot2_eq] at hsup
        linarith
      rw [hemp]; simp
  simp only [hzero2, Bool.false_eq_true, ↓reduceIte]
  set mu2Num := max (c0 * n1 * a2 + c1 * n0 * (2000 - a2)) (c0 * n1 * b2 + c1 * n0 * (2000 - b2))
  set mu2Den := 1000 * n0 * n1
  set g0Max := quadMaxScaled a2 b2 n0
  set g1Max := quadMaxScaled (2000 - b2) (2000 - a2) n1
  set v2Num := if L0 + L1 ≤ E01_4 then (E01_4 - L0 - L1) * v + L0 * g0Max + L1 * g1Max
    else (L0 * g0Max + L1 * g1Max) - (L0 + L1 - E01_4) * u
  set v2Den := 1000 * D
  have hmu2_le : ∑ g : Fin runs.length, ((b.cGrp.getD g.1 0 : ℝ) / ((runs[g.1]'g.2).2 : ℝ)) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i) ≤
      (mu2Num : ℝ) / (mu2Den : ℝ) := by
    rw [huniv2, Finset.sum_pair hg01, hp2_g1, hn0_eq, hn1_eq]
    have hlin : (c0 : ℝ) / (n0 : ℝ) * p2 + (c1 : ℝ) / (n1 : ℝ) * (2 - p2) ≤
        max ((c0 : ℝ) / (n0 : ℝ) * ((a2 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (2 - (a2 : ℝ) / 1000))
            ((c0 : ℝ) / (n0 : ℝ) * ((b2 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (2 - (b2 : ℝ) / 1000)) :=
      linear_le_max_endpoints hp2_lo' hp2_hi'
    have ha2_eq : (c0 : ℝ) / (n0 : ℝ) * ((a2 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (2 - (a2 : ℝ) / 1000) =
        ((c0 * n1 * a2 + c1 * n0 * (2000 - a2) : ℕ) : ℝ) / (mu2Den : ℝ) := by
      dsimp only [mu2Den]
      have hsub : ((2000 - a2 : ℕ) : ℝ) = 2000 - (a2 : ℝ) := by rw [Nat.cast_sub (by omega : a2 ≤ 2000)]; norm_num
      push_cast; rw [hsub]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos)]; ring
    have hb2_eq : (c0 : ℝ) / (n0 : ℝ) * ((b2 : ℝ) / 1000) + (c1 : ℝ) / (n1 : ℝ) * (2 - (b2 : ℝ) / 1000) =
        ((c0 * n1 * b2 + c1 * n0 * (2000 - b2) : ℕ) : ℝ) / (mu2Den : ℝ) := by
      dsimp only [mu2Den]
      have hsub : ((2000 - b2 : ℕ) : ℝ) = 2000 - (b2 : ℝ) := by rw [Nat.cast_sub hb2_le]; norm_num
      push_cast; rw [hsub]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos)]; ring
    rw [ha2_eq, hb2_eq] at hlin
    exact le_trans hlin (max_le (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (Nat.cast_nonneg _)))
  have hv2_le : (∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h),
        4 * ((b.cGrp.getD g.1 0 : ℝ) * (b.cGrp.getD h.1 0 : ℝ) /
          (((runs[g.1]'g.2).2 : ℝ) * ((runs[h.1]'h.2).2 : ℝ))) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P2 i k) ^ 2) +
      (∑ g : Fin runs.length,
        (if (runs[g.1]'g.2).2 ≤ 1 then (0 : ℝ)
         else max (2 * ((b.cGrp.getD g.1 0 : ℝ) ^ 2 - (b.qGrp.getD g.1 0 : ℝ)))
            (((runs[g.1]'g.2).2 : ℝ) * (b.qGrp.getD g.1 0 : ℝ) - (b.cGrp.getD g.1 0 : ℝ) ^ 2) /
            (((runs[g.1]'g.2).2 : ℝ) * (((runs[g.1]'g.2).2 : ℝ) - 1))) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P2 i k) ^ 2) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i) ^ 2 /
            ((runs[g.1]'g.2).2 : ℝ))) ≤ (v2Num : ℝ) / (v2Den : ℝ) := by
    rw [hlt_filter, huniv2, Finset.sum_pair hg01, hp2_g1, hn0_eq, hn1_eq]
    have ht00 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
        ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i k) ^ 2 = p2 - t01 := by
      have := hP2_tsum g0; rw [huniv2, Finset.sum_pair hg01] at this; linarith
    have ht10 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
        ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i k) ^ 2 = t01 := by
      dsimp only [t01, P2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hP2_symm]
    have ht11 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
        ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i k) ^ 2 = (2 - p2) - t01 := by
      have := hP2_tsum g1; rw [huniv2, Finset.sum_pair hg01, ht10, hp2_g1] at this; linarith
    rw [ht00, ht11, hE01_eq]
    have hg0_nn : 0 ≤ p2 - t01 - p2 ^ 2 / (n0 : ℝ) := by
      have h1 : p2 - t01 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i k) ^ 2 := ht00.symm
      rw [h1]
      -- `∑_{i,k ∈ G0} P_{ik}^2 ≥ ∑_{i ∈ G0} P_{ii}^2 ≥ (∑ P_{ii})^2 / n0`!
      have hdiag : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i i) ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i k) ^ 2 :=
        Finset.sum_le_sum fun i hi => Finset.single_le_sum (fun _ _ => sq_nonneg _) hi
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0))
        (fun _ => (1 : ℝ)) (fun i => P2 i i)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g0] at hcs
      have hcs0 : p2 ^ 2 ≤ (n0 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i i) ^ 2 := by
        rw [← hn0_eq]; exact hcs
      have hdiv : p2 ^ 2 / (n0 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (P2 i i) ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn0_pos)]; linarith
      linarith
    have hg1_nn : 0 ≤ (2 - p2) - t01 - (2 - p2) ^ 2 / (n1 : ℝ) := by
      have h1 : (2 - p2) - t01 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i k) ^ 2 := ht11.symm
      rw [h1]
      have hdiag : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i i) ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i k) ^ 2 :=
        Finset.sum_le_sum fun i hi => Finset.single_le_sum (fun _ _ => sq_nonneg _) hi
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1))
        (fun _ => (1 : ℝ)) (fun i => P2 i i)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g1, hp2_g1] at hcs
      have hcs1 : (2 - p2) ^ 2 ≤ (n1 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i i) ^ 2 := by
        rw [← hn1_eq]; exact hcs
      have hdiv : (2 - p2) ^ 2 / (n1 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (P2 i i) ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn1_pos)]; linarith
      linarith
    have h1 := mul_le_mul_of_nonneg_right hL0_ge hg0_nn
    have h2 := mul_le_mul_of_nonneg_right hL1_ge hg1_nn
    have hstep_alg : (E01_4 : ℝ) / (D : ℝ) * t01 + (L0 : ℝ) / (D : ℝ) * (p2 - t01 - p2 ^ 2 / (n0 : ℝ)) +
        (L1 : ℝ) / (D : ℝ) * ((2 - p2) - t01 - (2 - p2) ^ 2 / (n1 : ℝ)) =
        ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * t01 +
        (L0 : ℝ) / (D : ℝ) * (p2 - p2 ^ 2 / (n0 : ℝ)) +
        (L1 : ℝ) / (D : ℝ) * ((2 - p2) - (2 - p2) ^ 2 / (n1 : ℝ)) := by ring
    have hq0 := quadMaxScaled_sound (p := p2) hn0_pos hp2_lo' hp2_hi' (by rw [← hn0_eq]; exact (hP2_bd g0).2.2.2.2)
    have hq1_ := quadMaxScaled_sound (p := 2 - p2) hn1_pos
      (by rw [Nat.cast_sub hb2_le]; push_cast; linarith)
      (by rw [Nat.cast_sub (by omega : a2 ≤ 2000)]; push_cast; linarith)
      (by have := (hP2_bd g1).2.2.2.2; rw [hn1_eq, hp2_g1] at this; exact this)
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hpos_part : (L0 : ℝ) / (D : ℝ) * (p2 - p2 ^ 2 / (n0 : ℝ)) +
        (L1 : ℝ) / (D : ℝ) * ((2 - p2) - (2 - p2) ^ 2 / (n1 : ℝ)) ≤
        ((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) / (v2Den : ℝ) := by
      dsimp only [v2Den, g0Max, g1Max]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hq0 (show 0 ≤ (L0 : ℝ) / (D : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hq1_ (show 0 ≤ (L1 : ℝ) / (D : ℝ) by positivity)
      have heq : (L0 : ℝ) / (D : ℝ) * ((quadMaxScaled a2 b2 n0 : ℝ) / 1000) +
          (L1 : ℝ) / (D : ℝ) * ((quadMaxScaled (2000 - b2) (2000 - a2) n1 : ℝ) / 1000) =
          ((L0 : ℝ) * (quadMaxScaled a2 b2 n0 : ℝ) + (L1 : ℝ) * (quadMaxScaled (2000 - b2) (2000 - a2) n1 : ℝ)) / (1000 * (D : ℝ)) := by ring
      linarith
    dsimp only [v2Num]
    by_cases hsign : L0 + L1 ≤ E01_4
    · simp only [hsign, ↓reduceIte]
      have hc_nn : 0 ≤ ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) := by
        have : ((L0 + L1 : ℕ) : ℝ) ≤ (E01_4 : ℝ) := by exact_mod_cast hsign
        push_cast at this; exact div_nonneg (by linarith) (le_of_lt hD_posR)
      have ht_le := mul_le_mul_of_nonneg_left ht01_hi' hc_nn
      have hcomb : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * ((v : ℝ) / 1000) +
          ((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) / (v2Den : ℝ) =
          (((E01_4 - L0 - L1) * v + L0 * g0Max + L1 * g1Max : ℕ) : ℝ) / (v2Den : ℝ) := by
        dsimp only [v2Den]
        have hsub : ((E01_4 - L0 - L1 : ℕ) : ℝ) = (E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsub]
        field_simp [ne_of_gt hD_posR]; ring
      linarith
    · simp only [hsign, ↓reduceIte]
      have hc_np : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) ≤ 0 := by
        have : (E01_4 : ℝ) < ((L0 + L1 : ℕ) : ℝ) := by exact_mod_cast (show E01_4 < L0 + L1 by omega)
        push_cast at this; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hD_posR)
      have ht_le : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * t01 ≤
          ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * ((u : ℝ) / 1000) :=
        mul_le_mul_of_nonpos_left ht01_lo' hc_np
      have hsub_le : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * ((u : ℝ) / 1000) +
          ((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) / (v2Den : ℝ) ≤
          (((L0 * g0Max + L1 * g1Max) - (L0 + L1 - E01_4) * u : ℕ) : ℝ) / (v2Den : ℝ) := by
        dsimp only [v2Den]
        have hLHS : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) / (D : ℝ) * ((u : ℝ) / 1000) +
            ((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) / ((1000 * D : ℕ) : ℝ) =
            (((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) - (((L0 + L1 - E01_4) * u : ℕ) : ℝ)) / ((1000 * D : ℕ) : ℝ) := by
          have hsub : ((L0 + L1 - E01_4 : ℕ) : ℝ) = (L0 : ℝ) + (L1 : ℝ) - (E01_4 : ℝ) := by
            rw [Nat.cast_sub (by omega : E01_4 ≤ L0 + L1), Nat.cast_add]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsub]
          field_simp [ne_of_gt hD_posR]; ring
        rw [hLHS]; refine div_le_div_of_nonneg_right ?_ (by positivity)
        by_cases hge : (L0 + L1 - E01_4) * u ≤ L0 * g0Max + L1 * g1Max
        · rw [Nat.cast_sub hge]
        · have : ((L0 * g0Max + L1 * g1Max : ℕ) : ℝ) < (((L0 + L1 - E01_4) * u : ℕ) : ℝ) := by
            exact_mod_cast (show L0 * g0Max + L1 * g1Max < (L0 + L1 - E01_4) * u by omega)
          linarith [Nat.cast_nonneg (α := ℝ) (L0 * g0Max + L1 * g1Max - (L0 + L1 - E01_4) * u)]
      linarith
  have hmb2 := bucket_symm_markov_bb hs_runs hruns_pos hwf hP2_symm (by omega : 0 < q2)
    (by dsimp only [mu2Den]; positivity) (by dsimp only [v2Den]; positivity)
    hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc) (fun c _ => by rw [hdot2]; positivity) hmu2_le hv2_le
  exact le_min (le_min hcap1 (globalSfCap_sound hs_runs hruns_pos hwf hP2_symm (by simpa only [Nat.cast_ofNat] using hP2_tr)
    (fun hj => by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hP2_frob]; simp [show j ≠ 0 by omega])
    (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
    hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc))) (le_min hmb2.1 hmb2.2)

end V3CertSoundnessPart3

/-! ## §7g. `bucketCapExactK3_sound`, `r1BucketsIncompat_sound`, `checkLeafCap_sound` & `checkV3Cert_sound` -/

section V3CertSoundnessPart4

set_option maxHeartbeats 800000 in
/-- Soundness of `bucketCapExactK3` (`runs.length = 3`, simplex `P₂` box + `P₁ ≤ P₂` + K=3 Edge LP dual). -/
lemma bucketCapExactK3_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    (hK3 : runs.length = 3)
    {b : SigInfo} (hwf : SigInfoWF runs b)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {q1 q2 a0 b0 a1 b1 a2 b2 : ℕ}
    (ha0b0 : a0 ≤ b0) (ha1b1 : a1 ≤ b1) (ha2b2 : a2 ≤ b2)
    (hp0_lo : (a0 : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2))
    (hp0_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨0, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2) ≤ (b0 : ℝ) / 1000)
    (hp1_lo : (a1 : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨1, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2))
    (hp1_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨1, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2) ≤ (b1 : ℝ) / 1000)
    (hp2_lo : (a2 : ℝ) / 1000 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨2, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2))
    (hp2_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = ⟨2, by omega⟩), ((u1 i) ^ 2 + (u2 i) ^ 2) ≤ (b2 : ℝ) / 1000)
    {C_b : Finset (Fin j → ℤ)} (hC_sub : C_b ⊆ sigOrbit runs sFn b.sig)
    (hC_q1 : q1 ≠ 0 → ∀ c ∈ C_b, (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_q2 : q2 ≠ 0 → ∀ c ∈ C_b, (q2 : ℝ) / 1000 ≤
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2) :
    C_b.card ≤ bucketCapExactK3 runs b q1 q2 a0 b0 a1 b1 a2 b2 := by
  classical
  have hcard_N : C_b.card ≤ b.N := by
    rw [hwf.2.2.2.1]
    exact le_trans (Finset.card_le_card hC_sub)
      (sigOrbit_card_le hs_runs hwf.1 (fun g hg => (hwf.2.2.2.2.2.1 g hg).1))
  unfold bucketCapExactK3
  by_cases hN0 : (b.N == 0) = true
  · simp only [hN0, ↓reduceIte]; simp at hN0; omega
  simp only [hN0, Bool.false_eq_true, ↓reduceIte]
  let g0 : Fin runs.length := ⟨0, by omega⟩
  let g1 : Fin runs.length := ⟨1, by omega⟩
  let g2 : Fin runs.length := ⟨2, by omega⟩
  have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
  have hg02 : g0 ≠ g2 := by simp [g0, g2, Fin.ext_iff]
  have hg12 : g1 ≠ g2 := by simp [g1, g2, Fin.ext_iff]
  have huniv3 : (Finset.univ : Finset (Fin runs.length)) = {g0, g1, g2} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : g.1 = 0
    · left; exact Fin.ext h0
    · by_cases h1 : g.1 = 1
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext (by dsimp only [g2]; have := g.2; omega)
  have hsum3 : ∀ f : Fin runs.length → ℝ, ∑ g : Fin runs.length, f g = f g0 + f g1 + f g2 := fun f => by
    rw [huniv3, Finset.sum_insert (by simp [hg01, hg02]), Finset.sum_pair hg12]; ring
  set n0 := (runs.getD 0 (1, 1)).2
  set n1 := (runs.getD 1 (1, 1)).2
  set n2 := (runs.getD 2 (1, 1)).2
  have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
  have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
  have hn2_eq : (runs[2]'(by omega)).2 = n2 := by simp [n2, List.getD_eq_getElem?_getD, show 2 < runs.length by omega]
  have hn0_pos : 0 < n0 := by rw [← hn0_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  have hn1_pos : 0 < n1 := by rw [← hn1_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  have hn2_pos : 0 < n2 := by rw [← hn2_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
  set c0 := b.cGrp.getD 0 0
  set c1 := b.cGrp.getD 1 0
  set c2 := b.cGrp.getD 2 0
  set qg0 := b.qGrp.getD 0 0
  set qg1 := b.qGrp.getD 1 0
  set qg2 := b.qGrp.getD 2 0
  set m0 := max 1 (n0 - 1)
  set m1 := max 1 (n1 - 1)
  set m2 := max 1 (n2 - 1)
  set D := n0 * n1 * n2 * m0 * m1 * m2
  have hm0_pos : 0 < m0 := by omega
  have hm1_pos : 0 < m1 := by omega
  have hm2_pos : 0 < m2 := by omega
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  rcases hl0_eq : lggNumDen n0 c0 qg0 with ⟨l0n, l0d⟩
  rcases hl1_eq : lggNumDen n1 c1 qg1 with ⟨l1n, l1d⟩
  rcases hl2_eq : lggNumDen n2 c2 qg2 with ⟨l2n, l2d⟩
  set L0 := l0n * (D / l0d)
  set L1 := l1n * (D / l1d)
  set L2 := l2n * (D / l2d)
  set E01_4 := 4 * c0 * c1 * n2 * m0 * m1 * m2
  set E02_4 := 4 * c0 * c2 * n1 * m0 * m1 * m2
  set E12_4 := 4 * c1 * c2 * n0 * m0 * m1 * m2
  have hlgg_D : ∀ (nk ck qk ln ld : ℕ), 0 < nk → lggNumDen nk ck qk = (ln, ld) → ld ∣ D →
      (if nk ≤ 1 then (0 : ℝ) else
        max (2 * ((ck : ℝ) ^ 2 - (qk : ℝ))) ((nk : ℝ) * (qk : ℝ) - (ck : ℝ) ^ 2) / ((nk : ℝ) * ((nk : ℝ) - 1))) ≤
      ((ln * (D / ld) : ℕ) : ℝ) / (D : ℝ) := by
    intro nk ck qk ln ld hnk hl_eq hdvd
    by_cases h1 : nk ≤ 1
    · simp only [h1, ↓reduceIte]; positivity
    simp only [h1, ↓reduceIte]
    have h2 : 2 ≤ nk := by omega
    obtain ⟨hld, ha, hb⟩ := lggNumDen_ge (c_g := ck) (q_g := qk) h2
    rw [hl_eq] at hld ha hb; dsimp only at hld ha hb
    have hld_pos : 0 < ld := by rw [hld]; exact Nat.mul_pos (by omega) (by omega)
    have hden_pos : (0 : ℝ) < (nk : ℝ) * ((nk : ℝ) - 1) := by
      have h2R : (2 : ℝ) ≤ (nk : ℝ) := by exact_mod_cast h2
      have : (0 : ℝ) < (nk : ℝ) - 1 := by linarith
      positivity
    have hfrac : (ln : ℝ) / (ld : ℝ) = ((ln * (D / ld) : ℕ) : ℝ) / (D : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt (Nat.cast_pos.mpr hld_pos)) (ne_of_gt (Nat.cast_pos.mpr hD_pos))]
      have hnat : ln * D = ln * (D / ld) * ld := by rw [mul_assoc, Nat.div_mul_cancel hdvd]
      exact_mod_cast hnat
    rw [← hfrac, div_le_iff₀ hden_pos, max_le_iff]
    exact ⟨(div_le_iff₀ hden_pos).mp ha, (div_le_iff₀ hden_pos).mp hb⟩
  have hl0_dvd : l0d ∣ D := by
    unfold lggNumDen at hl0_eq; split_ifs at hl0_eq
    · cases hl0_eq; exact one_dvd D
    · cases hl0_eq; dsimp only [D, m0]; rw [max_eq_right (by omega : 1 ≤ n0 - 1)]; exact ⟨n1 * n2 * m1 * m2, by ring⟩
  have hl1_dvd : l1d ∣ D := by
    unfold lggNumDen at hl1_eq; split_ifs at hl1_eq
    · cases hl1_eq; exact one_dvd D
    · cases hl1_eq; dsimp only [D, m1]; rw [max_eq_right (by omega : 1 ≤ n1 - 1)]; exact ⟨n0 * n2 * m0 * m2, by ring⟩
  have hl2_dvd : l2d ∣ D := by
    unfold lggNumDen at hl2_eq; split_ifs at hl2_eq
    · cases hl2_eq; exact one_dvd D
    · cases hl2_eq; dsimp only [D, m2]; rw [max_eq_right (by omega : 1 ≤ n2 - 1)]; exact ⟨n0 * n1 * m0 * m1, by ring⟩
  have hL0_ge := hlgg_D n0 c0 qg0 l0n l0d hn0_pos hl0_eq hl0_dvd
  have hL1_ge := hlgg_D n1 c1 qg1 l1n l1d hn1_pos hl1_eq hl1_dvd
  have hL2_ge := hlgg_D n2 c2 qg2 l2n l2d hn2_pos hl2_eq hl2_dvd
  have hL0_def : l0n * (D / l0d) = L0 := rfl
  have hL1_def : l1n * (D / l1d) = L1 := rfl
  have hL2_def : l2n * (D / l2d) = L2 := rfl
  rw [hL0_def] at hL0_ge
  rw [hL1_def] at hL1_ge
  rw [hL2_def] at hL2_ge
  have hE01_eq : 4 * ((c0 : ℝ) * (c1 : ℝ) / ((n0 : ℝ) * (n1 : ℝ))) = (E01_4 : ℝ) / (D : ℝ) := by
    dsimp only [E01_4, D]; push_cast
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos),
      ne_of_gt (Nat.cast_pos.mpr hn2_pos), ne_of_gt (Nat.cast_pos.mpr hm0_pos),
      ne_of_gt (Nat.cast_pos.mpr hm1_pos), ne_of_gt (Nat.cast_pos.mpr hm2_pos)]
  have hE02_eq : 4 * ((c0 : ℝ) * (c2 : ℝ) / ((n0 : ℝ) * (n2 : ℝ))) = (E02_4 : ℝ) / (D : ℝ) := by
    dsimp only [E02_4, D]; push_cast
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos),
      ne_of_gt (Nat.cast_pos.mpr hn2_pos), ne_of_gt (Nat.cast_pos.mpr hm0_pos),
      ne_of_gt (Nat.cast_pos.mpr hm1_pos), ne_of_gt (Nat.cast_pos.mpr hm2_pos)]
  have hE12_eq : 4 * ((c1 : ℝ) * (c2 : ℝ) / ((n1 : ℝ) * (n2 : ℝ))) = (E12_4 : ℝ) / (D : ℝ) := by
    dsimp only [E12_4, D]; push_cast
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn0_pos), ne_of_gt (Nat.cast_pos.mpr hn1_pos),
      ne_of_gt (Nat.cast_pos.mpr hn2_pos), ne_of_gt (Nat.cast_pos.mpr hm0_pos),
      ne_of_gt (Nat.cast_pos.mpr hm1_pos), ne_of_gt (Nat.cast_pos.mpr hm2_pos)]
  let P1 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k
  let P2 : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun i k => u1 i * u1 k + u2 i * u2 k
  obtain ⟨hng_card, hng_pos, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
  obtain ⟨hP1_symm, hP1_quad, hP1_sum, hP1_bd, hP1_teq, _, _, hP1_frob⟩ := proj_rank1_props hng_card hu1
  obtain ⟨hP2_symm, hP2_quad, hP2_sum, hP2_bd, hP2_tsum, hP2_tge, hP2_frob⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
  dsimp only at hP1_sum hP1_bd hP1_teq hP2_sum hP2_bd hP2_tsum hP2_tge
  have hP1_tr : ∑ i : Fin j, P1 i i = (1 : ℝ) := by simpa [P1, sq] using hu1
  have hP2_tr : ∑ i : Fin j, P2 i i = (2 : ℝ) := by
    have : ∑ i : Fin j, P2 i i = (∑ i : Fin j, (u1 i) ^ 2) + (∑ i : Fin j, (u2 i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [P2, sq]
    rw [this, hu1, hu2]; norm_num
  have hdot1 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P1 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP1_quad]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hdot2 : ∀ c : Fin j → ℤ,
      ∑ i : Fin j, ∑ k : Fin j, P2 i k * (Real.sqrt (sFn i) * (c i : ℝ)) * (Real.sqrt (sFn k) * (c k : ℝ)) =
      (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
      (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := fun c => by
    rw [hP2_quad]; congr 1 <;> (congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
  set P1g : Fin runs.length → ℝ := fun g => ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i
  set P2g : Fin runs.length → ℝ := fun g => ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i
  have hP1u : ∀ g, P1g g = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (u1 i) ^ 2 := fun g =>
    Finset.sum_congr rfl fun i _ => by simp [P1, sq]
  have hP2u : ∀ g, P2g g = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), ((u1 i) ^ 2 + (u2 i) ^ 2) := fun g =>
    Finset.sum_congr rfl fun i _ => by simp [P2, sq]
  have hp2_0_lo : (a0 : ℝ) / 1000 ≤ P2g g0 := by rw [hP2u]; exact hp0_lo
  have hp2_0_hi : P2g g0 ≤ (b0 : ℝ) / 1000 := by rw [hP2u]; exact hp0_hi
  have hp2_1_lo : (a1 : ℝ) / 1000 ≤ P2g g1 := by rw [hP2u]; exact hp1_lo
  have hp2_1_hi : P2g g1 ≤ (b1 : ℝ) / 1000 := by rw [hP2u]; exact hp1_hi
  have hp2_2_lo : (a2 : ℝ) / 1000 ≤ P2g g2 := by rw [hP2u]; exact hp2_lo
  have hp2_2_hi : P2g g2 ≤ (b2 : ℝ) / 1000 := by rw [hP2u]; exact hp2_hi
  -- Induced bounds on `P1g` from `P2g - 1 ≤ P1g ≤ min 1 P2g`:
  set p1_a0 := a0 - 1000; set p1_b0 := min 1000 b0
  set p1_a1 := a1 - 1000; set p1_b1 := min 1000 b1
  set p1_a2 := a2 - 1000; set p1_b2 := min 1000 b2
  have hp1_bd_g : ∀ (g : Fin runs.length) (ag bg : ℕ), (ag : ℝ) / 1000 ≤ P2g g → P2g g ≤ (bg : ℝ) / 1000 →
      ((ag - 1000 : ℕ) : ℝ) / 1000 ≤ P1g g ∧ P1g g ≤ ((min 1000 bg : ℕ) : ℝ) / 1000 := by
    intro g ag bg hlo hhi
    obtain ⟨h12, h21, _, _, _⟩ := hP2_bd g
    obtain ⟨h1nn, h1le1, _⟩ := hP1_bd g
    constructor
    · by_cases h1000 : 1000 ≤ ag
      · rw [Nat.cast_sub h1000]; push_cast; linarith
      · have : ag - 1000 = 0 := by omega
        rw [this]; simp; exact h1nn
    · rw [min_div_1000]
      exact le_min (by norm_num; exact h1le1) (le_trans h12 hhi)
  have hp1_0 := hp1_bd_g g0 a0 b0 hp2_0_lo hp2_0_hi
  have hp1_1 := hp1_bd_g g1 a1 b1 hp2_1_lo hp2_1_hi
  have hp1_2 := hp1_bd_g g2 a2 b2 hp2_2_lo hp2_2_hi
  have hlt_filter3 : ∀ (f : Fin runs.length → Fin runs.length → ℝ),
      ∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h), f g h = f g0 g1 + f g0 g2 + f g1 g2 := fun f => by
    rw [hsum3]
    have hf0 : Finset.univ.filter (fun h : Fin runs.length => g0 < h) = {g1, g2} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt; by_cases h1 : h.1 = 1
        · left; exact Fin.ext h1
        · right; exact Fin.ext (by dsimp only [g0, g2] at hlt ⊢; have := h.2; omega)
      · rintro (rfl | rfl) <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hf1 : Finset.univ.filter (fun h : Fin runs.length => g1 < h) = {g2} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt; exact Fin.ext (by have hlt' : g1.1 < h.1 := hlt; dsimp only [g1, g2] at hlt' ⊢; have := h.2; omega)
      · rintro rfl; exact Fin.mk_lt_mk.mpr (by omega)
    have hf2 : Finset.univ.filter (fun h : Fin runs.length => g2 < h) = ∅ := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.mk_le_mk.mpr (by have := h.2; omega)
    rw [hf0, hf1, hf2, Finset.sum_pair hg12, Finset.sum_singleton, Finset.sum_empty, add_zero]
  -- Step 1: `C_b.card ≤ cap1`
  have hcap1 : C_b.card ≤
      (if q1 == 0 then b.N
       else if 1000 * b.ss < q1 || existZeroK3 c0 c1 c2 p1_b0 p1_b1 p1_b2 q1 then 0
       else
         let (mu1Num, mu1Den) := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 p1_a0 p1_b0 p1_a1 p1_b1 p1_a2 p1_b2 1
         let Nprod := n0 * n1 * n2
         let v1Num := E01_4 * p1_b0 * p1_b1 * Nprod + E02_4 * p1_b0 * p1_b2 * Nprod +
           E12_4 * p1_b1 * p1_b2 * Nprod +
           L0 * p1_b0 * p1_b0 * (n0 - 1) * n1 * n2 +
           L1 * p1_b1 * p1_b1 * n0 * (n1 - 1) * n2 +
           L2 * p1_b2 * p1_b2 * n0 * n1 * (n2 - 1)
         let v1Den := 1000 * 1000 * D * Nprod
         min (min (min b.N (hetCsCap b.N b.ss b.mOff q1)) (min (wt3TableCap b q1) (globalSfCap runs b 1 q1)))
             (min (markovCap b.N q1 mu1Num mu1Den) (bbCapFromMuV b.N q1 mu1Num mu1Den v1Num v1Den))) := by
    by_cases hq1 : q1 = 0
    · simp [hq1]; exact hcard_N
    have hq1b : (q1 == 0) = false := beq_false_of_ne hq1
    simp only [hq1b, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (decide (1000 * b.ss < q1) || existZeroK3 c0 c1 c2 p1_b0 p1_b1 p1_b2 q1) = true
    · simp only [hzero, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hzero
      rcases hzero with hgt | hex
      · have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
          (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
          hgt hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc)
        omega
      · have hemp : C_b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hsup := (proj_support_exist_le (grpOf := grpOfRuns runs hs_runs)
            (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
            (y := fun i => Real.sqrt (sFn i) * (c i : ℝ))
            (fun g => by
              have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              simp_rw [hpt]; exact hcg c (hC_sub hc) g) hu1 hu2 hu12).1
          rw [hsum3] at hsup
          simp_rw [← hP1u] at hsup
          have hstrict := existZeroK3_sound hex (hP1_bd g0).1 (hP1_bd g1).1 (hP1_bd g2).1 hp1_0.2 hp1_1.2 hp1_2.2
          have hdot_eq : ∑ i : Fin j, u1 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
              ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
          rw [hdot_eq] at hsup
          linarith [hC_q1 hq1 c hc]
        rw [hemp]; simp
    simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hP1_sum3 : P1g g0 + P1g g1 + P1g g2 = (1 : ℕ) := by rw [← hsum3]; simpa using hP1_sum
    have hp1_ab0 : p1_a0 ≤ p1_b0 := by
      have : (p1_a0 : ℝ) ≤ (p1_b0 : ℝ) := by linarith [hp1_0.1, hp1_0.2]
      exact_mod_cast this
    have hp1_ab1 : p1_a1 ≤ p1_b1 := by
      have : (p1_a1 : ℝ) ≤ (p1_b1 : ℝ) := by linarith [hp1_1.1, hp1_1.2]
      exact_mod_cast this
    have hp1_ab2 : p1_a2 ≤ p1_b2 := by
      have : (p1_a2 : ℝ) ≤ (p1_b2 : ℝ) := by linarith [hp1_2.1, hp1_2.2]
      exact_mod_cast this
    have hmu1 := simplexMeanMaxK3_sound hn0_pos hn1_pos hn2_pos hp1_ab0 hp1_ab1 hp1_ab2 (c0 := c0) (c1 := c1) (c2 := c2)
      hp1_0.1 hp1_0.2 hp1_1.1 hp1_1.2 hp1_2.1 hp1_2.2 hP1_sum3
    set res1 := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 p1_a0 p1_b0 p1_a1 p1_b1 p1_a2 p1_b2 1
    have hmu1' : (c0 : ℝ) / (n0 : ℝ) * P1g g0 + (c1 : ℝ) / (n1 : ℝ) * P1g g1 + (c2 : ℝ) / (n2 : ℝ) * P1g g2 ≤
        (res1.1 : ℝ) / (res1.2 : ℝ) := hmu1
    set Nprod := n0 * n1 * n2
    set v1Num := E01_4 * p1_b0 * p1_b1 * Nprod + E02_4 * p1_b0 * p1_b2 * Nprod +
      E12_4 * p1_b1 * p1_b2 * Nprod +
      L0 * p1_b0 * p1_b0 * (n0 - 1) * n1 * n2 +
      L1 * p1_b1 * p1_b1 * n0 * (n1 - 1) * n2 +
      L2 * p1_b2 * p1_b2 * n0 * n1 * (n2 - 1)
    set v1Den := 1000 * 1000 * D * Nprod
    have hv1_le : (∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h),
          4 * ((b.cGrp.getD g.1 0 : ℝ) * (b.cGrp.getD h.1 0 : ℝ) /
            (((runs[g.1]'g.2).2 : ℝ) * ((runs[h.1]'h.2).2 : ℝ))) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P1 i k) ^ 2) +
        (∑ g : Fin runs.length,
          (if (runs[g.1]'g.2).2 ≤ 1 then (0 : ℝ)
           else max (2 * ((b.cGrp.getD g.1 0 : ℝ) ^ 2 - (b.qGrp.getD g.1 0 : ℝ)))
              (((runs[g.1]'g.2).2 : ℝ) * (b.qGrp.getD g.1 0 : ℝ) - (b.cGrp.getD g.1 0 : ℝ) ^ 2) /
              (((runs[g.1]'g.2).2 : ℝ) * (((runs[g.1]'g.2).2 : ℝ) - 1))) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
              ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P1 i k) ^ 2) -
            (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P1 i i) ^ 2 /
              ((runs[g.1]'g.2).2 : ℝ))) ≤ (v1Num : ℝ) / (v1Den : ℝ) := by
      rw [hlt_filter3, hsum3, hP1_teq g0 g1, hP1_teq g0 g2, hP1_teq g1 g2,
          hP1_teq g0 g0, hP1_teq g1 g1, hP1_teq g2 g2, hn0_eq, hn1_eq, hn2_eq,
          hE01_eq, hE02_eq, hE12_eq]
      have hp_mul : ∀ (x y : ℝ) (bx by_ : ℕ), 0 ≤ x → x ≤ (bx : ℝ) / 1000 → 0 ≤ y → y ≤ (by_ : ℝ) / 1000 →
          x * y ≤ ((bx * by_ : ℕ) : ℝ) / (1000 * 1000 : ℝ) := fun x y bx by_ hx hxb hy hyb => by
        have := mul_le_mul hxb hyb hy (by positivity)
        push_cast; linarith [show ((bx : ℝ) / 1000) * ((by_ : ℝ) / 1000) = (bx : ℝ) * (by_ : ℝ) / (1000 * 1000 : ℝ) by ring]
      have hsq_term : ∀ (x : ℝ) (bx nk : ℕ), 0 < nk → 0 ≤ x → x ≤ (bx : ℝ) / 1000 →
          0 ≤ x * x - x ^ 2 / (nk : ℝ) ∧
          x * x - x ^ 2 / (nk : ℝ) ≤ ((bx * bx * (nk - 1) : ℕ) : ℝ) / (1000 * 1000 * (nk : ℝ)) := by
        intro x bx nk hnk hx hxb
        have hfac : x * x - x ^ 2 / (nk : ℝ) = x ^ 2 * (((nk - 1 : ℕ) : ℝ) / (nk : ℝ)) := by
          rw [Nat.cast_sub hnk]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnk)]; ring
        rw [hfac]; refine ⟨by positivity, ?_⟩
        have hsq := pow_le_pow_left₀ hx hxb 2
        have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((nk - 1 : ℕ) : ℝ) / (nk : ℝ))
        push_cast; linarith [show ((bx : ℝ) / 1000) ^ 2 * (((nk - 1 : ℕ) : ℝ) / (nk : ℝ)) =
          (bx : ℝ) * (bx : ℝ) * ((nk - 1 : ℕ) : ℝ) / (1000 * 1000 * (nk : ℝ)) by ring]
      have ht01 := mul_le_mul_of_nonneg_left (hp_mul (P1g g0) (P1g g1) p1_b0 p1_b1 (hP1_bd g0).1 hp1_0.2 (hP1_bd g1).1 hp1_1.2)
        (show 0 ≤ (E01_4 : ℝ) / (D : ℝ) by positivity)
      have ht02 := mul_le_mul_of_nonneg_left (hp_mul (P1g g0) (P1g g2) p1_b0 p1_b2 (hP1_bd g0).1 hp1_0.2 (hP1_bd g2).1 hp1_2.2)
        (show 0 ≤ (E02_4 : ℝ) / (D : ℝ) by positivity)
      have ht12 := mul_le_mul_of_nonneg_left (hp_mul (P1g g1) (P1g g2) p1_b1 p1_b2 (hP1_bd g1).1 hp1_1.2 (hP1_bd g2).1 hp1_2.2)
        (show 0 ≤ (E12_4 : ℝ) / (D : ℝ) by positivity)
      obtain ⟨hnn0, hd0⟩ := hsq_term (P1g g0) p1_b0 n0 hn0_pos (hP1_bd g0).1 hp1_0.2
      obtain ⟨hnn1, hd1⟩ := hsq_term (P1g g1) p1_b1 n1 hn1_pos (hP1_bd g1).1 hp1_1.2
      obtain ⟨hnn2, hd2⟩ := hsq_term (P1g g2) p1_b2 n2 hn2_pos (hP1_bd g2).1 hp1_2.2
      have hg0_b := le_trans (mul_le_mul_of_nonneg_right hL0_ge hnn0) (mul_le_mul_of_nonneg_left hd0 (by positivity))
      have hg1_b := le_trans (mul_le_mul_of_nonneg_right hL1_ge hnn1) (mul_le_mul_of_nonneg_left hd1 (by positivity))
      have hg2_b := le_trans (mul_le_mul_of_nonneg_right hL2_ge hnn2) (mul_le_mul_of_nonneg_left hd2 (by positivity))
      have htot_eq : (E01_4 : ℝ) / (D : ℝ) * (((p1_b0 * p1_b1 : ℕ) : ℝ) / (1000 * 1000 : ℝ)) +
          (E02_4 : ℝ) / (D : ℝ) * (((p1_b0 * p1_b2 : ℕ) : ℝ) / (1000 * 1000 : ℝ)) +
          (E12_4 : ℝ) / (D : ℝ) * (((p1_b1 * p1_b2 : ℕ) : ℝ) / (1000 * 1000 : ℝ)) +
          (L0 : ℝ) / (D : ℝ) * (((p1_b0 * p1_b0 * (n0 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n0 : ℝ))) +
          (L1 : ℝ) / (D : ℝ) * (((p1_b1 * p1_b1 * (n1 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n1 : ℝ))) +
          (L2 : ℝ) / (D : ℝ) * (((p1_b2 * p1_b2 * (n2 - 1) : ℕ) : ℝ) / (1000 * 1000 * (n2 : ℝ))) =
          (v1Num : ℝ) / (v1Den : ℝ) := by
        dsimp only [v1Num, v1Den, Nprod]; push_cast
        field_simp [ne_of_gt (Nat.cast_pos.mpr hD_pos), ne_of_gt (Nat.cast_pos.mpr hn0_pos),
          ne_of_gt (Nat.cast_pos.mpr hn1_pos), ne_of_gt (Nat.cast_pos.mpr hn2_pos)]
        ring
      linarith
    have hmb1 := bucket_symm_markov_bb hs_runs hruns_pos hwf hP1_symm (by omega : 0 < q1)
      (muNum := res1.1) (muDen := res1.2) (vNum := v1Num) (vDen := v1Den)
      (by dsimp only [res1]; unfold simplexMeanMaxK3; dsimp only; positivity) (by dsimp only [v1Den, Nprod]; positivity)
      hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc) (fun c _ => by rw [hdot1]; positivity)
      (by rw [hsum3, hn0_eq, hn1_eq, hn2_eq]; exact hmu1') hv1_le
    exact le_min (le_min (le_min hcard_N (hetCsCap_sound hs_runs hs_pos hruns_pos hwf hu1 hC_sub (hC_q1 hq1)))
      (le_min (wt3TableCap_sound hs_runs hs_pos hwf hu1 hC_sub (hC_q1 hq1))
        (globalSfCap_sound hs_runs hruns_pos hwf hP1_symm (by simpa only [Nat.cast_one] using hP1_tr)
          (fun hj => by rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hP1_frob]; simp [show j ≠ 0 by omega])
          (fun y => by rw [hP1_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).1.2)
          hC_sub (fun c hc => by rw [hdot1]; exact hC_q1 hq1 c hc))))
      (le_min hmb1.1 hmb1.2)
  -- Step 2: `q2`
  by_cases hq2 : q2 = 0
  · simp only [hq2, beq_self_eq_true, ↓reduceIte]; exact hcap1
  have hq2b : (q2 == 0) = false := beq_false_of_ne hq2
  simp only [hq2b, Bool.false_eq_true, ↓reduceIte]
  by_cases hzero2 : (decide (1000 * b.ss < q2) || existZeroK3 c0 c1 c2 b0 b1 b2 q2) = true
  · simp only [hzero2, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hzero2
    rcases hzero2 with hgt | hex
    · have hemp := bucket_empty_of_gt_ss hs_runs hruns_pos hwf
        (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
        hgt hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc)
      omega
    · have hemp : C_b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hsup := (proj_support_exist_le (grpOf := grpOfRuns runs hs_runs)
          (cg := fun g : Fin runs.length => b.cGrp.getD g.1 0)
          (y := fun i => Real.sqrt (sFn i) * (c i : ℝ))
          (fun g => by
            have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            simp_rw [hpt]; exact hcg c (hC_sub hc) g) hu1 hu2 hu12).2
        rw [hsum3] at hsup
        simp_rw [← hP2u] at hsup
        have hstrict := existZeroK3_sound hex (hP2_bd g0).2.2.1 (hP2_bd g1).2.2.1 (hP2_bd g2).2.2.1 hp2_0_hi hp2_1_hi hp2_2_hi
        have hdot1_eq : ∑ i : Fin j, u1 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
            ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
        have hdot2_eq : ∑ i : Fin j, u2 i * (Real.sqrt (sFn i) * (c i : ℝ)) =
            ∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ) := Finset.sum_congr rfl fun i _ => by ring
        rw [hdot1_eq, hdot2_eq] at hsup
        linarith [hC_q2 hq2 c hc]
      rw [hemp]; simp
  simp only [hzero2, Bool.false_eq_true, ↓reduceIte]
  have hP2_sum3 : P2g g0 + P2g g1 + P2g g2 = (2 : ℕ) := by rw [← hsum3]; simpa using hP2_sum
  have hmu2 := simplexMeanMaxK3_sound hn0_pos hn1_pos hn2_pos ha0b0 ha1b1 ha2b2 (c0 := c0) (c1 := c1) (c2 := c2)
    hp2_0_lo hp2_0_hi hp2_1_lo hp2_1_hi hp2_2_lo hp2_2_hi hP2_sum3
  set res2 := simplexMeanMaxK3 c0 c1 c2 n0 n1 n2 a0 b0 a1 b1 a2 b2 2
  have hmu2' : (c0 : ℝ) / (n0 : ℝ) * P2g g0 + (c1 : ℝ) / (n1 : ℝ) * P2g g1 + (c2 : ℝ) / (n2 : ℝ) * P2g g2 ≤
      (res2.1 : ℝ) / (res2.2 : ℝ) := hmu2
  set s0 := quadMaxScaled a0 b0 (min 2 n0)
  set s1 := quadMaxScaled a1 b1 (min 2 n1)
  set s2 := quadMaxScaled a2 b2 (min 2 n2)
  set w01 := E01_4 - (L0 + L1)
  set w02 := E02_4 - (L0 + L2)
  set w12 := E12_4 - (L1 + L2)
  set edge2 := k3EdgeLpDualInt s0 s1 s2 w01 w02 w12
  set g0q := quadMaxScaled a0 b0 n0
  set g1q := quadMaxScaled a1 b1 n1
  set g2q := quadMaxScaled a2 b2 n2
  set v2Num := edge2 + 2 * (L0 * g0q + L1 * g1q + L2 * g2q)
  set v2Den := 2 * 1000 * D
  have hv2_le : (∑ g : Fin runs.length, ∑ h ∈ Finset.univ.filter (fun h => g < h),
        4 * ((b.cGrp.getD g.1 0 : ℝ) * (b.cGrp.getD h.1 0 : ℝ) /
          (((runs[g.1]'g.2).2 : ℝ) * ((runs[h.1]'h.2).2 : ℝ))) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
          ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P2 i k) ^ 2) +
      (∑ g : Fin runs.length,
        (if (runs[g.1]'g.2).2 ≤ 1 then (0 : ℝ)
         else max (2 * ((b.cGrp.getD g.1 0 : ℝ) ^ 2 - (b.qGrp.getD g.1 0 : ℝ)))
            (((runs[g.1]'g.2).2 : ℝ) * (b.qGrp.getD g.1 0 : ℝ) - (b.cGrp.getD g.1 0 : ℝ) ^ 2) /
            (((runs[g.1]'g.2).2 : ℝ) * (((runs[g.1]'g.2).2 : ℝ) - 1))) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P2 i k) ^ 2) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), P2 i i) ^ 2 /
            ((runs[g.1]'g.2).2 : ℝ))) ≤ (v2Num : ℝ) / (v2Den : ℝ) := by
    rw [hlt_filter3, hsum3, hn0_eq, hn1_eq, hn2_eq, hE01_eq, hE02_eq, hE12_eq]
    set t2 : Fin runs.length → Fin runs.length → ℝ := fun g h =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
      ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = h), (P2 i k) ^ 2
    have ht_symm : ∀ g h, t2 g h = t2 h g := fun g h => by
      dsimp only [t2, P2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hP2_symm]
    have ht_sum : ∀ g, t2 g g0 + t2 g g1 + t2 g g2 = P2g g := fun g => by
      have h := hP2_tsum g; rw [hsum3] at h; exact h
    have ht00_eq : t2 g0 g0 = P2g g0 - t2 g0 g1 - t2 g0 g2 := by linarith [ht_sum g0]
    have ht11_eq : t2 g1 g1 = P2g g1 - t2 g0 g1 - t2 g1 g2 := by linarith [ht_sum g1, ht_symm g1 g0]
    have ht22_eq : t2 g2 g2 = P2g g2 - t2 g0 g2 - t2 g1 g2 := by linarith [ht_sum g2, ht_symm g2 g0, ht_symm g2 g1]
    have htgg_nn : ∀ (g : Fin runs.length) (nk : ℕ), (runs[g.1]'g.2).2 = nk → 0 < nk →
        0 ≤ t2 g g - (P2g g) ^ 2 / (nk : ℝ) := fun g nk hnk_eq hnk => by
      have hdiag : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P2 i i) ^ 2 ≤ t2 g g :=
        Finset.sum_le_sum fun i hi => Finset.single_le_sum (fun _ _ => sq_nonneg _) hi
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g))
        (fun _ => (1 : ℝ)) (fun i => P2 i i)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hng_card g, hnk_eq] at hcs
      have hdiv : (P2g g) ^ 2 / (nk : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), (P2 i i) ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hnk)]; linarith
      linarith
    have h0 := mul_le_mul_of_nonneg_right hL0_ge (htgg_nn g0 n0 hn0_eq hn0_pos)
    have h1 := mul_le_mul_of_nonneg_right hL1_ge (htgg_nn g1 n1 hn1_eq hn1_pos)
    have h2 := mul_le_mul_of_nonneg_right hL2_ge (htgg_nn g2 n2 hn2_eq hn2_pos)
    have h0' : (L0 : ℝ) / (D : ℝ) * (t2 g0 g0 - (P2g g0) ^ 2 / (n0 : ℝ)) =
        (L0 : ℝ) / (D : ℝ) * (P2g g0 - t2 g0 g1 - t2 g0 g2 - (P2g g0) ^ 2 / (n0 : ℝ)) := by rw [ht00_eq]
    have h1' : (L1 : ℝ) / (D : ℝ) * (t2 g1 g1 - (P2g g1) ^ 2 / (n1 : ℝ)) =
        (L1 : ℝ) / (D : ℝ) * (P2g g1 - t2 g0 g1 - t2 g1 g2 - (P2g g1) ^ 2 / (n1 : ℝ)) := by rw [ht11_eq]
    have h2' : (L2 : ℝ) / (D : ℝ) * (t2 g2 g2 - (P2g g2) ^ 2 / (n2 : ℝ)) =
        (L2 : ℝ) / (D : ℝ) * (P2g g2 - t2 g0 g2 - t2 g1 g2 - (P2g g2) ^ 2 / (n2 : ℝ)) := by rw [ht22_eq]
    have hdist : (E01_4 : ℝ) / (D : ℝ) * t2 g0 g1 + (E02_4 : ℝ) / (D : ℝ) * t2 g0 g2 + (E12_4 : ℝ) / (D : ℝ) * t2 g1 g2 +
        ((L0 : ℝ) / (D : ℝ) * (P2g g0 - t2 g0 g1 - t2 g0 g2 - (P2g g0) ^ 2 / (n0 : ℝ)) +
         (L1 : ℝ) / (D : ℝ) * (P2g g1 - t2 g0 g1 - t2 g1 g2 - (P2g g1) ^ 2 / (n1 : ℝ)) +
         (L2 : ℝ) / (D : ℝ) * (P2g g2 - t2 g0 g2 - t2 g1 g2 - (P2g g2) ^ 2 / (n2 : ℝ))) =
        (((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) * t2 g0 g1 +
         ((E02_4 : ℝ) - (L0 : ℝ) - (L2 : ℝ)) * t2 g0 g2 +
         ((E12_4 : ℝ) - (L1 : ℝ) - (L2 : ℝ)) * t2 g1 g2) / (D : ℝ) +
        ((L0 : ℝ) / (D : ℝ) * (P2g g0 - (P2g g0) ^ 2 / (n0 : ℝ)) +
         (L1 : ℝ) / (D : ℝ) * (P2g g1 - (P2g g1) ^ 2 / (n1 : ℝ)) +
         (L2 : ℝ) / (D : ℝ) * (P2g g2 - (P2g g2) ^ 2 / (n2 : ℝ))) := by ring
    -- Bound edge sum via `k3EdgeLpDualInt_sound`!
    have ht01_nn : 0 ≤ t2 g0 g1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht02_nn : 0 ≤ t2 g0 g2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht12_nn : 0 ≤ t2 g1 g2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs0_bd : t2 g0 g1 + t2 g0 g2 ≤ (s0 : ℝ) / 1000 := by
      have hge := hP2_tge g0; rw [hn0_eq] at hge
      have hq := quadMaxScaled_sound (p := P2g g0) (by omega : 0 < min 2 n0) hp2_0_lo hp2_0_hi
        (by rw [Nat.cast_min, Nat.cast_ofNat]; exact le_min (hP2_bd g0).2.2.2.1 (by rw [← hn0_eq]; exact (hP2_bd g0).2.2.2.2))
      have hge' : (P2g g0) ^ 2 / ((min 2 n0 : ℕ) : ℝ) ≤ t2 g0 g0 := hge
      linarith [ht00_eq, hge', hq]
    have hs1_bd : t2 g0 g1 + t2 g1 g2 ≤ (s1 : ℝ) / 1000 := by
      have hge := hP2_tge g1; rw [hn1_eq] at hge
      have hq := quadMaxScaled_sound (p := P2g g1) (by omega : 0 < min 2 n1) hp2_1_lo hp2_1_hi
        (by rw [Nat.cast_min, Nat.cast_ofNat]; exact le_min (hP2_bd g1).2.2.2.1 (by rw [← hn1_eq]; exact (hP2_bd g1).2.2.2.2))
      have hge' : (P2g g1) ^ 2 / ((min 2 n1 : ℕ) : ℝ) ≤ t2 g1 g1 := hge
      linarith [ht11_eq, hge', hq]
    have hs2_bd : t2 g0 g2 + t2 g1 g2 ≤ (s2 : ℝ) / 1000 := by
      have hge := hP2_tge g2; rw [hn2_eq] at hge
      have hq := quadMaxScaled_sound (p := P2g g2) (by omega : 0 < min 2 n2) hp2_2_lo hp2_2_hi
        (by rw [Nat.cast_min, Nat.cast_ofNat]; exact le_min (hP2_bd g2).2.2.2.1 (by rw [← hn2_eq]; exact (hP2_bd g2).2.2.2.2))
      have hge' : (P2g g2) ^ 2 / ((min 2 n2 : ℕ) : ℝ) ≤ t2 g2 g2 := hge
      linarith [ht22_eq, hge', hq]
    have hcoeff_le : ∀ (a b_ : ℕ), (a : ℝ) - (b_ : ℝ) ≤ ((a - b_ : ℕ) : ℝ) := fun a b_ => by
      by_cases h : b_ ≤ a
      · rw [Nat.cast_sub h]
      · have : (a : ℝ) < (b_ : ℝ) := by exact_mod_cast (show a < b_ by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (a - b_)]
    have hedge_sub : ((E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ)) * t2 g0 g1 +
        ((E02_4 : ℝ) - (L0 : ℝ) - (L2 : ℝ)) * t2 g0 g2 +
        ((E12_4 : ℝ) - (L1 : ℝ) - (L2 : ℝ)) * t2 g1 g2 ≤
        (w01 : ℝ) * t2 g0 g1 + (w02 : ℝ) * t2 g0 g2 + (w12 : ℝ) * t2 g1 g2 := by
      have h1 : (E01_4 : ℝ) - (L0 : ℝ) - (L1 : ℝ) ≤ (w01 : ℝ) := by
        simpa [w01, Nat.cast_add, sub_sub] using hcoeff_le E01_4 (L0 + L1)
      have h2 : (E02_4 : ℝ) - (L0 : ℝ) - (L2 : ℝ) ≤ (w02 : ℝ) := by
        simpa [w02, Nat.cast_add, sub_sub] using hcoeff_le E02_4 (L0 + L2)
      have h3 : (E12_4 : ℝ) - (L1 : ℝ) - (L2 : ℝ) ≤ (w12 : ℝ) := by
        simpa [w12, Nat.cast_add, sub_sub] using hcoeff_le E12_4 (L1 + L2)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 ht01_nn)
        (mul_le_mul_of_nonneg_right h2 ht02_nn)) (mul_le_mul_of_nonneg_right h3 ht12_nn)
    have hlp := k3EdgeLpDualInt_sound (s0 := s0) (s1 := s1) (s2 := s2) (w01 := w01) (w02 := w02) (w12 := w12)
      (r01 := (w01 : ℝ)) (r02 := (w02 : ℝ)) (r12 := (w12 : ℝ))
      (t01 := t2 g0 g1) (t02 := t2 g0 g2) (t12 := t2 g1 g2)
      ht01_nn ht02_nn ht12_nn le_rfl le_rfl le_rfl hs0_bd hs1_bd hs2_bd
    have hedge_bd : ((w01 : ℝ) * t2 g0 g1 + (w02 : ℝ) * t2 g0 g2 + (w12 : ℝ) * t2 g1 g2) / (D : ℝ) ≤
        (edge2 : ℝ) / (v2Den : ℝ) := by
      dsimp only [v2Den, edge2]; push_cast
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      rw [div_le_div_iff₀ hD_posR (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hlp (show 0 ≤ (1000 : ℝ) * (D : ℝ) by positivity)
      linarith [show 2 * ((w01 : ℝ) * t2 g0 g1 + (w02 : ℝ) * t2 g0 g2 + (w12 : ℝ) * t2 g1 g2) * (1000 * (D : ℝ)) =
          ((w01 : ℝ) * t2 g0 g1 + (w02 : ℝ) * t2 g0 g2 + (w12 : ℝ) * t2 g1 g2) * (2 * 1000 * (D : ℝ)) by ring,
        show ((k3EdgeLpDualInt s0 s1 s2 w01 w02 w12 : ℝ) / 1000) * (1000 * (D : ℝ)) =
          (k3EdgeLpDualInt s0 s1 s2 w01 w02 w12 : ℝ) * (D : ℝ) by ring, hmul]
    have hg0_q := quadMaxScaled_sound (p := P2g g0) hn0_pos hp2_0_lo hp2_0_hi (by rw [← hn0_eq]; exact (hP2_bd g0).2.2.2.2)
    have hg1_q := quadMaxScaled_sound (p := P2g g1) hn1_pos hp2_1_lo hp2_1_hi (by rw [← hn1_eq]; exact (hP2_bd g1).2.2.2.2)
    have hg2_q := quadMaxScaled_sound (p := P2g g2) hn2_pos hp2_2_lo hp2_2_hi (by rw [← hn2_eq]; exact (hP2_bd g2).2.2.2.2)
    have hdiag_bd : (L0 : ℝ) / (D : ℝ) * (P2g g0 - (P2g g0) ^ 2 / (n0 : ℝ)) +
        (L1 : ℝ) / (D : ℝ) * (P2g g1 - (P2g g1) ^ 2 / (n1 : ℝ)) +
        (L2 : ℝ) / (D : ℝ) * (P2g g2 - (P2g g2) ^ 2 / (n2 : ℝ)) ≤
        ((2 * (L0 * g0q + L1 * g1q + L2 * g2q) : ℕ) : ℝ) / (v2Den : ℝ) := by
      have h0 := mul_le_mul_of_nonneg_left hg0_q (show 0 ≤ (L0 : ℝ) / (D : ℝ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hg1_q (show 0 ≤ (L1 : ℝ) / (D : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg2_q (show 0 ≤ (L2 : ℝ) / (D : ℝ) by positivity)
      dsimp only [v2Den, g0q, g1q, g2q]; push_cast
      have heq : (L0 : ℝ) / (D : ℝ) * ((quadMaxScaled a0 b0 n0 : ℝ) / 1000) +
          (L1 : ℝ) / (D : ℝ) * ((quadMaxScaled a1 b1 n1 : ℝ) / 1000) +
          (L2 : ℝ) / (D : ℝ) * ((quadMaxScaled a2 b2 n2 : ℝ) / 1000) =
          2 * ((L0 : ℝ) * (quadMaxScaled a0 b0 n0 : ℝ) + (L1 : ℝ) * (quadMaxScaled a1 b1 n1 : ℝ) +
            (L2 : ℝ) * (quadMaxScaled a2 b2 n2 : ℝ)) / (2 * 1000 * (D : ℝ)) := by ring
      linarith
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    have hedge_div := div_le_div_of_nonneg_right hedge_sub hD_nn
    have hcomb : (edge2 : ℝ) / (v2Den : ℝ) + ((2 * (L0 * g0q + L1 * g1q + L2 * g2q) : ℕ) : ℝ) / (v2Den : ℝ) =
        (v2Num : ℝ) / (v2Den : ℝ) := by
      dsimp only [v2Num]; push_cast; ring
    change (E01_4 : ℝ) / (D : ℝ) * t2 g0 g1 + (E02_4 : ℝ) / (D : ℝ) * t2 g0 g2 + (E12_4 : ℝ) / (D : ℝ) * t2 g1 g2 +
      ((if n0 ≤ 1 then (0 : ℝ) else max (2 * ((c0 : ℝ) ^ 2 - (qg0 : ℝ))) ((n0 : ℝ) * (qg0 : ℝ) - (c0 : ℝ) ^ 2) / ((n0 : ℝ) * ((n0 : ℝ) - 1))) *
          (t2 g0 g0 - (P2g g0) ^ 2 / (n0 : ℝ)) +
       (if n1 ≤ 1 then (0 : ℝ) else max (2 * ((c1 : ℝ) ^ 2 - (qg1 : ℝ))) ((n1 : ℝ) * (qg1 : ℝ) - (c1 : ℝ) ^ 2) / ((n1 : ℝ) * ((n1 : ℝ) - 1))) *
          (t2 g1 g1 - (P2g g1) ^ 2 / (n1 : ℝ)) +
       (if n2 ≤ 1 then (0 : ℝ) else max (2 * ((c2 : ℝ) ^ 2 - (qg2 : ℝ))) ((n2 : ℝ) * (qg2 : ℝ) - (c2 : ℝ) ^ 2) / ((n2 : ℝ) * ((n2 : ℝ) - 1))) *
          (t2 g2 g2 - (P2g g2) ^ 2 / (n2 : ℝ))) ≤ (v2Num : ℝ) / (v2Den : ℝ)
    linarith [h0, h1, h2, h0', h1', h2', hdist, hedge_div, hedge_bd, hdiag_bd, hcomb]
  have hmb2 := bucket_symm_markov_bb hs_runs hruns_pos hwf hP2_symm (by omega : 0 < q2)
    (muNum := res2.1) (muDen := res2.2) (vNum := v2Num) (vDen := v2Den)
    (by dsimp only [res2]; unfold simplexMeanMaxK3; dsimp only; positivity) (by dsimp only [v2Den]; positivity)
    hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc) (fun c _ => by rw [hdot2]; positivity)
    (by rw [hsum3, hn0_eq, hn1_eq, hn2_eq]; exact hmu2') hv2_le
  exact le_min (le_min hcap1 (globalSfCap_sound hs_runs hruns_pos hwf hP2_symm (by simpa only [Nat.cast_ofNat] using hP2_tr)
    (fun hj => by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hP2_frob]; simp [show j ≠ 0 by omega])
    (fun y => by rw [hP2_quad]; exact (proj_quad_nn_le_norm hu1 hu2 hu12 y).2.2)
    hC_sub (fun c hc => by rw [hdot2]; exact hC_q2 hq2 c hc))) (le_min hmb2.1 hmb2.2)

/-- Soundness of `r1BucketsIncompat`: if `true`, no two vectors `c1 ∈ B1, c2 ∈ B2` can BOTH meet their `q1` thresholds! -/
lemma r1BucketsIncompat_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {b1 b2 : SigInfo} (hwf1 : SigInfoWF runs b1) (hwf2 : SigInfoWF runs b2)
    {q1a q1b : ℕ} (hinc : r1BucketsIncompat runs b1 q1a b2 q1b = true)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    {c1 c2 : Fin j → ℤ} (hc1 : c1 ∈ sigOrbit runs sFn b1.sig) (hc2 : c2 ∈ sigOrbit runs sFn b2.sig)
    (hq1 : (q1a : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c1 i : ℝ)) ^ 2)
    (hq2 : (q1b : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c2 i : ℝ)) ^ 2) : False := by
  let y1 : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c1 i : ℝ)
  let y2 : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c2 i : ℝ)
  have hnorm : ∀ (b : SigInfo) (hwf : SigInfoWF runs b) (c : Fin j → ℤ), c ∈ sigOrbit runs sFn b.sig →
      ∑ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (b.ss : ℝ) := by
    intro b hwf c hc
    obtain ⟨_, _, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
    rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hpt : ∀ i : Fin j, (Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 = (sFn i : ℝ) * (c i : ℝ) ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hpt, hcg c hc, hwf.2.2.2.2.1, ← Nat.cast_sum]
    congr 1
    exact sum_getD_eq_list_sum hwf.2.1
  have hy1 : ∑ i : Fin j, (y1 i) ^ 2 = (b1.ss : ℝ) := hnorm b1 hwf1 c1 hc1
  have hy2 : ∑ i : Fin j, (y2 i) ^ 2 = (b2.ss : ℝ) := hnorm b2 hwf2 c2 hc2
  have hdot1 : ∑ i : Fin j, u1 i * y1 i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c1 i : ℝ) :=
    Finset.sum_congr rfl fun _ _ => by dsimp only [y1]; ring
  have hdot2 : ∑ i : Fin j, u1 i * y2 i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c2 i : ℝ) :=
    Finset.sum_congr rfl fun _ _ => by dsimp only [y2]; ring
  unfold r1BucketsIncompat at hinc
  by_cases h0 : (q1a == 0 || q1b == 0) = true
  · rw [h0] at hinc; simp at hinc
  have h0f : (q1a == 0 || q1b == 0) = false := Bool.eq_false_iff.mpr h0
  rw [h0f] at hinc; simp only [Bool.false_eq_true, ↓reduceIte] at hinc
  have hqa_pos : 0 < q1a := by simp at h0f; omega
  have hqb_pos : 0 < q1b := by simp at h0f; omega
  by_cases hgt : (decide (1000 * b1.ss < q1a) || decide (1000 * b2.ss < q1b)) = true
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hgt
    rcases hgt with h1 | h2
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 y1
      rw [hu1, hy1, one_mul, hdot1] at hcs
      have h1R : (1000 : ℝ) * (b1.ss : ℝ) < (q1a : ℝ) := by exact_mod_cast h1
      linarith
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 y2
      rw [hu1, hy2, one_mul, hdot2] at hcs
      have h2R : (1000 : ℝ) * (b2.ss : ℝ) < (q1b : ℝ) := by exact_mod_cast h2
      linarith
  have hgtf : (decide (1000 * b1.ss < q1a) || decide (1000 * b2.ss < q1b)) = false := Bool.eq_false_iff.mpr hgt
  rw [hgtf] at hinc; simp only [Bool.false_eq_true, ↓reduceIte] at hinc
  have hss1_pos : 0 < b1.ss := by simp at hgtf; omega
  have hss2_pos : 0 < b2.ss := by simp at hgtf; omega
  set dp := dpMaxBuckets runs b1.sig b2.sig
  by_cases hprod : q1a * q1b ≤ 1000000 * dp * dp
  · simp [hprod] at hinc
  simp only [hprod, ↓reduceIte] at hinc
  by_cases hL : q1a * b2.ss + q1b * b1.ss + 1000 * dp * dp ≤ 1000 * b1.ss * b2.ss
  · simp [hL] at hinc
  simp only [hL, ↓reduceIte, decide_eq_true_eq] at hinc
  have hdp_bd : |∑ i : Fin j, y1 i * y2 i| ≤ (dp : ℝ) := by
    have heq : ∑ i : Fin j, y1 i * y2 i = ∑ i : Fin j, (sFn i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [y1, y2]
        have hsq : Real.sqrt (sFn i : ℝ) * Real.sqrt (sFn i : ℝ) = (sFn i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc Real.sqrt (sFn i : ℝ) * (c1 i : ℝ) * (Real.sqrt (sFn i : ℝ) * (c2 i : ℝ))
            = (Real.sqrt (sFn i : ℝ) * Real.sqrt (sFn i : ℝ)) * (c1 i : ℝ) * (c2 i : ℝ) := by ring
          _ = (sFn i : ℝ) * (c1 i : ℝ) * (c2 i : ℝ) := by rw [hsq]
    rw [heq]
    exact sigOrbit_dpMax_le hs_runs hwf1.1 hwf2.1
      (fun g hg => (hwf1.2.2.2.2.2.1 g hg).1) (fun g hg => (hwf2.2.2.2.2.2.1 g hg).1)
      (fun g hg => (hwf1.2.2.2.2.2.1 g hg).2.1) (fun g hg => (hwf2.2.2.2.2.2.1 g hg).2.1) hc1 hc2
  exact r1_pair_incompat hss1_pos hss2_pos (Nat.lt_of_not_le hprod) (Nat.lt_of_not_le hL) (by simpa [sq] using hinc)
    (le_of_eq hu1) hy1 hy2 hdp_bd (by rw [hdot1]; exact hq1) (by rw [hdot2]; exact hq2)

/-- Soundness of `checkLeafCap`: combines per-bucket caps + disjoint pairwise-R1-incompatible groups! -/
lemma checkLeafCap_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {c1 targetCap : ℕ} {sigs : List SigInfo} {caps : List ℕ} {q1Map : List (ℕ × ℕ)}
    {r1Groups : List (List ℕ)}
    (hlen_caps : caps.length = sigs.length)
    (hwf_all : ∀ b ∈ sigs, SigInfoWF runs b)
    (hchk : checkLeafCap runs c1 sigs caps q1Map r1Groups targetCap = true)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    {C : Finset (Fin j → ℤ)}
    (hC1 : (C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1).card ≤ c1)
    (hC_cov : ∀ c ∈ C, (Finset.univ.filter fun i : Fin j => c i ≠ 0).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig)
    (hC_q1 : ∀ idx (hi : idx < sigs.length),
      let b := sigs[idx]'hi
      let q1 := lookupQ q1Map b.ss
      q1 ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_caps : ∀ idx (hi : idx < sigs.length),
      (C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'hi).sig).card ≤ caps.getD idx 0) :
    C.card ≤ targetCap := by
  classical
  let C1 := C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1
  let C2 := C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card ≠ 1
  have hC1' : C1.card ≤ c1 := hC1
  have hC_split : C.card = C1.card + C2.card := by
    have hdisj : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hun : C1 ∪ C2 = C := by
      ext c; simp only [C1, C2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  let Cb (idx : ℕ) : Finset (Fin j → ℤ) :=
    if h : idx < sigs.length then C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'h).sig else ∅
  have hC2_sub : C2 ⊆ (Finset.range sigs.length).biUnion Cb := by
    intro c hc
    obtain ⟨b, hb, horb⟩ := hC_cov c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx, by simp [Cb, hidx, (Finset.mem_filter.mp hc).1, horb]⟩
  have hC2_sum : C2.card ≤ ∑ idx ∈ Finset.range sigs.length, (Cb idx).card :=
    le_trans (Finset.card_le_card hC2_sub) Finset.card_biUnion_le
  unfold checkLeafCap at hchk
  by_cases hemp : r1Groups.isEmpty = true
  · simp only [hemp, ↓reduceIte, decide_eq_true_eq] at hchk
    have hcaps_sum : ∑ idx ∈ Finset.range sigs.length, caps.getD idx 0 = caps.sum := by
      rw [← hlen_caps]
      have hgen : ∀ l : List ℕ, ∑ idx ∈ Finset.range l.length, l.getD idx 0 = l.sum := by
        intro l; induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton l x ih =>
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.sum_append, List.sum_singleton]
          have h1 : ∑ idx ∈ Finset.range l.length, (l ++ [x]).getD idx 0 = ∑ idx ∈ Finset.range l.length, l.getD idx 0 :=
            Finset.sum_congr rfl fun idx hidx => by
              have hlt : idx < l.length := Finset.mem_range.mp hidx
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h2 : (l ++ [x]).getD l.length 0 = x := by simp [List.getD_eq_getElem?_getD]
          rw [h1, h2, ih]
      exact hgen caps
    have hle : ∑ idx ∈ Finset.range sigs.length, (Cb idx).card ≤ caps.sum := by
      rw [← hcaps_sum]
      exact Finset.sum_le_sum fun idx hidx => by
        have hi : idx < sigs.length := Finset.mem_range.mp hidx
        simpa [Cb, hi] using hC_caps idx hi
    omega
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
  set allFlat := r1Groups.flatten
  by_cases hnd : checkLeafCap.listNodup allFlat = false
  · simp [hnd] at hchk
  have hndT : checkLeafCap.listNodup allFlat = true := Bool.eq_true_of_not_eq_false hnd
  simp only [hndT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hgrpOk : r1Groups.all (checkGroupIncompat runs sigs caps q1Map) = false
  · simp [hgrpOk] at hchk
  have hgrpT : r1Groups.all (checkGroupIncompat runs sigs caps q1Map) = true := Bool.eq_true_of_not_eq_false hgrpOk
  simp only [hgrpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  -- Helper: `listNodup l = true → l.Nodup`
  have hlistNodup : ∀ l : List ℕ, checkLeafCap.listNodup l = true → l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h; unfold checkLeafCap.listNodup at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
  have hflat_nd : allFlat.Nodup := hlistNodup allFlat hndT
  -- Key property of each valid group `g ∈ r1Groups`: `∑ idx ∈ g.toFinset, (Cb idx).card ≤ if g.isEmpty then 0 else 2`!
  have hgrp_cap : ∀ g ∈ r1Groups,
      (∀ idx ∈ g, idx < sigs.length) ∧
      (∑ idx ∈ g.toFinset, (Cb idx).card ≤ if g.isEmpty then 0 else 2) := by
    intro g hg
    have hg_ok := List.all_eq_true.mp hgrpT g hg
    -- Prove by induction on `g`: every `idx ∈ g` has `idx < sigs.length`, `(Cb idx).card ≤ 2`, and any two distinct `i, k ∈ g` cannot BOTH have nonempty `Cb`!
    have hprops : ∀ l : List ℕ, checkGroupIncompat runs sigs caps q1Map l = true →
        (∀ idx ∈ l, idx < sigs.length ∧ (Cb idx).card ≤ 2) ∧
        (∀ i ∈ l, ∀ k ∈ l, i ≠ k → (Cb i).card = 0 ∨ (Cb k).card = 0) := by
      intro l; induction l with
      | nil => intro _; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      | cons i rest ih =>
        intro hl; unfold checkGroupIncompat at hl
        cases hsi : sigs[i]? with
        | none => simp [hsi] at hl
        | some bi =>
          cases hci : caps[i]? with
          | none => simp [hsi, hci] at hl
          | some ci =>
            simp only [hsi, hci, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
            obtain ⟨⟨hci2, hall⟩, hrest⟩ := hl
            have hi_lt : i < sigs.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsi; simp at hsi
            have hbi_eq : sigs[i]'hi_lt = bi := by rw [List.getElem?_eq_getElem hi_lt] at hsi; exact Option.some.inj hsi
            have hci_eq : caps.getD i 0 = ci := by simp [List.getD_eq_getElem?_getD, hci]
            have hCbi_le2 : (Cb i).card ≤ 2 := by
              have h1 : (Cb i).card ≤ caps.getD i 0 := by simpa [Cb, hi_lt] using hC_caps i hi_lt
              omega
            obtain ⟨hr_bd, hr_inc⟩ := ih hrest
            have hpair_i : ∀ k ∈ rest, (Cb i).card = 0 ∨ (Cb k).card = 0 := fun k hk => by
              have hkm := hall k hk
              cases hsk : sigs[k]? with
              | none => simp [hsk] at hkm
              | some bk =>
                simp only [hsk, Bool.and_eq_true, decide_eq_true_eq] at hkm
                have hk_lt : k < sigs.length := by
                  by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsk; simp at hsk
                have hbk_eq : sigs[k]'hk_lt = bk := by rw [List.getElem?_eq_getElem hk_lt] at hsk; exact Option.some.inj hsk
                by_contra hboth
                push Not at hboth
                obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
                obtain ⟨c2, hc2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
                simp only [Cb, hi_lt, hk_lt, ↓reduceDIte, Finset.mem_filter] at hc1 hc2
                have hq1a_nz : lookupQ q1Map bi.ss ≠ 0 := by
                  intro h0; unfold r1BucketsIncompat at hkm; simp [h0] at hkm
                have hq1b_nz : lookupQ q1Map bk.ss ≠ 0 := by
                  intro h0; unfold r1BucketsIncompat at hkm; simp [h0] at hkm
                have hq1_i := hC_q1 i hi_lt; dsimp only at hq1_i; rw [hbi_eq] at hq1_i
                have hq1_k := hC_q1 k hk_lt; dsimp only at hq1_k; rw [hbk_eq] at hq1_k
                exact r1BucketsIncompat_sound hs_runs hruns_pos
                  (hwf_all bi (hbi_eq ▸ List.getElem_mem hi_lt)) (hwf_all bk (hbk_eq ▸ List.getElem_mem hk_lt))
                  hkm.2 hu1 (hbi_eq ▸ hc1.2) (hbk_eq ▸ hc2.2)
                  (hq1_i hq1a_nz c1 hc1.1 (hbi_eq ▸ hc1.2))
                  (hq1_k hq1b_nz c2 hc2.1 (hbk_eq ▸ hc2.2))
            refine ⟨fun idx hidx => by rcases List.mem_cons.mp hidx with rfl | h'; exact ⟨hi_lt, hCbi_le2⟩; exact hr_bd idx h', ?_⟩
            intro a ha b_ hb hab
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact hpair_i b_ hb'
            · exact (hpair_i a ha').symm
            · exact hr_inc a ha' b_ hb' hab
    obtain ⟨hbd, hinc⟩ := hprops g hg_ok
    refine ⟨fun idx hidx => (hbd idx hidx).1, ?_⟩
    cases g with
    | nil => simp
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hex : ∃ idx ∈ (x :: xs).toFinset, (Cb idx).card ≠ 0
      · obtain ⟨idx0, hidx0, hnz⟩ := hex
        have hzero : ∀ idx ∈ (x :: xs).toFinset, idx ≠ idx0 → (Cb idx).card = 0 := fun idx hidx hne => by
          rcases hinc idx (List.mem_toFinset.mp hidx) idx0 (List.mem_toFinset.mp hidx0) hne with h1 | h2
          · exact h1
          · exact absurd h2 hnz
        rw [Finset.sum_eq_single idx0 (fun idx hidx hne => hzero idx hidx hne) (fun h => absurd hidx0 h)]
        exact (hbd idx0 (List.mem_toFinset.mp hidx0)).2
      · push Not at hex
        rw [Finset.sum_eq_zero hex]; omega
  -- Split `Finset.range sigs.length` into `inFlat := allFlat.toFinset` and `outFlat := (Finset.range sigs.length).filter (· ∉ allFlat)`:
  let inFlat := allFlat.toFinset
  let outFlat := (Finset.range sigs.length).filter fun i => !allFlat.contains i
  have hsub_part : Finset.range sigs.length ⊆ inFlat ∪ outFlat := fun i hi => by
    by_cases hm : i ∈ allFlat
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hm)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by simp [hm]⟩)
  have hsum_un : ∀ (s₁ s₂ : Finset ℕ),
      ∑ idx ∈ s₁ ∪ s₂, (Cb idx).card ≤ (∑ idx ∈ s₁, (Cb idx).card) + ∑ idx ∈ s₂, (Cb idx).card := fun s₁ s₂ => by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun idx => (Cb idx).card)
    omega
  have hsum_split : ∑ idx ∈ Finset.range sigs.length, (Cb idx).card ≤
      (∑ idx ∈ inFlat, (Cb idx).card) + ∑ idx ∈ outFlat, (Cb idx).card :=
    le_trans (Finset.sum_le_sum_of_subset hsub_part) (hsum_un inFlat outFlat)
  -- Bound `∑ inFlat ≤ 2 * (r1Groups.filter (!·.isEmpty)).length`:
  have hin_le : ∑ idx ∈ inFlat, (Cb idx).card ≤ 2 * (r1Groups.filter (fun g => !g.isEmpty)).length := by
    have hgen : ∀ (gs : List (List ℕ)), (∀ g ∈ gs, ∑ idx ∈ g.toFinset, (Cb idx).card ≤ if g.isEmpty then 0 else 2) →
        ∑ idx ∈ gs.flatten.toFinset, (Cb idx).card ≤ 2 * (gs.filter (fun g => !g.isEmpty)).length := by
      intro gs; induction gs with
      | nil => intro _; simp
      | cons g rest ih =>
        intro hall
        rw [List.flatten_cons, List.toFinset_append]
        have h1 := hsum_un g.toFinset rest.flatten.toFinset
        have h2 := hall g (by simp)
        have h3 := ih (fun g' hg' => hall g' (by simp [hg']))
        rw [List.filter_cons]
        cases hg : g.isEmpty <;> simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false, List.length_cons] at h2 ⊢ <;> omega
    exact hgen r1Groups (fun g hg => (hgrp_cap g hg).2)
  -- Bound `∑ outFlat ≤ remCap`:
  have hout_le : ∑ idx ∈ outFlat, (Cb idx).card ≤
      ((List.range caps.length).filter (fun i => !allFlat.contains i)).foldl (fun acc i => acc + caps.getD i 0) 0 := by
    rw [foldl_add_eq, zero_add, hlen_caps]
    have htoF : outFlat = ((List.range sigs.length).filter (fun i => !allFlat.contains i)).toFinset := by
      ext i; simp [outFlat]
    have hnd_out : ((List.range sigs.length).filter (fun i => !allFlat.contains i)).Nodup :=
      (List.nodup_range).filter _
    rw [htoF]
    calc ∑ idx ∈ ((List.range sigs.length).filter (fun i => !allFlat.contains i)).toFinset, (Cb idx).card
        ≤ ∑ idx ∈ ((List.range sigs.length).filter (fun i => !allFlat.contains i)).toFinset, caps.getD idx 0 :=
          Finset.sum_le_sum fun idx hidx => by
            have hi : idx < sigs.length := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1
            simpa [Cb, hi] using hC_caps idx hi
      _ = (((List.range sigs.length).filter (fun i => !allFlat.contains i)).map fun i => caps.getD i 0).sum :=
          List.sum_toFinset _ hnd_out
  have htot : C.card ≤ c1 + 2 * (r1Groups.filter (fun g => !g.isEmpty)).length +
      ((List.range caps.length).filter (fun i => !allFlat.contains i)).foldl (fun acc i => acc + caps.getD i 0) 0 := by
    calc C.card = C1.card + C2.card := hC_split
      _ ≤ c1 + ∑ idx ∈ Finset.range sigs.length, (Cb idx).card := Nat.add_le_add hC1' hC2_sum
      _ ≤ c1 + ((∑ idx ∈ inFlat, (Cb idx).card) + ∑ idx ∈ outFlat, (Cb idx).card) := Nat.add_le_add_left hsum_split _
      _ ≤ c1 + (2 * (r1Groups.filter (fun g => !g.isEmpty)).length +
            ((List.range caps.length).filter (fun i => !allFlat.contains i)).foldl (fun acc i => acc + caps.getD i 0) 0) :=
          Nat.add_le_add_left (Nat.add_le_add hin_le hout_le) _
      _ = _ := by ring
  exact le_trans htot hchk

/-- Helper: `lookupQ q1Map ss` returns `q1` only if `(ss, q1)` came from a verified `Q1DualCert` in `q1Certs`. -/
lemma lookupQ_map_mem {α : Type} {f : α → ℕ × ℕ} {l : List α} {ss q : ℕ}
    (h : lookupQ (l.map f) ss = q) (hq : q ≠ 0) :
    ∃ x ∈ l, (f x).1 = ss ∧ (f x).2 = q := by
  induction l with
  | nil => simp [lookupQ] at h; exact absurd h.symm hq
  | cons x xs ih =>
    simp only [List.map_cons, lookupQ] at h
    split_ifs at h with heq
    · exact ⟨x, by simp, beq_iff_eq.mp heq, h⟩
    · obtain ⟨y, hy, h1, h2⟩ := ih h
      exact ⟨y, by simp [hy], h1, h2⟩

/-- Soundness of `checkL2Slice` for a fixed spectrum `(lam1, lam2, lam3, μ)` and orthonormal eigenvectors `(u1, u2)`! -/
lemma checkL2Slice_sound {j w T p c1 targetCap : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hj4 : 4 ≤ j) (hp_pos : 0 < p)
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {sigs : List SigInfo} (hwf_all : ∀ b ∈ sigs, SigInfoWF runs b)
    {sl : L2SliceCert} (hchk : checkL2Slice runs j w T p c1 targetCap sigs sl = true)
    {lam1 lam2 lam3 : ℝ} {μ : Fin (j - 3) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hlam23 : lam2 ≤ lam3)
    (hμ_ge : ∀ m, lam3 ≤ μ m)
    (htr : lam1 + lam2 + lam3 + ∑ m : Fin (j - 3), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m)
    (hlo_sl : (sliceLo sl : ℝ) / 1000 ≤ lam2)
    (hhi_sl : sliceHi sl ≠ 0 → lam2 ≤ (sliceHi sl : ℝ) / 1000)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {C : Finset (Fin j → ℤ)}
    (hC1 : (C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1).card ≤ c1)
    (hC_cov : ∀ c ∈ C, (Finset.univ.filter fun i : Fin j => c i ≠ 0).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig)
    (hC_cone1 : ∀ c ∈ C,
      lam2 * (∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2) - (w : ℝ) ≤
      (lam2 - lam1) * (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_cone2 : ∀ c ∈ C,
      lam3 * (∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2) - (w : ℝ) ≤
      (lam3 - lam1) * ((∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
        (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)) :
    C.card ≤ targetCap := by
  classical
  -- Build `μ2 : Fin (j - 2) → ℝ` by prepending `lam3` to `μ`:
  let μ2 : Fin (j - 2) → ℝ := fun m => if h : m.1 = 0 then lam3 else μ ⟨m.1 - 1, by omega⟩
  have hμ2_ge : ∀ m : Fin (j - 2), lam2 ≤ μ2 m := fun m => by
    dsimp only [μ2]; split_ifs
    · exact hlam23
    · exact le_trans hlam23 (hμ_ge _)
  have hμ2_sum : ∑ m : Fin (j - 2), μ2 m = lam3 + ∑ m : Fin (j - 3), μ m := by
    let m0 : Fin (j - 2) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
    have h0 : μ2 m0 = lam3 := by simp [μ2, m0]
    rw [h0]; congr 1
    refine Finset.sum_bij (fun m hm => (⟨m.1 - 1, by
        have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); omega⟩ : Fin (j - 3)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun k _ => ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [m0, Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (Nat.add_sub_cancel k.1 1)⟩)
      (fun m hm => by have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); simp [μ2, hne])
  have hμ2_prod : ∏ m : Fin (j - 2), μ2 m = lam3 * ∏ m : Fin (j - 3), μ m := by
    let m0 : Fin (j - 2) := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m0)]
    have h0 : μ2 m0 = lam3 := by simp [μ2, m0]
    rw [h0]; congr 1
    refine Finset.prod_bij (fun m hm => (⟨m.1 - 1, by
        have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); omega⟩ : Fin (j - 3)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun k _ => ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [m0, Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (Nat.add_sub_cancel k.1 1)⟩)
      (fun m hm => by have hne : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); simp [μ2, hne])
  have htr2 : lam1 + lam2 + ∑ m : Fin (j - 2), μ2 m = (j : ℝ) := by rw [hμ2_sum]; linarith
  have hdet2 : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ2 m := by rw [hμ2_prod]; linarith
  cases sl with
  | infeasLow lo hi nuNum nuDen =>
    unfold checkL2Slice at hchk
    have hhi_nz : hi ≠ 0 := by unfold checkInfeasLow at hchk; intro h0; simp [h0] at hchk
    exact False.elim (infeasLow_sound hp_pos hchk hlam1_pos hlam12 hμ2_ge htr2 hdet2 (hhi_sl hhi_nz))
  | infeasHigh lo hi nuNum nuDen =>
    unfold checkL2Slice at hchk
    exact False.elim (infeasHigh_sound hp_pos hchk hlam1_pos hlam12 hμ2_ge htr2 hdet2 hlo_sl)
  | active lo hi q1Certs q2Certs box =>
    unfold checkL2Slice at hchk
    dsimp only [sliceLo, sliceHi] at hlo_sl hhi_sl
    by_cases hq_bad : (!(q1Certs.all fun qc => checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen) ||
        !(q2Certs.all fun qc => checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen)) = true
    · simp [hq_bad] at hchk
    simp only [hq_bad, Bool.false_eq_true, ↓reduceIte] at hchk
    have hq1_all : ∀ qc ∈ q1Certs, checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq_bad; push Not at hq_bad
      exact List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hq_bad.1)
    have hq2_all : ∀ qc ∈ q2Certs, checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq_bad; push Not at hq_bad
      exact List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hq_bad.2)
    set q1Map := q1Certs.map fun qc => (qc.ss, qc.q1)
    set q2Map := q2Certs.map fun qc => (qc.ss, qc.q2)
    -- Helper: norm^2 of any `c ∈ sigOrbit runs sFn b.sig` equals `b.ss`!
    have horb_ss : ∀ (b : SigInfo), SigInfoWF runs b → ∀ c ∈ sigOrbit runs sFn b.sig,
        ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.ss : ℝ) := by
      intro b hwf c hc
      obtain ⟨_, _, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
      rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp_rw [hcg c hc, hwf.2.2.2.2.1, ← Nat.cast_sum]
      congr 1; exact sum_getD_eq_list_sum hwf.2.1
    have hC_q1_all : ∀ b ∈ sigs, lookupQ q1Map b.ss ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (lookupQ q1Map b.ss : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := by
      intro b hb hqnz c hc horb
      obtain ⟨qc, hqc, hss_eq, hq_eq⟩ := lookupQ_map_mem (f := fun qc : Q1DualCert => (qc.ss, qc.q1)) rfl hqnz
      rw [← hq_eq]
      have hcone := hC_cone1 c hc
      rw [horb_ss b (hwf_all b hb) c horb, ← hss_eq] at hcone
      exact q1Dual_sound hp_pos (hq1_all qc hqc) hlam1_pos hlam12 hμ2_ge htr2 hdet2 hlo_sl hcone
    have hC_q2_all : ∀ b ∈ sigs, lookupQ q2Map b.ss ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (lookupQ q2Map b.ss : ℝ) / 1000 ≤
          (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
          (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := by
      intro b hb hqnz c hc horb
      obtain ⟨qc, hqc, hss_eq, hq_eq⟩ := lookupQ_map_mem (f := fun qc : Q2DualCert => (qc.ss, qc.q2)) rfl hqnz
      rw [← hq_eq]
      have hhi_nz : hi ≠ 0 := by have := hq2_all qc hqc; unfold checkQ2Dual at this; intro h0; simp [h0] at this
      have hcone := hC_cone2 c hc
      rw [horb_ss b (hwf_all b hb) c horb, ← hss_eq] at hcone
      exact q2Dual_sound hp_pos (hq2_all qc hqc) hlam1_pos hlam12 hlam23 hμ_ge htr hdet (hhi_sl hhi_nz) hcone
    -- Dispatch on `box`: `.global`, `.k1`, `.k2`, `.k3`!
    have hng_card : ∀ g : Fin runs.length, (Finset.univ.filter fun i : Fin j => grpOfRuns runs hs_runs i = g).card = (runs[g.1]'g.2).2 :=
      fun g => grpOfRuns_card hs_runs g
    have hng_pos : ∀ g : Fin runs.length, 0 < (runs[g.1]'g.2).2 :=
      fun g => (hruns_pos _ (List.getElem_mem g.2)).2
    cases box with
    | global r1Groups =>
      refine checkLeafCap_sound hs_runs hruns_pos (by simp) hwf_all hchk hu1 hC1 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactGlobal_sound hs_runs hs_pos hruns_pos (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k1 r1Groups =>
      by_cases hK1 : (runs.length != 1) = true
      · simp [hK1] at hchk
      simp only [hK1, Bool.false_eq_true, ↓reduceIte] at hchk
      have hK1_eq : runs.length = 1 := by simp at hK1; exact hK1
      refine checkLeafCap_sound hs_runs hruns_pos (by simp) hwf_all hchk hu1 hC1 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK1_sound hs_runs hs_pos hruns_pos hK1_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k2 p1Boxes =>
      by_cases hK2 : (runs.length != 2) = true
      · simp [hK2] at hchk
      simp only [hK2, Bool.false_eq_true, ↓reduceIte] at hchk
      have hK2_eq : runs.length = 2 := by simp at hK2; exact hK2
      obtain ⟨_, _, hP1_sum, hP1_bd, _, _, _, _⟩ := proj_rank1_props hng_card hu1
      obtain ⟨hP2_symm, _, hP2_sum, hP2_bd, hP2_tsum, hP2_tge, _⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
      let g0 : Fin runs.length := ⟨0, by omega⟩
      let g1 : Fin runs.length := ⟨1, by omega⟩
      have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
      have huniv2 : (Finset.univ : Finset (Fin runs.length)) = {g0, g1} := by
        ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h : g.1 = 0
        · left; exact Fin.ext h
        · right; exact Fin.ext (by dsimp only [g1]; have := g.2; omega)
      set n0 := (runs.getD 0 (1, 1)).2; set n1 := (runs.getD 1 (1, 1)).2
      have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
      have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
      have hn0_pos : 0 < n0 := by rw [← hn0_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
      have hn1_pos : 0 < n1 := by rw [← hn1_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
      set p1_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u1 i) ^ 2
      set p2_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set t01 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
        ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (u1 i * u1 k + u2 i * u2 k) ^ 2
      have hp1_bd0 : ((1000 - 1000 * n1 : ℕ) : ℝ) / 1000 ≤ p1_0 ∧ p1_0 ≤ ((min 1000 (1000 * n0) : ℕ) : ℝ) / 1000 := by
        have h1 := hP1_bd g0; have h2 := hP1_bd g1
        dsimp only at h1 h2 hP1_sum
        rw [huniv2, Finset.sum_pair hg01] at hP1_sum
        have heq0 : p1_0 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b) i i :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        rw [heq0]; constructor
        · have : 1000 - 1000 * n1 = 0 := by omega
          rw [this]; simp; exact h1.1
        · rw [min_div_1000, le_min_iff]
          exact ⟨by linarith [h1.2.1], by push_cast; rw [← hn0_eq]; linarith [h1.2.2]⟩
      obtain ⟨a1, b1, p2Boxes, _, ha1b1, hb1_hi, ha1_le, hb1_ge, hp2_chk⟩ :=
        checkIntervalCover_sound hchk hp1_bd0.1 hp1_bd0.2
      have hb1_le1000 : b1 ≤ 1000 := le_trans hb1_hi (min_le_left _ _)
      have hp1_le_p2 : p1_0 ≤ p2_0 := Finset.sum_le_sum fun i _ => by linarith [sq_nonneg (u2 i)]
      have hp2_le_p1_1 : p2_0 ≤ p1_0 + 1 := by
        have hdiff : p2_0 - p1_0 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u2 i) ^ 2 := by
          dsimp only [p2_0, p1_0]; rw [Finset.sum_add_distrib]; ring
        have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u2 i) ^ 2 ≤ 1 := by
          rw [← hu2]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        linarith
      have hp2_sum2 : p2_0 + ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) = 2 := by
        have hsum_eq := hP2_sum
        rw [huniv2, Finset.sum_pair hg01] at hsum_eq
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        rw [h0, h1] at hsum_eq; exact hsum_eq
      have hp2_bd0 : ((max (2000 - 1000 * n1) a1 : ℕ) : ℝ) / 1000 ≤ p2_0 ∧
          p2_0 ≤ ((min (min 2000 (1000 * n0)) (b1 + 1000) : ℕ) : ℝ) / 1000 := by
        have h0 := hP2_bd g0; have h1 := hP2_bd g1
        dsimp only at h0 h1
        have heq0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have heq1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
            2 - p2_0 := by
          have := hp2_sum2
          have h1s : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp [sq]
          rw [h1s]; linarith
        rw [heq0] at h0; rw [heq1, hn1_eq] at h1; rw [hn0_eq] at h0
        constructor
        · rw [Nat.cast_max, div_le_iff₀ (by positivity : (0 : ℝ) < 1000), max_le_iff]
          constructor
          · by_cases hle : 1000 * n1 ≤ 2000
            · rw [Nat.cast_sub hle]; push_cast; linarith [h1.2.2.2.2]
            · have : 2000 - 1000 * n1 = 0 := by omega
              rw [this]; simp; linarith [h0.2.2.1]
          · linarith
        · rw [Nat.cast_min, Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff, le_min_iff]
          refine ⟨⟨by push_cast; linarith [h0.2.2.2.1], by push_cast; linarith [h0.2.2.2.2]⟩, by push_cast; linarith⟩
      have hlo2_le_hi2 : ¬ (min (min 2000 (1000 * n0)) (b1 + 1000) < max (2000 - 1000 * n1) a1) := by
        intro hlt
        have hltR : ((min (min 2000 (1000 * n0)) (b1 + 1000) : ℕ) : ℝ) < ((max (2000 - 1000 * n1) a1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        linarith [hp2_bd0.1, hp2_bd0.2]
      simp only [hlo2_le_hi2, ↓reduceIte] at hp2_chk
      obtain ⟨a2, b2, tBoxes, _, ha2b2, hb2_hi, ha2_le, hb2_ge, ht_chk⟩ :=
        checkIntervalCover_sound hp2_chk hp2_bd0.1 hp2_bd0.2
      have hb2_le2000 : b2 ≤ 2000 := le_trans hb2_hi (le_trans (min_le_left _ _) (min_le_left _ _))
      have ht01_nn : 0 ≤ t01 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht01_le : t01 ≤ (t01MaxK2Scaled a2 b2 n0 n1 : ℝ) / 1000 := by
        have h0_sum := hP2_tsum g0; have h0_ge := hP2_tge g0
        have h1_sum := hP2_tsum g1; have h1_ge := hP2_tge g1
        dsimp only at h0_sum h0_ge h1_sum h1_ge
        rw [huniv2, Finset.sum_pair hg01] at h0_sum h1_sum
        have heq0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have heq1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = 2 - p2_0 := by
          have h1s : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp [sq]
          rw [h1s]; linarith
        have ht10_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
              ((Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i k) ^ 2 = t01 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        have ht01_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
              ((Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i k) ^ 2 = t01 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp
        rw [heq0, ht01_eq] at h0_sum; rw [heq0, hn0_eq] at h0_ge
        rw [heq1, ht10_eq] at h1_sum; rw [heq1, hn1_eq] at h1_ge
        have hq0 : t01 ≤ (quadMaxScaled a2 b2 (min 2 n0) : ℝ) / 1000 := by
          have h0 := hP2_bd g0; dsimp only at h0; rw [heq0, hn0_eq] at h0
          have hq := quadMaxScaled_sound (by omega : 0 < min 2 n0) ha2_le hb2_ge
            (by rw [Nat.cast_min]; exact le_min h0.2.2.2.1 h0.2.2.2.2)
          linarith
        have hq1 : t01 ≤ (quadMaxScaled (2000 - b2) (2000 - a2) (min 2 n1) : ℝ) / 1000 := by
          have h1 := hP2_bd g1; dsimp only at h1; rw [heq1, hn1_eq] at h1
          have ha2_le2000 : a2 ≤ 2000 := le_trans ha2b2 hb2_le2000
          have hlo1 : ((2000 - b2 : ℕ) : ℝ) / 1000 ≤ 2 - p2_0 := by rw [Nat.cast_sub hb2_le2000]; push_cast; linarith
          have hhi1 : 2 - p2_0 ≤ ((2000 - a2 : ℕ) : ℝ) / 1000 := by rw [Nat.cast_sub ha2_le2000]; push_cast; linarith
          have hq := quadMaxScaled_sound (by omega : 0 < min 2 n1) hlo1 hhi1
            (by rw [Nat.cast_min]; exact le_min h1.2.2.2.1 h1.2.2.2.2)
          linarith
        unfold t01MaxK2Scaled
        have hmd : ∀ x y : ℕ, ((min x y : ℕ) : ℝ) / 1000 = min ((x : ℝ) / 1000) ((y : ℝ) / 1000) := fun x y => by
          rw [Nat.cast_min]; by_cases h : (x : ℝ) ≤ (y : ℝ)
          · rw [min_eq_left h, min_eq_left (by linarith)]
          · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
        rw [hmd]; exact le_min hq0 hq1
      obtain ⟨u, v, r1Groups, _, huv, _, hu_le, hv_ge, hleaf_chk⟩ :=
        checkIntervalCover_sound ht_chk (by simp; exact ht01_nn) ht01_le
      refine checkLeafCap_sound hs_runs hruns_pos (by simp) hwf_all hleaf_chk hu1 hC1 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK2_sound hs_runs hs_pos hruns_pos hK2_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        ha1b1 hb1_le1000 ha2b2 hb2_le2000 huv ha1_le hb1_ge ha2_le hb2_ge hu_le hv_ge
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k3 p0Boxes =>
      by_cases hK3 : (runs.length != 3) = true
      · simp [hK3] at hchk
      simp only [hK3, Bool.false_eq_true, ↓reduceIte] at hchk
      have hK3_eq : runs.length = 3 := by simp at hK3; exact hK3
      obtain ⟨_, _, hP2_sum, hP2_bd, _, _, _⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
      let g0 : Fin runs.length := ⟨0, by omega⟩
      let g1 : Fin runs.length := ⟨1, by omega⟩
      let g2 : Fin runs.length := ⟨2, by omega⟩
      have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
      have hg02 : g0 ≠ g2 := by simp [g0, g2, Fin.ext_iff]
      have hg12 : g1 ≠ g2 := by simp [g1, g2, Fin.ext_iff]
      have hsum3 : ∀ f : Fin runs.length → ℝ, ∑ g : Fin runs.length, f g = f g0 + f g1 + f g2 := fun f => by
        have huniv : (Finset.univ : Finset (Fin runs.length)) = {g0, g1, g2} := by
          ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases h0 : g.1 = 0; · left; exact Fin.ext h0
          · by_cases h1 : g.1 = 1; · right; left; exact Fin.ext h1
            · right; right; exact Fin.ext (by dsimp only [g2]; have := g.2; omega)
        rw [huniv, Finset.sum_insert (by simp [hg01, hg02]), Finset.sum_pair hg12]; ring
      set n0 := (runs.getD 0 (1, 1)).2; set n1 := (runs.getD 1 (1, 1)).2; set n2 := (runs.getD 2 (1, 1)).2
      have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
      have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
      have hn2_eq : (runs[2]'(by omega)).2 = n2 := by simp [n2, List.getD_eq_getElem?_getD, show 2 < runs.length by omega]
      set p2_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set p2_1 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set p2_2 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g2), ((u1 i) ^ 2 + (u2 i) ^ 2)
      have heq_g : ∀ (g : Fin runs.length),
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
        fun g => Finset.sum_congr rfl fun i _ => by simp [sq]
      have hp2_sum3 : p2_0 + p2_1 + p2_2 = 2 := by
        have := hP2_sum; dsimp only at this; rw [hsum3] at this; simp_rw [heq_g] at this; exact this
      have hb0_g := hP2_bd g0; dsimp only at hb0_g; rw [heq_g g0, hn0_eq] at hb0_g
      have hb1_g := hP2_bd g1; dsimp only at hb1_g; rw [heq_g g1, hn1_eq] at hb1_g
      have hb2_g := hP2_bd g2; dsimp only at hb2_g; rw [heq_g g2, hn2_eq] at hb2_g
      set p0HiG := min 2000 (1000 * n0)
      set p1HiG := min 2000 (1000 * n1)
      set p2HiG := min 2000 (1000 * n2)
      have hp0_hi : p2_0 ≤ (p0HiG : ℝ) / 1000 := by
        dsimp only [p0HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb0_g.2.2.2.1], by push_cast; linarith [hb0_g.2.2.2.2]⟩
      have hp1_hiG : p2_1 ≤ (p1HiG : ℝ) / 1000 := by
        dsimp only [p1HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb1_g.2.2.2.1], by push_cast; linarith [hb1_g.2.2.2.2]⟩
      have hp2_hiG : p2_2 ≤ (p2HiG : ℝ) / 1000 := by
        dsimp only [p2HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb2_g.2.2.2.1], by push_cast; linarith [hb2_g.2.2.2.2]⟩
      obtain ⟨a0, b0, p1Boxes, _, ha0b0, hb0_hi, ha0_le, hb0_ge, hp1_chk⟩ :=
        checkIntervalCover_sound hchk (by simp; exact hb0_g.2.2.1) hp0_hi
      have hb0_le2000 : b0 ≤ 2000 := le_trans hb0_hi (min_le_left _ _)
      have ha0_le2000 : a0 ≤ 2000 := le_trans ha0b0 hb0_le2000
      set lo1 := 2000 - b0 - p2HiG
      set hi1 := min p1HiG (2000 - a0)
      have hp1_lo : (lo1 : ℝ) / 1000 ≤ p2_1 := by
        dsimp only [lo1]
        by_cases hle : b0 + p2HiG ≤ 2000
        · have : 2000 - b0 - p2HiG = 2000 - (b0 + p2HiG) := by omega
          rw [this, Nat.cast_sub hle]; push_cast; linarith
        · have : 2000 - b0 - p2HiG = 0 := by omega
          rw [this]; simp; exact hb1_g.2.2.1
      have hp1_hi : p2_1 ≤ (hi1 : ℝ) / 1000 := by
        dsimp only [hi1]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        refine ⟨by linarith, ?_⟩
        rw [Nat.cast_sub ha0_le2000]; push_cast; linarith [hb2_g.2.2.1]
      have hlo1_le_hi1 : ¬ (hi1 < lo1) := by
        intro hlt
        have : (hi1 : ℝ) < (lo1 : ℝ) := by exact_mod_cast hlt
        linarith
      simp only [hlo1_le_hi1, ↓reduceIte] at hp1_chk
      obtain ⟨a1, b1, r1Groups, _, ha1b1, hb1_hi, ha1_le, hb1_ge, hr1_chk⟩ :=
        checkIntervalCover_sound hp1_chk hp1_lo hp1_hi
      have hb1_le_hi1 : b1 ≤ hi1 := hb1_hi
      have ha01_le2000 : a0 + a1 ≤ 2000 := by
        have : b1 ≤ 2000 - a0 := le_trans hb1_le_hi1 (min_le_right _ _)
        omega
      set a2 := 2000 - b0 - b1
      set b2 := min p2HiG (2000 - a0 - a1)
      have hp2_lo : (a2 : ℝ) / 1000 ≤ p2_2 := by
        dsimp only [a2]
        by_cases hle : b0 + b1 ≤ 2000
        · have : 2000 - b0 - b1 = 2000 - (b0 + b1) := by omega
          rw [this, Nat.cast_sub hle]; push_cast; linarith
        · have : 2000 - b0 - b1 = 0 := by omega
          rw [this]; simp; exact hb2_g.2.2.1
      have hp2_hi : p2_2 ≤ (b2 : ℝ) / 1000 := by
        dsimp only [b2]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        refine ⟨by linarith, ?_⟩
        have : 2000 - a0 - a1 = 2000 - (a0 + a1) := by omega
        rw [this, Nat.cast_sub ha01_le2000]; push_cast; linarith
      have ha2b2 : a2 ≤ b2 := by
        have : (a2 : ℝ) ≤ (b2 : ℝ) := by linarith
        exact_mod_cast this
      have hb2_not_lt : ¬ (b2 < a2) := by omega
      simp only [hb2_not_lt, ↓reduceIte] at hr1_chk
      refine checkLeafCap_sound hs_runs hruns_pos (by simp) hwf_all hr1_chk hu1 hC1 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK3_sound hs_runs hs_pos hruns_pos hK3_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        ha0b0 ha1b1 ha2b2 ha0_le hb0_ge ha1_le hb1_ge hp2_lo hp2_hi
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)

/-- `checkSliceList` soundness: any `0 ≤ lam2` is covered by some verified slice in `cert`. -/
lemma checkSliceList_sound {runs : List (ℕ × ℕ)} {j w T p c1 targetCap : ℕ} {sigs : List SigInfo}
    {cert : List L2SliceCert}
    (hchk : checkSliceList runs j w T p c1 targetCap sigs cert = true)
    {lam2 : ℝ} (hlam2_nn : 0 ≤ lam2) :
    ∃ sl ∈ cert, (sliceLo sl : ℝ) / 1000 ≤ lam2 ∧ (sliceHi sl ≠ 0 → lam2 ≤ (sliceHi sl : ℝ) / 1000) ∧
      checkL2Slice runs j w T p c1 targetCap sigs sl = true := by
  have hgo : ∀ (prev : L2SliceCert) (xs : List L2SliceCert),
      checkSliceList.go runs j w T p c1 targetCap sigs prev xs = true →
      (sliceLo prev : ℝ) / 1000 ≤ lam2 →
      ∃ sl ∈ prev :: xs, (sliceLo sl : ℝ) / 1000 ≤ lam2 ∧ (sliceHi sl ≠ 0 → lam2 ≤ (sliceHi sl : ℝ) / 1000) ∧
        checkL2Slice runs j w T p c1 targetCap sigs sl = true := by
    intro prev xs
    induction xs generalizing prev with
    | nil =>
      intro h hlo
      unfold checkSliceList.go at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨prev, by simp, hlo, fun hne => absurd h.1 hne, h.2⟩
    | cons nxt rest ih =>
      intro h hlo
      unfold checkSliceList.go at h
      by_cases hbad : ((sliceHi prev == 0) || (sliceHi prev < sliceLo nxt)) = true
      · simp [hbad] at h
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      have hgood : sliceHi prev ≠ 0 ∧ sliceLo nxt ≤ sliceHi prev := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad; omega
      by_cases hcur : checkL2Slice runs j w T p c1 targetCap sigs prev = true
      · simp only [hcur, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hle : lam2 ≤ (sliceHi prev : ℝ) / 1000
        · exact ⟨prev, by simp, hlo, fun _ => hle, hcur⟩
        · have hnxt_lo : (sliceLo nxt : ℝ) / 1000 ≤ lam2 := by
            have : (sliceLo nxt : ℝ) ≤ (sliceHi prev : ℝ) := by exact_mod_cast hgood.2
            linarith
          obtain ⟨sl, hsl, h1, h2, h3⟩ := ih nxt h hnxt_lo
          exact ⟨sl, List.mem_cons_of_mem prev hsl, h1, h2, h3⟩
      · have hcurf : checkL2Slice runs j w T p c1 targetCap sigs prev = false := Bool.eq_false_iff.mpr hcur
        simp [hcurf] at h
  cases cert with
  | nil => simp [checkSliceList] at hchk
  | cons sl rest =>
    unfold checkSliceList at hchk
    by_cases h0 : (sliceLo sl != 0) = true
    · simp [h0] at hchk
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
    have hlo0 : sliceLo sl = 0 := by simp at h0; exact h0
    exact hgo sl rest hchk (by rw [hlo0]; simp; exact hlam2_nn)

/-- **Master V3 Certificate Soundness (`checkV3Cert_sound`):**
For any `j ≥ 4`, positive weights `sFn : Fin j → ℕ`, symmetric positive-definite unit-diagonal
Gram matrix `M : Matrix (Fin j) (Fin j) ℝ` with `det M ≥ T / p`, and any set `C` of odd-parity
vectors `c : Fin j → ℤ` satisfying the quadratic energy bound `yᵀ M y ≤ w` (for `y_i = √s_i c_i`),
the `L`-energy bound `L * ∑ s_i c_i^2 ≤ 1000 * w`, the coordinate bound `c_i^2 * T * s_i ≤ w * p`,
and `c ≠ 0` on `|supp(c)| = 1` with `c1 ≤ targetCap`:
if `checkV3Cert (List.ofFn sFn) L w T p targetCap cert = true`, then `C.card ≤ targetCap`! -/
theorem checkV3Cert_sound {j L w T p targetCap : ℕ}
    (hp_pos : 0 < p) (hL_pos : 0 < L)
    {sFn : Fin j → ℕ} (hs_pos : ∀ i : Fin j, 0 < sFn i)
    {cert : V3Cert} (hchk : checkV3Cert (List.ofFn sFn) L w T p targetCap cert = true)
    {M : Matrix (Fin j) (Fin j) ℝ}
    (hM : M.PosDef)
    (hdiag : ∀ i : Fin j, M i i = 1)
    (hdet : (T : ℝ) / (p : ℝ) ≤ M.det)
    {C : Finset (Fin j → ℤ)}
    (hC_odd : ∀ c ∈ C, (∑ i : Fin j, (c i).natAbs) % 2 = 1)
    (hC_quad : ∀ c ∈ C, ∑ i : Fin j, ∑ k : Fin j,
      (Real.sqrt (sFn i) * (c i : ℝ)) * M i k * (Real.sqrt (sFn k) * (c k : ℝ)) ≤ (w : ℝ))
    (hC_L : ∀ c ∈ C, L * (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) ≤ 1000 * w)
    (hC_coord : ∀ c ∈ C, ∀ i : Fin j, (c i).natAbs ^ 2 * T * sFn i ≤ w * p)
    (hC_fisch : ∀ c ∈ C,
      (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 ∨
      fischerSupportOk (Finset.univ.filter fun i : Fin j => c i ≠ 0).card w
        (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) T p = true) :
    C.card ≤ targetCap := by
  classical
  unfold checkV3Cert at hchk
  have hlen : (List.ofFn sFn).length = j := List.length_ofFn
  rw [hlen] at hchk
  by_cases hj4 : j < 4
  · simp [hj4] at hchk
  simp only [hj4, ↓reduceIte] at hchk
  have hj4_ge : 4 ≤ j := by omega
  set runs := groupRuns (List.ofFn sFn)
  obtain ⟨hruns_n_pos, hruns_fm, hruns_sum⟩ := groupRuns_spec (List.ofFn sFn)
  rw [hlen] at hruns_sum
  have hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g := hruns_fm.symm
  have hruns_pos : ∀ q ∈ runs, 0 < q.1 ∧ 0 < q.2 := by
    intro q hq
    refine ⟨?_, hruns_n_pos q hq⟩
    have hmem_fm : q.1 ∈ runs.flatMap fun p => List.replicate p.2 p.1 :=
      List.mem_flatMap.mpr ⟨q, hq, List.mem_replicate.mpr ⟨ne_of_gt (hruns_n_pos q hq), rfl⟩⟩
    rw [hruns_fm, List.mem_ofFn] at hmem_fm
    obtain ⟨i, hi⟩ := hmem_fm; rw [← hi]; exact hs_pos i
  have hspec := enumSigs_spec hs_runs hruns_pos hL_pos C fun c hc =>
    ⟨hC_odd c hc, hC_L c hc, hC_coord c hc, hC_fisch c hc⟩
  rcases henum_eq : enumSigs runs L w T p with ⟨c1, sigs⟩
  rw [henum_eq] at hspec hchk
  obtain ⟨hwf_all, hC1_le, hC_cov⟩ := hspec
  dsimp only at hchk
  by_cases hc1_gt : targetCap < c1
  · simp [hc1_gt] at hchk
  simp only [hc1_gt, ↓reduceIte] at hchk
  by_cases hsig_emp : sigs.isEmpty = true
  · have hnil : sigs = [] := List.isEmpty_iff.mp hsig_emp
    have hsub1 : C ⊆ C.filter fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 := by
      intro c hc
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      by_contra hne1
      obtain ⟨b, hb, _⟩ := hC_cov c hc hne1
      rw [hnil] at hb; simp at hb
    exact le_trans (Finset.card_le_card hsub1) (le_trans hC1_le (by omega))
  simp only [hsig_emp, Bool.false_eq_true, ↓reduceIte] at hchk
  -- Apply `spectral_cone_rank2_ineq` to `M`!
  have htr_M : M.trace = (j : ℝ) := by
    rw [Matrix.trace]; simp [Matrix.diag, hdiag]
  obtain ⟨lam1, lam2, lam3, μ, u1, u2, hlam1_pos, hlam12, hlam23, hμ_ge, hu1, hu2, hu12, htr, hdet_eq, hcone1, hcone2⟩ :=
    spectral_cone_rank2_ineq (by omega : 3 ≤ j) hM htr_M
  have hdet_spec : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m := by
    rw [hdet_eq]; exact hdet
  obtain ⟨sl, _, hlo_sl, hhi_sl, hsl_chk⟩ := checkSliceList_sound hchk (le_trans (le_of_lt hlam1_pos) hlam12)
  refine checkL2Slice_sound hj4_ge hp_pos hs_runs hs_pos hruns_pos hwf_all hsl_chk
    hlam1_pos hlam12 hlam23 hμ_ge htr hdet_spec hlo_sl hhi_sl hu1 hu2 hu12 hC1_le hC_cov ?_ ?_
  · intro c hc
    let y : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c i : ℝ)
    have h1 := hcone1 y
    have h2 := hC_quad c hc
    have hysq : ∑ i : Fin j, (y i) ^ 2 = ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy1 : ∑ i : Fin j, u1 i * y i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [hysq, hy1] at h1; linarith
  · intro c hc
    let y : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c i : ℝ)
    have h1 := hcone2 y
    have h2 := hC_quad c hc
    have hysq : ∑ i : Fin j, (y i) ^ 2 = ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy1 : ∑ i : Fin j, u1 i * y i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    have hy2 : ∑ i : Fin j, u2 i * y i = ∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [hysq, hy1, hy2] at h1; linarith

end V3CertSoundnessPart4

/-! ## §8. Profile-Level `V3` Verifier (`checkProfileSCConeV2Ultra`), Ultra-to-Spec & Soundness -/

section ProfileV3Verifier

open LonelyRunner.RelationCapsSpecCone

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


/-- Look up the list of `(w, cap, cert)` certificates for a sorted weight profile `s`. -/
def lookupV3Certs : ProfileV3Certs → List ℕ → Option (List (ℕ × ℕ × V3Cert))
  | [], _ => none
  | (s0, wcs) :: rest, s => if s0 == s then some wcs else lookupV3Certs rest s

/-- Look up the `V3`-certified odd-relation cap for weight `w` inside `wCerts`. -/
def lookupV3Cap : List (ℕ × ℕ × V3Cert) → ℕ → Option ℕ
  | [], _ => none
  | (w0, cap, _) :: rest, w => if w0 == w then some cap else lookupV3Cap rest w

/-- Verify every `(w, cap, cert)` entry in `wCerts` via the pure-`ℕ` `checkV3Cert` checker. -/
def checkWCerts (s : List ℕ) (T p : ℕ) (wCerts : List (ℕ × ℕ × V3Cert)) : Bool :=
  wCerts.all fun (w, cap, cert) =>
    let jw := (s.filter (· ≤ w)).length
    let L := r6EigL jw p T
    decide (0 < L) && checkV3Cert (s.take jw) L w T p cap cert

/-- Lazy Theorem 3C + Spectral-Cone v2 (`V3`) Abel check with precomputed `mkOddPrecompUltra`:
uses `min cu cap` whenever `w` is certified in `wCerts`, and `min cu (countOddSpecCone ...)` otherwise. -/
def abelLazyV2Ultra (sFull : List ℕ) (T p rhs : ℕ) (wCerts : List (ℕ × ℕ × V3Cert)) :
    List (ℕ × List ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, abelAcc, _, _ => decide (abelAcc ≤ rhs)
  | (w, caps, coeff) :: rest, sRem, juPrev, supAcc, abelAcc, lastJu, lastL =>
    let (cnt, sNext) := peelLe w sRem 0
    let ju := juPrev + cnt
    if ju == 0 then
      abelLazyV2Ultra sFull T p rhs wCerts rest sNext 0 supAcc abelAcc lastJu lastL
    else
      let supAcc' := supAcc + caps.getD ju 0
      let cu := min (2 ^ ju) supAcc'
      let accWithCu := abelAcc + cu * coeff
      if abelPureKUltra rhs rest sNext ju supAcc' accWithCu then true
      else
        let L := if ju == lastJu then lastL else r6EigL ju p T
        let mw :=
          if L == 0 then cu
          else
            match lookupV3Cap wCerts w with
            | some cap => min cu cap
            | none => min cu (countOddSpecCone (sFull.take ju) L w T p)
        let abelAcc' := abelAcc + mw * coeff
        if rhs < abelAcc' then false
        else abelLazyV2Ultra sFull T p rhs wCerts rest sNext ju supAcc' abelAcc' ju L

/-- Sequence-level ultra verifier: fast path delegates to `checkSeqProfileSCConeUltra`,
falling back to `V3` certificates in `certs` ONLY for profiles surviving `V0`. -/
def checkSeqProfileSCConeV2Ultra (a T dNum dDen rhs p : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (certs : ProfileV3Certs) (s : List ℕ) : Bool :=
  if checkSeqProfileSCConeUltra a T dNum dDen rhs p pre s then true
  else if 4 * T < p then false
  else
    match lookupV3Certs certs s with
    | none => false
    | some wCerts =>
      checkWCerts s T p wCerts &&
      abelLazyV2Ultra s T p rhs wCerts pre s 0 0 0 0 0

def checkProfileSCConeV2AuxUltra (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (certs : ProfileV3Certs) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV2Ultra a T dNum dDen rhs prodSf pre certs acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && abelPureKUltra rhs pre (List.replicate (rem + 1) 3 ++ acc) 0 0 0 then true
    else
      dfsGoUltra
        (fun w => checkProfileSCConeV2AuxUltra r a T dNum dDen rhs pre certs rem w (sumSf + w) (prodSf * w) (w :: acc))
        rem a T sumSf prodSf ((maxW - 1) / 2) maxW

/-- Ultra-fast kernel-verified Spectral-Cone v2 (`V3`) profile verifier for `(r, a, T, dNum, dDen, certs)`. -/
def checkProfileSCConeV2Ultra (r a T dNum dDen : ℕ) (certs : ProfileV3Certs) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecompUltra r a nOdd dNum dDen
  checkProfileSCConeV2AuxUltra r a T dNum dDen rhs pre certs r nOdd 0 1 []

/-- Specification-level sequence verifier (clean target for `checkProfileSCConeV2_of_ultra`). -/
def checkSeqProfileSCConeV2 (a T dNum dDen : ℕ) (certs : ProfileV3Certs) (s : List ℕ) : Bool :=
  if checkSeqProfileSCCone a T dNum dDen s then true
  else
    let p := s.foldl (· * ·) 1
    if p ≤ T || 4 * T < p then false
    else
      match lookupV3Certs certs s with
      | none => false
      | some wCerts =>
        if !checkWCerts s T p wCerts then false
        else
          let nOdd := if a % 2 == 1 then a else a - 1
          let r := s.length
          let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
          let MdV2 : ℕ → ℕ := fun w =>
            let jw := (s.filter (· ≤ w)).length
            let cu := cumKBound a s w
            if jw == 0 then 0
            else
              let L := Ls.getD jw 0
              if L == 0 then cu
              else
                match lookupV3Cap wCerts w with
                | some cap => min cu cap
                | none => min cu (countOddSpecCone (s.take jw) L w T p)
          decide (r6AbelSum nOdd dNum dDen MdV2 ≤ dNum * 2 ^ nOdd)

def checkProfileSCConeV2Aux (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3Certs) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV2 a T dNum dDen certs acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let ws := (List.range ((maxW - 1) / 2)).map (fun i => maxW - 2 * i)
      ws.all fun w =>
        checkProfileSCConeV2Aux r a T dNum dDen nOdd certs rem w (sumSf + w) (prodSf * w) (w :: acc)

def checkProfileSCConeV2 (r a T dNum dDen : ℕ) (certs : ProfileV3Certs) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  checkProfileSCConeV2Aux r a T dNum dDen nOdd certs r nOdd 0 1 []


/-! ### Ultra-to-Spec Equivalence (`checkProfileSCConeV2_of_ultra`) -/

private lemma checkProfileSCConeV2Aux_true_of_pureK_le (r a T dNum dDen nOdd : ℕ)
    (certs : ProfileV3Certs)
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1) :
    ∀ rem maxW sumSf prodSf acc,
      r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ acc)) ≤ dNum * 2 ^ nOdd →
      checkProfileSCConeV2Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCConeV2Aux
    by_cases hskip : (sumSf < a || prodSf ≤ T) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
      · simp only [hodd, ↓reduceIte]
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        unfold checkSeqProfileSCConeV2
        have hsc : checkSeqProfileSCCone a T dNum dDen acc = true := by
          unfold checkSeqProfileSCCone
          simp only [List.replicate_zero, List.nil_append] at hpure
          dsimp only; rw [← hnOdd]
          by_cases hpT : acc.foldl (· * ·) 1 ≤ T <;> simp [hpT, hpure]
        simp [hsc]
  | succ rem ih =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCConeV2Aux
    by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · simp [hpr]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
      have hw3 : 3 ≤ maxW - 2 * i := by omega
      refine ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) ?_
      exact le_trans (r6AbelSum_mono_sc (cumKBound_mono_filter_sc a (filter_append_replicate_three_sc _ hw3 acc))) hpure

private lemma checkProfileSCConeV2Aux_true_of_pruned {r a T dNum dDen nOdd rem w sumSf prodSf : ℕ}
    {certs : ProfileV3Certs} {acc : List ℕ}
    (hpr : prodSf * w ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * w < a) :
    checkProfileSCConeV2Aux r a T dNum dDen nOdd certs rem w (sumSf + w) (prodSf * w) (w :: acc) = true := by
  cases rem with
  | zero =>
    unfold checkProfileSCConeV2Aux
    rcases hpr with h1 | h2
    · have h1' : prodSf * w ≤ T := by simpa using h1
      simp [h1']
    · have h2' : sumSf + w < a := by omega
      simp [h2']
  | succ rem' =>
    unfold checkProfileSCConeV2Aux
    have hpow : prodSf * w * w ^ (rem' + 1) = prodSf * w ^ (rem' + 1 + 1) := by ring
    have hsum : sumSf + w + (rem' + 1) * w = sumSf + (rem' + 1 + 1) * w := by ring
    rw [hpow, hsum]
    rcases hpr with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma abelLazyV2Ultra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ}
    {wCerts : List (ℕ × ℕ × V3Cert)}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyV2Ultra s T p rhs wCerts (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else
          match lookupV3Cap wCerts w with
          | some cap => min cu cap
          | none => min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let MdV2 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else
        match lookupV3Cap wCerts w with
        | some cap => min cu cap
        | none => min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd_le_cum : ∀ w, MdV2 w ≤ cumKBound a s w := fun w => by
    dsimp only [MdV2]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · cases lookupV3Cap wCerts w <;> exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyV2Ultra s T p rhs wCerts ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        MdV2 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyV2Ultra, decide_eq_true_eq] at hret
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
      rw [hdropP] at hret; unfold abelLazyV2Ultra at hret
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
        have hMd0 : MdV2 (2 * k + 3) = 0 := by dsimp only [MdV2]; simp [hju0]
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
              MdV2 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd_le_cum _)) ihxs
          have hhd_le : MdV2 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd_le_cum _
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
            else
              match lookupV3Cap wCerts (2 * k + 3) with
              | some cap => min cu cap
              | none => min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_eq_mw : MdV2 (2 * k + 3) = mw := by
            dsimp only [MdV2, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else match lookupV3Cap wCerts (2 * k + 3) with
                | some cap => min (cumKBound a s (2 * k + 3)) cap
                | none => min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) = _
            rw [hLs_get, hcum_eq]
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            dsimp only at hstep ⊢; rw [hMd_eq_mw]; omega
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

private lemma checkSeqProfileSCCone_of_ultra {r a T dNum dDen nOdd prodSf : ℕ} {acc : List ℕ}
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1)
    (hacc_len : acc.length = r) (hprod : prodSf = acc.prod)
    (hsort : acc.Pairwise (· ≤ ·)) (h3 : ∀ x ∈ acc, 3 ≤ x)
    (hu : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf (mkOddPrecompUltra r a nOdd dNum dDen) acc = true) :
    checkSeqProfileSCCone a T dNum dDen acc = true := by
  unfold checkSeqProfileSCConeUltra at hu; unfold checkSeqProfileSCCone
  have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
  dsimp only at hu ⊢; rw [hfp, ← hnOdd]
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

theorem checkProfileSCConeV2_of_ultra {r a T dNum dDen : ℕ} {certs : ProfileV3Certs}
    (h : checkProfileSCConeV2Ultra r a T dNum dDen certs = true) :
    checkProfileSCConeV2 r a T dNum dDen certs = true := by
  unfold checkProfileSCConeV2Ultra at h; unfold checkProfileSCConeV2
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      rem + acc.length = r →
      prodSf = acc.prod →
      acc.Pairwise (· ≤ ·) →
      (∀ x ∈ acc, maxW ≤ x) →
      (∀ x ∈ acc, 3 ≤ x) →
      checkProfileSCConeV2AuxUltra r a T dNum dDen (dNum * 2 ^ nOdd)
        (mkOddPrecompUltra r a nOdd dNum dDen) certs rem maxW sumSf prodSf acc = true →
      checkProfileSCConeV2Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true := by
    intro rem; induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hlen hprod hsort _ h3 hu
      unfold checkProfileSCConeV2AuxUltra at hu; unfold checkProfileSCConeV2Aux
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          unfold checkSeqProfileSCConeV2Ultra at hu; unfold checkSeqProfileSCConeV2
          have hacc_len : acc.length = r := by omega
          by_cases hsc : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf
              (mkOddPrecompUltra r a nOdd dNum dDen) acc = true
          · have hsc' := checkSeqProfileSCCone_of_ultra rfl hacc_len hprod hsort h3 hsc
            simp [hsc']
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hu
            by_cases hsc2 : checkSeqProfileSCCone a T dNum dDen acc = true
            · simp [hsc2]
            · simp only [hsc2, Bool.false_eq_true, ↓reduceIte]
              have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
              rw [hfp]
              have hnot_pT : ¬ prodSf ≤ T := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
              by_cases h4T : 4 * T < prodSf
              · simp [h4T] at hu
              · have hcondF : (decide (prodSf ≤ T) || decide (4 * T < prodSf)) = false := by
                  simp [hnot_pT, h4T]
                simp only [h4T, ↓reduceIte] at hu
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
                cases hlu : lookupV3Certs certs acc with
                | none => rw [hlu] at hu; simp at hu
                | some wCerts =>
                  rw [hlu] at hu
                  simp only [Bool.and_eq_true] at hu
                  obtain ⟨hwc, hab⟩ := hu
                  simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                  have hab' := abelLazyV2Ultra_sound hacc_len hsort h3 hab
                  simpa only [nOdd, hacc_len] using hab'
    | succ rem ih =>
      intro maxW sumSf prodSf acc hlen hprod hsort hmax h3 hu
      unfold checkProfileSCConeV2AuxUltra at hu; unfold checkProfileSCConeV2Aux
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
          have hres := checkProfileSCConeV2Aux_true_of_pureK_le r a T dNum dDen nOdd certs rfl (rem + 1) maxW sumSf prodSf acc hpk'
          unfold checkProfileSCConeV2Aux at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
          rw [List.all_eq_true]
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
          rcases dfsGoUltra_spec _ rem a T sumSf prodSf ((maxW - 1) / 2) maxW hu i hi_lt with hpr_i | hstep_i
          · exact checkProfileSCConeV2Aux_true_of_pruned hpr_i
          · set w0 := maxW - 2 * i
            have hw3 : 3 ≤ w0 := by omega
            have hw_le_max : w0 ≤ maxW := Nat.sub_le _ _
            refine ih w0 (sumSf + w0) (prodSf * w0) (w0 :: acc) (by simp; omega)
              (by rw [List.prod_cons, hprod, mul_comm])
              (List.pairwise_cons.mpr ⟨fun y hy => le_trans hw_le_max (hmax y hy), hsort⟩)
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans hw_le_max (hmax y hy'))
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hw3; exact h3 y hy')
              hstep_i
  exact haux r nOdd 0 1 [] (by simp) rfl List.Pairwise.nil (by simp) (by simp) h

/-! ### Normalized Gram Matrix Bridge & Master Profile Soundness (`rankR_profile_det_le_of_checkConeV2`) -/

private lemma checkProfileSCConeV2Aux_spec (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3Certs) :
    ∀ (rem maxW sumSf prodSf : ℕ) (acc : List ℕ),
      Odd maxW →
      checkProfileSCConeV2Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true →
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
        checkSeqProfileSCConeV2 a T dNum dDen certs (pre ++ acc) = true := by
  intro rem
  induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pre hpre_len _ _ _ hsum hprod ha hT hno2
    cases pre with
    | nil =>
      unfold checkProfileSCConeV2Aux at hchk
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
    unfold checkProfileSCConeV2Aux at hchk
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
    simp only [hnot_prune, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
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
    have hw_mem : w_last ∈ ((List.range ((maxW - 1) / 2)).map fun i => maxW - 2 * i) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, hw_eq.symm⟩
    have hchk_rec := hchk w_last hw_mem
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

private lemma lookupV3Cap_mem {wCerts : List (ℕ × ℕ × V3Cert)} {w cap : ℕ}
    (h : lookupV3Cap wCerts w = some cap) :
    ∃ cert : V3Cert, (w, cap, cert) ∈ wCerts := by
  induction wCerts with
  | nil => simp [lookupV3Cap] at h
  | cons entry rest ih =>
    rcases entry with ⟨w0, cap0, cert0⟩
    unfold lookupV3Cap at h
    by_cases heq : (w0 == w) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hw : w0 = w := beq_iff_eq.mp heq
      subst hw; subst h; exact ⟨cert0, List.mem_cons_self⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨cert, hmem⟩ := ih h
      exact ⟨cert, List.mem_cons_of_mem _ hmem⟩

private lemma normGram_posDef_det_quad {jw a : ℕ}
    (hjf : Fin jw → Fin a → ℤ) (s' : Fin jw → ℕ)
    (hs'_pos : ∀ k : Fin jw, 0 < s' k)
    (hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ))
    (hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k))) :
    let e : Fin jw → Fin a → ℝ := fun k t => vecR (hjf k) t / Real.sqrt (s' k : ℝ)
    let M : Matrix (Fin jw) (Fin jw) ℝ := gramMat e
    M.PosDef ∧
    (∀ i : Fin jw, M i i = 1) ∧
    M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) ∧
    (∀ c : Fin jw → ℤ,
      ∑ i : Fin jw, ∑ k : Fin jw,
        (Real.sqrt (s' i : ℝ) * (c i : ℝ)) * M i k * (Real.sqrt (s' k : ℝ) * (c k : ℝ)) =
      normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k))) := by
  intro e M
  have hsqrt_pos : ∀ k : Fin jw, 0 < Real.sqrt (s' k : ℝ) := fun k =>
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hs'_pos k))
  have hsqrt_ne : ∀ k : Fin jw, Real.sqrt (s' k : ℝ) ≠ 0 := fun k => ne_of_gt (hsqrt_pos k)
  have hM_symm : M.IsHermitian := by
    ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, M, gramMat, Matrix.of_apply, dotVec]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hM_quad : ∀ y : Fin jw → ℝ,
      ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k = normSq (∑ i : Fin jw, y i • e i) := fun y => by
    unfold normSq dotVec
    have hL : ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k =
        ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := by
      calc ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k
          = ∑ i : Fin jw, ∑ k : Fin jw, ∑ t : Fin a, (y i * e i t) * (y k * e k t) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [M, gramMat, Matrix.of_apply, dotVec, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ i : Fin jw, ∑ t : Fin a, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun y hy => ?_⟩
    have hdp : star y ⬝ᵥ M.mulVec y = ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdp, hM_quad y]
    have hcomb_ne : (∑ i : Fin jw, y i • e i) ≠ 0 := by
      intro h0
      have hcomb2 : ∑ i : Fin jw, (y i / Real.sqrt (s' i : ℝ)) • vecR (hjf i) = 0 := by
        rw [← h0]; funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hall0 := Fintype.linearIndependent_iff.mp hjf_liR (fun i => y i / Real.sqrt (s' i : ℝ)) hcomb2
      apply hy; funext i
      have hi0 := hall0 i
      exact (div_eq_zero_iff.mp hi0).resolve_right (hsqrt_ne i)
    have hex : ∃ t : Fin a, (∑ i : Fin jw, y i • e i) t ≠ 0 := by
      by_contra hall; push Not at hall; exact hcomb_ne (funext hall)
    obtain ⟨t0, ht0⟩ := hex
    unfold normSq dotVec
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ (∑ i : Fin jw, y i • e i) t * (∑ i : Fin jw, y i • e i) t :=
      fun _ _ => mul_self_nonneg _
    have hpos0 : 0 < (∑ i : Fin jw, y i • e i) t0 * (∑ i : Fin jw, y i • e i) t0 :=
      mul_self_pos.mpr ht0
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn (Finset.mem_univ t0))
  have hM_diag : ∀ i : Fin jw, M i i = 1 := fun i => by
    have h1 : M i i = normSq (vecR (hjf i)) / (s' i : ℝ) := by
      simp only [M, gramMat, Matrix.of_apply, dotVec, e, normSq]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp [hsqrt_ne i]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_right₀ _ (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
    rw [h1, hnorm_hjf i, div_self (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
  have hM_det : M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
    let D : Matrix (Fin jw) (Fin jw) ℝ := Matrix.diagonal fun k => (Real.sqrt (s' k : ℝ))⁻¹
    have hfact : M = D * gramMat (fun k => vecR (hjf k)) * D := by
      ext i k
      simp only [M, D, gramMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dotVec, e,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_sq : (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) =
        (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (gramMat (fun k => vecR (hjf k))).det *
            (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)
        = (gramMat (fun k => vecR (hjf k))).det *
            ((∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)) := by ring
      _ = (gramMat (fun k => vecR (hjf k))).det * (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by rw [hprod_sq]
      _ = _ := by rw [div_eq_mul_inv]
  refine ⟨hM_pd, hM_diag, hM_det, fun c => ?_⟩
  rw [hM_quad]
  congr 1; funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hsqrt_ne k]

/-- **Complete Soundness of `checkProfileSCConeV2` (`rankR_profile_det_le_of_checkConeV2`):**
Drop-in Spectral-Cone v2 (`V3`) upgrade of `RelationCapsSpecCone.rankR_profile_det_le_of_checkCone`. -/
theorem rankR_profile_det_le_of_checkConeV2 {a r T dNum dDen : ℕ} {certs : ProfileV3Certs}
    (hr1 : 1 ≤ r) (hra : r + 1 ≤ a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hchk : checkProfileSCConeV2 r a T dNum dDen certs = true)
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
  have hchk_seq : checkSeqProfileSCConeV2 a T dNum dDen certs s = true := by
    unfold checkProfileSCConeV2 at hchk
    have hspec := checkProfileSCConeV2Aux_spec r a T dNum dDen nOdd certs r nOdd 0 1 [] hnOdd_odd hchk s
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
  have hfold_p : s.foldl (· * ·) 1 = p := by rw [foldl_mul_eq_prod_sc, hs_prod_eq]
  have hp_not_le : ¬ p ≤ T := by omega
  have hlen_s : s.length = r := List.length_ofFn
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  -- Unify `V0` (`checkSeqProfileSCCone`) and `V3` (`wCerts`): both produce `p ≤ 4 * T` + valid `wCerts` + Abel sum `≤ dNum * 2 ^ nOdd`!
  have hunified : ∃ wCerts : List (ℕ × ℕ × V3Cert),
      p ≤ 4 * T ∧ checkWCerts s T p wCerts = true ∧
      r6AbelSum nOdd dNum dDen (fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound a s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else
            match lookupV3Cap wCerts w with
            | some cap => min cu cap
            | none => min cu (countOddSpecCone (s.take jw) L w T p)) ≤ dNum * 2 ^ nOdd := by
    unfold checkSeqProfileSCConeV2 at hchk_seq
    by_cases hsc : checkSeqProfileSCCone a T dNum dDen s = true
    · unfold checkSeqProfileSCCone at hsc
      rw [hfold_p] at hsc
      simp only [hp_not_le, ↓reduceIte] at hsc
      change (if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd then true
        else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
        else _) = true at hsc
      by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
      · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
          (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
        linarith
      simp only [hcum, ↓reduceIte] at hsc
      by_cases hrr : checkSeqRR_20 a T dNum dDen s = true
      · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
          hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hno_det_full hrr
        linarith
      by_cases h4T : 4 * T < p
      · simp [h4T, hrr] at hsc
      simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hsc
      refine ⟨[], by omega, by simp [checkWCerts], ?_⟩
      simpa only [lookupV3Cap, nOdd, Ls, hlen_s] using hsc
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hchk_seq
      rw [hfold_p] at hchk_seq
      by_cases h4T : 4 * T < p
      · simp [h4T] at hchk_seq
      have hcondF : (decide (p ≤ T) || decide (4 * T < p)) = false := by simp [hp_not_le, h4T]
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hchk_seq
      cases hlu : lookupV3Certs certs s with
      | none => rw [hlu] at hchk_seq; simp at hchk_seq
      | some wCerts =>
        rw [hlu] at hchk_seq
        by_cases hwc : checkWCerts s T p wCerts = true
        · simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk_seq
          refine ⟨wCerts, by omega, hwc, ?_⟩
          simpa only [nOdd, Ls, hlen_s] using hchk_seq
        · have hwcf : checkWCerts s T p wCerts = false := Bool.eq_false_iff.mpr hwc
          simp [hwcf] at hchk_seq
  obtain ⟨wCerts, hp_le_4T, hwc_ok, hchk_abel⟩ := hunified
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
  let MdV2 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else
        match lookupV3Cap wCerts w with
        | some cap => min cu cap
        | none => min cu (countOddSpecCone (s.take jw) L w T p)
  have hcap_d1 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ MdV2 w := fun w hw_odd hw3 hw_le => by
    have hcu := hcap_cum w hw_odd hw3 hw_le
    dsimp only [MdV2]
    set jw := ((List.ofFn sFn).filter (· ≤ w)).length with hjw_def
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
    have hjw_s : (s.filter (· ≤ w)).length = jw := rfl
    change (K.filter fun x => l1Weight x ≤ w).card ≤
      if (s.filter (· ≤ w)).length == 0 then 0 else
      let L := Ls.getD (s.filter (· ≤ w)).length 0
      if L == 0 then cumKBound a s w
      else
        match lookupV3Cap wCerts w with
        | some cap => min (cumKBound a s w) cap
        | none => min (cumKBound a s w) (countOddSpecCone (s.take (s.filter (· ≤ w)).length) L w T p)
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
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_ok : r6EigOk jw p T L = true := by rw [hgetL_eq]; exact r6EigL_ok (by omega) p T
    let hjf : Fin jw → Fin a → ℤ := fun k => h ⟨k.1, by have := k.2; omega⟩
    let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have := k.2; omega⟩
    have htake_eq : s.take jw = List.ofFn s' := by
      apply List.ext_getElem (by simp [s, s', hjw_le])
      intro i hi1 hi2; simp only [s, s', List.getElem_take, List.getElem_ofFn]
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
    have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
    have hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k)) :=
      hh_liR.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hs'_mono : ∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2 := fun k1 k2 hk =>
      hh_mono ⟨k1.1, by omega⟩ ⟨k2.1, by omega⟩ (Fin.mk_le_mk.mpr hk)
    have hCset_props : ∀ c ∈ Cset,
        (∑ k : Fin jw, (c k).natAbs) % 2 = 1 ∧
        L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w ∧
        (∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p) ∧
        normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ) := by
      intro c hc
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
    -- Dispatch `lookupV3Cap wCerts w`:
    cases hcap_opt : lookupV3Cap wCerts w with
    | none =>
      refine le_min hcu ?_
      rw [htake_eq, hcard_eq]
      exact countOddSpecCone_ge_card (by omega) hjf s' hs'_pos hs'_mono hnorm_hjf hjf_liR
        hL_pos (by omega) hp_posN hratio Cset hCset_props
    | some cap =>
      refine le_min hcu ?_
      rw [hcard_eq]
      obtain ⟨cert, hcert_mem⟩ := lookupV3Cap_mem hcap_opt
      have hwc_entry := List.all_eq_true.mp hwc_ok (w, cap, cert) hcert_mem
      dsimp only at hwc_entry
      rw [hjw_s, ← hgetL_eq, htake_eq] at hwc_entry
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc_entry
      obtain ⟨hM_pd, hM_diag, hM_det, hM_quad⟩ := normGram_posDef_det_quad hjf s' hs'_pos hnorm_hjf hjf_liR
      refine checkV3Cert_sound hp_posN hL_pos hs'_pos hwc_entry.2 hM_pd hM_diag (by rw [hM_det]; exact hratio)
        (fun c hc => (hCset_props c hc).1)
        (fun c hc => by rw [hM_quad c]; exact (hCset_props c hc).2.2.2)
        (fun c hc => (hCset_props c hc).2.1)
        (fun c hc => (hCset_props c hc).2.2.1)
        (fun c hc => Or.inr (fischerSupportOk_sound (fun k => vecR (hjf k)) s' hs'_pos hnorm_hjf
          hp_posN (by omega) hratio c (hCset_props c hc).2.2.2))
  have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
    (fun x hx => hO_wt x (hK_sub hx)) MdV2 hcap_d1 hchk_abel
  linarith

end ProfileV3Verifier


/-! ## §9. Kernel-Verified `scCapConeV2_{17..20}` Tables, Dominance & Drop-In Soundness Theorems -/

section VerifiedTablesV2

/-- Kernel-verified Spectral-Cone v2 (`V3`) Gram-determinant caps (`n = 17`, `k = 18`, `r = 4..11`, `a = r+1..17`),
computed at `rieszDelta 17 >= 7581/1000`. -/
def scCapConeV2_17 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 214), (8, 214), (9, 214), (10, 214), (11, 214), (12, 214), (13, 214), (14, 214), (15, 214), (16, 214), (17, 214)]
  | 5 => lookupCap a [(6, 1125), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2552), (12, 2552), (13, 2777), (14, 2777), (15, 3204), (16, 3204), (17, 3631)]
  | 6 => lookupCap a [(7, 10706), (8, 12374), (9, 21722), (10, 26874), (11, 26874), (12, 28769), (13, 33167), (14, 39197), (15, 41643), (16, 48050), (17, 54456)]
  | 7 => lookupCap a [(8, 104914), (9, 195497), (10, 301274), (11, 339857), (12, 503474), (13, 503474), (14, 509553), (15, 587945), (16, 720741), (17, 816840)]
  | 8 => lookupCap a [(9, 1852972), (10, 2711458), (11, 3762808), (12, 15944050), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050)]
  | 9 => lookupCap a [(10, 30118145), (11, 42641985), (12, 175384541), (13, 207272639), (14, 209677651), (15, 239160737), (16, 239160737), (17, 271048835)]
  | 10 => lookupCap a [(11, 405928360), (12, 1929229941), (13, 2279999022), (14, 2725809459), (15, 9891420534), (16, 9891420534), (17, 9891420534)]
  | 11 => lookupCap a [(12, 21221529351), (13, 25079989233), (14, 35435522955), (15, 148371308004), (16, 148371308004), (17, 205094381560)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v2 (`V3`) Gram-determinant caps (`n = 18`, `k = 19`, `r = 4..11`, `a = r+1..18`),
computed at `rieszDelta 18 >= 8956/1000`. -/
def scCapConeV2_18 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 203), (8, 203), (9, 203), (10, 203), (11, 203), (12, 203), (13, 203), (14, 203), (15, 203), (16, 203), (17, 203), (18, 203)]
  | 5 => lookupCap a [(6, 829), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2518), (12, 2518), (13, 2628), (14, 2628), (15, 3032), (16, 3032), (17, 3436), (18, 3436)]
  | 6 => lookupCap a [(7, 8633), (8, 11800), (9, 19294), (10, 21533), (11, 24489), (12, 24489), (13, 27136), (14, 34158), (15, 39413), (16, 45477), (17, 51540), (18, 58412)]
  | 7 => lookupCap a [(8, 90741), (9, 167316), (10, 274480), (11, 302583), (12, 401187), (13, 401187), (14, 444052), (15, 512368), (16, 682146), (17, 773099), (18, 993003)]
  | 8 => lookupCap a [(9, 1852972), (10, 2470313), (11, 3328411), (12, 11093560), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050), (18, 16881042)]
  | 9 => lookupCap a [(10, 24924259), (11, 36811986), (12, 126522918), (13, 207272639), (14, 207272639), (15, 239160737), (16, 239160737), (17, 271048835), (18, 286977705)]
  | 10 => lookupCap a [(11, 335463223), (12, 1391752098), (13, 2279999022), (14, 2694544298), (15, 9891420534), (16, 9891420534), (17, 9891420534), (18, 9891420534)]
  | 11 => lookupCap a [(12, 15309273074), (13, 25079989233), (14, 35029075871), (15, 148371308004), (16, 148371308004), (17, 168154149071), (18, 168154149071)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v2 (`V3`) Gram-determinant caps (`n = 19`, `k = 20`, `r = 4..11`, `a = r+1..19`),
computed at `rieszDelta 19 >= 10431/1000`. -/
def scCapConeV2_19 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1415), (8, 1676), (9, 2145), (10, 2145), (11, 2145), (12, 2145), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148)]
  | 6 => lookupCap a [(7, 8593), (8, 11365), (9, 18101), (10, 20090), (11, 20443), (12, 22869), (13, 27027), (14, 27998), (15, 36855), (16, 37275), (17, 42245), (18, 47878), (19, 53510)]
  | 7 => lookupCap a [(8, 82079), (9, 162901), (10, 252717), (11, 280967), (12, 376502), (13, 376502), (14, 425532), (15, 490998), (16, 637875), (17, 722925), (18, 813912), (19, 909667)]
  | 8 => lookupCap a [(9, 1586924), (10, 2343132), (11, 3186636), (12, 8618914), (13, 11093560), (14, 11093560), (15, 11093560), (16, 11093560), (17, 11093560), (18, 15785469), (19, 15785469)]
  | 9 => lookupCap a [(10, 24168572), (11, 36811986), (12, 101249043), (13, 175384541), (14, 207272639), (15, 207272639), (16, 207272639), (17, 207272639), (18, 268352973), (19, 299923911)]
  | 10 => lookupCap a [(11, 331307867), (12, 1329709922), (13, 2279999022), (14, 2694544298), (15, 8256205487), (16, 8256205487), (17, 8256205487), (18, 8256205487), (19, 8256205487)]
  | 11 => lookupCap a [(12, 14626809133), (13, 25079989233), (14, 35029075871), (15, 143849819204), (16, 148371308004), (17, 168154149071), (18, 168154149071), (19, 181215645871)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v2 (`V3`) Gram-determinant caps (`n = 20`, `k = 21`, `r = 4..11`, `a = r+1..20`),
computed at `rieszDelta 20 >= 12008/1000`. -/
def scCapConeV2_20 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 135), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0), (20, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1218), (8, 1495), (9, 1799), (10, 1799), (11, 1823), (12, 1823), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148), (20, 3148)]
  | 6 => lookupCap a [(7, 8523), (8, 9261), (9, 16465), (10, 19142), (11, 20123), (12, 20123), (13, 22113), (14, 27998), (15, 32305), (16, 37275), (17, 42245), (18, 47878), (19, 53510), (20, 59806)]
  | 7 => lookupCap a [(8, 82079), (9, 133948), (10, 240151), (11, 270906), (12, 376502), (13, 376502), (14, 376502), (15, 419961), (16, 559120), (17, 633669), (18, 813912), (19, 909667), (20, 1136296)]
  | 8 => lookupCap a [(9, 1441201), (10, 2161357), (11, 3019395), (12, 7504725), (13, 8618914), (14, 8618914), (15, 8618914), (16, 8618914), (17, 9505025), (18, 13836500), (19, 15464323), (20, 21589618)]
  | 9 => lookupCap a [(10, 24167989), (11, 36811065), (12, 87068621), (13, 145876414), (14, 175384541), (15, 175384541), (16, 175384541), (17, 175384541), (18, 235220488), (19, 262893486), (20, 410202727)]
  | 10 => lookupCap a [(11, 331299585), (12, 1003020502), (13, 1896393379), (14, 2279999022), (15, 5909428270), (16, 5909428270), (17, 5909428270), (18, 5909428270), (19, 5909428270), (20, 7793851812)]
  | 11 => lookupCap a [(12, 12089447976), (13, 21777604680), (14, 29639987275), (15, 109915364292), (16, 128588466937), (17, 128588466937), (18, 128588466937), (19, 128588466937), (20, 148083184410)]
  | _ => 0

/-! ### Kernel Verification of Tightened `V3` Cells for `n = 17` (`k = 18`) -/

def certsV2_17_6_8 : ProfileV3Certs := [
  ([3, 3, 5, 7, 7, 7], [(7, 19, [.active 0 0 [⟨11, 6963, false, 103, 0, 100⟩, ⟨13, 12017, false, 73, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 5, 5, 7], [(7, 37, [.active 0 0 [⟨15, 8625, false, 158, 0, 100⟩, ⟨17, 13667, false, 139, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_6_8_ok : checkProfileSCConeV2Ultra 6 8 (scCapConeV2_17 6 8) 7581 1000 certsV2_17_6_8 = true := by decide +kernel

def certsV2_17_6_9 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 16, [.active 0 0 [⟨13, 11691, false, 84, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], [(7, 25, [.active 0 0 [⟨13, 7754, false, 150, 0, 100⟩, ⟨15, 12588, false, 123, 0, 100⟩, ⟨17, 15889, false, 99, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 43, [.infeasLow 0 383 242 100, .active 383 537 [⟨19, 12633, false, 180, 0, 100⟩, ⟨21, 16654, false, 167, 0, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 14128, 0, 170, 167, 100⟩, ⟨19, 17150, 0, 148, 158, 100⟩, ⟨21, 19918, 0, 128, 151, 100⟩, ⟨31, 30999, 0, 108, 144, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 537 691 [⟨17, 8478, false, 291, 214, 100⟩, ⟨19, 12755, false, 194, 32, 100⟩, ⟨21, 16654, false, 167, 0, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 12126, 1, 233, 24, 100⟩, ⟨19, 15690, 0, 178, 105, 100⟩, ⟨21, 18661, 0, 160, 100, 100⟩, ⟨31, 30999, 0, 105, 84, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [[2, 3]])])]), (125, 250, [(125, 1000, [(0, 250, [[2, 3]])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 625, [(500, 1000, [(0, 250, [])])]), (625, 750, [(625, 1000, [(0, 235, [])])]), (750, 1000, [(750, 1000, [(0, 188, [])])])]), .active 691 1000 [⟨17, 10576, false, 280, 174, 100⟩, ⟨19, 13655, false, 217, 82, 100⟩, ⟨21, 16734, false, 177, 25, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 12078, 1, 2427, 0, 1000⟩, ⟨19, 15016, 1, 214, 0, 100⟩, ⟨21, 17742, 1, 189, 0, 100⟩, ⟨31, 30465, 0, 111, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12648, false, 261, 143, 100⟩, ⟨19, 15178, false, 218, 99, 100⟩, ⟨21, 17707, false, 187, 68, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 44, [.active 0 0 [⟨17, 11623, false, 164, 0, 100⟩, ⟨19, 15560, false, 148, 0, 100⟩, ⟨21, 18667, false, 133, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_17_6_9_ok : checkProfileSCConeV2Ultra 6 9 (scCapConeV2_17 6 9) 7581 1000 certsV2_17_6_9 = true := by decide +kernel

def certsV2_17_6_10 : ProfileV3Certs := [
  ([5, 7, 7, 7, 7, 7], [(7, 60, [.infeasLow 0 313 329 100, .active 313 484 [⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 14677, 0, 210, 215, 100⟩, ⟨21, 17831, 0, 193, 208, 100⟩, ⟨27, 25778, 0, 146, 188, 100⟩, ⟨33, 32999, 0, 111, 174, 100⟩, ⟨35, 34999, 0, 113, 175, 100⟩, ⟨41, 40999, 0, 117, 176, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 4, 5]])]), (333, 667, [(0, 250, [[1, 3, 5]])]), (667, 1000, [(0, 223, [[1, 3, 5]])])])]), .active 484 527 [⟨19, 8134, false, 447, 520, 100⟩, ⟨21, 11720, false, 310, 237, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 13840, 0, 219, 191, 100⟩, ⟨21, 17242, 0, 204, 185, 100⟩, ⟨27, 25367, 0, 158, 168, 100⟩, ⟨33, 32666, 0, 121, 154, 100⟩, ⟨35, 34999, 0, 112, 150, 100⟩, ⟨41, 40999, 0, 116, 152, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 4, 5]])]), (333, 500, [(0, 250, [[1, 3, 4, 5]])]), (500, 667, [(0, 125, []), (125, 250, [[1, 3, 5]])]), (667, 1000, [(0, 111, [[1, 3, 5]]), (111, 167, [[1, 3, 5]]), (167, 223, [[1, 3, 5]])])])]), .active 527 570 [⟨19, 9245, false, 421, 436, 100⟩, ⟨21, 12479, false, 312, 229, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12897, 0, 226, 170, 100⟩, ⟨21, 16659, 0, 212, 165, 100⟩, ⟨27, 24997, 0, 168, 150, 100⟩, ⟨33, 32331, 0, 1304, 1363, 1000⟩, ⟨35, 34699, 0, 120, 133, 100⟩, ⟨41, 40999, 0, 114, 131, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 570 656 [⟨19, 10094, false, 407, 388, 100⟩, ⟨21, 13099, false, 314, 224, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12691, 1, 298, 0, 100⟩, ⟨21, 15679, 1, 2655, 228, 1000⟩, ⟨27, 24346, 0, 183, 119, 100⟩, ⟨33, 31778, 0, 146, 107, 100⟩, ⟨35, 34155, 0, 135, 104, 100⟩, ⟨41, 40999, 0, 112, 97, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3, 5]])])])]), .active 656 1000 [⟨19, 11354, false, 394, 334, 100⟩, ⟨21, 14081, false, 318, 217, 100⟩, ⟨27, 22260, false, 201, 39, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12691, 1, 298, 0, 100⟩, ⟨21, 15646, 1, 275, 0, 100⟩, ⟨27, 23432, 1, 216, 0, 100⟩, ⟨33, 30641, 1, 171, 0, 100⟩, ⟨35, 32993, 1, 158, 4, 100⟩, ⟨41, 40046, 0, 130, 26, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14079, false, 359, 231, 100⟩, ⟨21, 16425, false, 308, 180, 100⟩, ⟨27, 23465, false, 215, 87, 100⟩, ⟨33, 30504, false, 166, 38, 100⟩, ⟨35, 32851, false, 154, 26, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 37, [.active 0 0 [⟨17, 12685, false, 1533, 0, 1000⟩, ⟨19, 16222, false, 136, 0, 100⟩, ⟨21, 19226, false, 120, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 53, [.infeasLow 0 394 231 100, .active 394 1000 [⟨19, 13535, false, 173, 0, 100⟩, ⟨21, 17185, false, 160, 0, 100⟩, ⟨31, 30674, false, 100, 0, 100⟩] [⟨17, 12394, 1, 231, 0, 100⟩, ⟨19, 15300, 1, 202, 0, 100⟩, ⟨21, 18018, 1, 177, 0, 100⟩, ⟨31, 30795, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12811, false, 243, 126, 100⟩, ⟨19, 15373, false, 203, 85, 100⟩, ⟨21, 17935, false, 174, 56, 100⟩, ⟨31, 30674, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_17_6_10_ok : checkProfileSCConeV2Ultra 6 10 (scCapConeV2_17 6 10) 7581 1000 certsV2_17_6_10 = true := by decide +kernel

def certsV2_17_6_11 : ProfileV3Certs := [
  ([3, 3, 5, 7, 9, 11], [(7, 10, [.active 0 0 [⟨11, 9866, false, 71, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 17, [.active 0 0 [⟨13, 11919, false, 79, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 9, 9, 9], [(9, 40, [.active 0 0 [⟨15, 12419, false, 82, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 9, 9], [(9, 40, [.infeasLow 0 604 98 100, .active 604 1000 [⟨15, 8828, false, 117, 0, 100⟩, ⟨17, 14407, false, 94, 0, 100⟩, ⟨19, 18115, false, 76, 0, 100⟩] [⟨13, 5623, 1, 177, 0, 100⟩, ⟨15, 10956, 1, 128, 0, 100⟩, ⟨17, 14701, 1, 97, 5, 100⟩, ⟨19, 18292, 0, 77, 15, 100⟩] (.k3 [(0, 500, [(0, 500, []), (500, 750, []), (750, 1000, []), (1000, 1125, []), (1125, 1250, []), (1250, 1500, []), (1500, 2000, [])]), (500, 750, [(0, 750, []), (750, 937, []), (937, 1125, []), (1125, 1500, [])]), (750, 1000, [(0, 625, []), (625, 703, []), (703, 742, []), (742, 781, []), (781, 937, []), (937, 1250, [])]), (1000, 2000, [(0, 250, []), (250, 500, []), (500, 625, []), (625, 750, []), (750, 1000, [])])]), .active 1000 0 [⟨13, 7258, false, 190, 108, 100⟩, ⟨15, 10888, false, 127, 44, 100⟩, ⟨17, 14517, false, 95, 12, 100⟩, ⟨19, 18115, false, 76, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])]), (7, 15, [.active 0 0 [⟨13, 11324, false, 104, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 7, 7, 7, 9], [(7, 31, [.active 0 0 [⟨15, 10474, false, 161, 0, 100⟩, ⟨17, 14352, false, 138, 0, 100⟩, ⟨19, 17452, false, 118, 0, 100⟩, ⟨21, 20306, false, 100, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 7, 7, 7, 7, 7], [(7, 60, [.infeasLow 0 313 329 100, .active 313 484 [⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 14677, 0, 210, 215, 100⟩, ⟨21, 17831, 0, 193, 208, 100⟩, ⟨27, 25778, 0, 146, 188, 100⟩, ⟨33, 32999, 0, 111, 174, 100⟩, ⟨35, 34999, 0, 113, 175, 100⟩, ⟨41, 40999, 0, 117, 176, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 4, 5]])]), (333, 667, [(0, 250, [[1, 3, 5]])]), (667, 1000, [(0, 223, [[1, 3, 5]])])])]), .active 484 527 [⟨19, 8134, false, 447, 520, 100⟩, ⟨21, 11720, false, 310, 237, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 13840, 0, 219, 191, 100⟩, ⟨21, 17242, 0, 204, 185, 100⟩, ⟨27, 25367, 0, 158, 168, 100⟩, ⟨33, 32666, 0, 121, 154, 100⟩, ⟨35, 34999, 0, 112, 150, 100⟩, ⟨41, 40999, 0, 116, 152, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 4, 5]])]), (333, 500, [(0, 250, [[1, 3, 4, 5]])]), (500, 667, [(0, 125, []), (125, 250, [[1, 3, 5]])]), (667, 1000, [(0, 111, [[1, 3, 5]]), (111, 167, [[1, 3, 5]]), (167, 223, [[1, 3, 5]])])])]), .active 527 570 [⟨19, 9245, false, 421, 436, 100⟩, ⟨21, 12479, false, 312, 229, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12897, 0, 226, 170, 100⟩, ⟨21, 16659, 0, 212, 165, 100⟩, ⟨27, 24997, 0, 168, 150, 100⟩, ⟨33, 32331, 0, 1304, 1363, 1000⟩, ⟨35, 34699, 0, 120, 133, 100⟩, ⟨41, 40999, 0, 114, 131, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 570 656 [⟨19, 10094, false, 407, 388, 100⟩, ⟨21, 13099, false, 314, 224, 100⟩, ⟨27, 22113, false, 186, 0, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12691, 1, 298, 0, 100⟩, ⟨21, 15679, 1, 2655, 228, 1000⟩, ⟨27, 24346, 0, 183, 119, 100⟩, ⟨33, 31778, 0, 146, 107, 100⟩, ⟨35, 34155, 0, 135, 104, 100⟩, ⟨41, 40999, 0, 112, 97, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3, 5]])])])]), .active 656 1000 [⟨19, 11354, false, 394, 334, 100⟩, ⟨21, 14081, false, 318, 217, 100⟩, ⟨27, 22260, false, 201, 39, 100⟩, ⟨33, 30231, false, 160, 0, 100⟩, ⟨35, 32717, false, 151, 0, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [⟨19, 12691, 1, 298, 0, 100⟩, ⟨21, 15646, 1, 275, 0, 100⟩, ⟨27, 23432, 1, 216, 0, 100⟩, ⟨33, 30641, 1, 171, 0, 100⟩, ⟨35, 32993, 1, 158, 4, 100⟩, ⟨41, 40046, 0, 130, 26, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14079, false, 359, 231, 100⟩, ⟨21, 16425, false, 308, 180, 100⟩, ⟨27, 23465, false, 215, 87, 100⟩, ⟨33, 30504, false, 166, 38, 100⟩, ⟨35, 32851, false, 154, 26, 100⟩, ⟨41, 39890, false, 127, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 37, [.active 0 0 [⟨17, 12685, false, 1533, 0, 1000⟩, ⟨19, 16222, false, 136, 0, 100⟩, ⟨21, 19226, false, 120, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 53, [.infeasLow 0 394 231 100, .active 394 1000 [⟨19, 13535, false, 173, 0, 100⟩, ⟨21, 17185, false, 160, 0, 100⟩, ⟨31, 30674, false, 100, 0, 100⟩] [⟨17, 12394, 1, 231, 0, 100⟩, ⟨19, 15300, 1, 202, 0, 100⟩, ⟨21, 18018, 1, 177, 0, 100⟩, ⟨31, 30795, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12811, false, 243, 126, 100⟩, ⟨19, 15373, false, 203, 85, 100⟩, ⟨21, 17935, false, 174, 56, 100⟩, ⟨31, 30674, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_17_6_11_ok : checkProfileSCConeV2Ultra 6 11 (scCapConeV2_17 6 11) 7581 1000 certsV2_17_6_11 = true := by decide +kernel

def certsV2_17_6_12 : ProfileV3Certs := [
  ([3, 3, 5, 7, 11, 11], [(7, 15, [.active 0 0 [⟨11, 6000, false, 144, 0, 100⟩, ⟨13, 11375, false, 103, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 9, 9], [(9, 36, [.active 0 0 [⟨15, 11864, false, 90, 0, 100⟩, ⟨17, 16129, false, 68, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([5, 7, 7, 7, 7, 7], [(7, 60, [.infeasLow 0 327 309 100, .active 327 495 [⟨27, 22944, false, 175, 0, 100⟩, ⟨33, 30831, false, 147, 0, 100⟩, ⟨35, 33287, false, 138, 0, 100⟩, ⟨41, 40423, false, 113, 0, 100⟩] [⟨19, 15335, 0, 198, 202, 100⟩, ⟨21, 18340, 0, 180, 195, 100⟩, ⟨27, 26183, 0, 132, 176, 100⟩, ⟨33, 32999, 0, 111, 167, 100⟩, ⟨35, 34999, 0, 113, 168, 100⟩, ⟨41, 40999, 0, 116, 169, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [[1, 3, 5]])]), (667, 1000, [(0, 223, [])])])]), .active 495 663 [⟨19, 9020, false, 371, 362, 100⟩, ⟨21, 12734, false, 2625, 1435, 1000⟩, ⟨27, 22944, false, 175, 0, 100⟩, ⟨33, 30831, false, 147, 0, 100⟩, ⟨35, 33287, false, 138, 0, 100⟩, ⟨41, 40423, false, 113, 0, 100⟩] [⟨19, 13267, 1, 277, 8, 100⟩, ⟨21, 16391, 0, 210, 124, 100⟩, ⟨27, 24861, 0, 168, 112, 100⟩, ⟨33, 32233, 0, 131, 100, 100⟩, ⟨35, 34609, 0, 120, 97, 100⟩, ⟨41, 40999, 0, 112, 95, 100⟩] (.k2 [(0, 500, [(0, 333, [(0, 223, [[1, 3, 4, 5]])]), (333, 416, [(0, 243, [[1, 3, 4, 5]])]), (416, 500, [(0, 125, [[1, 3, 4, 5]]), (125, 187, [[1, 3, 4, 5]]), (187, 250, [[1, 3, 4, 5]])]), (500, 667, [(0, 125, [[1, 3, 4, 5]]), (125, 187, [[1, 3, 4, 5]]), (187, 250, [[1, 3, 4, 5]])]), (667, 1000, [(0, 111, [[1, 3, 4, 5]]), (111, 167, [[1, 3, 4, 5]]), (167, 223, [[1, 3, 4, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 663 1000 [⟨19, 11784, false, 347, 264, 100⟩, ⟨21, 14576, false, 281, 163, 100⟩, ⟨27, 22952, false, 178, 9, 100⟩, ⟨33, 30831, false, 147, 0, 100⟩, ⟨35, 33287, false, 138, 0, 100⟩, ⟨41, 40423, false, 113, 0, 100⟩] [⟨19, 13263, 1, 280, 0, 100⟩, ⟨21, 16137, 1, 257, 0, 100⟩, ⟨27, 23856, 1, 197, 0, 100⟩, ⟨33, 31081, 1, 153, 5, 100⟩, ⟨35, 33479, 0, 142, 28, 100⟩, ⟨41, 40554, 0, 116, 23, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14279, false, 323, 197, 100⟩, ⟨21, 16659, false, 277, 151, 100⟩, ⟨27, 23799, false, 194, 67, 100⟩, ⟨33, 30939, false, 149, 23, 100⟩, ⟨35, 33319, false, 138, 12, 100⟩, ⟨41, 40423, false, 113, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 37, [.active 0 0 [⟨17, 13797, false, 137, 0, 100⟩, ⟨19, 17052, false, 119, 0, 100⟩, ⟨21, 19972, false, 103, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_6_12_ok : checkProfileSCConeV2Ultra 6 12 (scCapConeV2_17 6 12) 7581 1000 certsV2_17_6_12 = true := by decide +kernel

def certsV2_17_6_13 : ProfileV3Certs := [
  ([3, 3, 5, 7, 11, 11], [(7, 15, [.active 0 0 [⟨11, 10113, false, 66, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([5, 7, 7, 7, 7, 7], [(7, 60, [.infeasLow 0 360 267 100, .active 360 1000 [⟨21, 15201, false, 183, 0, 100⟩, ⟨33, 32036, false, 117, 0, 100⟩, ⟨35, 34463, false, 109, 0, 100⟩] [⟨19, 14366, 1, 241, 0, 100⟩, ⟨21, 17130, 1, 216, 0, 100⟩, ⟨33, 32185, 0, 120, 24, 100⟩, ⟨35, 34592, 0, 111, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14787, false, 255, 133, 100⟩, ⟨21, 17252, false, 218, 97, 100⟩, ⟨33, 32036, false, 117, 0, 100⟩, ⟨35, 34463, false, 109, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_6_13_ok : checkProfileSCConeV2Ultra 6 13 (scCapConeV2_17 6 13) 7581 1000 certsV2_17_6_13 = true := by decide +kernel

def certsV2_17_7_9 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 9], [(7, 43, [.infeasLow 0 383 242 100, .active 383 537 [⟨19, 12633, false, 180, 0, 100⟩, ⟨21, 16654, false, 167, 0, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 14128, 0, 170, 167, 100⟩, ⟨19, 17150, 0, 148, 158, 100⟩, ⟨21, 19918, 0, 128, 151, 100⟩, ⟨31, 30999, 0, 108, 144, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 537 691 [⟨17, 8478, false, 291, 214, 100⟩, ⟨19, 12755, false, 194, 32, 100⟩, ⟨21, 16654, false, 167, 0, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 12126, 1, 233, 24, 100⟩, ⟨19, 15690, 0, 178, 105, 100⟩, ⟨21, 18661, 0, 160, 100, 100⟩, ⟨31, 30999, 0, 105, 84, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [[2, 3]])])]), (125, 250, [(125, 1000, [(0, 250, [[2, 3]])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 625, [(500, 1000, [(0, 250, [])])]), (625, 750, [(625, 1000, [(0, 235, [])])]), (750, 1000, [(750, 1000, [(0, 188, [])])])]), .active 691 1000 [⟨17, 10576, false, 280, 174, 100⟩, ⟨19, 13655, false, 217, 82, 100⟩, ⟨21, 16734, false, 177, 25, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [⟨17, 12077, 1, 243, 0, 100⟩, ⟨19, 15016, 1, 214, 0, 100⟩, ⟨21, 17742, 1, 189, 0, 100⟩, ⟨31, 30465, 0, 111, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12648, false, 261, 143, 100⟩, ⟨19, 15178, false, 218, 99, 100⟩, ⟨21, 17707, false, 187, 68, 100⟩, ⟨31, 30330, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7, 9], [(7, 44, [.active 0 0 [⟨17, 11623, false, 164, 0, 100⟩, ⟨19, 15560, false, 148, 0, 100⟩, ⟨21, 18667, false, 133, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7, 7], [(7, 41, [.active 0 0 [⟨17, 13030, false, 140, 0, 100⟩, ⟨19, 16513, false, 123, 0, 100⟩, ⟨21, 19516, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_7_9_ok : checkProfileSCConeV2Ultra 7 9 (scCapConeV2_17 7 9) 7581 1000 certsV2_17_7_9 = true := by decide +kernel

def certsV2_17_7_10 : ProfileV3Certs := [
  ([7, 7, 7, 7, 7, 7, 9], [(7, 61, [.infeasLow 0 290 367 100, .active 290 467 [⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 16838, 0, 215, 229, 100⟩, ⟨35, 34738, 0, 122, 189, 100⟩] (.k1 []), .active 467 645 [⟨21, 10193, false, 410, 447, 100⟩, ⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 14756, 1, 303, 0, 100⟩, ⟨35, 33392, 0, 161, 116, 100⟩] (.k1 []), .active 645 1000 [⟨21, 13340, false, 389, 325, 100⟩, ⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 14756, 1, 303, 0, 100⟩, ⟨35, 32276, 1, 188, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16081, false, 366, 235, 100⟩, ⟨35, 32163, false, 183, 52, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], [(7, 53, [.infeasLow 0 363 263 100, .active 363 1000 [⟨21, 15377, false, 181, 0, 100⟩, ⟨33, 32114, false, 116, 0, 100⟩, ⟨35, 34541, false, 107, 0, 100⟩] [⟨19, 14435, 1, 238, 0, 100⟩, ⟨21, 17194, 1, 213, 0, 100⟩, ⟨33, 32259, 0, 118, 24, 100⟩, ⟨35, 34667, 0, 109, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 1000 0 [⟨19, 14825, false, 251, 129, 100⟩, ⟨21, 17296, false, 215, 93, 100⟩, ⟨33, 32114, false, 116, 0, 100⟩, ⟨35, 34541, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_7_10_ok : checkProfileSCConeV2Ultra 7 10 (scCapConeV2_17 7 10) 7581 1000 certsV2_17_7_10 = true := by decide +kernel

def certsV2_17_7_11 : ProfileV3Certs := [
  ([3, 3, 7, 9, 9, 9, 11], [(9, 57, [.infeasLow 0 543 126 100, .active 543 1000 [⟨19, 15783, false, 113, 0, 100⟩, ⟨21, 19258, false, 964, 0, 1000⟩] [⟨15, 8983, 1, 184, 0, 100⟩, ⟨19, 16237, 1, 118, 2, 100⟩, ⟨21, 19480, 0, 99, 20, 100⟩] (.k3 [(0, 1000, [(0, 1000, [[4, 5]])]), (1000, 2000, [(0, 62, [[4, 5]]), (62, 125, [[4, 5]]), (125, 250, [[4, 5]]), (250, 500, [[4, 5]]), (500, 1000, [])])]), .active 1000 0 [⟨13, 6421, false, 289, 196, 100⟩, ⟨15, 9631, false, 193, 100, 100⟩, ⟨19, 16052, false, 116, 22, 100⟩, ⟨21, 19263, false, 96, 3, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 5, 7, 7, 7, 9, 11], [(7, 26, [.active 0 0 [⟨15, 12818, false, 117, 0, 100⟩, ⟨17, 16091, false, 94, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([7, 7, 7, 7, 7, 7, 11], [(7, 60, [.infeasLow 0 276 393 100, .active 276 457 [⟨35, 30900, false, 184, 0, 100⟩] [⟨21, 16009, 0, 228, 243, 100⟩, ⟨35, 34282, 0, 138, 203, 100⟩] (.k1 []), .active 457 638 [⟨21, 9291, false, 494, 633, 100⟩, ⟨35, 30900, false, 184, 0, 100⟩] [⟨21, 14093, 1, 321, 0, 100⟩, ⟨35, 32860, 0, 178, 124, 100⟩] (.k1 []), .active 638 1000 [⟨21, 12896, false, 445, 411, 100⟩, ⟨35, 30901, false, 186, 4, 100⟩] [⟨21, 14093, 1, 321, 0, 100⟩, ⟨35, 31808, 1, 209, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 15879, false, 411, 278, 100⟩, ⟨35, 31759, false, 205, 73, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 11], [(7, 53, [.infeasLow 0 343 287 100, .active 343 1000 [⟨21, 13477, false, 194, 0, 100⟩, ⟨33, 31438, false, 132, 0, 100⟩, ⟨35, 33874, false, 123, 0, 100⟩] [⟨19, 13827, 1, 261, 0, 100⟩, ⟨21, 16638, 1, 237, 0, 100⟩, ⟨33, 31621, 0, 137, 27, 100⟩, ⟨35, 34032, 0, 126, 25, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 583, [(0, 250, [[1, 3]])]), (583, 625, [(0, 244, [[1, 3]])]), (625, 667, [(0, 235, [[1, 3]])]), (667, 708, [(0, 223, [[1, 3]])]), (708, 750, [(0, 207, [[1, 3]])]), (750, 833, [(0, 188, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 1000 0 [⟨19, 14517, false, 287, 163, 100⟩, ⟨21, 16937, false, 246, 122, 100⟩, ⟨33, 31455, false, 133, 9, 100⟩, ⟨35, 33874, false, 123, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 9, 9, 9, 9, 9], [(9, 70, [.infeasLow 0 512 133 100, .active 512 1000 [⟨21, 18130, false, 109, 0, 100⟩] [⟨15, 7128, 1, 196, 0, 100⟩, ⟨21, 18468, 1, 113, 0, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 9171, false, 223, 131, 100⟩, ⟨21, 18343, false, 111, 20, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 9, 9], [(7, 20, [.active 0 0 [⟨17, 14399, false, 137, 0, 100⟩, ⟨19, 17492, false, 117, 0, 100⟩, ⟨21, 20345, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 9], [(7, 42, [.infeasLow 0 314 328 100, .active 314 485 [⟨35, 32749, false, 150, 0, 100⟩] [⟨21, 17853, 0, 193, 207, 100⟩, ⟨35, 34999, 0, 113, 174, 100⟩] (.k1 []), .active 485 657 [⟨21, 11781, false, 307, 232, 100⟩, ⟨35, 32749, false, 150, 0, 100⟩] [⟨21, 15707, 1, 265, 23, 100⟩, ⟨35, 34176, 0, 134, 104, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14112, false, 316, 214, 100⟩, ⟨35, 32749, false, 150, 0, 100⟩] [⟨21, 15673, 1, 274, 0, 100⟩, ⟨35, 33017, 1, 157, 5, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16437, false, 306, 178, 100⟩, ⟨35, 32875, false, 153, 25, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_17_7_11_ok : checkProfileSCConeV2Ultra 7 11 (scCapConeV2_17 7 11) 7581 1000 certsV2_17_7_11 = true := by decide +kernel

def certsV2_17_8_10 : ProfileV3Certs := [
  ([7, 7, 7, 7, 7, 7, 9, 9], [(7, 61, [.infeasLow 0 290 367 100, .active 290 467 [⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 16838, 0, 215, 229, 100⟩, ⟨35, 34738, 0, 122, 189, 100⟩] (.k1 []), .active 467 645 [⟨21, 10193, false, 410, 447, 100⟩, ⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 14756, 1, 303, 0, 100⟩, ⟨35, 33392, 0, 161, 116, 100⟩] (.k1 []), .active 645 1000 [⟨21, 13340, false, 389, 325, 100⟩, ⟨35, 31682, false, 172, 0, 100⟩] [⟨21, 14756, 1, 303, 0, 100⟩, ⟨35, 32276, 1, 188, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16081, false, 366, 235, 100⟩, ⟨35, 32163, false, 183, 52, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9, 9], [(7, 53, [.infeasLow 0 363 263 100, .active 363 1000 [⟨21, 15377, false, 181, 0, 100⟩, ⟨33, 32114, false, 116, 0, 100⟩, ⟨35, 34541, false, 107, 0, 100⟩] [⟨19, 14435, 1, 238, 0, 100⟩, ⟨21, 17194, 1, 213, 0, 100⟩, ⟨33, 32259, 0, 118, 24, 100⟩, ⟨35, 34667, 0, 109, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 1000 0 [⟨19, 14825, false, 251, 129, 100⟩, ⟨21, 17296, false, 215, 93, 100⟩, ⟨33, 32114, false, 116, 0, 100⟩, ⟨35, 34541, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_8_10_ok : checkProfileSCConeV2Ultra 8 10 (scCapConeV2_17 8 10) 7581 1000 certsV2_17_8_10 = true := by decide +kernel

def certsV2_17_8_11 : ProfileV3Certs := [
  ([3, 3, 9, 9, 9, 9, 9, 11], [(9, 70, [.infeasLow 0 515 132 100, .active 515 1000 [⟨21, 18254, false, 108, 0, 100⟩] [⟨15, 7325, 1, 1934, 0, 1000⟩, ⟨21, 18561, 1, 111, 1, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 9217, false, 219, 127, 100⟩, ⟨21, 18435, false, 109, 18, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 9, 11], [(7, 41, [.infeasLow 0 315 326 100, .active 315 400 [⟨35, 32804, false, 149, 0, 100⟩] [⟨21, 19133, 0, 161, 260, 100⟩, ⟨35, 34999, 0, 115, 238, 100⟩] (.k1 []), .active 400 443 [⟨21, 9519, false, 315, 283, 100⟩, ⟨35, 32804, false, 149, 0, 100⟩] [⟨21, 18501, 0, 178, 231, 100⟩, ⟨35, 34999, 0, 114, 202, 100⟩] (.k1 []), .active 443 486 [⟨21, 10926, false, 303, 236, 100⟩, ⟨35, 32804, false, 149, 0, 100⟩] [⟨21, 17904, 0, 192, 206, 100⟩, ⟨35, 34999, 0, 113, 173, 100⟩] (.k1 []), .active 486 657 [⟨21, 11873, false, 303, 222, 100⟩, ⟨35, 32804, false, 149, 0, 100⟩] [⟨21, 15759, 1, 262, 25, 100⟩, ⟨35, 34222, 0, 133, 103, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14151, false, 312, 209, 100⟩, ⟨35, 32804, false, 149, 0, 100⟩] [⟨21, 15721, 1, 272, 0, 100⟩, ⟨35, 33059, 1, 156, 5, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16458, false, 303, 175, 100⟩, ⟨35, 32917, false, 151, 24, 100⟩] [] (.k1 [])])]),
  ([7, 7, 7, 7, 7, 7, 7, 9], [(9, 189, [.infeasLow 0 418 186 100, .active 418 1000 [⟨23, 16586, false, 147, 0, 100⟩, ⟨35, 34648, false, 90, 0, 100⟩] [⟨21, 15324, 1, 183, 0, 100⟩, ⟨23, 18413, 1, 164, 0, 100⟩, ⟨35, 34731, 0, 91, 13, 100⟩] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])]), .active 1000 0 [⟨21, 16011, false, 196, 96, 100⟩, ⟨23, 18680, false, 168, 68, 100⟩, ⟨35, 34648, false, 90, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_17_8_11_ok : checkProfileSCConeV2Ultra 8 11 (scCapConeV2_17 8 11) 7581 1000 certsV2_17_8_11 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `V3` Cells for `n = 18` (`k = 19`) -/

def certsV2_18_6_8 : ProfileV3Certs := [
  ([3, 3, 5, 7, 7, 7], [(7, 22, [.active 0 0 [⟨13, 11063, false, 91, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 5, 5, 5, 7, 7], [(7, 29, [.infeasLow 0 522 137 100, .active 522 641 [⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 10991, 0, 118, 104, 100⟩, ⟨15, 14414, 0, 90, 95, 100⟩, ⟨17, 16999, 0, 83, 93, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])]), .active 641 656 [⟨13, 6533, false, 195, 88, 100⟩, ⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 10815, 0, 122, 100, 100⟩, ⟨15, 14265, 0, 94, 91, 100⟩, ⟨17, 16999, 0, 82, 88, 100⟩] (.k3 [(0, 250, [(0, 2000, [[0, 1, 2]])]), (250, 375, [(0, 875, []), (875, 1312, [[0, 1, 2]]), (1312, 1531, [[0, 1]]), (1531, 1640, [[0, 1]]), (1640, 1750, [])]), (375, 437, [(0, 812, []), (812, 1218, [[0, 1, 2]]), (1218, 1421, [[0, 1]]), (1421, 1523, [[0, 1]]), (1523, 1574, []), (1574, 1625, [])]), (437, 500, [(0, 1563, [[0, 1, 2]])]), (500, 1000, [(0, 1500, [[0, 1, 2]])])]), .active 656 671 [⟨13, 6751, false, 193, 85, 100⟩, ⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 10643, 0, 126, 96, 100⟩, ⟨15, 14125, 0, 97, 88, 100⟩, ⟨17, 16999, 0, 82, 83, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])]), .active 671 701 [⟨13, 6944, false, 192, 83, 100⟩, ⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 10309, 0, 132, 89, 100⟩, ⟨15, 13867, 0, 103, 81, 100⟩, ⟨17, 16978, 0, 82, 74, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])]), .active 701 761 [⟨13, 7279, false, 190, 81, 100⟩, ⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 9659, 0, 142, 75, 100⟩, ⟨15, 13419, 0, 113, 67, 100⟩, ⟨17, 16558, 0, 90, 61, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])]), .active 761 1000 [⟨13, 7821, false, 188, 80, 100⟩, ⟨15, 11928, false, 125, 0, 100⟩, ⟨17, 15420, false, 104, 0, 100⟩] [⟨13, 9122, 1, 172, 0, 100⟩, ⟨15, 12483, 1, 133, 0, 100⟩, ⟨17, 15608, 0, 107, 21, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])]), .active 1000 0 [⟨13, 9264, false, 1736, 765, 1000⟩, ⟨15, 12352, false, 130, 33, 100⟩, ⟨17, 15440, false, 104, 7, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([5, 5, 5, 5, 5, 7], [(7, 41, [.infeasLow 0 452 182 100, .active 452 589 [⟨17, 12899, false, 151, 0, 100⟩, ⟨25, 24820, false, 90, 0, 100⟩] [⟨15, 12812, 0, 139, 131, 100⟩, ⟨17, 15942, 0, 114, 122, 100⟩, ⟨25, 24999, 0, 100, 118, 100⟩] (.k2 [(0, 1000, [(1000, 1500, [(0, 250, [])]), (1500, 1750, [(0, 62, []), (62, 125, []), (125, 250, [])]), (1750, 1812, [(0, 94, []), (94, 141, []), (141, 188, [])]), (1812, 1875, [(0, 76, []), (76, 153, [])]), (1875, 1906, [(0, 110, [])]), (1906, 1937, [(0, 86, [])]), (1937, 2000, [(0, 60, [])])])]), .active 589 726 [⟨15, 8023, false, 2185, 1034, 1000⟩, ⟨17, 12899, false, 151, 0, 100⟩, ⟨25, 24820, false, 90, 0, 100⟩] [⟨15, 11311, 0, 165, 91, 100⟩, ⟨17, 14799, 0, 141, 84, 100⟩, ⟨25, 24999, 0, 97, 72, 100⟩] (.k2 [(0, 500, [(1000, 1500, [(0, 250, [])])]), (500, 750, [(1000, 1750, [(0, 250, [])])]), (750, 875, [(1000, 1875, [(0, 250, [])])]), (875, 937, [(1000, 1937, [(0, 250, [])])]), (937, 1000, [(1000, 2000, [(0, 250, [])])])]), .active 726 1000 [⟨15, 9450, false, 218, 102, 100⟩, ⟨17, 12977, false, 159, 20, 100⟩, ⟨25, 24820, false, 90, 0, 100⟩] [⟨15, 10838, 1, 201, 0, 100⟩, ⟨17, 13909, 1, 167, 0, 100⟩, ⟨25, 24935, 0, 92, 18, 100⟩] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])]), .active 1000 0 [⟨15, 11075, false, 206, 97, 100⟩, ⟨17, 13844, false, 164, 56, 100⟩, ⟨25, 24820, false, 90, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_18_6_8_ok : checkProfileSCConeV2Ultra 6 8 (scCapConeV2_18 6 8) 8956 1000 certsV2_18_6_8 = true := by decide +kernel

def certsV2_18_6_9 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 22, [.active 0 0 [⟨13, 9441, false, 131, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], [(7, 31, [.active 0 0 [⟨15, 10585, false, 159, 0, 100⟩, ⟨17, 14417, false, 137, 0, 100⟩, ⟨19, 17508, false, 116, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [[0, 1]])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 42, [.infeasLow 0 450 183 100, .active 450 1000 [⟨17, 12777, false, 152, 0, 100⟩, ⟨19, 16286, false, 135, 0, 100⟩, ⟨21, 19281, false, 119, 0, 100⟩] [⟨15, 10775, 1, 203, 0, 100⟩, ⟨17, 13851, 1, 170, 0, 100⟩, ⟨19, 16695, 1, 143, 0, 100⟩, ⟨21, 19476, 0, 122, 24, 100⟩] (.k3 [(0, 1000, [(0, 1000, [[0, 1, 4]])])]), .active 1000 0 [⟨15, 11037, false, 209, 100, 100⟩, ⟨17, 13796, false, 167, 58, 100⟩, ⟨19, 16556, false, 139, 30, 100⟩, ⟨21, 19315, false, 119, 11, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 51, [.infeasLow 0 395 230 100, .active 395 546 [⟨19, 13639, false, 173, 0, 100⟩, ⟨21, 17252, false, 159, 0, 100⟩, ⟨29, 28219, false, 109, 0, 100⟩, ⟨31, 30721, false, 99, 0, 100⟩] [⟨15, 10931, 0, 183, 167, 100⟩, ⟨17, 14497, 0, 159, 158, 100⟩, ⟨19, 17465, 0, 137, 150, 100⟩, ⟨21, 20218, 0, 118, 143, 100⟩, ⟨29, 28999, 0, 106, 139, 100⟩, ⟨31, 30999, 0, 108, 139, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 3, 5]])])])]), .active 546 697 [⟨15, 4812, false, 482, 566, 100⟩, ⟨17, 9228, false, 251, 143, 100⟩, ⟨19, 13639, false, 173, 0, 100⟩, ⟨21, 17252, false, 159, 0, 100⟩, ⟨29, 28219, false, 109, 0, 100⟩, ⟨31, 30721, false, 99, 0, 100⟩] [⟨15, 9082, 1, 262, 0, 100⟩, ⟨17, 12744, 0, 188, 106, 100⟩, ⟨19, 16126, 0, 1680, 1004, 1000⟩, ⟨21, 19029, 0, 149, 95, 100⟩, ⟨29, 28999, 0, 102, 82, 100⟩, ⟨31, 30999, 0, 104, 82, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [[0, 3, 5]])]), (1000, 1250, [(0, 500, [[0, 3, 5]])]), (1250, 1500, [(0, 469, [[3, 5]])]), (1500, 2000, [(0, 375, [])])])]), .active 697 1000 [⟨15, 7806, false, 355, 284, 100⟩, ⟨17, 10956, false, 253, 137, 100⟩, ⟨19, 14105, false, 197, 56, 100⟩, ⟨21, 17255, false, 161, 5, 100⟩, ⟨29, 28219, false, 109, 0, 100⟩, ⟨31, 30721, false, 99, 0, 100⟩] [⟨15, 9082, 1, 262, 0, 100⟩, ⟨17, 12436, 1, 229, 0, 100⟩, ⟨19, 15338, 1, 200, 0, 100⟩, ⟨21, 18055, 1, 176, 0, 100⟩, ⟨29, 28359, 0, 111, 22, 100⟩, ⟨31, 30839, 0, 101, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10267, false, 301, 184, 100⟩, ⟨17, 12834, false, 241, 124, 100⟩, ⟨19, 15400, false, 201, 84, 100⟩, ⟨21, 17967, false, 172, 55, 100⟩, ⟨29, 28219, false, 109, 0, 100⟩, ⟨31, 30721, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_6_9_ok : checkProfileSCConeV2Ultra 6 9 (scCapConeV2_18 6 9) 8956 1000 certsV2_18_6_9 = true := by decide +kernel

def certsV2_18_6_10 : ProfileV3Certs := [
  ([3, 3, 5, 7, 9, 9], [(7, 14, [.active 0 0 [⟨11, 9369, false, 83, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 9], [(7, 16, [.active 0 0 [⟨13, 11530, false, 88, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], [(7, 25, [.active 0 0 [⟨13, 7207, false, 153, 0, 100⟩, ⟨15, 12460, false, 126, 0, 100⟩, ⟨17, 15778, false, 102, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 44, [.infeasLow 0 381 244 100, .active 381 535 [⟨19, 12387, false, 182, 0, 100⟩, ⟨21, 16526, false, 169, 0, 100⟩, ⟨31, 30253, false, 110, 0, 100⟩] [⟨17, 14055, 0, 171, 168, 100⟩, ⟨19, 17089, 0, 150, 160, 100⟩, ⟨21, 19861, 0, 130, 153, 100⟩, ⟨31, 30999, 0, 108, 145, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 535 690 [⟨17, 8330, false, 300, 229, 100⟩, ⟨19, 12584, false, 199, 40, 100⟩, ⟨21, 16526, false, 169, 0, 100⟩, ⟨31, 30253, false, 110, 0, 100⟩] [⟨17, 12046, 1, 236, 22, 100⟩, ⟨19, 15598, 0, 180, 106, 100⟩, ⟨21, 18585, 0, 162, 101, 100⟩, ⟨31, 30999, 0, 105, 84, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 187, [(125, 1000, [(0, 250, [])])]), (187, 250, [(187, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 874, [(0, 140, [])]), (874, 895, [(0, 111, [])]), (895, 916, [(0, 94, [])]), (916, 958, [(0, 77, [])]), (958, 1000, [(0, 41, [])])])]), .active 690 1000 [⟨17, 10505, false, 286, 181, 100⟩, ⟨19, 13570, false, 221, 88, 100⟩, ⟨21, 16635, false, 180, 29, 100⟩, ⟨31, 30253, false, 110, 0, 100⟩] [⟨17, 12005, 1, 245, 0, 100⟩, ⟨19, 14951, 1, 217, 0, 100⟩, ⟨21, 17681, 1, 192, 0, 100⟩, ⟨31, 30392, 0, 113, 23, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12613, false, 266, 147, 100⟩, ⟨19, 15136, false, 221, 102, 100⟩, ⟨21, 17658, false, 190, 71, 100⟩, ⟨31, 30253, false, 110, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 61, [.infeasLow 0 338 294 100, .active 338 503 [⟨21, 12537, false, 197, 0, 100⟩, ⟨31, 28734, false, 147, 0, 100⟩, ⟨33, 31231, false, 137, 0, 100⟩] [⟨17, 12225, 0, 207, 201, 100⟩, ⟨19, 15741, 0, 188, 193, 100⟩, ⟨21, 18672, 0, 170, 186, 100⟩, ⟨31, 30999, 0, 109, 162, 100⟩, ⟨33, 32999, 0, 111, 163, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [])]), (1000, 2000, [(0, 500, [])])])]), .active 503 669 [⟨17, 5871, false, 537, 693, 100⟩, ⟨19, 9679, false, 326, 272, 100⟩, ⟨21, 13488, false, 234, 89, 100⟩, ⟨31, 28734, false, 147, 0, 100⟩, ⟨33, 31231, false, 137, 0, 100⟩] [⟨17, 10419, 1, 2945, 0, 1000⟩, ⟨19, 13658, 1, 260, 18, 100⟩, ⟨21, 16919, 0, 201, 119, 100⟩, ⟨31, 30140, 0, 131, 99, 100⟩, ⟨33, 32546, 0, 120, 95, 100⟩] (.k2 [(0, 250, [(0, 1250, [(0, 500, [])])]), (250, 500, [(250, 1500, [(0, 500, [[2, 4]])])]), (500, 1000, [(500, 1000, [(0, 500, [])]), (1000, 1250, [(0, 500, [])]), (1250, 1500, [(0, 469, [])]), (1500, 2000, [(0, 375, [])])])]), .active 669 1000 [⟨17, 9278, false, 414, 365, 100⟩, ⟨19, 12117, false, 317, 220, 100⟩, ⟨21, 14956, false, 257, 130, 100⟩, ⟨31, 28734, false, 147, 0, 100⟩, ⟨33, 31231, false, 137, 0, 100⟩] [⟨17, 10419, 1, 2945, 0, 1000⟩, ⟨19, 13636, 1, 268, 0, 100⟩, ⟨21, 16467, 1, 244, 0, 100⟩, ⟨31, 29007, 1, 154, 4, 100⟩, ⟨33, 31426, 0, 142, 28, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12027, false, 359, 234, 100⟩, ⟨19, 14432, false, 299, 174, 100⟩, ⟨21, 16837, false, 256, 132, 100⟩, ⟨31, 28864, false, 150, 25, 100⟩, ⟨33, 31270, false, 138, 13, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 37, [.active 0 0 [⟨15, 10520, false, 145, 0, 100⟩, ⟨17, 14462, false, 125, 0, 100⟩, ⟨19, 17608, false, 106, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 47, [.active 0 0 [⟨17, 11401, false, 166, 0, 100⟩, ⟨19, 15439, false, 150, 0, 100⟩, ⟨21, 18569, false, 135, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_6_10_ok : checkProfileSCConeV2Ultra 6 10 (scCapConeV2_18 6 10) 8956 1000 certsV2_18_6_10 = true := by decide +kernel

def certsV2_18_6_11 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 11], [(7, 22, [.active 0 0 [⟨13, 10214, false, 117, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 9, 9, 9], [(9, 59, [.active 0 0 [⟨15, 7542, false, 120, 0, 100⟩, ⟨17, 14215, false, 97, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 9, 9], [(7, 14, [.active 0 0 [⟨13, 9840, false, 146, 0, 100⟩, ⟨17, 16641, false, 88, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])]), (9, 63, [.infeasLow 0 553 121 100, .active 553 1000 [⟨17, 11836, false, 127, 0, 100⟩, ⟨19, 16176, false, 107, 0, 100⟩, ⟨21, 19602, false, 91, 0, 100⟩] [⟨15, 9324, 1, 175, 0, 100⟩, ⟨17, 13175, 1, 138, 0, 100⟩, ⟨19, 16521, 1, 111, 4, 100⟩, ⟨21, 19804, 0, 92, 18, 100⟩] (.k3 [(0, 1000, [(0, 250, []), (250, 500, [[0, 5]]), (500, 750, [[0, 5]]), (750, 1000, [[0, 5]]), (1000, 2000, [])]), (1000, 2000, [(0, 250, []), (250, 500, [[0, 5]]), (500, 750, [[0, 5]]), (750, 1000, [])])]), .active 1000 0 [⟨13, 6534, false, 272, 180, 100⟩, ⟨15, 9801, false, 181, 89, 100⟩, ⟨17, 13068, false, 136, 44, 100⟩, ⟨19, 16336, false, 109, 17, 100⟩, ⟨21, 19602, false, 91, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 44, [.active 0 0 [⟨17, 10308, false, 1726, 0, 1000⟩, ⟨19, 14955, false, 157, 0, 100⟩, ⟨21, 18187, false, 142, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 61, [.infeasLow 0 369 257 100, .active 369 1000 [⟨19, 10194, false, 189, 0, 100⟩, ⟨21, 15803, false, 177, 0, 100⟩, ⟨31, 29854, false, 120, 0, 100⟩, ⟨33, 32318, false, 111, 0, 100⟩] [⟨17, 11616, 1, 259, 0, 100⟩, ⟨19, 14613, 1, 231, 0, 100⟩, ⟨21, 17360, 1, 206, 0, 100⟩, ⟨31, 30013, 0, 123, 25, 100⟩, ⟨33, 32453, 0, 113, 23, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [[2, 4]])]), (1000, 1500, [(0, 125, [[2, 4]]), (125, 250, [[2, 4]]), (250, 500, [[2, 4]])]), (1500, 2000, [(0, 375, [])])])]), .active 1000 0 [⟨17, 12439, false, 288, 168, 100⟩, ⟨19, 14927, false, 240, 120, 100⟩, ⟨21, 17415, false, 206, 85, 100⟩, ⟨31, 29854, false, 120, 0, 100⟩, ⟨33, 32318, false, 111, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 47, [.active 0 0 [⟨15, 9122, false, 156, 0, 100⟩, ⟨17, 13812, false, 137, 0, 100⟩, ⟨19, 17064, false, 119, 0, 100⟩, ⟨21, 19984, false, 102, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_6_11_ok : checkProfileSCConeV2Ultra 6 11 (scCapConeV2_18 6 11) 8956 1000 certsV2_18_6_11 = true := by decide +kernel

def certsV2_18_6_12 : ProfileV3Certs := [
  ([3, 3, 5, 7, 9, 11], [(7, 15, [.active 0 0 [⟨11, 7668, false, 124, 0, 100⟩, ⟨13, 12019, false, 85, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 22, [.active 0 0 [⟨13, 10214, false, 117, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 9, 9, 9], [(9, 59, [.active 0 0 [⟨15, 7542, false, 120, 0, 100⟩, ⟨17, 14215, false, 97, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 9, 9], [(7, 14, [.active 0 0 [⟨13, 9840, false, 146, 0, 100⟩, ⟨17, 16641, false, 88, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])]), (9, 63, [.infeasLow 0 553 121 100, .active 553 1000 [⟨17, 11836, false, 127, 0, 100⟩, ⟨19, 16176, false, 107, 0, 100⟩, ⟨21, 19602, false, 91, 0, 100⟩] [⟨15, 9324, 1, 175, 0, 100⟩, ⟨17, 13175, 1, 138, 0, 100⟩, ⟨19, 16521, 1, 111, 4, 100⟩, ⟨21, 19804, 0, 92, 18, 100⟩] (.k3 [(0, 1000, [(0, 250, []), (250, 500, [[0, 5]]), (500, 750, [[0, 5]]), (750, 1000, [[0, 5]]), (1000, 2000, [])]), (1000, 2000, [(0, 250, []), (250, 500, [[0, 5]]), (500, 750, [[0, 5]]), (750, 1000, [])])]), .active 1000 0 [⟨13, 6534, false, 272, 180, 100⟩, ⟨15, 9801, false, 181, 89, 100⟩, ⟨17, 13068, false, 136, 44, 100⟩, ⟨19, 16336, false, 109, 17, 100⟩, ⟨21, 19602, false, 91, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 44, [.active 0 0 [⟨17, 10308, false, 1726, 0, 1000⟩, ⟨19, 14955, false, 157, 0, 100⟩, ⟨21, 18187, false, 142, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 61, [.infeasLow 0 369 257 100, .active 369 1000 [⟨19, 10194, false, 189, 0, 100⟩, ⟨21, 15803, false, 177, 0, 100⟩, ⟨31, 29854, false, 120, 0, 100⟩, ⟨33, 32318, false, 111, 0, 100⟩] [⟨17, 11616, 1, 259, 0, 100⟩, ⟨19, 14613, 1, 231, 0, 100⟩, ⟨21, 17360, 1, 206, 0, 100⟩, ⟨31, 30013, 0, 123, 25, 100⟩, ⟨33, 32453, 0, 113, 23, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [[2, 4]])]), (1000, 1500, [(0, 125, [[2, 4]]), (125, 250, [[2, 4]]), (250, 500, [[2, 4]])]), (1500, 2000, [(0, 375, [])])])]), .active 1000 0 [⟨17, 12439, false, 288, 168, 100⟩, ⟨19, 14927, false, 240, 120, 100⟩, ⟨21, 17415, false, 206, 85, 100⟩, ⟨31, 29854, false, 120, 0, 100⟩, ⟨33, 32318, false, 111, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 47, [.active 0 0 [⟨15, 9122, false, 156, 0, 100⟩, ⟨17, 13812, false, 137, 0, 100⟩, ⟨19, 17064, false, 119, 0, 100⟩, ⟨21, 19984, false, 102, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_6_12_ok : checkProfileSCConeV2Ultra 6 12 (scCapConeV2_18 6 12) 8956 1000 certsV2_18_6_12 = true := by decide +kernel

def certsV2_18_6_13 : ProfileV3Certs := [
  ([3, 5, 5, 5, 11, 13], [(5, 14, [.active 0 0 [⟨13, 10821, false, 178, 0, 100⟩, ⟨15, 13735, false, 146, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 11, 13], [(7, 15, [.active 0 0 [⟨11, 9354, false, 84, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 13], [(7, 25, [.active 0 0 [⟨13, 8783, false, 140, 0, 100⟩, ⟨17, 16265, false, 90, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 22, [.active 0 0 [⟨13, 12107, false, 75, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 9, 9], [(9, 56, [.active 0 0 [⟨15, 9502, false, 114, 0, 100⟩, ⟨17, 14645, false, 91, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 44, [.active 0 0 [⟨17, 12859, false, 151, 0, 100⟩, ⟨19, 16344, false, 134, 0, 100⟩, ⟨21, 19331, false, 118, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], [(7, 61, [.active 0 0 [⟨19, 13731, false, 172, 0, 100⟩, ⟨21, 17312, false, 158, 0, 100⟩, ⟨31, 30762, false, 98, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_6_13_ok : checkProfileSCConeV2Ultra 6 13 (scCapConeV2_18 6 13) 8956 1000 certsV2_18_6_13 = true := by decide +kernel

def certsV2_18_7_9 : ProfileV3Certs := [
  ([3, 5, 7, 7, 7, 7, 9], [(7, 42, [.infeasLow 0 437 193 100, .active 437 1000 [⟨17, 12051, false, 160, 0, 100⟩, ⟨19, 15810, false, 144, 0, 100⟩, ⟨21, 18874, false, 128, 0, 100⟩] [⟨15, 10434, 1, 217, 0, 100⟩, ⟨17, 13545, 1, 183, 0, 100⟩, ⟨19, 16390, 1, 155, 0, 100⟩, ⟨21, 19120, 1, 133, 5, 100⟩] (.k3 [(0, 500, [(0, 500, [[0, 1, 4]]), (500, 625, [[0, 1, 4]]), (625, 687, [[0, 1, 4]]), (687, 750, [[0, 1, 4]]), (750, 812, [[0, 1, 4]]), (812, 843, [[0, 1, 4]]), (843, 875, [[0, 1, 4]]), (875, 937, [[0, 1, 4]]), (937, 1000, [[0, 1, 4]])]), (500, 750, [(0, 500, [[0, 1, 4]]), (500, 625, [[0, 1, 4]]), (625, 687, [[1, 4]]), (687, 718, [[1, 4]]), (718, 750, []), (750, 875, [[1, 4]]), (875, 1000, [[1, 4]])]), (750, 1000, [(0, 500, [[0, 1, 4]]), (500, 750, [[1, 4]]), (750, 1000, [[1, 4]])])]), .active 1000 0 [⟨15, 10844, false, 227, 116, 100⟩, ⟨17, 13555, false, 182, 71, 100⟩, ⟨19, 16266, false, 151, 41, 100⟩, ⟨21, 18977, false, 130, 19, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7, 9], [(7, 51, [.infeasLow 0 385 240 100, .active 385 538 [⟨19, 12803, false, 179, 0, 100⟩, ⟨21, 16746, false, 166, 0, 100⟩, ⟨29, 27884, false, 117, 0, 100⟩, ⟨31, 30387, false, 107, 0, 100⟩] [⟨15, 10421, 0, 191, 174, 100⟩, ⟨17, 14188, 0, 168, 165, 100⟩, ⟨19, 17200, 0, 146, 157, 100⟩, ⟨21, 19965, 0, 127, 150, 100⟩, ⟨29, 28999, 0, 106, 143, 100⟩, ⟨31, 30999, 0, 108, 143, 100⟩] (.k2 [(0, 1000, [(0, 500, [(0, 375, [])]), (500, 750, [(0, 469, [])]), (750, 1000, [(0, 500, [[0, 5]])]), (1000, 2000, [(0, 500, [[0, 5]])])])]), .active 538 692 [⟨15, 4277, false, 572, 736, 100⟩, ⟨17, 8579, false, 285, 203, 100⟩, ⟨19, 12881, false, 190, 26, 100⟩, ⟨21, 16746, false, 166, 0, 100⟩, ⟨29, 27884, false, 117, 0, 100⟩, ⟨31, 30387, false, 107, 0, 100⟩] [⟨15, 8665, 1, 273, 0, 100⟩, ⟨17, 12189, 0, 196, 110, 100⟩, ⟨19, 15755, 0, 177, 105, 100⟩, ⟨21, 18715, 0, 159, 99, 100⟩, ⟨29, 28999, 0, 103, 83, 100⟩, ⟨31, 30999, 0, 105, 84, 100⟩] (.k2 [(0, 125, [(0, 1125, [(0, 500, [])])]), (125, 187, [(125, 1187, [(0, 500, [])])]), (187, 250, [(187, 1250, [(0, 500, [])])]), (250, 375, [(250, 1375, [(0, 500, [[3, 5]])])]), (375, 500, [(375, 1500, [(0, 500, [[3, 5]])])]), (500, 1000, [(500, 1000, [(0, 500, [])]), (1000, 1500, [(0, 500, [])]), (1500, 1625, [(0, 375, [])]), (1625, 1750, [(0, 305, [])]), (1750, 2000, [(0, 219, [])])])]), .active 692 1000 [⟨15, 7543, false, 3889, 3313, 1000⟩, ⟨17, 10631, false, 276, 168, 100⟩, ⟨19, 13720, false, 214, 78, 100⟩, ⟨21, 16808, false, 175, 22, 100⟩, ⟨29, 27884, false, 117, 0, 100⟩, ⟨31, 30387, false, 107, 0, 100⟩] [⟨15, 8665, 1, 273, 0, 100⟩, ⟨17, 12131, 1, 241, 0, 100⟩, ⟨19, 15063, 1, 212, 0, 100⟩, ⟨21, 17788, 1, 187, 0, 100⟩, ⟨29, 28041, 0, 120, 24, 100⟩, ⟨31, 30520, 0, 109, 22, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10139, false, 323, 204, 100⟩, ⟨17, 12674, false, 258, 140, 100⟩, ⟨19, 15209, false, 215, 97, 100⟩, ⟨21, 17744, false, 184, 66, 100⟩, ⟨29, 27884, false, 117, 0, 100⟩, ⟨31, 30387, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 7, 9], [(7, 33, [.active 0 0 [⟨13, 9909, false, 112, 0, 100⟩, ⟨15, 13810, false, 87, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7, 7], [(7, 48, [.infeasLow 0 403 207 100, .active 403 1000 [⟨19, 14186, false, 156, 0, 100⟩, ⟨21, 17663, false, 143, 0, 100⟩] [⟨17, 12563, 1, 201, 0, 100⟩, ⟨19, 15512, 1, 176, 0, 100⟩, ⟨21, 18270, 1, 154, 0, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 1000, [(0, 223, [])])])]), .active 1000 0 [⟨17, 13021, false, 214, 106, 100⟩, ⟨19, 15625, false, 178, 70, 100⟩, ⟨21, 18230, false, 152, 45, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7, 7], [(7, 49, [.active 0 0 [⟨17, 13144, false, 138, 0, 100⟩, ⟨19, 16596, false, 122, 0, 100⟩, ⟨21, 19590, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_18_7_9_ok : checkProfileSCConeV2Ultra 7 9 (scCapConeV2_18 7 9) 8956 1000 certsV2_18_7_9 = true := by decide +kernel

def certsV2_18_7_10 : ProfileV3Certs := [
  ([5, 7, 7, 7, 7, 7, 9], [(7, 60, [.infeasLow 0 340 291 100, .active 340 1000 [⟨21, 13026, false, 195, 0, 100⟩, ⟨33, 31329, false, 135, 0, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [⟨19, 13727, 1, 265, 0, 100⟩, ⟨21, 16548, 1, 241, 0, 100⟩, ⟨33, 31518, 0, 139, 28, 100⟩, ⟨35, 33931, 0, 129, 26, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 1000 0 [⟨19, 14472, false, 293, 169, 100⟩, ⟨21, 16884, false, 252, 127, 100⟩, ⟨33, 31356, false, 135, 11, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7], [(7, 49, [.infeasLow 0 315 304 100, .active 315 400 [⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 18974, 0, 148, 237, 100⟩, ⟨35, 34999, 0, 108, 220, 100⟩] (.k1 []), .active 400 443 [⟨21, 9507, false, 296, 269, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 18288, 0, 164, 208, 100⟩, ⟨35, 34999, 0, 107, 187, 100⟩] (.k1 []), .active 443 486 [⟨21, 10930, false, 285, 224, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 17639, 0, 175, 184, 100⟩, ⟨35, 34999, 0, 106, 160, 100⟩] (.k1 []), .active 486 657 [⟨21, 11889, false, 284, 210, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15587, 1, 241, 13, 100⟩, ⟨35, 34224, 0, 124, 92, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14190, false, 292, 197, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15573, 1, 247, 0, 100⟩, ⟨35, 33128, 1, 144, 2, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16515, false, 283, 164, 100⟩, ⟨35, 33031, false, 142, 23, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_18_7_10_ok : checkProfileSCConeV2Ultra 7 10 (scCapConeV2_18 7 10) 8956 1000 certsV2_18_7_10 = true := by decide +kernel

def certsV2_18_7_11 : ProfileV3Certs := [
  ([3, 3, 7, 7, 9, 9, 11], [(9, 46, [.active 0 0 [⟨15, 10192, false, 108, 0, 100⟩, ⟨17, 14980, false, 85, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([5, 7, 7, 7, 7, 7, 11], [(7, 61, [.infeasLow 0 318 322 100, .active 318 488 [⟨27, 22409, false, 182, 0, 100⟩, ⟨33, 30440, false, 155, 0, 100⟩, ⟨35, 32914, false, 146, 0, 100⟩, ⟨41, 40072, false, 122, 0, 100⟩] [⟨19, 14907, 0, 206, 210, 100⟩, ⟨21, 18005, 0, 189, 203, 100⟩, ⟨27, 25913, 0, 141, 184, 100⟩, ⟨33, 32999, 0, 111, 172, 100⟩, ⟨35, 34999, 0, 113, 172, 100⟩, ⟨41, 40999, 0, 116, 174, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 125, [[1, 3, 4, 5]]), (125, 187, [[1, 3, 5]]), (187, 250, [[1, 3, 5]])]), (667, 1000, [(0, 223, [])])])]), .active 488 659 [⟨19, 8437, false, 419, 461, 100⟩, ⟨21, 12062, false, 293, 203, 100⟩, ⟨27, 22409, false, 182, 0, 100⟩, ⟨33, 30440, false, 155, 0, 100⟩, ⟨35, 32914, false, 146, 0, 100⟩, ⟨41, 40072, false, 122, 0, 100⟩] [⟨19, 12890, 1, 292, 0, 100⟩, ⟨21, 15862, 1, 258, 27, 100⟩, ⟨27, 24520, 0, 178, 116, 100⟩, ⟨33, 31929, 0, 141, 105, 100⟩, ⟨35, 34305, 0, 130, 102, 100⟩, ⟨41, 40999, 0, 112, 96, 100⟩] (.k2 [(0, 62, [(0, 1000, [(0, 250, [[1, 3]])])]), (62, 125, [(62, 1000, [(0, 250, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [[3, 4, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 659 1000 [⟨19, 11504, false, 378, 309, 100⟩, ⟨21, 14251, false, 305, 198, 100⟩, ⟨27, 22490, false, 193, 29, 100⟩, ⟨33, 30440, false, 155, 0, 100⟩, ⟨35, 32914, false, 146, 0, 100⟩, ⟨41, 40072, false, 122, 0, 100⟩] [⟨19, 12890, 1, 292, 0, 100⟩, ⟨21, 15816, 1, 269, 0, 100⟩, ⟨27, 23576, 1, 210, 0, 100⟩, ⟨33, 30788, 1, 165, 2, 100⟩, ⟨35, 33146, 1, 153, 6, 100⟩, ⟨41, 40218, 0, 125, 25, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14145, false, 346, 219, 100⟩, ⟨21, 16502, false, 297, 169, 100⟩, ⟨27, 23575, false, 208, 80, 100⟩, ⟨33, 30647, false, 160, 32, 100⟩, ⟨35, 33005, false, 148, 21, 100⟩, ⟨41, 40072, false, 122, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 7, 7, 7, 7, 7, 11], [(7, 37, [.active 0 0 [⟨17, 13092, false, 148, 0, 100⟩, ⟨19, 16511, false, 130, 0, 100⟩, ⟨21, 19480, false, 114, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7, 11], [(7, 54, [.infeasLow 0 400 225 100, .active 400 1000 [⟨19, 13990, false, 169, 0, 100⟩, ⟨21, 17486, false, 155, 0, 100⟩] [⟨17, 12584, 1, 223, 0, 100⟩, ⟨19, 15473, 1, 195, 0, 100⟩, ⟨21, 18188, 1, 170, 0, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12916, false, 232, 116, 100⟩, ⟨19, 15500, false, 194, 77, 100⟩, ⟨21, 18083, false, 166, 50, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 9, 9, 9, 9], [(9, 74, [.active 0 0 [⟨19, 17370, false, 84, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 7, 7, 7, 7, 9, 9], [(7, 26, [.active 0 0 [⟨17, 12738, false, 169, 0, 100⟩, ⟨19, 16191, false, 149, 0, 100⟩, ⟨21, 19147, false, 131, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 9, 9], [(9, 99, [.active 0 0 [⟨17, 13219, false, 105, 0, 100⟩, ⟨19, 17191, false, 87, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 9], [(7, 49, [.infeasLow 0 291 365 100, .active 291 468 [⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16872, 0, 214, 228, 100⟩, ⟨35, 34759, 0, 121, 188, 100⟩] (.k1 []), .active 468 479 [⟨21, 10256, false, 406, 437, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16680, 0, 217, 221, 100⟩, ⟨35, 34652, 0, 124, 182, 100⟩] (.k1 []), .active 479 484 [⟨21, 10546, false, 402, 422, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16593, 0, 218, 218, 100⟩, ⟨35, 34605, 0, 126, 180, 100⟩] (.k1 []), .active 484 490 [⟨21, 10670, false, 401, 416, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16487, 0, 219, 214, 100⟩, ⟨35, 34550, 0, 127, 177, 100⟩] (.k1 []), .active 490 512 [⟨21, 10815, false, 399, 409, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16095, 0, 224, 202, 100⟩, ⟨35, 34357, 0, 133, 166, 100⟩] (.k1 []), .active 512 556 [⟨21, 11301, false, 395, 388, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 15276, 0, 231, 179, 100⟩, ⟨35, 34009, 0, 144, 147, 100⟩] (.k1 []), .active 556 645 [⟨21, 12116, false, 390, 358, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 14791, 1, 302, 0, 100⟩, ⟨35, 33422, 0, 160, 116, 100⟩] (.k1 []), .active 645 1000 [⟨21, 13361, false, 3866, 3204, 1000⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 14791, 1, 302, 0, 100⟩, ⟨35, 32301, 1, 187, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16093, false, 364, 233, 100⟩, ⟨35, 32186, false, 182, 51, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], [(7, 42, [.infeasLow 0 364 262 100, .active 364 523 [⟨21, 15457, false, 181, 0, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 16600, 0, 165, 173, 100⟩, ⟨21, 19413, 0, 146, 165, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 152, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 523 682 [⟨19, 11404, false, 240, 111, 100⟩, ⟨21, 15457, false, 181, 0, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 14864, 0, 195, 113, 100⟩, ⟨21, 18003, 0, 178, 108, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 682 1000 [⟨19, 12975, false, 254, 132, 100⟩, ⟨21, 15945, false, 207, 63, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 14468, 1, 237, 0, 100⟩, ⟨21, 17224, 1, 212, 0, 100⟩, ⟨33, 32294, 0, 117, 23, 100⟩, ⟨35, 34702, 0, 108, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14843, false, 249, 128, 100⟩, ⟨21, 17317, false, 213, 92, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_18_7_11_ok : checkProfileSCConeV2Ultra 7 11 (scCapConeV2_18 7 11) 8956 1000 certsV2_18_7_11 = true := by decide +kernel

def certsV2_18_8_10 : ProfileV3Certs := [
  ([5, 7, 7, 7, 7, 7, 9, 9], [(7, 60, [.infeasLow 0 340 291 100, .active 340 1000 [⟨21, 13026, false, 195, 0, 100⟩, ⟨33, 31329, false, 135, 0, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [⟨19, 13727, 1, 265, 0, 100⟩, ⟨21, 16548, 1, 241, 0, 100⟩, ⟨33, 31518, 0, 139, 28, 100⟩, ⟨35, 33931, 0, 129, 26, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 1000 0 [⟨19, 14472, false, 293, 169, 100⟩, ⟨21, 16884, false, 252, 127, 100⟩, ⟨33, 31356, false, 135, 11, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7, 9], [(7, 49, [.infeasLow 0 315 304 100, .active 315 400 [⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 18974, 0, 148, 237, 100⟩, ⟨35, 34999, 0, 108, 220, 100⟩] (.k1 []), .active 400 443 [⟨21, 9507, false, 296, 269, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 18288, 0, 164, 208, 100⟩, ⟨35, 34999, 0, 107, 187, 100⟩] (.k1 []), .active 443 486 [⟨21, 10930, false, 285, 224, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 17639, 0, 175, 184, 100⟩, ⟨35, 34999, 0, 106, 160, 100⟩] (.k1 []), .active 486 657 [⟨21, 11889, false, 284, 210, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15587, 1, 241, 13, 100⟩, ⟨35, 34224, 0, 124, 92, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14190, false, 292, 197, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15573, 1, 247, 0, 100⟩, ⟨35, 33128, 1, 144, 2, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16515, false, 283, 164, 100⟩, ⟨35, 33031, false, 142, 23, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_18_8_10_ok : checkProfileSCConeV2Ultra 8 10 (scCapConeV2_18 8 10) 8956 1000 certsV2_18_8_10 = true := by decide +kernel

def certsV2_18_8_11 : ProfileV3Certs := [
  ([3, 3, 7, 9, 9, 9, 9, 11], [(9, 74, [.active 0 0 [⟨19, 17370, false, 84, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 7, 7, 7, 7, 9, 9, 11], [(7, 26, [.active 0 0 [⟨17, 12738, false, 169, 0, 100⟩, ⟨19, 16191, false, 149, 0, 100⟩, ⟨21, 19147, false, 131, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 9, 9, 11], [(9, 99, [.active 0 0 [⟨17, 13219, false, 105, 0, 100⟩, ⟨19, 17191, false, 87, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 9, 11], [(7, 48, [.infeasLow 0 291 365 100, .active 291 468 [⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16872, 0, 214, 228, 100⟩, ⟨35, 34759, 0, 121, 188, 100⟩] (.k1 []), .active 468 479 [⟨21, 10256, false, 406, 437, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16680, 0, 217, 221, 100⟩, ⟨35, 34652, 0, 124, 182, 100⟩] (.k1 []), .active 479 484 [⟨21, 10546, false, 402, 422, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16593, 0, 218, 218, 100⟩, ⟨35, 34605, 0, 126, 180, 100⟩] (.k1 []), .active 484 490 [⟨21, 10670, false, 401, 416, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16487, 0, 219, 214, 100⟩, ⟨35, 34550, 0, 127, 177, 100⟩] (.k1 []), .active 490 512 [⟨21, 10815, false, 399, 409, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 16095, 0, 224, 202, 100⟩, ⟨35, 34357, 0, 133, 166, 100⟩] (.k1 []), .active 512 556 [⟨21, 11300, false, 395, 388, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 15276, 0, 231, 179, 100⟩, ⟨35, 34009, 0, 144, 147, 100⟩] (.k1 []), .active 556 645 [⟨21, 12116, false, 390, 358, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 14791, 1, 302, 0, 100⟩, ⟨35, 33422, 0, 160, 116, 100⟩] (.k1 []), .active 645 1000 [⟨21, 13360, false, 387, 321, 100⟩, ⟨35, 31722, false, 171, 0, 100⟩] [⟨21, 14791, 1, 302, 0, 100⟩, ⟨35, 32301, 1, 187, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16093, false, 364, 233, 100⟩, ⟨35, 32186, false, 182, 51, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9, 11], [(7, 41, [.infeasLow 0 364 262 100, .active 364 523 [⟨21, 15457, false, 181, 0, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 16600, 0, 165, 173, 100⟩, ⟨21, 19413, 0, 146, 165, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 152, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [[1, 3]])]), (667, 1000, [(0, 223, [[1, 3]])])])]), .active 523 682 [⟨19, 11404, false, 240, 111, 100⟩, ⟨21, 15457, false, 181, 0, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 14864, 0, 195, 113, 100⟩, ⟨21, 18003, 0, 178, 108, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 682 1000 [⟨19, 12975, false, 254, 132, 100⟩, ⟨21, 15945, false, 207, 63, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [⟨19, 14468, 1, 237, 0, 100⟩, ⟨21, 17224, 1, 212, 0, 100⟩, ⟨33, 32294, 0, 117, 23, 100⟩, ⟨35, 34702, 0, 108, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14843, false, 249, 128, 100⟩, ⟨21, 17317, false, 213, 92, 100⟩, ⟨33, 32151, false, 115, 0, 100⟩, ⟨35, 34578, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 7, 7, 7, 7, 7, 9, 11], [(9, 127, [.active 0 0 [⟨17, 9512, false, 131, 0, 100⟩, ⟨19, 15315, false, 113, 0, 100⟩, ⟨21, 18922, false, 98, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([7, 7, 7, 7, 7, 7, 9, 9], [(7, 45, [.infeasLow 0 332 302 100, .active 332 499 [⟨35, 33453, false, 134, 0, 100⟩] [⟨21, 18476, 0, 176, 191, 100⟩, ⟨35, 34999, 0, 113, 166, 100⟩] (.k1 []), .active 499 666 [⟨21, 13058, false, 250, 120, 100⟩, ⟨35, 33453, false, 134, 0, 100⟩] [⟨21, 16619, 0, 206, 122, 100⟩, ⟨35, 34740, 0, 116, 95, 100⟩] (.k1 []), .active 666 1000 [⟨21, 14740, false, 2704, 1488, 1000⟩, ⟨35, 33453, false, 134, 0, 100⟩] [⟨21, 16279, 1, 251, 0, 100⟩, ⟨35, 33634, 0, 138, 28, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16734, false, 268, 142, 100⟩, ⟨35, 33468, false, 134, 8, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_18_8_11_ok : checkProfileSCConeV2Ultra 8 11 (scCapConeV2_18 8 11) 8956 1000 certsV2_18_8_11 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `V3` Cells for `n = 19` (`k = 20`) -/

def certsV2_19_6_8 : ProfileV3Certs := [
  ([3, 5, 5, 5, 7, 7], [(5, 11, [.active 0 0 [⟨13, 12307, false, 110, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_19_6_8_ok : checkProfileSCConeV2Ultra 6 8 (scCapConeV2_19 6 8) 10431 1000 certsV2_19_6_8 = true := by decide +kernel

def certsV2_19_6_9 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 27, [.active 0 0 [⟨13, 7268, false, 152, 0, 100⟩, ⟨17, 15788, false, 102, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 47, [.infeasLow 0 429 200 100, .active 429 571 [⟨17, 11420, false, 166, 0, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18578, false, 135, 0, 100⟩] [⟨15, 12150, 0, 157, 145, 100⟩, ⟨17, 15382, 0, 132, 136, 100⟩, ⟨19, 18274, 0, 110, 129, 100⟩, ⟨21, 20999, 0, 94, 123, 100⟩] (.k3 [(0, 1000, [(0, 500, [[0, 5]]), (500, 625, []), (625, 687, []), (687, 750, []), (750, 812, []), (812, 875, []), (875, 937, []), (937, 1000, [])])]), .active 571 642 [⟨15, 6617, false, 297, 233, 100⟩, ⟨17, 11447, false, 172, 13, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18578, false, 135, 0, 100⟩] [⟨15, 11186, 0, 173, 121, 100⟩, ⟨17, 14690, 0, 149, 113, 100⟩, ⟨19, 17655, 0, 127, 106, 100⟩, ⟨21, 20422, 0, 109, 101, 100⟩] (.k3 [(0, 500, [(0, 500, [[0, 5]]), (500, 1000, [[0, 4]])]), (500, 1000, [(0, 250, []), (250, 375, [[0, 5]]), (375, 500, [[0, 5]]), (500, 531, []), (531, 562, []), (562, 625, []), (625, 687, []), (687, 718, []), (718, 750, []), (750, 781, []), (781, 812, []), (812, 875, []), (875, 1000, [])])]), .active 642 714 [⟨15, 7878, false, 275, 183, 100⟩, ⟨17, 11725, false, 185, 43, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18578, false, 135, 0, 100⟩] [⟨15, 10228, 1, 217, 20, 100⟩, ⟨17, 14072, 0, 161, 93, 100⟩, ⟨19, 17142, 0, 139, 87, 100⟩, ⟨21, 19945, 0, 120, 82, 100⟩] (.k3 [(0, 500, [(0, 1000, [[0, 5]])]), (500, 750, [(0, 1000, [[0, 5]])]), (750, 1000, [(0, 250, []), (250, 375, []), (375, 437, []), (437, 500, []), (500, 1000, [])])]), .active 714 1000 [⟨15, 8729, false, 266, 164, 100⟩, ⟨17, 12090, false, 192, 60, 100⟩, ⟨19, 15450, false, 151, 1, 100⟩, ⟨21, 18578, false, 135, 0, 100⟩] [⟨15, 10185, 1, 226, 0, 100⟩, ⟨17, 13328, 1, 192, 0, 100⟩, ⟨19, 16178, 1, 164, 0, 100⟩, ⟨21, 18896, 1, 141, 3, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 10716, false, 240, 129, 100⟩, ⟨17, 13395, false, 192, 80, 100⟩, ⟨19, 16074, false, 160, 48, 100⟩, ⟨21, 18753, false, 137, 25, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([3, 5, 5, 7, 7, 7], [(7, 39, [.active 0 0 [⟨13, 9276, false, 121, 0, 100⟩, ⟨15, 13390, false, 96, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([5, 5, 5, 5, 7, 7], [(7, 47, [.active 0 0 [⟨15, 10235, false, 148, 0, 100⟩, ⟨17, 14303, false, 128, 0, 100⟩, ⟨19, 17471, false, 109, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_19_6_9_ok : checkProfileSCConeV2Ultra 6 9 (scCapConeV2_19 6 9) 10431 1000 certsV2_19_6_9 = true := by decide +kernel

def certsV2_19_6_10 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 21, [.active 0 0 [⟨13, 10265, false, 116, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], [(7, 31, [.active 0 0 [⟨15, 11361, false, 148, 0, 100⟩, ⟨17, 14922, false, 124, 0, 100⟩, ⟨19, 17960, false, 104, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 50, [.infeasLow 0 363 263 100, .active 363 522 [⟨21, 15382, false, 181, 0, 100⟩, ⟨31, 29650, false, 125, 0, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [⟨17, 13405, 0, 187, 181, 100⟩, ⟨19, 16572, 0, 166, 173, 100⟩, ⟨21, 19388, 0, 146, 166, 100⟩, ⟨31, 30999, 0, 109, 152, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 153, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [[1, 3, 5]])]), (667, 833, [(0, 223, [[1, 3, 5]])]), (833, 1000, [(0, 140, [[1, 3, 5]])])])]), .active 522 561 [⟨17, 7277, false, 378, 375, 100⟩, ⟨19, 11331, false, 243, 116, 100⟩, ⟨21, 15382, false, 181, 0, 100⟩, ⟨31, 29650, false, 125, 0, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [⟨17, 12775, 0, 196, 164, 100⟩, ⟨19, 16120, 0, 176, 157, 100⟩, ⟨21, 19000, 0, 157, 150, 100⟩, ⟨31, 30999, 0, 108, 132, 100⟩, ⟨33, 32999, 0, 109, 133, 100⟩, ⟨35, 34999, 0, 111, 133, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 5]])]), (333, 667, [(0, 250, [[1, 3, 5]])]), (667, 750, [(0, 223, [[1, 3, 5]])]), (750, 833, [(0, 188, [[1, 3, 5]])]), (833, 916, [(0, 140, [[1, 3, 5]])]), (916, 1000, [(0, 77, [[1, 3, 5]])])])]), .active 561 601 [⟨17, 8183, false, 357, 318, 100⟩, ⟨19, 11802, false, 247, 123, 100⟩, ⟨21, 15421, false, 189, 20, 100⟩, ⟨31, 29650, false, 125, 0, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [⟨17, 12090, 0, 203, 147, 100⟩, ⟨19, 15675, 0, 184, 141, 100⟩, ⟨21, 18633, 0, 166, 135, 100⟩, ⟨31, 30999, 0, 107, 115, 100⟩, ⟨33, 32999, 0, 108, 116, 100⟩, ⟨35, 34999, 0, 110, 116, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [[1, 3, 4]])])]), (125, 187, [(125, 1000, [(0, 250, [])])]), (187, 250, [(187, 1000, [(0, 250, [[3, 5]])])]), (250, 312, [(250, 1000, [(0, 250, [[3, 5]])])]), (312, 375, [(312, 1000, [(0, 250, [])])]), (375, 500, [(375, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 601 681 [⟨17, 8898, false, 345, 285, 100⟩, ⟨19, 12224, false, 251, 128, 100⟩, ⟨21, 15549, false, 197, 39, 100⟩, ⟨31, 29650, false, 125, 0, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [⟨17, 11414, 1, 263, 8, 100⟩, ⟨19, 14820, 0, 196, 114, 100⟩, ⟨21, 17969, 0, 179, 109, 100⟩, ⟨31, 30884, 0, 108, 88, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (250, 500, [(250, 1000, [(0, 250, [[3, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 681 1000 [⟨17, 9969, false, 333, 247, 100⟩, ⟨19, 12936, false, 257, 135, 100⟩, ⟨21, 15903, false, 209, 65, 100⟩, ⟨31, 29650, false, 125, 0, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [⟨17, 11409, 1, 266, 0, 100⟩, ⟨19, 14437, 1, 238, 0, 100⟩, ⟨21, 17196, 1, 213, 0, 100⟩, ⟨31, 29820, 0, 129, 26, 100⟩, ⟨33, 32261, 0, 118, 24, 100⟩, ⟨35, 34669, 0, 109, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3, 5]])])])]), .active 1000 0 [⟨17, 12355, false, 301, 179, 100⟩, ⟨19, 14826, false, 251, 129, 100⟩, ⟨21, 17298, false, 215, 93, 100⟩, ⟨31, 29653, false, 125, 4, 100⟩, ⟨33, 32116, false, 115, 0, 100⟩, ⟨35, 34544, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 43, [.infeasLow 0 464 173 100, .active 464 1000 [⟨17, 13452, false, 143, 0, 100⟩, ⟨19, 16781, false, 125, 0, 100⟩, ⟨21, 19723, false, 108, 0, 100⟩] [⟨15, 11143, 1, 188, 0, 100⟩, ⟨17, 14194, 1, 155, 0, 100⟩, ⟨19, 17050, 1, 130, 4, 100⟩, ⟨21, 19890, 0, 111, 22, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 11271, false, 190, 83, 100⟩, ⟨17, 14088, false, 152, 45, 100⟩, ⟨19, 16906, false, 127, 20, 100⟩, ⟨21, 19724, false, 109, 2, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 53, [.infeasLow 0 407 219 100, .active 407 1000 [⟨19, 14382, false, 165, 0, 100⟩, ⟨21, 17761, false, 150, 0, 100⟩, ⟨29, 28590, false, 100, 0, 100⟩] [⟨15, 9504, 1, 249, 0, 100⟩, ⟨17, 12763, 1, 216, 0, 100⟩, ⟨19, 15640, 1, 187, 0, 100⟩, ⟨21, 18352, 1, 163, 0, 100⟩, ⟨29, 28714, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 4]])])])]), .active 1000 0 [⟨15, 10418, false, 278, 163, 100⟩, ⟨17, 13022, false, 222, 107, 100⟩, ⟨19, 15627, false, 185, 70, 100⟩, ⟨21, 18232, false, 159, 44, 100⟩, ⟨29, 28590, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_19_6_10_ok : checkProfileSCConeV2Ultra 6 10 (scCapConeV2_19 6 10) 10431 1000 certsV2_19_6_10 = true := by decide +kernel

def certsV2_19_6_11 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 11], [(7, 27, [.infeasLow 0 506 163 100, .active 506 629 [⟨17, 14812, false, 127, 0, 100⟩] [⟨13, 10871, 0, 146, 132, 100⟩, ⟨17, 16999, 0, 91, 110, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 629 753 [⟨13, 5592, false, 269, 175, 100⟩, ⟨17, 14812, false, 127, 0, 100⟩] [⟨13, 9523, 0, 176, 99, 100⟩, ⟨17, 16194, 0, 112, 78, 100⟩] (.k2 [(0, 500, [(0, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])]), .active 753 1000 [⟨13, 7293, false, 239, 123, 100⟩, ⟨17, 14812, false, 127, 0, 100⟩] [⟨13, 8883, 1, 217, 0, 100⟩, ⟨17, 15160, 0, 134, 34, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 8934, false, 214, 102, 100⟩, ⟨17, 14890, false, 128, 16, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 9, 9], [(9, 48, [.active 0 0 [⟨15, 11691, false, 92, 0, 100⟩, ⟨17, 15990, false, 70, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], [(7, 18, [.active 0 0 [⟨13, 10590, false, 109, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], [(7, 28, [.active 0 0 [⟨15, 11656, false, 142, 0, 100⟩, ⟨17, 15137, false, 1188, 0, 1000⟩, ⟨19, 18159, false, 99, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2]])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 50, [.infeasLow 0 367 259 100, .active 367 525 [⟨21, 15696, false, 178, 0, 100⟩, ⟨31, 29800, false, 121, 0, 100⟩, ⟨33, 32264, false, 112, 0, 100⟩, ⟨35, 34692, false, 103, 0, 100⟩] [⟨17, 13578, 0, 183, 178, 100⟩, ⟨19, 16706, 0, 162, 170, 100⟩, ⟨21, 19508, 0, 142, 163, 100⟩, ⟨31, 30999, 0, 109, 150, 100⟩, ⟨33, 32999, 0, 110, 151, 100⟩, ⟨35, 34999, 0, 112, 151, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [[1, 3, 5]])]), (667, 833, [(0, 223, [[1, 3, 5]])]), (833, 1000, [(0, 140, [[1, 3, 5]])])])]), .active 525 604 [⟨17, 7525, false, 357, 335, 100⟩, ⟨19, 11629, false, 231, 95, 100⟩, ⟨21, 15696, false, 178, 0, 100⟩, ⟨31, 29800, false, 121, 0, 100⟩, ⟨33, 32264, false, 112, 0, 100⟩, ⟨35, 34692, false, 103, 0, 100⟩] [⟨17, 12342, 0, 199, 145, 100⟩, ⟨19, 15836, 0, 180, 138, 100⟩, ⟨21, 18767, 0, 162, 132, 100⟩, ⟨31, 30999, 0, 107, 114, 100⟩, ⟨33, 32999, 0, 108, 115, 100⟩, ⟨35, 34999, 0, 110, 115, 100⟩] (.k2 [(0, 250, [(0, 166, [(0, 139, [[1, 3, 4]])]), (166, 333, [(0, 223, [[1, 3, 5]])]), (333, 500, [(0, 250, [[1, 3, 5]])]), (500, 667, [(0, 250, [[1, 3, 5]])]), (667, 1000, [(0, 223, [[1, 3, 5]])])]), (250, 500, [(250, 458, [(0, 249, [])]), (458, 562, [(0, 250, [])]), (562, 614, [(0, 247, [])]), (614, 667, [(0, 238, [])]), (667, 750, [(0, 223, [])]), (750, 833, [(0, 188, [])]), (833, 1000, [(0, 140, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 604 683 [⟨17, 9075, false, 330, 261, 100⟩, ⟨19, 12429, false, 241, 113, 100⟩, ⟨21, 15784, false, 190, 28, 100⟩, ⟨31, 29800, false, 121, 0, 100⟩, ⟨33, 32264, false, 112, 0, 100⟩, ⟨35, 34692, false, 103, 0, 100⟩] [⟨17, 11573, 1, 256, 12, 100⟩, ⟨19, 15029, 0, 192, 112, 100⟩, ⟨21, 18130, 0, 175, 107, 100⟩, ⟨31, 30999, 0, 105, 86, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 87, 100⟩] (.k2 [(0, 500, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 683 1000 [⟨17, 10095, false, 321, 230, 100⟩, ⟨19, 13086, false, 247, 123, 100⟩, ⟨21, 16077, false, 201, 55, 100⟩, ⟨31, 29800, false, 121, 0, 100⟩, ⟨33, 32264, false, 112, 0, 100⟩, ⟨35, 34692, false, 103, 0, 100⟩] [⟨17, 11562, 1, 261, 0, 100⟩, ⟨19, 14567, 1, 233, 0, 100⟩, ⟨21, 17317, 1, 208, 0, 100⟩, ⟨31, 29962, 0, 125, 25, 100⟩, ⟨33, 32402, 0, 114, 23, 100⟩, ⟨35, 34812, 0, 1048, 210, 1000⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12417, false, 292, 171, 100⟩, ⟨19, 14900, false, 243, 122, 100⟩, ⟨21, 17383, false, 208, 88, 100⟩, ⟨31, 29801, false, 121, 1, 100⟩, ⟨33, 32264, false, 112, 0, 100⟩, ⟨35, 34692, false, 103, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 43, [.active 0 0 [⟨15, 8824, false, 157, 0, 100⟩, ⟨17, 13719, false, 138, 0, 100⟩, ⟨19, 16990, false, 120, 0, 100⟩, ⟨21, 19915, false, 104, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 53, [.active 0 0 [⟨17, 9140, false, 176, 0, 100⟩, ⟨19, 14668, false, 161, 0, 100⟩, ⟨21, 17971, false, 147, 0, 100⟩, ⟨29, 28754, false, 97, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_19_6_11_ok : checkProfileSCConeV2Ultra 6 11 (scCapConeV2_19 6 11) 10431 1000 certsV2_19_6_11 = true := by decide +kernel

def certsV2_19_6_12 : ProfileV3Certs := [
  ([3, 5, 5, 5, 11, 11], [(5, 15, [.active 0 0 [⟨13, 10789, false, 179, 0, 100⟩, ⟨15, 13709, false, 147, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 27, [.active 0 0 [⟨13, 8669, false, 142, 0, 100⟩, ⟨17, 16212, false, 91, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 50, [.infeasLow 0 397 228 100, .active 397 1000 [⟨19, 13795, false, 171, 0, 100⟩, ⟨21, 17354, false, 157, 0, 100⟩, ⟨31, 30792, false, 98, 0, 100⟩] [⟨17, 12500, 1, 227, 0, 100⟩, ⟨19, 15397, 1, 198, 0, 100⟩, ⟨21, 18112, 1, 173, 0, 100⟩, ⟨31, 30908, 0, 99, 20, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12869, false, 237, 120, 100⟩, ⟨19, 15443, false, 197, 81, 100⟩, ⟨21, 18017, false, 169, 53, 100⟩, ⟨31, 30792, false, 98, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 53, [.active 0 0 [⟨17, 12698, false, 153, 0, 100⟩, ⟨19, 16232, false, 136, 0, 100⟩, ⟨21, 19234, false, 120, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_19_6_12_ok : checkProfileSCConeV2Ultra 6 12 (scCapConeV2_19 6 12) 10431 1000 certsV2_19_6_12 = true := by decide +kernel

def certsV2_19_6_13 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 13], [(7, 30, [.active 0 0 [⟨13, 8669, false, 142, 0, 100⟩, ⟨17, 16212, false, 91, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 27, [.active 0 0 [⟨13, 12028, false, 77, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 50, [.active 0 0 [⟨17, 12787, false, 152, 0, 100⟩, ⟨19, 16294, false, 135, 0, 100⟩, ⟨21, 19287, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_19_6_13_ok : checkProfileSCConeV2Ultra 6 13 (scCapConeV2_19 6 13) 10431 1000 certsV2_19_6_13 = true := by decide +kernel

def certsV2_19_7_9 : ProfileV3Certs := [
  ([3, 5, 7, 7, 7, 7, 9], [(7, 47, [.infeasLow 0 428 200 100, .active 428 571 [⟨17, 11419, false, 166, 0, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18577, false, 135, 0, 100⟩] [⟨15, 12150, 0, 157, 145, 100⟩, ⟨17, 15381, 0, 132, 136, 100⟩, ⟨19, 18273, 0, 110, 129, 100⟩, ⟨21, 20999, 0, 94, 123, 100⟩] (.k3 [(0, 1000, [(0, 500, [[0, 5]]), (500, 625, []), (625, 687, []), (687, 750, []), (750, 812, []), (812, 875, []), (875, 937, []), (937, 1000, [])])]), .active 571 642 [⟨15, 6617, false, 297, 233, 100⟩, ⟨17, 11446, false, 172, 13, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18577, false, 135, 0, 100⟩] [⟨15, 11185, 0, 173, 121, 100⟩, ⟨17, 14689, 0, 149, 113, 100⟩, ⟨19, 17655, 0, 1271, 1065, 1000⟩, ⟨21, 20421, 0, 109, 101, 100⟩] (.k3 [(0, 500, [(0, 500, [[0, 5]]), (500, 1000, [[0, 4]])]), (500, 1000, [(0, 250, []), (250, 375, [[0, 5]]), (375, 500, [[0, 5]]), (500, 531, []), (531, 562, []), (562, 625, []), (625, 687, []), (687, 718, []), (718, 750, []), (750, 781, []), (781, 812, []), (812, 875, []), (875, 1000, [])])]), .active 642 714 [⟨15, 7878, false, 275, 183, 100⟩, ⟨17, 11724, false, 185, 43, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18577, false, 135, 0, 100⟩] [⟨15, 10228, 1, 217, 20, 100⟩, ⟨17, 14071, 0, 161, 93, 100⟩, ⟨19, 17141, 0, 139, 87, 100⟩, ⟨21, 19945, 0, 1205, 818, 1000⟩] (.k3 [(0, 500, [(0, 1000, [[0, 5]])]), (500, 750, [(0, 1000, [[0, 5]])]), (750, 1000, [(0, 250, []), (250, 375, []), (375, 437, []), (437, 500, []), (500, 1000, [])])]), .active 714 1000 [⟨15, 8729, false, 266, 164, 100⟩, ⟨17, 12089, false, 192, 60, 100⟩, ⟨19, 15449, false, 150, 0, 100⟩, ⟨21, 18577, false, 135, 0, 100⟩] [⟨15, 10185, 1, 226, 0, 100⟩, ⟨17, 13327, 1, 192, 0, 100⟩, ⟨19, 16177, 1, 164, 0, 100⟩, ⟨21, 18896, 1, 141, 3, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 10716, false, 240, 129, 100⟩, ⟨17, 13395, false, 192, 80, 100⟩, ⟨19, 16074, false, 160, 48, 100⟩, ⟨21, 18753, false, 137, 25, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([3, 5, 5, 7, 7, 7, 9], [(7, 39, [.active 0 0 [⟨13, 9275, false, 121, 0, 100⟩, ⟨15, 13389, false, 96, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([5, 5, 5, 5, 7, 7, 9], [(7, 47, [.active 0 0 [⟨15, 10233, false, 148, 0, 100⟩, ⟨17, 14302, false, 128, 0, 100⟩, ⟨19, 17470, false, 109, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([5, 5, 5, 7, 7, 7, 7], [(7, 55, [.active 0 0 [⟨17, 12652, false, 144, 0, 100⟩, ⟨19, 16248, false, 128, 0, 100⟩, ⟨21, 19284, false, 113, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_19_7_9_ok : checkProfileSCConeV2Ultra 7 9 (scCapConeV2_19 7 9) 10431 1000 certsV2_19_7_9 = true := by decide +kernel

def certsV2_19_7_10 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 9], [(7, 42, [.active 0 0 [⟨17, 13426, false, 143, 0, 100⟩, ⟨19, 16761, false, 125, 0, 100⟩, ⟨21, 19705, false, 109, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7, 9], [(7, 59, [.active 0 0 [⟨19, 14354, false, 165, 0, 100⟩, ⟨21, 17741, false, 151, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7], [(7, 56, [.infeasLow 0 298 330 100, .active 298 473 [⟨35, 32168, false, 154, 0, 100⟩, ⟨49, 48709, false, 106, 0, 100⟩] [⟨21, 16871, 0, 189, 197, 100⟩, ⟨35, 34998, 0, 107, 168, 100⟩, ⟨49, 48999, 0, 113, 170, 100⟩] (.k1 [[1, 2]]), .active 473 649 [⟨21, 10741, false, 347, 341, 100⟩, ⟨35, 32168, false, 154, 0, 100⟩, ⟨49, 48709, false, 106, 0, 100⟩] [⟨21, 14898, 1, 265, 0, 100⟩, ⟨35, 33640, 0, 140, 99, 100⟩, ⟨49, 48999, 0, 110, 91, 100⟩] (.k1 []), .active 649 1000 [⟨21, 13635, false, 339, 266, 100⟩, ⟨35, 32168, false, 154, 0, 100⟩, ⟨49, 48709, false, 106, 0, 100⟩] [⟨21, 14898, 1, 265, 0, 100⟩, ⟨35, 32579, 1, 163, 0, 100⟩, ⟨49, 48795, 0, 108, 18, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16252, false, 321, 201, 100⟩, ⟨35, 32505, false, 161, 40, 100⟩, ⟨49, 48709, false, 106, 0, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_19_7_10_ok : checkProfileSCConeV2Ultra 7 10 (scCapConeV2_19 7 10) 10431 1000 certsV2_19_7_10 = true := by decide +kernel

def certsV2_19_7_11 : ProfileV3Certs := [
  ([3, 3, 7, 7, 9, 9, 11], [(7, 15, [.active 0 0 [⟨13, 10533, false, 128, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7, 11], [(7, 43, [.active 0 0 [⟨17, 11621, false, 164, 0, 100⟩, ⟨19, 15558, false, 148, 0, 100⟩, ⟨21, 18666, false, 133, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7, 11], [(7, 60, [.infeasLow 0 380 245 100, .active 380 1000 [⟨19, 12279, false, 182, 0, 100⟩, ⟨21, 16473, false, 170, 0, 100⟩, ⟨31, 30221, false, 111, 0, 100⟩, ⟨33, 32683, false, 102, 0, 100⟩] [⟨17, 11975, 1, 247, 0, 100⟩, ⟨19, 14925, 1, 218, 0, 100⟩, ⟨21, 17655, 1, 193, 0, 100⟩, ⟨31, 30361, 0, 114, 23, 100⟩, ⟨33, 32803, 0, 103, 21, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12599, false, 267, 148, 100⟩, ⟨19, 15118, false, 223, 104, 100⟩, ⟨21, 17638, false, 191, 72, 100⟩, ⟨31, 30221, false, 111, 0, 100⟩, ⟨33, 32683, false, 102, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 9], [(7, 56, [.infeasLow 0 278 390 100, .active 278 458 [⟨35, 31005, false, 183, 0, 100⟩] [⟨21, 16131, 0, 227, 241, 100⟩, ⟨35, 34343, 0, 135, 201, 100⟩] (.k1 []), .active 458 639 [⟨21, 9394, false, 483, 607, 100⟩, ⟨35, 31005, false, 183, 0, 100⟩] [⟨21, 14182, 1, 319, 0, 100⟩, ⟨35, 32929, 0, 176, 123, 100⟩] (.k1 []), .active 639 1000 [⟨21, 12953, false, 437, 399, 100⟩, ⟨35, 31005, false, 183, 0, 100⟩] [⟨21, 14182, 1, 319, 0, 100⟩, ⟨35, 31868, 1, 206, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 15904, false, 405, 272, 100⟩, ⟨35, 31809, false, 202, 70, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], [(7, 49, [.infeasLow 0 346 284 100, .active 346 509 [⟨21, 13791, false, 192, 0, 100⟩, ⟨33, 31526, false, 130, 0, 100⟩, ⟨35, 33960, false, 121, 0, 100⟩] [⟨19, 16030, 0, 181, 187, 100⟩, ⟨21, 18915, 0, 162, 179, 100⟩, ⟨33, 32999, 0, 111, 159, 100⟩, ⟨35, 34999, 0, 112, 160, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 509 673 [⟨19, 10198, false, 296, 214, 100⟩, ⟨21, 14084, false, 214, 54, 100⟩, ⟨33, 31526, false, 130, 0, 100⟩, ⟨35, 33960, false, 121, 0, 100⟩] [⟨19, 13951, 1, 248, 25, 100⟩, ⟨21, 17288, 0, 194, 116, 100⟩, ⟨33, 32789, 0, 113, 92, 100⟩, ⟨35, 34999, 0, 108, 90, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3]])])])]), .active 673 1000 [⟨19, 12375, false, 296, 190, 100⟩, ⟨21, 15253, false, 240, 107, 100⟩, ⟨33, 31526, false, 130, 0, 100⟩, ⟨35, 33960, false, 121, 0, 100⟩] [⟨19, 13907, 1, 258, 0, 100⟩, ⟨21, 16710, 1, 234, 0, 100⟩, ⟨33, 31703, 0, 134, 27, 100⟩, ⟨35, 34113, 0, 124, 25, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14555, false, 282, 159, 100⟩, ⟨21, 16981, false, 242, 118, 100⟩, ⟨33, 31536, false, 130, 7, 100⟩, ⟨35, 33960, false, 121, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7], [(7, 56, [.infeasLow 0 320 297 100, .active 320 490 [⟨35, 33114, false, 135, 0, 100⟩] [⟨21, 17837, 0, 171, 180, 100⟩, ⟨35, 34999, 0, 106, 158, 100⟩] (.k1 []), .active 490 660 [⟨21, 12239, false, 268, 179, 100⟩, ⟨35, 33114, false, 135, 0, 100⟩] [⟨21, 15782, 1, 234, 17, 100⟩, ⟨35, 34387, 0, 119, 90, 100⟩] (.k1 []), .active 660 1000 [⟨21, 14366, false, 280, 179, 100⟩, ⟨35, 33114, false, 135, 0, 100⟩] [⟨21, 15758, 1, 241, 0, 100⟩, ⟨35, 33291, 1, 139, 3, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16597, false, 273, 155, 100⟩, ⟨35, 33194, false, 1364, 183, 1000⟩] [] (.k1 [])])])
]
theorem scCapConeV2_19_7_11_ok : checkProfileSCConeV2Ultra 7 11 (scCapConeV2_19 7 11) 10431 1000 certsV2_19_7_11 = true := by decide +kernel

def certsV2_19_8_10 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 9, 9], [(7, 42, [.active 0 0 [⟨17, 13878, false, 136, 0, 100⟩, ⟨19, 17117, false, 117, 0, 100⟩, ⟨21, 20033, false, 101, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7, 9], [(7, 55, [.infeasLow 0 304 321 100, .active 304 478 [⟨35, 32440, false, 148, 0, 100⟩, ⟨49, 48945, false, 101, 0, 100⟩] [⟨21, 17153, 0, 184, 192, 100⟩, ⟨35, 34999, 0, 106, 165, 100⟩, ⟨49, 48999, 0, 113, 167, 100⟩] (.k1 [[1, 2]]), .active 478 652 [⟨21, 11150, false, 323, 290, 100⟩, ⟨35, 32440, false, 148, 0, 100⟩, ⟨49, 48945, false, 101, 0, 100⟩] [⟨21, 15146, 1, 257, 3, 100⟩, ⟨35, 33849, 0, 134, 97, 100⟩, ⟨49, 48999, 0, 110, 90, 100⟩] (.k1 []), .active 652 1000 [⟨21, 13829, false, 322, 240, 100⟩, ⟨35, 32440, false, 148, 0, 100⟩, ⟨49, 48945, false, 101, 0, 100⟩] [⟨21, 15146, 1, 258, 0, 100⟩, ⟨35, 32773, 1, 156, 0, 100⟩, ⟨49, 48999, 0, 103, 17, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16343, false, 307, 187, 100⟩, ⟨35, 32686, false, 154, 34, 100⟩, ⟨49, 48945, false, 101, 0, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_19_8_10_ok : checkProfileSCConeV2Ultra 8 10 (scCapConeV2_19 8 10) 10431 1000 certsV2_19_8_10 = true := by decide +kernel

def certsV2_19_8_11 : ProfileV3Certs := [
  ([7, 7, 7, 7, 7, 7, 9, 11], [(7, 55, [.infeasLow 0 283 380 100, .active 283 462 [⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 16452, 0, 222, 236, 100⟩, ⟨35, 34514, 0, 129, 196, 100⟩] (.k1 []), .active 462 484 [⟨21, 9739, false, 449, 533, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 16021, 0, 226, 221, 100⟩, ⟨35, 34304, 0, 136, 184, 100⟩] (.k1 []), .active 484 489 [⟨21, 10348, false, 439, 492, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 15921, 0, 227, 218, 100⟩, ⟨35, 34258, 0, 137, 182, 100⟩] (.k1 []), .active 489 492 [⟨21, 10475, false, 437, 484, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 15861, 0, 228, 217, 100⟩, ⟨35, 34231, 0, 138, 180, 100⟩] (.k1 []), .active 492 495 [⟨21, 10549, false, 436, 480, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 15800, 0, 229, 215, 100⟩, ⟨35, 34204, 0, 139, 179, 100⟩] (.k1 []), .active 495 506 [⟨21, 10621, false, 435, 476, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 15575, 0, 231, 208, 100⟩, ⟨35, 34109, 0, 142, 173, 100⟩] (.k1 []), .active 506 551 [⟨21, 10876, false, 432, 461, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 14585, 0, 237, 184, 100⟩, ⟨35, 33747, 0, 153, 153, 100⟩] (.k1 []), .active 551 641 [⟨21, 11774, false, 423, 418, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 14439, 1, 312, 0, 100⟩, ⟨35, 33137, 0, 169, 120, 100⟩] (.k1 []), .active 641 1000 [⟨21, 13111, false, 416, 365, 100⟩, ⟨35, 31308, false, 178, 0, 100⟩] [⟨21, 14439, 1, 312, 0, 100⟩, ⟨35, 32046, 1, 198, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 15979, false, 387, 256, 100⟩, ⟨35, 31959, false, 194, 62, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9, 11], [(7, 48, [.infeasLow 0 353 275 100, .active 353 1000 [⟨21, 14570, false, 188, 0, 100⟩, ⟨33, 31783, false, 124, 0, 100⟩, ⟨35, 34213, false, 115, 0, 100⟩] [⟨19, 14141, 1, 250, 0, 100⟩, ⟨21, 16922, 1, 225, 0, 100⟩, ⟨33, 31945, 0, 127, 25, 100⟩, ⟨35, 34353, 0, 117, 23, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 667, [(0, 250, [[1, 3]])]), (667, 833, [(0, 223, [[1, 3]])]), (833, 1000, [(0, 140, [])])])]), .active 1000 0 [⟨19, 14669, false, 268, 145, 100⟩, ⟨21, 17114, false, 230, 107, 100⟩, ⟨33, 31783, false, 124, 0, 100⟩, ⟨35, 34213, false, 115, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7, 11], [(7, 48, [.infeasLow 0 326 289 100, .active 326 494 [⟨35, 33378, false, 129, 0, 100⟩] [⟨21, 18107, 0, 166, 175, 100⟩, ⟨35, 34999, 0, 106, 155, 100⟩] (.k1 []), .active 494 663 [⟨21, 12694, false, 248, 140, 100⟩, ⟨35, 33378, false, 129, 0, 100⟩] [⟨21, 16039, 1, 225, 23, 100⟩, ⟨35, 34609, 0, 113, 88, 100⟩] (.k1 []), .active 663 1000 [⟨21, 14596, false, 265, 157, 100⟩, ⟨35, 33378, false, 129, 0, 100⟩] [⟨21, 15996, 1, 234, 0, 100⟩, ⟨35, 33512, 1, 132, 6, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16708, false, 260, 143, 100⟩, ⟨35, 33417, false, 130, 13, 100⟩] [] (.k1 [])])]),
  ([7, 7, 7, 7, 7, 7, 9, 9], [(7, 52, [.infeasLow 0 322 316 100, .active 322 1000 [⟨35, 33093, false, 142, 0, 100⟩] [⟨21, 15970, 1, 263, 0, 100⟩, ⟨35, 33297, 0, 148, 30, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16576, false, 287, 160, 100⟩, ⟨35, 33152, false, 143, 17, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_19_8_11_ok : checkProfileSCConeV2Ultra 8 11 (scCapConeV2_19 8 11) 10431 1000 certsV2_19_8_11 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `V3` Cells for `n = 20` (`k = 21`) -/

def certsV2_20_6_8 : ProfileV3Certs := [
  ([3, 5, 5, 5, 7, 7], [(5, 12, [.active 0 0 [⟨13, 10789, false, 179, 0, 100⟩, ⟨15, 13709, false, 147, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 7, 7], [(7, 24, [.active 0 0 [⟨11, 8649, false, 81, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([3, 5, 5, 5, 5, 7], [(7, 36, [.active 0 0 [⟨13, 9348, false, 120, 0, 100⟩, ⟨15, 13433, false, 95, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])])
]
theorem scCapConeV2_20_6_8_ok : checkProfileSCConeV2Ultra 6 8 (scCapConeV2_20 6 8) 12008 1000 certsV2_20_6_8 = true := by decide +kernel

def certsV2_20_6_9 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 31, [.infeasLow 0 500 167 100, .active 500 750 [⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 9286, 0, 182, 102, 100⟩, ⟨17, 16052, 0, 118, 81, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 750 1000 [⟨13, 7113, false, 252, 140, 100⟩, ⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 8735, 1, 224, 0, 100⟩, ⟨17, 14990, 0, 140, 35, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 8842, false, 223, 110, 100⟩, ⟨17, 14737, false, 134, 21, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 7], [(7, 26, [.active 0 0 [⟨13, 10998, false, 93, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 7], [(7, 36, [.active 0 0 [⟨15, 11870, false, 126, 0, 100⟩, ⟨17, 15376, false, 105, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([5, 5, 5, 5, 7, 7], [(7, 52, [.infeasLow 0 451 183 100, .active 451 1000 [⟨17, 12840, false, 151, 0, 100⟩, ⟨19, 16331, false, 134, 0, 100⟩] [⟨15, 10807, 1, 202, 0, 100⟩, ⟨17, 13881, 1, 168, 0, 100⟩, ⟨19, 16726, 1, 142, 1, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 11057, false, 207, 99, 100⟩, ⟨17, 13821, false, 166, 57, 100⟩, ⟨19, 16585, false, 138, 30, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_20_6_9_ok : checkProfileSCConeV2Ultra 6 9 (scCapConeV2_20 6 9) 12008 1000 certsV2_20_6_9 = true := by decide +kernel

def certsV2_20_6_10 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 9], [(7, 26, [.active 0 0 [⟨13, 9260, false, 134, 0, 100⟩, ⟨17, 16516, false, 84, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 55, [.infeasLow 0 351 277 100, .active 351 513 [⟨21, 14361, false, 189, 0, 100⟩, ⟨31, 29231, false, 135, 0, 100⟩, ⟨33, 31708, false, 126, 0, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [⟨17, 12904, 0, 197, 191, 100⟩, ⟨19, 16201, 0, 177, 183, 100⟩, ⟨21, 19062, 0, 157, 175, 100⟩, ⟨31, 30999, 0, 109, 156, 100⟩, ⟨33, 32999, 0, 111, 157, 100⟩, ⟨35, 34999, 0, 112, 158, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [[1, 3, 5]])]), (833, 1000, [(0, 140, [[1, 3, 5]])])])]), .active 513 553 [⟨17, 6601, false, 444, 505, 100⟩, ⟨19, 10537, false, 278, 181, 100⟩, ⟨21, 14473, false, 203, 34, 100⟩, ⟨31, 29231, false, 135, 0, 100⟩, ⟨33, 31708, false, 126, 0, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [⟨17, 12139, 0, 205, 171, 100⟩, ⟨19, 15696, 0, 186, 164, 100⟩, ⟨21, 18643, 0, 1680, 1578, 1000⟩, ⟨31, 30999, 0, 108, 136, 100⟩, ⟨33, 32999, 0, 110, 137, 100⟩, ⟨35, 34999, 0, 111, 137, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 5]])]), (333, 500, [(0, 250, [[1, 3, 5]])]), (500, 583, [(0, 250, [[1, 3, 5]])]), (583, 667, [(0, 244, [[1, 3, 5]])]), (667, 750, [(0, 223, [[1, 3, 5]])]), (750, 833, [(0, 188, [[1, 3, 5]])]), (833, 874, [(0, 140, [[1, 3, 5]])]), (874, 916, [(0, 111, [[1, 3, 5]])]), (916, 958, [(0, 77, [[1, 3, 5]])]), (958, 1000, [(0, 41, [[1, 3, 5]])])])]), .active 553 594 [⟨17, 7643, false, 408, 410, 100⟩, ⟨19, 11164, false, 279, 177, 100⟩, ⟨21, 14685, false, 212, 56, 100⟩, ⟨31, 29231, false, 135, 0, 100⟩, ⟨33, 31708, false, 126, 0, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [⟨17, 11236, 0, 212, 153, 100⟩, ⟨19, 15190, 0, 194, 147, 100⟩, ⟨21, 18241, 0, 177, 142, 100⟩, ⟨31, 30999, 0, 107, 118, 100⟩, ⟨33, 32999, 0, 109, 119, 100⟩, ⟨35, 34999, 0, 110, 119, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (250, 312, [(250, 1000, [(0, 250, [[3, 5]])])]), (312, 375, [(312, 1000, [(0, 250, [])])]), (375, 500, [(375, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 916, [(0, 140, [])]), (916, 1000, [(0, 77, [])])])]), .active 594 675 [⟨17, 8453, false, 388, 356, 100⟩, ⟨19, 11695, false, 281, 175, 100⟩, ⟨21, 14936, false, 220, 72, 100⟩, ⟨31, 29231, false, 135, 0, 100⟩, ⟨33, 31708, false, 126, 0, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [⟨17, 10970, 1, 279, 0, 100⟩, ⟨19, 14195, 0, 205, 119, 100⟩, ⟨21, 17510, 0, 189, 114, 100⟩, ⟨31, 30537, 0, 119, 93, 100⟩, ⟨33, 32946, 0, 108, 90, 100⟩, ⟨35, 34999, 0, 108, 90, 100⟩] (.k2 [(0, 500, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 675 1000 [⟨17, 9632, false, 369, 299, 100⟩, ⟨19, 12537, false, 284, 172, 100⟩, ⟨21, 15443, false, 230, 93, 100⟩, ⟨31, 29231, false, 135, 0, 100⟩, ⟨33, 31708, false, 126, 0, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [⟨17, 10970, 1, 279, 0, 100⟩, ⟨19, 14073, 1, 252, 0, 100⟩, ⟨21, 16861, 1, 228, 0, 100⟩, ⟨31, 29427, 0, 140, 28, 100⟩, ⟨33, 31875, 0, 129, 26, 100⟩, ⟨35, 34283, 0, 119, 24, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[1, 3, 5]])])])]), .active 1000 0 [⟨17, 12196, false, 327, 204, 100⟩, ⟨19, 14635, false, 272, 149, 100⟩, ⟨21, 17074, false, 233, 110, 100⟩, ⟨31, 29270, false, 136, 13, 100⟩, ⟨33, 31710, false, 126, 3, 100⟩, ⟨35, 34139, false, 117, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 48, [.infeasLow 0 447 186 100, .active 447 1000 [⟨17, 12633, false, 154, 0, 100⟩, ⟨19, 16187, false, 137, 0, 100⟩, ⟨21, 19195, false, 121, 0, 100⟩] [⟨15, 10703, 1, 206, 0, 100⟩, ⟨17, 13785, 1, 173, 0, 100⟩, ⟨19, 16629, 1, 146, 0, 100⟩, ⟨21, 19396, 0, 125, 25, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 10994, false, 213, 104, 100⟩, ⟨17, 13743, false, 170, 61, 100⟩, ⟨19, 16492, false, 142, 33, 100⟩, ⟨21, 19240, false, 122, 12, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 58, [.infeasLow 0 393 232 100, .active 393 1000 [⟨19, 13477, false, 174, 0, 100⟩, ⟨21, 17147, false, 161, 0, 100⟩, ⟨29, 28147, false, 111, 0, 100⟩, ⟨31, 30649, false, 101, 0, 100⟩] [⟨15, 8995, 1, 265, 0, 100⟩, ⟨17, 12371, 1, 232, 0, 100⟩, ⟨19, 15279, 1, 203, 0, 100⟩, ⟨21, 17998, 1, 178, 0, 100⟩, ⟨29, 28291, 0, 113, 23, 100⟩, ⟨31, 30770, 0, 103, 21, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [[0, 3, 5]])]), (1000, 1250, [(0, 500, [[0, 3, 5]])]), (1250, 1500, [(0, 469, [[3, 5]])]), (1500, 2000, [(0, 375, [])])])]), .active 1000 0 [⟨15, 10239, false, 305, 188, 100⟩, ⟨17, 12799, false, 244, 127, 100⟩, ⟨19, 15358, false, 204, 86, 100⟩, ⟨21, 17918, false, 175, 57, 100⟩, ⟨29, 28147, false, 111, 0, 100⟩, ⟨31, 30649, false, 101, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 7], [(7, 40, [.active 0 0 [⟨13, 10525, false, 102, 0, 100⟩, ⟨15, 14286, false, 77, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])])
]
theorem scCapConeV2_20_6_10_ok : checkProfileSCConeV2Ultra 6 10 (scCapConeV2_20 6 10) 12008 1000 certsV2_20_6_10 = true := by decide +kernel

def certsV2_20_6_11 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 11], [(7, 31, [.infeasLow 0 500 167 100, .active 500 750 [⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 9286, 0, 182, 102, 100⟩, ⟨17, 16052, 0, 118, 81, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 750 1000 [⟨13, 7112, false, 253, 140, 100⟩, ⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 8735, 1, 224, 0, 100⟩, ⟨17, 14990, 0, 140, 35, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 8842, false, 223, 110, 100⟩, ⟨17, 14736, false, 134, 21, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 9, 9], [(9, 63, [.active 0 0 [⟨15, 11143, false, 99, 0, 100⟩, ⟨17, 15578, false, 76, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], [(7, 23, [.active 0 0 [⟨13, 10296, false, 115, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 55, [.infeasLow 0 363 263 100, .active 363 522 [⟨21, 15412, false, 181, 0, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 13426, 0, 186, 181, 100⟩, ⟨19, 16588, 0, 165, 173, 100⟩, ⟨21, 19402, 0, 146, 166, 100⟩, ⟨31, 30999, 0, 109, 152, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 153, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 1000, [(0, 223, [[1, 3, 5]])])])]), .active 522 601 [⟨17, 7293, false, 3760, 3717, 1000⟩, ⟨19, 11355, false, 242, 114, 100⟩, ⟨21, 15412, false, 181, 0, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 12119, 0, 202, 147, 100⟩, ⟨19, 15693, 0, 184, 141, 100⟩, ⟨21, 18648, 0, 165, 135, 100⟩, ⟨31, 30999, 0, 107, 115, 100⟩, ⟨33, 32999, 0, 108, 116, 100⟩, ⟨35, 34999, 0, 110, 116, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 5]])]), (333, 500, [(0, 250, [[1, 3, 5]])]), (500, 583, [(0, 250, [[1, 3, 5]])]), (583, 667, [(0, 244, [[1, 3, 5]])]), (667, 750, [(0, 223, [[1, 3, 5]])]), (750, 791, [(0, 188, [[1, 3, 5]])]), (791, 833, [(0, 166, [[1, 3, 5]])]), (833, 874, [(0, 140, [[1, 3, 5]])]), (874, 916, [(0, 111, [[1, 3, 5]])]), (916, 958, [(0, 77, [[1, 3, 5]])]), (958, 1000, [(0, 41, [[1, 3, 5]])])])]), .active 601 681 [⟨17, 8910, false, 344, 283, 100⟩, ⟨19, 12240, false, 250, 127, 100⟩, ⟨21, 15569, false, 197, 38, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 11429, 1, 262, 8, 100⟩, ⟨19, 14842, 0, 195, 114, 100⟩, ⟨21, 17986, 0, 178, 109, 100⟩, ⟨31, 30897, 0, 108, 88, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 500, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 681 1000 [⟨17, 9979, false, 332, 246, 100⟩, ⟨19, 12948, false, 256, 134, 100⟩, ⟨21, 15918, false, 208, 64, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 11424, 1, 265, 0, 100⟩, ⟨19, 14449, 1, 238, 0, 100⟩, ⟨21, 17207, 1, 213, 0, 100⟩, ⟨31, 29833, 0, 128, 26, 100⟩, ⟨33, 32274, 0, 118, 24, 100⟩, ⟨35, 34682, 0, 108, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12361, false, 300, 178, 100⟩, ⟨19, 14833, false, 250, 129, 100⟩, ⟨21, 17306, false, 214, 93, 100⟩, ⟨31, 29667, false, 125, 4, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 48, [.infeasLow 0 465 173 100, .active 465 1000 [⟨17, 13478, false, 142, 0, 100⟩, ⟨19, 16801, false, 124, 0, 100⟩, ⟨21, 19741, false, 108, 0, 100⟩] [⟨15, 11158, 1, 188, 0, 100⟩, ⟨17, 14208, 1, 155, 0, 100⟩, ⟨19, 17065, 1, 129, 4, 100⟩, ⟨21, 19907, 0, 111, 22, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 11281, false, 189, 83, 100⟩, ⟨17, 14101, false, 151, 45, 100⟩, ⟨19, 16921, false, 126, 20, 100⟩, ⟨21, 19742, false, 108, 2, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 58, [.infeasLow 0 407 219 100, .active 407 1000 [⟨19, 14410, false, 164, 0, 100⟩, ⟨21, 17781, false, 150, 0, 100⟩, ⟨29, 28606, false, 100, 0, 100⟩] [⟨15, 9520, 1, 249, 0, 100⟩, ⟨17, 12776, 1, 215, 0, 100⟩, ⟨19, 15652, 1, 187, 0, 100⟩, ⟨21, 18365, 1, 162, 0, 100⟩, ⟨29, 28729, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10424, false, 277, 162, 100⟩, ⟨17, 13030, false, 222, 107, 100⟩, ⟨19, 15637, false, 185, 70, 100⟩, ⟨21, 18243, false, 158, 43, 100⟩, ⟨29, 28606, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_20_6_11_ok : checkProfileSCConeV2Ultra 6 11 (scCapConeV2_20 6 11) 12008 1000 certsV2_20_6_11 = true := by decide +kernel

def certsV2_20_6_12 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 11], [(7, 31, [.infeasLow 0 500 167 100, .active 500 750 [⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 9286, 0, 182, 102, 100⟩, ⟨17, 16052, 0, 118, 81, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 750 1000 [⟨13, 7112, false, 253, 140, 100⟩, ⟨17, 14616, false, 132, 0, 100⟩] [⟨13, 8735, 1, 224, 0, 100⟩, ⟨17, 14990, 0, 140, 35, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 8842, false, 223, 110, 100⟩, ⟨17, 14736, false, 134, 21, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 9, 9], [(9, 63, [.active 0 0 [⟨15, 11143, false, 99, 0, 100⟩, ⟨17, 15578, false, 76, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], [(7, 23, [.active 0 0 [⟨13, 10296, false, 115, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 55, [.infeasLow 0 363 263 100, .active 363 522 [⟨21, 15412, false, 181, 0, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 13426, 0, 186, 181, 100⟩, ⟨19, 16588, 0, 165, 173, 100⟩, ⟨21, 19402, 0, 146, 166, 100⟩, ⟨31, 30999, 0, 109, 152, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 153, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 1000, [(0, 223, [[1, 3, 5]])])])]), .active 522 601 [⟨17, 7293, false, 3760, 3717, 1000⟩, ⟨19, 11355, false, 242, 114, 100⟩, ⟨21, 15412, false, 181, 0, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 12119, 0, 202, 147, 100⟩, ⟨19, 15693, 0, 184, 141, 100⟩, ⟨21, 18648, 0, 165, 135, 100⟩, ⟨31, 30999, 0, 107, 115, 100⟩, ⟨33, 32999, 0, 108, 116, 100⟩, ⟨35, 34999, 0, 110, 116, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3, 5]])]), (333, 500, [(0, 250, [[1, 3, 5]])]), (500, 583, [(0, 250, [[1, 3, 5]])]), (583, 667, [(0, 244, [[1, 3, 5]])]), (667, 750, [(0, 223, [[1, 3, 5]])]), (750, 791, [(0, 188, [[1, 3, 5]])]), (791, 833, [(0, 166, [[1, 3, 5]])]), (833, 874, [(0, 140, [[1, 3, 5]])]), (874, 916, [(0, 111, [[1, 3, 5]])]), (916, 958, [(0, 77, [[1, 3, 5]])]), (958, 1000, [(0, 41, [[1, 3, 5]])])])]), .active 601 681 [⟨17, 8910, false, 344, 283, 100⟩, ⟨19, 12240, false, 250, 127, 100⟩, ⟨21, 15569, false, 197, 38, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 11429, 1, 262, 8, 100⟩, ⟨19, 14842, 0, 195, 114, 100⟩, ⟨21, 17986, 0, 178, 109, 100⟩, ⟨31, 30897, 0, 108, 88, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 500, [(0, 1000, [(0, 250, [[1, 3, 5]])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 681 1000 [⟨17, 9979, false, 332, 246, 100⟩, ⟨19, 12948, false, 256, 134, 100⟩, ⟨21, 15918, false, 208, 64, 100⟩, ⟨31, 29664, false, 125, 0, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [⟨17, 11424, 1, 265, 0, 100⟩, ⟨19, 14449, 1, 238, 0, 100⟩, ⟨21, 17207, 1, 213, 0, 100⟩, ⟨31, 29833, 0, 128, 26, 100⟩, ⟨33, 32274, 0, 118, 24, 100⟩, ⟨35, 34682, 0, 108, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12361, false, 300, 178, 100⟩, ⟨19, 14833, false, 250, 129, 100⟩, ⟨21, 17306, false, 214, 93, 100⟩, ⟨31, 29667, false, 125, 4, 100⟩, ⟨33, 32130, false, 115, 0, 100⟩, ⟨35, 34557, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], [(7, 48, [.infeasLow 0 465 173 100, .active 465 1000 [⟨17, 13478, false, 142, 0, 100⟩, ⟨19, 16801, false, 124, 0, 100⟩, ⟨21, 19741, false, 108, 0, 100⟩] [⟨15, 11158, 1, 188, 0, 100⟩, ⟨17, 14208, 1, 155, 0, 100⟩, ⟨19, 17065, 1, 129, 4, 100⟩, ⟨21, 19907, 0, 111, 22, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 11281, false, 189, 83, 100⟩, ⟨17, 14101, false, 151, 45, 100⟩, ⟨19, 16921, false, 126, 20, 100⟩, ⟨21, 19742, false, 108, 2, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 58, [.infeasLow 0 407 219 100, .active 407 1000 [⟨19, 14410, false, 164, 0, 100⟩, ⟨21, 17781, false, 150, 0, 100⟩, ⟨29, 28606, false, 100, 0, 100⟩] [⟨15, 9520, 1, 249, 0, 100⟩, ⟨17, 12776, 1, 215, 0, 100⟩, ⟨19, 15652, 1, 187, 0, 100⟩, ⟨21, 18365, 1, 162, 0, 100⟩, ⟨29, 28729, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10424, false, 277, 162, 100⟩, ⟨17, 13030, false, 222, 107, 100⟩, ⟨19, 15637, false, 185, 70, 100⟩, ⟨21, 18243, false, 158, 43, 100⟩, ⟨29, 28606, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_20_6_12_ok : checkProfileSCConeV2Ultra 6 12 (scCapConeV2_20 6 12) 12008 1000 certsV2_20_6_12 = true := by decide +kernel

def certsV2_20_6_13 : ProfileV3Certs := [
  ([3, 3, 5, 5, 11, 13], [(5, 10, [.active 0 0 [⟨11, 10135, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 7, 13], [(7, 27, [.active 0 0 [⟨13, 11445, false, 90, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 11], [(7, 31, [.active 0 0 [⟨13, 7229, false, 153, 0, 100⟩, ⟨17, 15782, false, 102, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 9], [(7, 23, [.active 0 0 [⟨13, 12028, false, 77, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], [(7, 55, [.infeasLow 0 388 237 100, .active 388 1000 [⟨19, 13081, false, 177, 0, 100⟩, ⟨21, 16906, false, 164, 0, 100⟩, ⟨31, 30489, false, 1046, 0, 1000⟩] [⟨17, 12225, 1, 237, 0, 100⟩, ⟨19, 15147, 1, 209, 0, 100⟩, ⟨21, 17869, 1, 184, 0, 100⟩, ⟨31, 30617, 0, 107, 21, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12722, false, 253, 135, 100⟩, ⟨19, 15266, false, 211, 93, 100⟩, ⟨21, 17811, false, 180, 63, 100⟩, ⟨31, 30489, false, 1046, 0, 1000⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], [(7, 58, [.active 0 0 [⟨17, 12033, false, 161, 0, 100⟩, ⟨19, 15799, false, 144, 0, 100⟩, ⟨21, 18865, false, 128, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
theorem scCapConeV2_20_6_13_ok : checkProfileSCConeV2Ultra 6 13 (scCapConeV2_20 6 13) 12008 1000 certsV2_20_6_13 = true := by decide +kernel

def certsV2_20_7_9 : ProfileV3Certs := [
  ([3, 3, 7, 7, 7, 7, 9], [(7, 26, [.active 0 0 [⟨13, 8668, false, 128, 0, 100⟩, ⟨17, 16377, false, 83, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 7, 9], [(7, 36, [.infeasLow 0 478 164 100, .active 478 739 [⟨15, 9608, false, 153, 0, 100⟩, ⟨17, 14000, false, 133, 0, 100⟩, ⟨19, 17217, false, 115, 0, 100⟩, ⟨21, 20127, false, 99, 0, 100⟩] [⟨13, 7952, 1, 212, 8, 100⟩, ⟨15, 12221, 0, 146, 82, 100⟩, ⟨17, 15489, 0, 121, 75, 100⟩, ⟨19, 18419, 0, 101, 70, 100⟩, ⟨21, 20999, 0, 90, 67, 100⟩] (.k3 [(0, 500, [(0, 1000, [[0, 1, 2, 6, 7]]), (1000, 1250, [[0, 1, 2, 6, 7]]), (1250, 1500, [[1, 2, 6, 7]]), (1500, 2000, [])]), (500, 625, [(0, 750, [[0, 1, 2, 6, 7]]), (750, 843, [[1, 2, 6, 7]]), (843, 937, [[1, 2, 6]]), (937, 1125, [[1, 2, 6]]), (1125, 1500, [[1, 2, 6]])]), (625, 750, [(0, 687, [[0, 1, 2, 6]]), (687, 730, [[1, 2, 6]]), (730, 773, [[1, 2, 6]]), (773, 859, [[1, 2, 6]]), (859, 1031, [[1, 2, 6]]), (1031, 1375, [[1, 2, 6]])]), (750, 875, [(0, 625, [[0, 1, 2, 6]]), (625, 937, [[1, 2, 6]]), (937, 1250, [[1, 2, 6]])]), (875, 1000, [(0, 562, [[0, 1, 2, 6]]), (562, 843, [[1, 2, 6]]), (843, 1125, [[2, 6]])])]), .active 739 1000 [⟨13, 6573, false, 276, 187, 100⟩, ⟨15, 10301, false, 176, 52, 100⟩, ⟨17, 14000, false, 133, 0, 100⟩, ⟨19, 17217, false, 115, 0, 100⟩, ⟨21, 20127, false, 99, 0, 100⟩] [⟨13, 7942, 1, 215, 0, 100⟩, ⟨15, 11477, 1, 174, 0, 100⟩, ⟨17, 14516, 1, 142, 0, 100⟩, ⟨19, 17417, 0, 119, 24, 100⟩, ⟨21, 20272, 0, 101, 20, 100⟩] (.k3 [(0, 1000, [(0, 2000, [[0, 1, 2, 6]])])]), .active 1000 0 [⟨13, 8629, false, 231, 127, 100⟩, ⟨15, 11506, false, 174, 69, 100⟩, ⟨17, 14383, false, 139, 35, 100⟩, ⟨19, 17259, false, 116, 11, 100⟩, ⟨21, 20127, false, 99, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])]),
  ([5, 5, 5, 5, 7, 7, 9], [(7, 52, [.infeasLow 0 418 209 100, .active 418 563 [⟨17, 10333, false, 172, 0, 100⟩, ⟨19, 14964, false, 157, 0, 100⟩, ⟨27, 26386, false, 103, 0, 100⟩] [⟨15, 11812, 0, 165, 152, 100⟩, ⟨17, 15117, 0, 140, 143, 100⟩, ⟨19, 18024, 0, 119, 135, 100⟩, ⟨27, 26999, 0, 104, 130, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [])]), (1000, 1500, [(0, 500, [])]), (1500, 2000, [(0, 375, [])])])]), .active 563 709 [⟨15, 6023, false, 344, 314, 100⟩, ⟨17, 10717, false, 193, 46, 100⟩, ⟨19, 14964, false, 157, 0, 100⟩, ⟨27, 26386, false, 103, 0, 100⟩] [⟨15, 9882, 1, 232, 13, 100⟩, ⟨17, 13698, 0, 169, 97, 100⟩, ⟨19, 16838, 0, 148, 91, 100⟩, ⟨27, 26999, 0, 100, 77, 100⟩] (.k2 [(0, 500, [(0, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])]), .active 709 1000 [⟨15, 8430, false, 292, 197, 100⟩, ⟨17, 11718, false, 210, 82, 100⟩, ⟨19, 15007, false, 164, 17, 100⟩, ⟨27, 26386, false, 103, 0, 100⟩] [⟨15, 9865, 1, 237, 0, 100⟩, ⟨17, 13057, 1, 204, 0, 100⟩, ⟨19, 15917, 1, 175, 0, 100⟩, ⟨27, 26518, 0, 105, 21, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10567, false, 258, 145, 100⟩, ⟨17, 13209, false, 206, 93, 100⟩, ⟨19, 15850, false, 172, 59, 100⟩, ⟨27, 26386, false, 103, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 7, 7, 7, 7, 7], [(7, 51, [.infeasLow 0 439 179 100, .active 439 1000 [⟨17, 12216, false, 149, 0, 100⟩, ⟨19, 15962, false, 133, 0, 100⟩, ⟨21, 19039, false, 118, 0, 100⟩] [⟨15, 10378, 1, 195, 0, 100⟩, ⟨17, 13568, 1, 166, 0, 100⟩, ⟨19, 16467, 1, 141, 0, 100⟩, ⟨21, 19235, 1, 122, 2, 100⟩] (.k3 [(0, 500, [(0, 500, []), (500, 750, [[0, 1, 4]]), (750, 875, [[0, 1, 4]]), (875, 1000, [[0, 1, 4]])]), (500, 1000, [(0, 500, [[0, 1, 4]]), (500, 625, [[0, 1, 4]]), (625, 687, [[1, 4]]), (687, 750, [[1, 4]]), (750, 781, [[1, 4]]), (781, 812, [[1, 4]]), (812, 843, [[1, 4]]), (843, 875, [[1, 4]]), (875, 906, [[1, 4]]), (906, 937, [[1, 4]]), (937, 1000, [[1, 4]])])]), .active 1000 0 [⟨15, 10935, false, 209, 107, 100⟩, ⟨17, 13669, false, 167, 65, 100⟩, ⟨19, 16403, false, 140, 37, 100⟩, ⟨21, 19137, false, 120, 17, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([3, 5, 5, 7, 7, 7, 7], [(7, 42, [.active 0 0 [⟨13, 10308, false, 99, 0, 100⟩, ⟨15, 14177, false, 77, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 2000, [])])])])])
]
theorem scCapConeV2_20_7_9_ok : checkProfileSCConeV2Ultra 7 9 (scCapConeV2_20 7 9) 12008 1000 certsV2_20_7_9 = true := by decide +kernel

def certsV2_20_7_10 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 9], [(7, 47, [.active 0 0 [⟨17, 12552, false, 155, 0, 100⟩, ⟨19, 16133, false, 138, 0, 100⟩, ⟨21, 19148, false, 122, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7], [(7, 62, [.infeasLow 0 288 346 100, .active 288 466 [⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 16325, 0, 197, 204, 100⟩, ⟨35, 34679, 0, 116, 175, 100⟩, ⟨49, 48999, 0, 114, 174, 100⟩] (.k1 []), .active 466 644 [⟨21, 10107, false, 392, 438, 100⟩, ⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 14458, 1, 275, 0, 100⟩, ⟨35, 33280, 0, 150, 103, 100⟩, ⟨49, 48999, 0, 110, 93, 100⟩] (.k1 []), .active 644 1000 [⟨21, 13320, false, 370, 314, 100⟩, ⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 14458, 1, 275, 0, 100⟩, ⟨35, 32254, 1, 175, 0, 100⟩, ⟨49, 48411, 0, 117, 20, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16107, false, 347, 225, 100⟩, ⟨35, 32215, false, 173, 52, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 7], [(7, 55, [.infeasLow 0 361 248 100, .active 361 1000 [⟨21, 15340, false, 170, 0, 100⟩, ⟨33, 32222, false, 109, 0, 100⟩, ⟨35, 34664, false, 100, 0, 100⟩] [⟨19, 14307, 1, 218, 0, 100⟩, ⟨21, 17124, 1, 196, 0, 100⟩, ⟨33, 32323, 0, 110, 18, 100⟩, ⟨35, 34751, 0, 102, 17, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 583, [(0, 250, [[1, 3]])]), (583, 667, [(0, 244, [[1, 3]])]), (667, 750, [(0, 223, [[1, 3]])]), (750, 833, [(0, 188, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 1000 0 [⟨19, 14874, false, 236, 123, 100⟩, ⟨21, 17353, false, 202, 89, 100⟩, ⟨33, 32222, false, 109, 0, 100⟩, ⟨35, 34664, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_20_7_10_ok : checkProfileSCConeV2Ultra 7 10 (scCapConeV2_20 7 10) 12008 1000 certsV2_20_7_10 = true := by decide +kernel

def certsV2_20_7_11 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 11], [(7, 48, [.active 0 0 [⟨17, 10534, false, 171, 0, 100⟩, ⟨19, 15039, false, 156, 0, 100⟩, ⟨21, 18253, false, 141, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 9], [(7, 62, [.infeasLow 0 271 404 100, .active 271 453 [⟨35, 30628, false, 188, 0, 100⟩] [⟨21, 15723, 0, 232, 247, 100⟩, ⟨35, 34145, 0, 143, 208, 100⟩] (.k1 []), .active 453 635 [⟨21, 8988, false, 526, 705, 100⟩, ⟨35, 30628, false, 188, 0, 100⟩] [⟨21, 13865, 1, 327, 0, 100⟩, ⟨35, 32688, 0, 183, 127, 100⟩] (.k1 []), .active 635 1000 [⟨21, 12751, false, 464, 441, 100⟩, ⟨35, 30646, false, 193, 14, 100⟩] [⟨21, 13865, 1, 327, 0, 100⟩, ⟨35, 31659, 1, 216, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 15819, false, 426, 293, 100⟩, ⟨35, 31639, false, 213, 80, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], [(7, 55, [.infeasLow 0 337 295 100, .active 337 502 [⟨21, 12464, false, 197, 0, 100⟩, ⟨33, 31218, false, 138, 0, 100⟩, ⟨35, 33660, false, 128, 0, 100⟩] [⟨19, 15739, 0, 189, 194, 100⟩, ⟨21, 18670, 0, 170, 187, 100⟩, ⟨33, 32999, 0, 111, 163, 100⟩, ⟨35, 34999, 0, 112, 164, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 125, [[1, 3]]), (125, 187, [[1, 3]]), (187, 250, [[1, 3]])])])]), .active 502 668 [⟨19, 9641, false, 327, 276, 100⟩, ⟨21, 13455, false, 234, 91, 100⟩, ⟨33, 31218, false, 138, 0, 100⟩, ⟨35, 33660, false, 128, 0, 100⟩] [⟨19, 13647, 1, 261, 18, 100⟩, ⟨21, 16910, 0, 201, 120, 100⟩, ⟨33, 32540, 0, 121, 96, 100⟩, ⟨35, 34919, 0, 111, 93, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 667, [(0, 250, [[1, 3]])]), (667, 750, [(0, 223, [[1, 3]])]), (750, 833, [(0, 188, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 668 1000 [⟨19, 12098, false, 318, 222, 100⟩, ⟨21, 14937, false, 258, 131, 100⟩, ⟨33, 31218, false, 138, 0, 100⟩, ⟨35, 33660, false, 128, 0, 100⟩] [⟨19, 13624, 1, 268, 0, 100⟩, ⟨21, 16456, 1, 244, 0, 100⟩, ⟨33, 31414, 0, 142, 28, 100⟩, ⟨35, 33829, 0, 132, 26, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14427, false, 300, 175, 100⟩, ⟨21, 16831, false, 257, 132, 100⟩, ⟨33, 31259, false, 138, 14, 100⟩, ⟨35, 33663, false, 129, 4, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7], [(7, 62, [.infeasLow 0 312 309 100, .active 312 484 [⟨35, 32795, false, 142, 0, 100⟩] [⟨21, 17521, 0, 178, 186, 100⟩, ⟨35, 34999, 0, 106, 161, 100⟩] (.k1 []), .active 484 656 [⟨21, 11701, false, 293, 229, 100⟩, ⟨35, 32795, false, 142, 0, 100⟩] [⟨21, 15477, 1, 245, 11, 100⟩, ⟨35, 34129, 0, 126, 93, 100⟩] (.k1 []), .active 656 1000 [⟨21, 14100, false, 299, 207, 100⟩, ⟨35, 32795, false, 142, 0, 100⟩] [⟨21, 15469, 1, 249, 0, 100⟩, ⟨35, 33038, 1, 147, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16471, false, 289, 170, 100⟩, ⟨35, 32942, false, 144, 25, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_20_7_11_ok : checkProfileSCConeV2Ultra 7 11 (scCapConeV2_20 7 11) 12008 1000 certsV2_20_7_11 = true := by decide +kernel

def certsV2_20_8_10 : ProfileV3Certs := [
  ([3, 7, 7, 7, 7, 7, 9, 9], [(7, 47, [.active 0 0 [⟨17, 12552, false, 155, 0, 100⟩, ⟨19, 16133, false, 138, 0, 100⟩, ⟨21, 19148, false, 122, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7, 9], [(7, 62, [.infeasLow 0 288 346 100, .active 288 466 [⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 16325, 0, 197, 204, 100⟩, ⟨35, 34679, 0, 116, 175, 100⟩, ⟨49, 48999, 0, 114, 174, 100⟩] (.k1 []), .active 466 644 [⟨21, 10107, false, 392, 438, 100⟩, ⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 14458, 1, 275, 0, 100⟩, ⟨35, 33280, 0, 150, 103, 100⟩, ⟨49, 48999, 0, 110, 93, 100⟩] (.k1 []), .active 644 1000 [⟨21, 13320, false, 370, 314, 100⟩, ⟨35, 31685, false, 162, 0, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [⟨21, 14458, 1, 275, 0, 100⟩, ⟨35, 32254, 1, 175, 0, 100⟩, ⟨49, 48411, 0, 117, 20, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16107, false, 347, 225, 100⟩, ⟨35, 32215, false, 173, 52, 100⟩, ⟨49, 48313, false, 115, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 7, 9], [(7, 54, [.infeasLow 0 361 248 100, .active 361 1000 [⟨21, 15340, false, 170, 0, 100⟩, ⟨33, 32222, false, 109, 0, 100⟩, ⟨35, 34664, false, 100, 0, 100⟩] [⟨19, 14307, 1, 218, 0, 100⟩, ⟨21, 17124, 1, 196, 0, 100⟩, ⟨33, 32323, 0, 110, 18, 100⟩, ⟨35, 34751, 0, 102, 17, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 583, [(0, 250, [[1, 3]])]), (583, 667, [(0, 244, [[1, 3]])]), (667, 750, [(0, 223, [[1, 3]])]), (750, 833, [(0, 188, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 1000 0 [⟨19, 14874, false, 236, 123, 100⟩, ⟨21, 17353, false, 202, 89, 100⟩, ⟨33, 32222, false, 109, 0, 100⟩, ⟨35, 34664, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
theorem scCapConeV2_20_8_10_ok : checkProfileSCConeV2Ultra 8 10 (scCapConeV2_20 8 10) 12008 1000 certsV2_20_8_10 = true := by decide +kernel

def certsV2_20_8_11 : ProfileV3Certs := [
  ([7, 7, 7, 7, 7, 7, 9, 11], [(7, 61, [.infeasLow 0 274 397 100, .active 274 455 [⟨35, 30766, false, 186, 0, 100⟩] [⟨21, 15870, 0, 230, 245, 100⟩, ⟨35, 34214, 0, 140, 205, 100⟩] (.k1 []), .active 455 637 [⟨21, 9139, false, 510, 668, 100⟩, ⟨35, 30766, false, 186, 0, 100⟩] [⟨21, 13981, 1, 324, 0, 100⟩, ⟨35, 32772, 0, 180, 125, 100⟩] (.k1 []), .active 637 1000 [⟨21, 12830, false, 454, 425, 100⟩, ⟨35, 30774, false, 189, 9, 100⟩] [⟨21, 13981, 1, 324, 0, 100⟩, ⟨35, 31734, 1, 212, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 15849, false, 418, 285, 100⟩, ⟨35, 31699, false, 209, 76, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9, 11], [(7, 54, [.infeasLow 0 340 291 100, .active 340 1000 [⟨21, 13027, false, 195, 0, 100⟩, ⟨33, 31329, false, 135, 0, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [⟨19, 13727, 1, 265, 0, 100⟩, ⟨21, 16548, 1, 241, 0, 100⟩, ⟨33, 31518, 0, 139, 28, 100⟩, ⟨35, 33931, 0, 129, 26, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 667, [(0, 250, [[1, 3]])]), (667, 833, [(0, 223, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 1000 0 [⟨19, 14472, false, 293, 169, 100⟩, ⟨21, 16884, false, 252, 127, 100⟩, ⟨33, 31356, false, 135, 11, 100⟩, ⟨35, 33768, false, 126, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([7, 7, 7, 7, 7, 7, 7, 11], [(7, 55, [.infeasLow 0 315 304 100, .active 315 486 [⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 17639, 0, 175, 184, 100⟩, ⟨35, 34999, 0, 106, 160, 100⟩] (.k1 []), .active 486 657 [⟨21, 11889, false, 284, 210, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15587, 1, 241, 13, 100⟩, ⟨35, 34224, 0, 124, 92, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14190, false, 292, 197, 100⟩, ⟨35, 32910, false, 139, 0, 100⟩] [⟨21, 15573, 1, 247, 0, 100⟩, ⟨35, 33128, 1, 144, 2, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16515, false, 283, 164, 100⟩, ⟨35, 33031, false, 142, 23, 100⟩] [] (.k1 [])])]),
  ([7, 7, 7, 7, 7, 7, 9, 9], [(7, 58, [.infeasLow 0 311 332 100, .active 311 1000 [⟨35, 32638, false, 153, 0, 100⟩] [⟨21, 15578, 1, 277, 0, 100⟩, ⟨35, 32933, 1, 161, 4, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16395, false, 312, 184, 100⟩, ⟨35, 32791, false, 156, 28, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV2_20_8_11_ok : checkProfileSCConeV2Ultra 8 11 (scCapConeV2_20 8 11) 12008 1000 certsV2_20_8_11 = true := by decide +kernel

/-- Universal table dominance check: `scCapConeV2_n r a ≤ scCapCone{n} r a` across all `n ∈ {17..20}`, `r ∈ {4..11}`, `a ∈ {r+1..n}`. -/
def checkDominatesRow (n : ℕ) (fNew fOld : ℕ → ℕ → ℕ) : Bool :=
  (List.range 8).all fun dr =>
    let r := dr + 4
    (List.range (n - r)).all fun da =>
      let a := da + (r + 1)
      decide (fNew r a ≤ fOld r a)

private lemma checkDominatesRow_sound {n : ℕ} {fNew fOld : ℕ → ℕ → ℕ}
    (h : checkDominatesRow n fNew fOld = true) {r a : ℕ}
    (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ n) :
    fNew r a ≤ fOld r a := by
  unfold checkDominatesRow at h
  have h1 := List.all_eq_true.mp h (r - 4) (List.mem_range.mpr (by omega))
  have hr_eq : r - 4 + 4 = r := by omega
  dsimp only at h1; rw [hr_eq] at h1
  have h2 := List.all_eq_true.mp h1 (a - (r + 1)) (List.mem_range.mpr (by omega))
  have ha_eq : a - (r + 1) + (r + 1) = a := by omega
  rw [ha_eq] at h2
  exact of_decide_eq_true h2

private theorem dominates_17_bool : checkDominatesRow 17 scCapConeV2_17 scCapCone17 = true := by decide +kernel
private theorem dominates_18_bool : checkDominatesRow 18 scCapConeV2_18 scCapCone18 = true := by decide +kernel
private theorem dominates_19_bool : checkDominatesRow 19 scCapConeV2_19 scCapCone19 = true := by decide +kernel
private theorem dominates_20_bool : checkDominatesRow 20 scCapConeV2_20 scCapCone20 = true := by decide +kernel

/-- **Universal Dominance:** `scCapConeV2_{17..20} r a ≤ scCapCone{17..20} r a` for every `(r, a)` with `4 ≤ r ≤ 11`, `r + 1 ≤ a ≤ n`. -/
theorem scCapConeV2_dominates_scCapCone :
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 17 → scCapConeV2_17 r a ≤ scCapCone17 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 18 → scCapConeV2_18 r a ≤ scCapCone18 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 19 → scCapConeV2_19 r a ≤ scCapCone19 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 20 → scCapConeV2_20 r a ≤ scCapCone20 r a) :=
  ⟨fun _ _ h1 h2 h3 h4 => checkDominatesRow_sound dominates_17_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRow_sound dominates_18_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRow_sound dominates_19_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRow_sound dominates_20_bool h1 h2 h3 h4⟩

/-- **Campaign A Wave 15 Headline Targets (`k = 18..21`):** All 9 headline `V3` reductions verified in-kernel. -/
theorem scCapConeV2_headline_targets :
    scCapConeV2_17 6 10 ≤ 26874 ∧ scCapConeV2_17 7 9 ≤ 195497 ∧
    scCapConeV2_18 6 10 ≤ 21533 ∧ scCapConeV2_18 6 11 ≤ 24489 ∧
    scCapConeV2_19 6 10 ≤ 20090 ∧ scCapConeV2_19 6 11 ≤ 20443 ∧
    scCapConeV2_20 6 10 ≤ 19142 ∧ scCapConeV2_20 6 11 ≤ 20123 ∧ scCapConeV2_20 7 9 ≤ 133948 := by
  decide +kernel

private def checkEqOutside (n : ℕ) (skip : List (ℕ × ℕ)) (fNew fOld : ℕ → ℕ → ℕ) : Bool :=
  (List.range 8).all fun dr =>
    let r := dr + 4
    (List.range (n - r)).all fun da =>
      let a := da + (r + 1)
      skip.contains (r, a) || decide (fNew r a = fOld r a)

private lemma checkEqOutside_sound {n : ℕ} {skip : List (ℕ × ℕ)} {fNew fOld : ℕ → ℕ → ℕ}
    (h : checkEqOutside n skip fNew fOld = true) {r a : ℕ}
    (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ n)
    (hnot : (r, a) ∉ skip) : fNew r a = fOld r a := by
  unfold checkEqOutside at h
  have h1 := List.all_eq_true.mp h (r - 4) (List.mem_range.mpr (by omega))
  have hr_eq : r - 4 + 4 = r := by omega
  dsimp only at h1; rw [hr_eq] at h1
  have h2 := List.all_eq_true.mp h1 (a - (r + 1)) (List.mem_range.mpr (by omega))
  have ha_eq : a - (r + 1) + (r + 1) = a := by omega
  rw [ha_eq] at h2
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2.resolve_left hnot

private def tightenedCellsV2_17 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11)]
private theorem scCapConeV2_17_eq_other_bool : checkEqOutside 17 tightenedCellsV2_17 scCapConeV2_17 scCapCone17 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v2 (`V3`) Gram-Determinant Cap Theorem (`n = 17`, `k = 18`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV2_17 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV2_17 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV2_17
  · simp only [tightenedCellsV2_17, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (7581 : ℝ) / (1000 : ℝ) ≤ rieszDelta 17 := by
      have h' := rieszDelta_seventeen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_7_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_7_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_17_8_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV2_of_ultra scCapConeV2_17_8_11_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV2_17 r a = scCapCone17 r a :=
      checkEqOutside_sound scCapConeV2_17_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone17 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV2_18 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11)]
private theorem scCapConeV2_18_eq_other_bool : checkEqOutside 18 tightenedCellsV2_18 scCapConeV2_18 scCapCone18 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v2 (`V3`) Gram-Determinant Cap Theorem (`n = 18`, `k = 19`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV2_18 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV2_18 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV2_18
  · simp only [tightenedCellsV2_18, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (8956 : ℝ) / (1000 : ℝ) ≤ rieszDelta 18 := by
      have h' := rieszDelta_eighteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_7_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_7_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_18_8_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV2_of_ultra scCapConeV2_18_8_11_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV2_18 r a = scCapCone18 r a :=
      checkEqOutside_sound scCapConeV2_18_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone18 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV2_19 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11)]
private theorem scCapConeV2_19_eq_other_bool : checkEqOutside 19 tightenedCellsV2_19 scCapConeV2_19 scCapCone19 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v2 (`V3`) Gram-Determinant Cap Theorem (`n = 19`, `k = 20`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV2_19 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV2_19 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV2_19
  · simp only [tightenedCellsV2_19, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
      have h' := rieszDelta_nineteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_7_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_7_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_19_8_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV2_of_ultra scCapConeV2_19_8_11_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV2_19 r a = scCapCone19 r a :=
      checkEqOutside_sound scCapConeV2_19_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone19 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV2_20 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11)]
private theorem scCapConeV2_20_eq_other_bool : checkEqOutside 20 tightenedCellsV2_20 scCapConeV2_20 scCapCone20 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v2 (`V3`) Gram-Determinant Cap Theorem (`n = 20`, `k = 21`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV2_20 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV2_20 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV2_20
  · simp only [tightenedCellsV2_20, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
      have h' := rieszDelta_twenty_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_7_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_7_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV2_of_ultra scCapConeV2_20_8_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV2 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV2_of_ultra scCapConeV2_20_8_11_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV2_20 r a = scCapCone20 r a :=
      checkEqOutside_sound scCapConeV2_20_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone20 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

end VerifiedTablesV2

end LonelyRunner.RelationCapsSpecConeV2
