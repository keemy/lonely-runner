module

public import LonelyRunner.Sieve.SpecConeV5Shards.Theorems

@[expose] public section

/-!
# Shared Prefix Gram Infrastructure for Pure-Kernel `SpecConeV5` Checkers

Proves once, for arbitrary prefix rank `k ≤ r`, all shared lattice/Gram theorems used by
`exactGram3_v5`, `exactGram4_3333_v5`, `exactGram4_v5`, and `exactGram5_sym_v5`:
- Exact integer Gram matrix & quadratic form identities (`vecR_gramMat_eq_dotZ`, `intNormSq_linComb_eq`)
- Master Cramer-Fischer cofactor & Hadamard box bounds (`gramMat_cramer_cofactor_bound`,
  `gramMat_cramer_hadamard_bound`, `gramMat_det_le_cofactor_mul_diag`)
- Off-diagonal inner-product bound (`offdiag_dotZ_bound`) & prefix determinant lower bound
- `safe_idx` distinct-support `D_0` lower bounds (both basis vectors and weight-3 `O_5` cosets)
- Sign/equal-weight-permutation normalization preserving greedy prefix spans (`sign_perm_basis`)
- Exact algebraic determinant formulas for `3×3`, `4×4`, and `5×5` Schur-complement Gram matrices
- Lex-positive canonicalization & `𝔽₂`-coset counting (`card_K_le_two_mul_cosets`)

Zero `sorry`, zero `native_decide`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2
open LonelyRunner.RelationCapsSpecConeV3

/-! ## §1. Basic Gram Matrix, Dot Product, and Quadratic Form Identities -/

section GramIdentities

/-- Entry `(i, j)` of the real Gram matrix of integer vectors `h` equals `(dotZ (h i) (h j) : ℝ)`. -/
lemma vecR_gramMat_eq_dotZ {k a : ℕ} (h : Fin k → Fin a → ℤ) (i j : Fin k) :
    gramMat (fun t => vecR (h t)) i j = (dotZ (h i) (h j) : ℝ) := by
  unfold gramMat dotVec dotZ vecR
  push_cast; rfl

/-- Integer Gram matrix `gramMatZ h i j = dotZ (h i) (h j)`. -/
def gramMatZ {k a : ℕ} (h : Fin k → Fin a → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => dotZ (h i) (h j)

lemma gramMat_eq_map_gramMatZ {k a : ℕ} (h : Fin k → Fin a → ℤ) :
    gramMat (fun t => vecR (h t)) = (gramMatZ h).map (Int.cast : ℤ → ℝ) := by
  ext i j; exact vecR_gramMat_eq_dotZ h i j

lemma gramMat_det_eq_int_cast {k a : ℕ} (h : Fin k → Fin a → ℤ) :
    (gramMat (fun t => vecR (h t))).det = ((gramMatZ h).det : ℝ) := by
  rw [gramMat_eq_map_gramMatZ]
  exact (RingHom.map_det (Int.castRingHom ℝ) (gramMatZ h)).symm

/-- Exact quadratic form expansion for `intNormSq (∑ j, c j • h j)`. -/
lemma intNormSq_linComb_eq {k a : ℕ} (h : Fin k → Fin a → ℤ) (c : Fin k → ℤ) :
    (intNormSq (∑ j : Fin k, c j • h j) : ℤ) =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * dotZ (h i) (h j) := by
  rw [intNormSq_eq_dotZ]
  unfold dotZ
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Exact dot product of `h i` with a linear combination `∑ j, c j • h j`. -/
lemma dotZ_basis_linComb {k a : ℕ} (h : Fin k → Fin a → ℤ) (c : Fin k → ℤ) (i : Fin k) :
    dotZ (h i) (∑ j : Fin k, c j • h j) = ∑ j : Fin k, dotZ (h i) (h j) * c j := by
  unfold dotZ
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Exact dot product of two linear combinations `∑ i, c1 i • h i` and `∑ j, c2 j • h j`. -/
lemma dotZ_linComb_linComb {k a : ℕ} (h : Fin k → Fin a → ℤ) (c1 c2 : Fin k → ℤ) :
    dotZ (∑ i : Fin k, c1 i • h i) (∑ j : Fin k, c2 j • h j) =
      ∑ i : Fin k, ∑ j : Fin k, c1 i * dotZ (h i) (h j) * c2 j := by
  unfold dotZ
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Any integer linear combination of vectors orthogonal to `v` is orthogonal to `v`. -/
lemma linComb_orth_v {k a : ℕ} {v : Fin a → ℕ} {h : Fin k → Fin a → ℤ}
    (hh_orth : ∀ j : Fin k, ∑ t : Fin a, h j t * (v t : ℤ) = 0) (c : Fin k → ℤ) :
    ∑ t : Fin a, (∑ j : Fin k, c j • h j) t * (v t : ℤ) = 0 := by
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∑ t : Fin a, c j * h j t * (v t : ℤ) = c j * ∑ t : Fin a, h j t * (v t : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [h1, hh_orth j, mul_zero]

/-- If `dotZ x y ≠ 0`, then `supp x` and `supp y` are NOT disjoint. -/
lemma dotZ_ne_zero_imp_not_disjoint {a : ℕ} {x y : Fin a → ℤ} (h : dotZ x y ≠ 0) :
    ¬ Disjoint (supp x) (supp y) := by
  intro hdisj
  apply h
  rw [dotZ_eq_sum_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.sum_empty]

/-- Real `normSq` of `vecR z` equals `(intNormSq z : ℝ)`. -/
lemma normSq_vecR_eq_intNormSq {a : ℕ} (z : Fin a → ℤ) :
    normSq (vecR z) = (intNormSq z : ℝ) := by
  unfold normSq dotVec vecR intNormSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hR : ((z i).natAbs : ℝ) ^ 2 = ((z i : ℝ)) ^ 2 := by simp
  rw [hR, sq]

/-- Off-diagonal inner product bound for two linearly independent odd ternary relations `h_i, h_j`. -/
lemma offdiag_dotZ_bound {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {x y : Fin a → ℤ}
    (hx_r : x ∈ ternaryRels v) (hx_odd : Odd (l1Weight x))
    (hy_r : y ∈ ternaryRels v) (hy_odd : Odd (l1Weight y))
    (hne1 : x + y ≠ 0) (hne2 : x - y ≠ 0) :
    (dotZ x y).natAbs ≤ min (min (l1Weight x) (l1Weight y)) ((l1Weight x + l1Weight y) / 2 - 2) := by
  have hxt := (mem_ternaryRels.mp hx_r).1
  have hyt := (mem_ternaryRels.mp hy_r).1
  have hxo := (mem_ternaryRels.mp hx_r).2
  have hyo := (mem_ternaryRels.mp hy_r).2
  have hle_x : (dotZ x y).natAbs ≤ l1Weight x := by
    have hZ : |dotZ x y| ≤ ∑ i : Fin a, |x i| := by
      calc |dotZ x y| ≤ ∑ i : Fin a, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin a, |x i| := Finset.sum_le_sum fun i _ => by
            rcases hxt i with a1 | a1 | a1 <;> rcases hyt i with b1 | b1 | b1 <;> simp [a1, b1]
    have hL : (∑ i : Fin a, |x i|) = (l1Weight x : ℤ) := by
      unfold l1Weight; push_cast; rfl
    rw [hL] at hZ
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hZ)
  have hle_y : (dotZ x y).natAbs ≤ l1Weight y := by
    have hcomm : dotZ x y = dotZ y x := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    have hZ : |dotZ y x| ≤ ∑ i : Fin a, |y i| := by
      calc |dotZ y x| ≤ ∑ i : Fin a, |y i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin a, |y i| := Finset.sum_le_sum fun i _ => by
            rcases hyt i with a1 | a1 | a1 <;> rcases hxt i with b1 | b1 | b1 <;> simp [a1, b1]
    have hL : (∑ i : Fin a, |y i|) = (l1Weight y : ℤ) := by
      unfold l1Weight; push_cast; rfl
    rw [hL] at hZ
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hZ)
  have hsum_orth : ∑ i : Fin a, (x + y) i * (v i : ℤ) = 0 := by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; linarith
  have hsub_orth : ∑ i : Fin a, (x - y) i * (v i : ℤ) = 0 := by
    simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; linarith
  have hsq_add_ge3 : 3 ≤ intNormSq (x + y) := by
    by_contra hlt; exact normSq_two_false hv_pos hv_inj hsum_orth hne1 (by omega)
  have hsq_sub_ge3 : 3 ≤ intNormSq (x - y) := by
    by_contra hlt; exact normSq_two_false hv_pos hv_inj hsub_orth hne2 (by omega)
  have hsq_add_eq : (intNormSq (x + y) : ℤ) = (l1Weight x : ℤ) + (l1Weight y : ℤ) + 2 * dotZ x y := by
    rw [intNormSq_eq_dotZ]
    have h1 : dotZ (x + y) (x + y) = dotZ x x + dotZ y y + 2 * dotZ x y := by
      unfold dotZ; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [h1, ← intNormSq_eq_dotZ, ← intNormSq_eq_dotZ,
      intNormSq_eq_l1Weight_of_ternary hxt, intNormSq_eq_l1Weight_of_ternary hyt]
  have hsq_sub_eq : (intNormSq (x - y) : ℤ) = (l1Weight x : ℤ) + (l1Weight y : ℤ) - 2 * dotZ x y := by
    rw [intNormSq_eq_dotZ]
    have h1 : dotZ (x - y) (x - y) = dotZ x x + dotZ y y - 2 * dotZ x y := by
      unfold dotZ; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [h1, ← intNormSq_eq_dotZ, ← intNormSq_eq_dotZ,
      intNormSq_eq_l1Weight_of_ternary hxt, intNormSq_eq_l1Weight_of_ternary hyt]
  obtain ⟨m1, hm1⟩ := hx_odd
  obtain ⟨m2, hm2⟩ := hy_odd
  omega

end GramIdentities

/-! ## §2. Master Cramer-Fischer Cofactor & Hadamard Box Bounds -/

section CramerBox

/-- Index embedding `Fin (k - 1) ↪ Fin k` skipping index `i : Fin k`. -/
def skipFin {k : ℕ} (i : Fin k) : Fin (k - 1) ↪ Fin k where
  toFun := fun j => ⟨if j.1 < i.1 then j.1 else j.1 + 1, by have := j.2; have := i.2; split_ifs <;> omega⟩
  inj' := fun j1 j2 heq => by
    have hval := congrArg Fin.val heq
    dsimp only at hval
    split_ifs at hval <;> exact Fin.ext (by omega)

/-- **Master Cramer-Fischer Cofactor Bound (`gramMat_cramer_cofactor_bound`):**
For any `k`-tuple of vectors `h : Fin k → Fin a → ℤ`, integer coordinates `c : Fin k → ℤ`,
and index `i : Fin k`, writing `x = ∑ j, c j • h j`:
`det(G(h)) * (c i)^2 ≤ det(G(h ∘ skipFin i)) * intNormSq x`. -/
theorem gramMat_cramer_cofactor_bound {k a : ℕ} (h : Fin k → Fin a → ℤ)
    (c : Fin k → ℤ) (i : Fin k) :
    (gramMat (fun j => vecR (h j))).det * ((c i : ℝ) ^ 2) ≤
      (gramMat (fun j : Fin (k - 1) => vecR (h (skipFin i j)))).det *
        (intNormSq (∑ j : Fin k, c j • h j) : ℝ) := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  -- Build a bijection `σ : Fin k ≃ Fin k` sending `0..k-2` to `skipFin i` and `k-1` to `i`.
  let f : Fin k → Fin k := fun t =>
    if ht : t.1 < k - 1 then skipFin i ⟨t.1, ht⟩ else i
  have hf_inj : Function.Injective f := by
    intro t1 t2 heq
    dsimp only [f] at heq
    by_cases h1 : t1.1 < k - 1 <;> by_cases h2 : t2.1 < k - 1
    · simp only [h1, h2, ↓reduceDIte] at heq
      have := (skipFin i).injective heq
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq
      change (if t1.1 < i.1 then t1.1 else t1.1 + 1) = i.1 at hval
      split_ifs at hval <;> omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq
      change i.1 = (if t2.1 < i.1 then t2.1 else t2.1 + 1) at hval
      split_ifs at hval <;> omega
    · exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Define `u : Fin k → Fin a → ℝ` as `vecR (h (σ t))` for `t < k - 1`, and `vecR x` at `t = k - 1`.
  let x : Fin a → ℤ := ∑ j : Fin k, c j • h j
  let u : Fin k → Fin a → ℝ := fun t => if t.1 < k - 1 then vecR (h (σ t)) else vecR x
  -- Express `u` as `M *ᵥ (vecR ∘ h ∘ σ)` where `M` is lower-triangular with diag `(1, ..., 1, c i)`.
  let M : Matrix (Fin k) (Fin k) ℝ := fun r t =>
    if r.1 < k - 1 then (if r = t then 1 else 0) else (c (σ t) : ℝ)
  have hu_eq : ∀ r : Fin k, u r = ∑ t : Fin k, M r t • vecR (h (σ t)) := fun r => by
    dsimp only [u, M]
    by_cases hr : r.1 < k - 1
    · simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp
      · intro t _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    · simp only [hr, ↓reduceIte]
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR, x]
      push_cast
      rw [← Equiv.sum_comp σ (fun j : Fin k => (c j : ℝ) * (h j s : ℝ))]
  -- Hence `gramMat u = M * gramMat (vecR ∘ h ∘ σ) * Mᵀ`!
  have hgram_u : gramMat u = M * gramMat (fun t => vecR (h (σ t))) * Mᵀ := by
    ext r1 r2
    change dotVec (u r1) (u r2) = (M * gramMat (fun t => vecR (h (σ t))) * Mᵀ) r1 r2
    rw [hu_eq r1, hu_eq r2]
    simp only [gramMat, dotVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  -- Compute `M.det = c i`: `M` is lower triangular (`M r t = 0` whenever `r < t`).
  have hM_tri : M.IsLowerTriangular := by
    intro r t hrt
    have hr_lt : r.1 < k - 1 := by
      have : r.1 < t.1 := hrt
      omega
    have hne : r ≠ t := ne_of_lt hrt
    simp [M, hr_lt, hne]
  have hM_det : M.det = (c i : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M hM_tri]
    rw [Finset.prod_eq_single ⟨k - 1, by omega⟩]
    · have hσ_last : σ ⟨k - 1, by omega⟩ = i := by
        change f ⟨k - 1, by omega⟩ = i; simp [f]
      simp [M, hσ_last]
    · intro t _ hne
      have ht_lt : t.1 < k - 1 := by
        have : t.1 ≠ k - 1 := fun h => hne (Fin.ext h)
        omega
      simp [M, ht_lt]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- `det(gramMat (vecR ∘ h ∘ σ)) = det(gramMat (vecR ∘ h))`
  have hdet_perm : (gramMat (fun t => vecR (h (σ t)))).det = (gramMat (fun j => vecR (h j))).det := by
    have hsub : gramMat (fun t => vecR (h (σ t))) = (gramMat (fun j => vecR (h j))).submatrix σ σ := by
      ext r1 r2; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet_u_eq : (gramMat u).det = (gramMat (fun j => vecR (h j))).det * ((c i : ℝ) ^ 2) := by
    rw [hgram_u, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det, hdet_perm]; ring
  -- Apply Fischer `gramMat_det_le_prefix_mul_suffix` to `u` with prefix `k - 1` and suffix `{k - 1}`!
  have hfisch := gramMat_det_le_prefix_mul_suffix (by omega : k - 1 ≤ k) u
  have hpre_eq : (fun j : Fin (k - 1) => u ⟨j.1, by omega⟩) =
      fun j : Fin (k - 1) => vecR (h (skipFin i j)) := by
    funext j
    have hj : j.1 < k - 1 := j.2
    have hσj : σ ⟨j.1, by omega⟩ = skipFin i j := by
      change f ⟨j.1, by omega⟩ = skipFin i j; simp [f, hj]
    simp [u, hj, hσj]
  have hsuf_eq : ∏ m ∈ Finset.univ.filter (fun m : Fin k => k - 1 ≤ m.1), normSq (u m) =
      (intNormSq x : ℝ) := by
    have hfilt : Finset.univ.filter (fun m : Fin k => k - 1 ≤ m.1) = {⟨k - 1, by omega⟩} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_singleton]
    have hnot : ¬ (k - 1 < k - 1) := by omega
    simp only [u, hnot, ↓reduceIte, normSq_vecR_eq_intNormSq]
  rw [hdet_u_eq, hpre_eq, hsuf_eq] at hfisch
  exact hfisch

/-- Corollary 1: `det(G(h)) ≤ cof_ii * intNormSq (h i)`. -/
lemma gramMat_det_le_cofactor_mul_diag {k a : ℕ} (h : Fin k → Fin a → ℤ) (i : Fin k) :
    (gramMat (fun j => vecR (h j))).det ≤
      (gramMat (fun j : Fin (k - 1) => vecR (h (skipFin i j)))).det * (intNormSq (h i) : ℝ) := by
  have hcr := gramMat_cramer_cofactor_bound h (fun j => if j = i then 1 else 0) i
  have hsum : (∑ j : Fin k, (if j = i then (1 : ℤ) else 0) • h j) = h i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [hsum] at hcr
  simpa using hcr

/-- Corollary 2 (Hadamard Cramer box bound — ZERO `4×4` Bareiss determinants needed!):
`det(G(h)) * (c i)^2 ≤ (∏ j : Fin (k - 1), intNormSq (h (skipFin i j))) * intNormSq (∑ j, c j • h j)`. -/
lemma gramMat_cramer_hadamard_bound {k a : ℕ} (h : Fin k → Fin a → ℤ)
    (c : Fin k → ℤ) (i : Fin k) :
    (gramMat (fun j => vecR (h j))).det * ((c i : ℝ) ^ 2) ≤
      (∏ j : Fin (k - 1), (intNormSq (h (skipFin i j)) : ℝ)) *
        (intNormSq (∑ j : Fin k, c j • h j) : ℝ) := by
  refine le_trans (gramMat_cramer_cofactor_bound h c i) ?_
  have hhad := gramMat_det_le_prod_normSq (fun j : Fin (k - 1) => vecR (h (skipFin i j)))
  simp_rw [normSq_vecR_eq_intNormSq] at hhad
  exact mul_le_mul_of_nonneg_right hhad (Nat.cast_nonneg _)

/-- Integer square-root extraction: if `0 < det` and `det * m^2 ≤ cof * w`, then `m ≤ Nat.sqrt (w * cof / det)`. -/
lemma natAbs_le_sqrt_of_sq_mul_le {det cof w m : ℕ} (hdet : 0 < det)
    (hle : det * m ^ 2 ≤ cof * w) :
    m ≤ Nat.sqrt (w * cof / det) := by
  rw [Nat.le_sqrt]
  have h1 : m * m * det ≤ w * cof := by nlinarith
  exact (Nat.le_div_iff_mul_le hdet).mpr h1

/-- Integer `det` lower bound on any `k`-prefix of an `r`-basis with `det > T`. -/
lemma prefix_gram_det_ge {r k a T : ℕ} (hkr : k ≤ r)
    {h : Fin r → Fin a → ℤ}
    (hh_ter : ∀ j : Fin r, ∀ t : Fin a, h j t = -1 ∨ h j t = 0 ∨ h j t = 1)
    (hdet_gt : (T : ℝ) < (gramMat (fun j => vecR (h j))).det) :
    let hpre : Fin k → Fin a → ℤ := fun j => h ⟨j.1, by omega⟩
    let p_tail : ℕ := ∏ m ∈ Finset.univ.filter (fun m : Fin r => k ≤ m.1), l1Weight (h m)
    0 < (gramMatZ hpre).det ∧
    (T : ℤ) < (gramMatZ hpre).det * (p_tail : ℤ) ∧
    (0 < p_tail → ((T + p_tail - 1) / p_tail : ℕ) ≤ (gramMatZ hpre).det) := by
  intro hpre p_tail
  have hfisch := gramMat_det_le_prefix_mul_suffix hkr (fun j => vecR (h j))
  have hnorm : ∀ j : Fin r, normSq (vecR (h j)) = (l1Weight (h j) : ℝ) := fun j => by
    rw [normSq_vecR_eq_intNormSq, intNormSq_eq_l1Weight_of_ternary (hh_ter j)]
  simp only [hnorm] at hfisch
  have hlt_R : (T : ℝ) < ((gramMatZ hpre).det : ℝ) * (p_tail : ℝ) := by
    have h1 := lt_of_lt_of_le hdet_gt hfisch
    rw [gramMat_det_eq_int_cast hpre] at h1
    simpa [p_tail, Nat.cast_prod] using h1
  have hlt_Z : (T : ℤ) < (gramMatZ hpre).det * (p_tail : ℤ) := by exact_mod_cast hlt_R
  have hpos_det : 0 < (gramMatZ hpre).det := by
    have hp0 : (0 : ℤ) ≤ (p_tail : ℤ) := Nat.cast_nonneg _
    by_contra hle; push Not at hle
    have : (gramMatZ hpre).det * (p_tail : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp0
    omega
  refine ⟨hpos_det, hlt_Z, fun hp_pos => ?_⟩
  have hdiv : ((T + p_tail - 1) / p_tail : ℕ) * p_tail ≤ T + p_tail - 1 := Nat.div_mul_le_self _ _
  have hZ : (((T + p_tail - 1) / p_tail : ℕ) : ℤ) * (p_tail : ℤ) ≤ (T : ℤ) + (p_tail : ℤ) - 1 := by
    have : ((T + p_tail - 1) / p_tail : ℕ) * p_tail + 1 ≤ T + p_tail := by omega
    exact_mod_cast (by omega : (((T + p_tail - 1) / p_tail : ℕ) * p_tail : ℤ) ≤ (T : ℤ) + (p_tail : ℤ) - 1)
  nlinarith

end CramerBox

/-! ## §3. Exact Algebraic Determinants for `3×3`, `4×4`, and `5×5` Schur Complement -/

section ExactDets

/-- `3×3` symmetric determinant formula `cof3`. -/
def detSym3 (d0 d1 d2 g01 g02 g12 : ℤ) : ℤ :=
  d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)

lemma gramMatZ_det_fin3 {a : ℕ} (h : Fin 3 → Fin a → ℤ) :
    (gramMatZ h).det =
      detSym3 (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2))
              (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2)) := by
  have hsym : ∀ i j : Fin 3, dotZ (h i) (h j) = dotZ (h j) (h i) := fun i j =>
    Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [Matrix.det_fin_three]
  simp only [gramMatZ, detSym3, hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- `4×4` symmetric determinant and cofactors `(det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33)`. -/
def adjSym4 (d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 : ℤ) :
    ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let a00 := detSym3 d1 d2 d3 g12 g13 g23
  let a11 := detSym3 d0 d2 d3 g02 g03 g23
  let a22 := detSym3 d0 d1 d3 g01 g03 g13
  let a33 := detSym3 d0 d1 d2 g01 g02 g12
  let a01 := -(g01 * (d2 * d3 - g23 * g23) - g12 * (g02 * d3 - g23 * g03) + g13 * (g02 * g23 - d2 * g03))
  let a02 := g01 * (g12 * d3 - g23 * g13) - d1 * (g02 * d3 - g23 * g03) + g13 * (g02 * g13 - g12 * g03)
  let a03 := -(g01 * (g12 * g23 - d2 * g13) - d1 * (g02 * g23 - d2 * g03) + g12 * (g02 * g13 - g12 * g03))
  let a12 := -(d0 * (g12 * d3 - g23 * g13) - g01 * (g02 * d3 - g23 * g03) + g03 * (g02 * g13 - g12 * g03))
  let a13 := d0 * (g12 * g23 - d2 * g13) - g01 * (g02 * g23 - d2 * g03) + g02 * (g02 * g13 - g12 * g03)
  let a23 := -(d0 * (d1 * g23 - g12 * g13) - g01 * (g01 * g23 - g12 * g03) + g02 * (g01 * g13 - d1 * g03))
  let det4 := d0 * a00 + g01 * a01 + g02 * a02 + g03 * a03
  (det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33)

lemma gramMatZ_det_fin4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) :
    (gramMatZ h).det =
      (adjSym4 (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3))
               (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 0) (h 3))
               (dotZ (h 1) (h 2)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))).1 := by
  have hsym : ∀ i j : Fin 4, dotZ (h i) (h j) = dotZ (h j) (h i) := fun i j =>
    Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hM : gramMatZ h =
      Matrix.of ![![dotZ (h 0) (h 0), dotZ (h 0) (h 1), dotZ (h 0) (h 2), dotZ (h 0) (h 3)],
                  ![dotZ (h 0) (h 1), dotZ (h 1) (h 1), dotZ (h 1) (h 2), dotZ (h 1) (h 3)],
                  ![dotZ (h 0) (h 2), dotZ (h 1) (h 2), dotZ (h 2) (h 2), dotZ (h 2) (h 3)],
                  ![dotZ (h 0) (h 3), dotZ (h 1) (h 3), dotZ (h 2) (h 3), dotZ (h 3) (h 3)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gramMatZ] <;> exact hsym _ _
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, adjSym4, detSym3]
  ring

/-- **Exact `5×5` Schur-Complement Determinant Identity:**
`det(G_5) = d4 * det4 - (a33 * g34^2 + 2 * B_q * g34 + C_q)`. -/
def detSym5Schur (d0 d1 d2 d3 d4 g01 g02 g03 g04 g12 g13 g14 g23 g24 g34 : ℤ) : ℤ :=
  let (det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33) :=
    adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  let C_q := a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
    2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24)
  let B_q := a03 * g04 + a13 * g14 + a23 * g24
  d4 * det4 - (a33 * g34 * g34 + 2 * B_q * g34 + C_q)

set_option maxHeartbeats 600000 in
lemma gramMatZ_det_fin5 {a : ℕ} (h : Fin 5 → Fin a → ℤ) :
    (gramMatZ h).det =
      detSym5Schur
        (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3)) (dotZ (h 4) (h 4))
        (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 0) (h 3)) (dotZ (h 0) (h 4))
        (dotZ (h 1) (h 2)) (dotZ (h 1) (h 3)) (dotZ (h 1) (h 4))
        (dotZ (h 2) (h 3)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4)) := by
  have hsym : ∀ i j : Fin 5, dotZ (h i) (h j) = dotZ (h j) (h i) := fun i j =>
    Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hM : gramMatZ h =
      Matrix.of ![![dotZ (h 0) (h 0), dotZ (h 0) (h 1), dotZ (h 0) (h 2), dotZ (h 0) (h 3), dotZ (h 0) (h 4)],
                  ![dotZ (h 0) (h 1), dotZ (h 1) (h 1), dotZ (h 1) (h 2), dotZ (h 1) (h 3), dotZ (h 1) (h 4)],
                  ![dotZ (h 0) (h 2), dotZ (h 1) (h 2), dotZ (h 2) (h 2), dotZ (h 2) (h 3), dotZ (h 2) (h 4)],
                  ![dotZ (h 0) (h 3), dotZ (h 1) (h 3), dotZ (h 2) (h 3), dotZ (h 3) (h 3), dotZ (h 3) (h 4)],
                  ![dotZ (h 0) (h 4), dotZ (h 1) (h 4), dotZ (h 2) (h 4), dotZ (h 3) (h 4), dotZ (h 4) (h 4)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gramMatZ] <;> exact hsym _ _
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove,
    detSym5Schur, adjSym4, detSym3]
  simp
  ring

end ExactDets

/-! ## §4. `safe_idx` Distinct-Support `D_0` Lower Bounds -/

section SafeIdxD0

/-- Basis vectors `h i` for `i ∈ I` where `d_i ≤ 5 ∨ (∀ j, d_j = d_i → j = i)` have pairwise
distinct supports! -/
lemma safe_idx_supp_inj {k a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ t, 0 < v t) (hv_inj : Function.Injective v)
    {h : Fin k → Fin a → ℤ}
    (hh_r : ∀ i : Fin k, h i ∈ ternaryRels v)
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    {i j : Fin k}
    (hi_safe : l1Weight (h i) ≤ 5 ∨ ∀ t : Fin k, l1Weight (h t) = l1Weight (h i) → t = i)
    (hsupp : supp (h i) = supp (h j)) :
    i = j := by
  have hwt_eq : l1Weight (h j) = l1Weight (h i) := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_r j)).1),
        ← hsupp,
        supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_r i)).1)]
  rcases hi_safe with h5 | huniq
  · have hpm := o5_unique_supp hv_pos hv_inj (hh_r i) (hh_r j) hsupp h5
    by_contra hne
    rcases hpm with heq | hneg
    · have h0 := Fintype.linearIndependent_iff.mp hh_li
        (fun t => if t = j then (1 : ℚ) else if t = i then -1 else 0) (by
          rw [Finset.sum_eq_add j i (Ne.symm hne)]
          · simp only [↓reduceIte, hne, one_smul, neg_smul]
            funext u; simp [vecQ, heq]
          · intro t _ ht; simp [ht.1, ht.2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro hm; exact absurd (Finset.mem_univ _) hm) j
      simp at h0
    · have h0 := Fintype.linearIndependent_iff.mp hh_li
        (fun t => if t = j then (1 : ℚ) else if t = i then 1 else 0) (by
          rw [Finset.sum_eq_add j i (Ne.symm hne)]
          · simp only [↓reduceIte, hne, one_smul]
            funext u; simp [vecQ, hneg]
          · intro t _ ht; simp [ht.1, ht.2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro hm; exact absurd (Finset.mem_univ _) hm) j
      simp at h0
  · exact (huniq j hwt_eq).symm

/-- Weight-`w_e` `D_0` unit contribution of a support `S` of size `w_s`:
`((dNum + (w_e + w_s) * dDen) * 2^(nOdd - w_s - (w_e - 1)))` if `w_s + (w_e - 1) ≤ nOdd` else `0`. -/
def d0Unit (nOdd dNum dDen w_e w_s : ℕ) : ℕ :=
  if w_s + w_e - 1 ≤ nOdd then (dNum + (w_e + w_s) * dDen) * 2 ^ (nOdd - w_s - (w_e - 1)) else 0

lemma d0Unit_le_term {nOdd dNum dDen w_e w_s : ℕ} (hdDen : 0 < dDen) (hwe : 1 ≤ w_e)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) :
    (d0Unit nOdd dNum dDen w_e w_s : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
      (2 * (δ + (w_e : ℝ) + (w_s : ℝ)) / (2 : ℝ) ^ w_s) / (2 : ℝ) ^ w_e := by
  unfold d0Unit
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_lo
  split_ifs with hle
  · have hdd_pos : (0 : ℝ) < (dDen : ℝ) := Nat.cast_pos.mpr hdDen
    have hpow : (2 : ℝ) ^ nOdd = (2 : ℝ) ^ (nOdd - w_s - (w_e - 1)) * (2 : ℝ) ^ (w_s + w_e - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : 2 * (2 : ℝ) ^ (w_s + w_e - 1) = (2 : ℝ) ^ w_s * (2 : ℝ) ^ w_e := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hnum_le : ((dNum + (w_e + w_s) * dDen : ℕ) : ℝ) ≤ (dDen : ℝ) * (δ + (w_e : ℝ) + (w_s : ℝ)) := by
      have hd : (dNum : ℝ) ≤ δ * (dDen : ℝ) := (div_le_iff₀ hdd_pos).mp hδ_lo
      push_cast; nlinarith
    have h1 : (((dNum + (w_e + w_s) * dDen) * 2 ^ (nOdd - w_s - (w_e - 1)) : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) =
        ((dNum + (w_e + w_s) * dDen : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ (w_s + w_e - 1)) := by
      rw [hpow]; push_cast
      have hne : (2 : ℝ) ^ (nOdd - w_s - (w_e - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
    have h2 : (2 * (δ + (w_e : ℝ) + (w_s : ℝ)) / (2 : ℝ) ^ w_s) / (2 : ℝ) ^ w_e =
        ((dDen : ℝ) * (δ + (w_e : ℝ) + (w_s : ℝ))) / ((dDen : ℝ) * (2 : ℝ) ^ (w_s + w_e - 1)) := by
      rw [div_div, ← hpow2]
      have hne1 : (dDen : ℝ) ≠ 0 := ne_of_gt hdd_pos
      have hne2 : (2 : ℝ) ^ (w_s + w_e - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne1, hne2]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hnum_le (by positivity)
  · simp only [Nat.cast_zero, zero_div]; positivity

/-- Per-element `D_0(e) / 2^(l1Weight e)` lower bound from any injective family of hitting supports
in `K.image supp`. -/
lemma d0_div_ge_of_hitting_supps {a nOdd dNum dDen : ℕ} (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ)
    {K : Finset (Fin a → ℤ)} {e : Fin a → ℤ} (hwe : 1 ≤ l1Weight e)
    {S_hit : Finset (Finset (Fin a))}
    (hS_sub : S_hit ⊆ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S)) :
    ((∑ S ∈ S_hit, d0Unit nOdd dNum dDen (l1Weight e) S.card : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
      (∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
        2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ l1Weight e := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_lo
  rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun S _ => d0Unit_le_term hdDen hwe hδ_lo) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun S _ _ => by positivity

end SafeIdxD0

/-! ## §5. Lex-Positive Canonicalization & `𝔽₂`-Coset Counting -/

section CanonAndCosets

/-- Lex-positive predicate on `Fin k → ℤ`: first nonzero entry is positive. -/
def isLexPos {k : ℕ} (c : Fin k → ℤ) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → c j = 0) ∧ 0 < c i

lemma isLexPos_or_neg {k : ℕ} {c : Fin k → ℤ} (hne : c ≠ 0) :
    isLexPos c ∨ isLexPos (-c) := by
  classical
  have hneS : (Finset.univ.filter fun i : Fin k => c i ≠ 0).Nonempty := by
    by_contra hemp
    apply hne; funext i
    by_contra hci
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  let i0 := (Finset.univ.filter fun i : Fin k => c i ≠ 0).min' hneS
  have hi0_nz : c i0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hneS)).2
  have hprev : ∀ j : Fin k, j < i0 → c j = 0 := fun j hj => by
    by_contra hnz
    exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)) (not_le.mpr hj)
  rcases lt_or_gt_of_ne hi0_nz with hlt | hgt
  · exact Or.inr ⟨i0, fun j hj => by simp [hprev j hj], by simp; omega⟩
  · exact Or.inl ⟨i0, hprev, hgt⟩

lemma not_isLexPos_neg {k : ℕ} {c : Fin k → ℤ} (h : isLexPos c) : ¬ isLexPos (-c) := by
  rintro ⟨j, hj0, hjpos⟩
  obtain ⟨i, hi0, hipos⟩ := h
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hj0 i hij; simp at this; omega
  · simp at hjpos; omega
  · have := hi0 j hji; simp [this] at hjpos

/-- Bitmask of the mod-2 parity vector `parVec c` for `c : Fin k → ℤ`. -/
def parMask {k : ℕ} (c : Fin k → ℤ) : ℕ :=
  ∑ i : Fin k, if (c i).natAbs % 2 = 1 then 2 ^ i.1 else 0

lemma parMask_neg {k : ℕ} (c : Fin k → ℤ) : parMask (-c) = parMask c := by
  unfold parMask; refine Finset.sum_congr rfl fun i _ => by simp

lemma parMask_inj {k : ℕ} {c1 c2 : Fin k → ℤ} (h : parMask c1 = parMask c2) :
    parVec c1 = parVec c2 := by
  -- Proof by induction on `k` via uniqueness of binary representation!
  suffices hall : ∀ (m : ℕ) (f1 f2 : Fin m → Bool),
      (∑ i : Fin m, if f1 i then 2 ^ i.1 else 0) = (∑ i : Fin m, if f2 i then 2 ^ i.1 else 0) →
      f1 = f2 by
    exact hall k (parVec c1) (parVec c2) (by
      simpa [parMask, parVec] using h)
  intro m; induction m with
  | zero => intro f1 f2 _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro f1 f2 heq
    have hsplit : ∀ f : Fin (m + 1) → Bool,
        (∑ i : Fin (m + 1), if f i then 2 ^ i.1 else 0) =
        (if f 0 then 1 else 0) + 2 * (∑ i : Fin m, if f i.succ then 2 ^ i.1 else 0) := fun f => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit f1, hsplit f2] at heq
    have h0 : f1 0 = f2 0 := by cases h1 : f1 0 <;> cases h2 : f2 0 <;> simp [h1, h2] at heq ⊢ <;> omega
    have hrest : (∑ i : Fin m, if f1 i.succ then 2 ^ i.1 else 0) =
        (∑ i : Fin m, if f2 i.succ then 2 ^ i.1 else 0) := by
      cases h1 : f1 0 <;> cases h2 : f2 0 <;> simp [h1, h2] at heq h0 ⊢ <;> omega
    have htail := ih (fun i => f1 i.succ) (fun i => f2 i.succ) hrest
    funext i; refine Fin.cases h0 (fun j => congrFun htail j) i

/-- **Odd-parity of coordinates:** if `x = ∑ i, c i • h i` has `Odd (l1Weight x)` and every `h i`
is ternary of odd weight, then `(∑ i, (c i).natAbs) % 2 = 1`. -/
lemma linComb_odd_coords {k a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_ter : ∀ i : Fin k, ∀ t : Fin a, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hh_odd : ∀ i : Fin k, Odd (l1Weight (h i)))
    {c : Fin k → ℤ}
    (hx_ter : ∀ t : Fin a, (∑ i : Fin k, c i • h i) t = -1 ∨ (∑ i : Fin k, c i • h i) t = 0 ∨ (∑ i : Fin k, c i • h i) t = 1)
    (hx_odd : Odd (l1Weight (∑ i : Fin k, c i • h i))) :
    (∑ i : Fin k, (c i).natAbs) % 2 = 1 := by
  have hmod2 : ∀ z : ℤ, (z % 2 = 0 ↔ z.natAbs % 2 = 0) := fun z => by omega
  have hsum_mod : (∑ t : Fin a, (∑ i : Fin k, c i • h i) t) % 2 =
      (∑ i : Fin k, c i * (∑ t : Fin a, h i t)) % 2 := by
    congr 1
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hter_par : ∀ (z : Fin a → ℤ), (∀ t, z t = -1 ∨ z t = 0 ∨ z t = 1) →
      (∑ t : Fin a, z t) % 2 = ((l1Weight z : ℤ) % 2) := fun z hz => by
    have hdiff : Even ((l1Weight z : ℤ) - ∑ t : Fin a, z t) := by
      have h1 : (l1Weight z : ℤ) - ∑ t : Fin a, z t = ∑ t : Fin a, (((z t).natAbs : ℤ) - z t) := by
        unfold l1Weight; push_cast; rw [← Finset.sum_sub_distrib]
      rw [h1]
      refine Finset.sum_induction _ (fun s : ℤ => Even s) (fun _ _ ha hb => ha.add hb) ⟨0, by ring⟩ fun t _ => ?_
      rcases hz t with h | h | h <;> simp [h]
    obtain ⟨m, hm⟩ := hdiff; omega
  have hlhs : (∑ t : Fin a, (∑ i : Fin k, c i • h i) t) % 2 = 1 := by
    rw [hter_par _ hx_ter]; obtain ⟨m, hm⟩ := hx_odd; omega
  rw [hlhs] at hsum_mod
  have hdiff_c : Even ((∑ i : Fin k, ((c i).natAbs : ℤ)) - ∑ i : Fin k, c i * (∑ t : Fin a, h i t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (fun s : ℤ => Even s) (fun _ _ ha hb => ha.add hb) ⟨0, by ring⟩ fun i _ => ?_
    have hhi : (∑ t : Fin a, h i t) % 2 = 1 := by
      rw [hter_par _ (hh_ter i)]; obtain ⟨m, hm⟩ := hh_odd i; omega
    have h1 : ((c i).natAbs : ℤ) % 2 = (c i) % 2 := by omega
    have h2 : (c i * ∑ t : Fin a, h i t) % 2 = (c i) % 2 := by
      rw [Int.mul_emod, hhi, mul_one, Int.emod_emod]
    exact Int.even_iff.mpr (by omega)
  obtain ⟨m, hm⟩ := hdiff_c
  have hcast : (∑ i : Fin k, ((c i).natAbs : ℤ)) = ((∑ i : Fin k, (c i).natAbs : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast] at hm
  omega

/-- **`𝔽₂`-Coset Cardinality Bound (`card_K_le_two_mul_masks`):**
If `K ⊆ O` has unique support (`suppVec x = suppVec y → x = ±y`), `h : Fin k → Fin a → ℤ` are
linearly independent ternary odd relations, and every `x ∈ S` (`S ⊆ K`) can be written as
`x = ∑ i, c i • h i` with `parMask c ∈ Mset`, then `S.card ≤ 2 * Mset.card`! -/
lemma card_K_le_two_mul_masks {k a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    {S : Finset (Fin a → ℤ)}
    (hS_uniq : ∀ x ∈ S, ∀ y ∈ S, suppVec x = suppVec y → x = y ∨ x = -y)
    {Mset : Finset ℕ}
    (hS_cov : ∀ x ∈ S, ∃ c : Fin k → ℤ, x = ∑ i : Fin k, c i • h i ∧ parMask c ∈ Mset) :
    S.card ≤ 2 * Mset.card := by
  classical
  choose cOf hc_eq hc_mem using hS_cov
  let C : Finset (Fin k → ℤ) := S.attach.image fun x => cOf x.1 x.2
  have hinj_lin : ∀ c1 c2 : Fin k → ℤ,
      (∑ i : Fin k, c1 i • h i) = (∑ i : Fin k, c2 i • h i) → c1 = c2 := by
    intro c1 c2 heq
    funext i
    have h0 := Fintype.linearIndependent_iff.mp hh_li (fun j => (c1 j - c2 j : ℚ)) (by
      funext t
      have ht := congrFun heq t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ] at ht ⊢
      have h1 : ∑ j : Fin k, ((c1 j : ℚ) - (c2 j : ℚ)) * (h j t : ℚ) =
          (∑ j : Fin k, (c1 j : ℚ) * (h j t : ℚ)) - (∑ j : Fin k, (c2 j : ℚ) * (h j t : ℚ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have htQ : (∑ j : Fin k, (c1 j : ℚ) * (h j t : ℚ)) = ∑ j : Fin k, (c2 j : ℚ) * (h j t : ℚ) := by
        exact_mod_cast ht
      linarith) i
    exact_mod_cast sub_eq_zero.mp h0
  have hS_card_eq : S.card = C.card := by
    rw [← Finset.card_attach (s := S)]
    symm
    refine Finset.card_image_of_injective _ fun x1 x2 heq => Subtype.ext ?_
    rw [hc_eq x1.1 x1.2, hc_eq x2.1 x2.2, heq]
  have hC_f2 : ∀ c1 ∈ C, ∀ c2 ∈ C, parVec c1 = parVec c2 → c1 = c2 ∨ c1 = -c2 := by
    intro c1 hc1 c2 hc2 hpar
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hc2
    have hsupp_eq : suppVec x1.1 = suppVec x2.1 := by
      funext t
      have hmod : ∀ (x : Fin a → ℤ) (c : Fin k → ℤ), x = ∑ i : Fin k, c i • h i →
          suppVec x t = ∑ i : Fin k, (if parVec c i then (1 : ZMod 2) else 0) * suppVec (h i) t := by
        intro x c hxeq
        have ht_val : (x t : ZMod 2) = ∑ i : Fin k, (c i : ZMod 2) * (h i t : ZMod 2) := by
          rw [hxeq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        unfold suppVec
        rw [ht_val]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [parVec, decide_eq_true_eq]
        have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
        have hmod2 : (c i : ZMod 2) = ((c i % 2 : ℤ) : ZMod 2) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv (c i) 2]
          rw [Int.cast_add, Int.cast_mul, h2z, zero_mul, add_zero]
        by_cases h1 : (c i).natAbs % 2 = 1
        · simp only [h1, ↓reduceIte]
          have h2 : c i % 2 = 1 := by omega
          rw [hmod2, h2]; rfl
        · simp only [h1, ↓reduceIte]
          have h2 : c i % 2 = 0 := by omega
          rw [hmod2, h2]; rfl
      rw [hmod x1.1 _ (hc_eq x1.1 x1.2), hmod x2.1 _ (hc_eq x2.1 x2.2), hpar]
    rcases hS_uniq x1.1 x1.2 x2.1 x2.2 hsupp_eq with heq | hneg
    · left; exact hinj_lin _ _ (by rw [← hc_eq x1.1 x1.2, ← hc_eq x2.1 x2.2, heq])
    · right; refine hinj_lin _ _ ?_
      rw [← hc_eq x1.1 x1.2, hneg]
      conv_lhs => rw [hc_eq x2.1 x2.2]
      funext t; simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; simp
  have hcard1 := card_le_two_mul_parVec_image hC_f2
  have himg_le : (C.image parVec).card ≤ Mset.card := by
    have hmap_sub : C.image parMask ⊆ Mset := by
      intro m hm
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      exact hc_mem x.1 x.2
    have hbij : (C.image parVec).card ≤ (C.image parMask).card := by
      -- `parMask c1 = parMask c2 → parVec c1 = parVec c2`, so `C.image parVec` is a surjection from `C.image parMask`!
      have hsurj : C.image parVec ⊆ (C.image parMask).image
          (fun m => fun i : Fin k => decide ((m / 2 ^ i.1) % 2 = 1)) := by
        intro p hp
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_image.mpr ⟨parMask c, Finset.mem_image_of_mem _ hc, ?_⟩
        -- Prove `((parMask c) / 2^i) % 2 = 1 ↔ (c i).natAbs % 2 = 1`!
        have hbit : ∀ (m : ℕ) (f : Fin m → Bool) (i : Fin m),
            ((∑ j : Fin m, if f j then 2 ^ j.1 else 0) / 2 ^ i.1) % 2 = if f i then 1 else 0 := by
          intro m; induction m with
          | zero => intro f i; exact Fin.elim0 i
          | succ m ih =>
            intro f i
            have hsplit : (∑ j : Fin (m + 1), if f j then 2 ^ j.1 else 0) =
                (if f 0 then 1 else 0) + 2 * (∑ j : Fin m, if f j.succ then 2 ^ j.1 else 0) := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            rw [hsplit]
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.val_zero, pow_zero, Nat.div_one]
              cases f 0 <;> simp
            · intro j
              simp only [Fin.val_succ, pow_succ']
              rw [← Nat.div_div_eq_div_mul]
              have hdiv2 : ((if f 0 then 1 else 0) + 2 * ∑ t : Fin m, if f t.succ then 2 ^ t.1 else 0) / 2 =
                  ∑ t : Fin m, if f t.succ then 2 ^ t.1 else 0 := by
                cases f 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
              rw [hdiv2]; exact ih (fun t => f t.succ) j
        funext i
        have hb := hbit k (parVec c) i
        have hpm_eq : parMask c = ∑ j : Fin k, if parVec c j then 2 ^ j.1 else 0 := by
          unfold parMask parVec; refine Finset.sum_congr rfl fun j _ => by simp
        rw [hpm_eq, hb]
        cases parVec c i <;> decide
      exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    exact le_trans hbij (Finset.card_le_card hmap_sub)
  rw [hS_card_eq]
  exact le_trans hcard1 (Nat.mul_le_mul_left 2 himg_le)

end CanonAndCosets

/-! ## §6. Sign & Equal-Weight Permutation Normalization -/

section Normalization

/-- Applying signs `sgn : Fin k → ℤ` (`±1`) and an equal-weight permutation `σ : Equiv.Perm (Fin k)`
produces a basis `h' i = sgn i • h (σ i)` preserving weights, membership in `O`, linear independence,
Gram determinant, and every prefix span `span(h_0..h_{jw-1})` for `jw = (s.filter (· ≤ w)).length`! -/
def signPermBasis {k a : ℕ} (h : Fin k → Fin a → ℤ)
    (sgn : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) : Fin k → Fin a → ℤ :=
  fun i => sgn i • h (σ i)

lemma signPermBasis_props {k a : ℕ} {v : Fin a → ℕ}
    {h : Fin k → Fin a → ℤ}
    (hh_O : ∀ i : Fin k, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (sgn : Fin k → ℤ) (hsgn : ∀ i : Fin k, sgn i = 1 ∨ sgn i = -1)
    (σ : Equiv.Perm (Fin k))
    (hσ_wt : ∀ i : Fin k, l1Weight (h (σ i)) = l1Weight (h i)) :
    let h' := signPermBasis h sgn σ
    (∀ i : Fin k, h' i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) ∧
    (∀ i : Fin k, l1Weight (h' i) = l1Weight (h i)) ∧
    LinearIndependent ℚ (fun i => vecQ (h' i)) ∧
    (gramMatZ h').det = (gramMatZ h).det ∧
    (∀ (jw : ℕ) (hjw : jw ≤ k),
      (∀ i : Fin k, i.1 < jw → (σ i).1 < jw) →
      Submodule.span ℚ (Set.range fun i : Fin jw => vecQ (h' ⟨i.1, by omega⟩)) =
        Submodule.span ℚ (Set.range fun i : Fin jw => vecQ (h ⟨i.1, by omega⟩))) ∧
    (∀ (jw : ℕ) (hjw : jw ≤ k),
      (∀ i : Fin k, i.1 < jw → (σ i).1 < jw) →
      ∀ (x : Fin a → ℤ),
        (∃ c : Fin jw → ℤ, x = ∑ i : Fin jw, c i • h ⟨i.1, by omega⟩) →
        (∃ c' : Fin jw → ℤ, x = ∑ i : Fin jw, c' i • h' ⟨i.1, by omega⟩)) := by
  intro h'
  have hwt' : ∀ i : Fin k, l1Weight (h' i) = l1Weight (h i) := fun i => by
    dsimp only [h', signPermBasis]
    rcases hsgn i with h1 | h1 <;> rw [h1]
    · simpa using hσ_wt i
    · rw [neg_one_smul, l1Weight_neg, hσ_wt i]
  have hO' : ∀ i : Fin k, h' i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => by
    have ho := hh_O (σ i)
    have hr := (Finset.mem_filter.mp ho).1
    have hod := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨?_, by rw [hwt' i, ← hσ_wt i]; exact hod⟩
    dsimp only [h', signPermBasis]
    rcases hsgn i with h1 | h1 <;> rw [h1]
    · simpa using hr
    · rw [neg_one_smul]
      refine mem_ternaryRels.mpr ⟨fun t => ?_, ?_⟩
      · rcases (mem_ternaryRels.mp hr).1 t with c | c | c <;> simp [c]
      · have hs : ∑ t, (-h (σ i)) t * (v t : ℤ) = -(∑ t, h (σ i) t * (v t : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by simp
        rw [hs, (mem_ternaryRels.mp hr).2, neg_zero]
  have hli' : LinearIndependent ℚ (fun i => vecQ (h' i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j : Fin k, (g (σ.symm j) * (sgn (σ.symm j) : ℚ)) • vecQ (h j) = 0 := by
      rw [← Equiv.sum_comp σ (fun j => (g (σ.symm j) * (sgn (σ.symm j) : ℚ)) • vecQ (h j))]
      convert hg using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.symm_apply_apply, h', signPermBasis]
      funext t; simp [vecQ, mul_assoc]
    have h0 := Fintype.linearIndependent_iff.mp hh_li _ hg' (σ i)
    simp only [Equiv.symm_apply_apply] at h0
    have hsne : (sgn i : ℚ) ≠ 0 := by rcases hsgn i with h1 | h1 <;> simp [h1]
    exact (mul_eq_zero.mp h0).resolve_right hsne
  have hdet' : (gramMatZ h').det = (gramMatZ h).det := by
    let D : Matrix (Fin k) (Fin k) ℤ := Matrix.diagonal sgn
    have hGeq : gramMatZ h' = D * (gramMatZ h).submatrix σ σ * D := by
      ext i j
      dsimp only [D]
      simp only [gramMatZ, h', signPermBasis, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.submatrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold dotZ; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by simp; ring
    have hDdet : D.det * D.det = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => by rcases hsgn i with h1 | h1 <;> simp [h1]
    rw [hGeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    calc D.det * (gramMatZ h).det * D.det = (D.det * D.det) * (gramMatZ h).det := by ring
      _ = (gramMatZ h).det := by rw [hDdet, one_mul]
  -- Helper: if `σ` preserves `< jw`, then `σ` restricts to a bijection on `Fin jw`!
  have hσ_inv_lt : ∀ (jw : ℕ) (hjw : jw ≤ k),
      (∀ i : Fin k, i.1 < jw → (σ i).1 < jw) →
      ∀ i : Fin k, i.1 < jw → (σ.symm i).1 < jw := fun jw hjw hlt => by
    let S : Finset (Fin k) := Finset.univ.filter fun t : Fin k => t.1 < jw
    have himg : S.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt x (Finset.mem_filter.mp hx).2⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    intro i hi
    have hiS : i ∈ S.image σ := himg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hiS
    have hx_eq : σ.symm i = x := by rw [← hxe, Equiv.symm_apply_apply]
    rw [hx_eq]; exact (Finset.mem_filter.mp hx).2
  have hspan' : ∀ (jw : ℕ) (hjw : jw ≤ k),
      (∀ i : Fin k, i.1 < jw → (σ i).1 < jw) →
      Submodule.span ℚ (Set.range fun i : Fin jw => vecQ (h' ⟨i.1, by omega⟩)) =
        Submodule.span ℚ (Set.range fun i : Fin jw => vecQ (h ⟨i.1, by omega⟩)) := fun jw hjw hlt => by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have hsi : (σ ⟨i.1, by omega⟩).1 < jw := hlt ⟨i.1, by omega⟩ i.2
      have hvec : vecQ (h' ⟨i.1, by omega⟩) =
          (sgn ⟨i.1, by omega⟩ : ℚ) • vecQ (h ⟨(σ ⟨i.1, by omega⟩).1, by omega⟩) := by
        funext t; simp [h', signPermBasis, vecQ]
      dsimp only
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(σ ⟨i.1, by omega⟩).1, hsi⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have hsi : (σ.symm ⟨i.1, by omega⟩).1 < jw := hσ_inv_lt jw hjw hlt ⟨i.1, by omega⟩ i.2
      have hvec : vecQ (h ⟨i.1, by omega⟩) =
          (sgn ⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩ : ℚ) • vecQ (h' ⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩) := by
        funext t; simp only [h', signPermBasis, vecQ, Pi.smul_apply, smul_eq_mul, Fin.eta, Equiv.apply_symm_apply]
        rcases hsgn (σ.symm ⟨i.1, by omega⟩) with hs | hs <;> simp [hs]
      dsimp only
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(σ.symm ⟨i.1, by omega⟩).1, hsi⟩, rfl⟩)
  have hcomb' : ∀ (jw : ℕ) (hjw : jw ≤ k),
      (∀ i : Fin k, i.1 < jw → (σ i).1 < jw) →
      ∀ (x : Fin a → ℤ),
        (∃ c : Fin jw → ℤ, x = ∑ i : Fin jw, c i • h ⟨i.1, by omega⟩) →
        (∃ c' : Fin jw → ℤ, x = ∑ i : Fin jw, c' i • h' ⟨i.1, by omega⟩) := fun jw hjw hlt x ⟨c, hx⟩ => by
    refine ⟨fun i => sgn ⟨i.1, by omega⟩ * c ⟨(σ ⟨i.1, by omega⟩).1, hlt ⟨i.1, by omega⟩ i.2⟩, ?_⟩
    rw [hx]
    symm
    refine Finset.sum_bij (fun i _ => (⟨(σ ⟨i.1, by omega⟩).1, hlt ⟨i.1, by omega⟩ i.2⟩ : Fin jw))
      (fun _ _ => Finset.mem_univ _)
      (fun i1 _ i2 _ heq => by
        have h1 : σ ⟨i1.1, by omega⟩ = σ ⟨i2.1, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
        exact Fin.ext (by simpa using congrArg Fin.val (σ.injective h1)))
      (fun j _ => by
        have hsj := hσ_inv_lt jw hjw hlt ⟨j.1, by omega⟩ j.2
        refine ⟨⟨(σ.symm ⟨j.1, by omega⟩).1, hsj⟩, Finset.mem_univ _, Fin.ext ?_⟩
        simp)
      (fun i _ => by
        funext t
        simp only [h', signPermBasis, Pi.smul_apply, smul_eq_mul]
        rcases hsgn ⟨i.1, by omega⟩ with hs | hs <;> simp [hs])
  exact ⟨hO', hwt', hli', hdet', hspan', hcomb'⟩

/-- Sign-only normalization on `Fin 3`: ensures `g01 ≥ 0`, `g02 ≥ 0`, and `g01 = 0 → g12 ≥ 0`! -/
lemma exists_norm_signs_fin3 {a : ℕ} (h : Fin 3 → Fin a → ℤ) :
    ∃ (sgn : Fin 3 → ℤ), (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      let h' := signPermBasis h sgn (Equiv.refl _)
      0 ≤ dotZ (h' 0) (h' 1) ∧ 0 ≤ dotZ (h' 0) (h' 2) ∧
      (dotZ (h' 0) (h' 1) = 0 → 0 ≤ dotZ (h' 1) (h' 2)) := by
  let s1 : ℤ := if 0 ≤ dotZ (h 0) (h 1) then 1 else -1
  let s2_0 : ℤ := if 0 ≤ dotZ (h 0) (h 2) then 1 else -1
  let s2 : ℤ := if dotZ (h 0) (h 1) = 0 ∧ dotZ (h 0) (h 2) = 0 then (if 0 ≤ s1 * dotZ (h 1) (h 2) then 1 else -1) else s2_0
  -- Wait: if `g01 = 0` and `g02 ≠ 0`, flip `h 1` instead of `h 2` so `g02 ≥ 0` stays intact AND `g12 ≥ 0`!
  let s1' : ℤ := if dotZ (h 0) (h 1) = 0 then (if 0 ≤ s2_0 * dotZ (h 1) (h 2) then 1 else -1) else s1
  let sgn : Fin 3 → ℤ := ![1, s1', s2_0]
  have hsgn : ∀ i : Fin 3, sgn i = 1 ∨ sgn i = -1 := fun i => by
    fin_cases i
    · left; rfl
    · dsimp only [sgn, s1', s1, Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs <;> simp
    · dsimp only [sgn, s2_0, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs <;> simp
  refine ⟨sgn, hsgn, ?_, ?_, ?_⟩
  · have hdot : dotZ (signPermBasis h sgn (Equiv.refl _) 0) (signPermBasis h sgn (Equiv.refl _) 1) =
        s1' * dotZ (h 0) (h 1) := by
      unfold signPermBasis dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp [sgn]; ring
    rw [hdot]; dsimp only [s1', s1]; split_ifs <;> simp_all; omega
  · have hdot : dotZ (signPermBasis h sgn (Equiv.refl _) 0) (signPermBasis h sgn (Equiv.refl _) 2) =
        s2_0 * dotZ (h 0) (h 2) := by
      unfold signPermBasis dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp [sgn]; ring
    rw [hdot]; dsimp only [s2_0]; split_ifs <;> omega
  · intro h01
    have h01' : dotZ (h 0) (h 1) = 0 := by
      have hdot : dotZ (signPermBasis h sgn (Equiv.refl _) 0) (signPermBasis h sgn (Equiv.refl _) 1) =
          s1' * dotZ (h 0) (h 1) := by
        unfold signPermBasis dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp [sgn]; ring
      rw [hdot] at h01
      have hs1_ne : s1' ≠ 0 := by dsimp only [s1', s1]; split_ifs <;> decide
      exact (mul_eq_zero.mp h01).resolve_left hs1_ne
    have hdot : dotZ (signPermBasis h sgn (Equiv.refl _) 1) (signPermBasis h sgn (Equiv.refl _) 2) =
        s1' * (s2_0 * dotZ (h 1) (h 2)) := by
      unfold signPermBasis dotZ; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp [sgn]; ring
    rw [hdot]; simp only [s1', h01', ↓reduceIte]; split_ifs <;> omega

/-- Sign + equal-weight `(2, 3)` swap normalization on `Fin 4`:
ensures `g01 ≥ 0`, `g02 ≥ 0`, `g03 ≥ 0`, `(g01 = 0 → g12 ≥ 0)`, and `(d2 = d3 → g02 ≤ g03)`! -/
lemma exists_norm_fin4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) :
    ∃ (sgn : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)),
      (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      (∀ i, l1Weight (h (σ i)) = l1Weight (h i)) ∧
      (∀ jw : ℕ, (∀ i : Fin 4, ∀ j : Fin 4, i.1 < jw → jw ≤ j.1 → l1Weight (h i) < l1Weight (h j)) →
        ∀ i : Fin 4, i.1 < jw → (σ i).1 < jw) ∧
      let h' := signPermBasis h sgn σ
      0 ≤ dotZ (h' 0) (h' 1) ∧ 0 ≤ dotZ (h' 0) (h' 2) ∧ 0 ≤ dotZ (h' 0) (h' 3) ∧
      (dotZ (h' 0) (h' 1) = 0 → 0 ≤ dotZ (h' 1) (h' 2)) ∧
      (l1Weight (h 2) = l1Weight (h 3) → dotZ (h' 0) (h' 2) ≤ dotZ (h' 0) (h' 3)) := by
  let needSwap : Bool := decide (l1Weight (h 2) = l1Weight (h 3) ∧
    (dotZ (h 0) (h 3)).natAbs < (dotZ (h 0) (h 2)).natAbs)
  let σ : Equiv.Perm (Fin 4) := if needSwap then Equiv.swap (2 : Fin 4) (3 : Fin 4) else Equiv.refl _
  let h1 : Fin 4 → Fin a → ℤ := fun i => h (σ i)
  let s2 : ℤ := if 0 ≤ dotZ (h1 0) (h1 2) then 1 else -1
  let s3 : ℤ := if 0 ≤ dotZ (h1 0) (h1 3) then 1 else -1
  let s1 : ℤ := if dotZ (h1 0) (h1 1) = 0 then (if 0 ≤ s2 * dotZ (h1 1) (h1 2) then 1 else -1)
                else (if 0 ≤ dotZ (h1 0) (h1 1) then 1 else -1)
  let sgn : Fin 4 → ℤ := ![1, s1, s2, s3]
  have hsgn : ∀ i : Fin 4, sgn i = 1 ∨ sgn i = -1 := fun i => by
    fin_cases i
    · left; rfl
    · dsimp only [sgn, s1, Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs <;> simp
    · dsimp only [sgn, s2, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs <;> simp
    · dsimp only [sgn, s3]; simp [Matrix.cons_val]; exact le_or_gt _ _
  have hσ_wt : ∀ i : Fin 4, l1Weight (h (σ i)) = l1Weight (h i) := fun i => by
    dsimp only [σ, needSwap]
    by_cases hsw : l1Weight (h 2) = l1Weight (h 3) ∧ (dotZ (h 0) (h 3)).natAbs < (dotZ (h 0) (h 2)).natAbs
    · simp only [hsw, and_self, decide_true, ↓reduceIte]
      fin_cases i <;> simp [Equiv.swap_apply_def, hsw.1]
    · simp [hsw]
  have hσ_jw : ∀ jw : ℕ, (∀ i j : Fin 4, i.1 < jw → jw ≤ j.1 → l1Weight (h i) < l1Weight (h j)) →
      ∀ i : Fin 4, i.1 < jw → (σ i).1 < jw := fun jw hstrict i hi => by
    by_contra hge
    have hlt := hstrict i (σ i) hi (by omega)
    have heq := hσ_wt i
    omega
  have hdot_sp : ∀ i j : Fin 4, dotZ (signPermBasis h sgn σ i) (signPermBasis h sgn σ j) =
      sgn i * sgn j * dotZ (h1 i) (h1 j) := fun i j => by
    unfold signPermBasis dotZ; dsimp only [h1]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨sgn, σ, hsgn, hσ_wt, hσ_jw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdot_sp 0 1]; dsimp only [sgn, s1, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> simp_all; omega
  · rw [hdot_sp 0 2]; dsimp only [sgn, s2, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one]
    split_ifs <;> simp <;> omega
  · rw [hdot_sp 0 3]; change 0 ≤ 1 * s3 * dotZ (h1 0) (h1 3); dsimp only [s3]; split_ifs <;> omega
  · intro h01
    rw [hdot_sp 0 1] at h01
    have hs1_ne : sgn 0 * sgn 1 ≠ 0 := by
      rcases hsgn 0 with a0 | a0 <;> rcases hsgn 1 with a1 | a1 <;> simp [a0, a1]
    have h01' : dotZ (h1 0) (h1 1) = 0 := (mul_eq_zero.mp h01).resolve_left hs1_ne
    rw [hdot_sp 1 2]
    change s1 * s2 * dotZ (h1 1) (h1 2) ≥ 0
    simp only [s1, h01', ↓reduceIte]
    have hassoc : (if 0 ≤ s2 * dotZ (h1 1) (h1 2) then (1 : ℤ) else -1) * s2 * dotZ (h1 1) (h1 2) =
        (if 0 ≤ s2 * dotZ (h1 1) (h1 2) then (1 : ℤ) else -1) * (s2 * dotZ (h1 1) (h1 2)) := by ring
    rw [hassoc]; split_ifs <;> omega
  · intro hwt23
    rw [hdot_sp 0 2, hdot_sp 0 3]
    have h2 : sgn 0 * sgn 2 * dotZ (h1 0) (h1 2) = ((dotZ (h1 0) (h1 2)).natAbs : ℤ) := by
      change 1 * s2 * dotZ (h1 0) (h1 2) = _
      dsimp only [s2]; split_ifs <;> omega
    have h3 : sgn 0 * sgn 3 * dotZ (h1 0) (h1 3) = ((dotZ (h1 0) (h1 3)).natAbs : ℤ) := by
      change 1 * s3 * dotZ (h1 0) (h1 3) = _
      dsimp only [s3]; split_ifs <;> omega
    rw [h2, h3]
    dsimp only [h1, σ, needSwap]
    by_cases hlt : (dotZ (h 0) (h 3)).natAbs < (dotZ (h 0) (h 2)).natAbs
    · simp only [hwt23, hlt, and_self, decide_true, ↓reduceIte,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    · simp only [hwt23, hlt, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
      omega

/-- Sign + equal-weight `{2, 3, 4}` normalization on `Fin 5` (100% sound for ALL `g01`!):
- `g01, g02, g03, g04 ≥ 0`
- `g01 = 0 → g12 ≥ 0`
- `d2 = d3 → g02 ≤ g03 ∧ (g01 ≠ 0 → g02 = g03 → g12 ≤ g13)`
- `d3 = d4 → g03 ≤ g04 ∧ (g03 = g04 → g13 ≤ g14)`! -/
lemma exists_norm_fin5 {a : ℕ} (h : Fin 5 → Fin a → ℤ) :
    ∃ (sgn : Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5)),
      (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      (∀ i, l1Weight (h (σ i)) = l1Weight (h i)) ∧
      (∀ jw : ℕ, (∀ i j : Fin 5, i.1 < jw → jw ≤ j.1 → l1Weight (h i) < l1Weight (h j)) →
        ∀ i : Fin 5, i.1 < jw → (σ i).1 < jw) ∧
      let h' := signPermBasis h sgn σ
      0 ≤ dotZ (h' 0) (h' 1) ∧ 0 ≤ dotZ (h' 0) (h' 2) ∧
      0 ≤ dotZ (h' 0) (h' 3) ∧ 0 ≤ dotZ (h' 0) (h' 4) ∧
      (dotZ (h' 0) (h' 1) = 0 → 0 ≤ dotZ (h' 1) (h' 2)) ∧
      (l1Weight (h 2) = l1Weight (h 3) →
        dotZ (h' 0) (h' 2) ≤ dotZ (h' 0) (h' 3) ∧
        (dotZ (h' 0) (h' 1) ≠ 0 → dotZ (h' 0) (h' 2) = dotZ (h' 0) (h' 3) →
          dotZ (h' 1) (h' 2) ≤ dotZ (h' 1) (h' 3))) ∧
      (l1Weight (h 3) = l1Weight (h 4) →
        dotZ (h' 0) (h' 3) ≤ dotZ (h' 0) (h' 4) ∧
        (dotZ (h' 0) (h' 3) = dotZ (h' 0) (h' 4) → dotZ (h' 1) (h' 3) ≤ dotZ (h' 1) (h' 4))) := by
  let s0 : Fin 5 → ℤ := fun i => if i = 0 then 1 else if 0 ≤ dotZ (h 0) (h i) then 1 else -1
  have hs0 : ∀ i : Fin 5, s0 i = 1 ∨ s0 i = -1 := fun i => by
    dsimp only [s0]; split_ifs <;> simp
  let u : Fin 5 → Fin a → ℤ := fun i => s0 i • h i
  have hu_wt : ∀ i : Fin 5, l1Weight (u i) = l1Weight (h i) := fun i => by
    dsimp only [u]; rcases hs0 i with h1 | h1 <;> simp [h1, l1Weight_neg]
  have hu_0j : ∀ i : Fin 5, 0 ≤ dotZ (u 0) (u i) := fun i => by
    have hdot : dotZ (u 0) (u i) = s0 0 * s0 i * dotZ (h 0) (h i) := by
      unfold u dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp; ring
    rw [hdot]; dsimp only [s0]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, mul_one, one_mul, ← intNormSq_eq_dotZ]; exact Nat.cast_nonneg _
    · simp only [↓reduceIte, hi, one_mul]; split_ifs <;> omega
  let lexGt (a b : ℤ × ℤ) : Bool := decide (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 < a.2))
  let sort234 (f : Fin 5 → Fin a → ℤ) (key : Fin 5 → ℤ × ℤ) : Equiv.Perm (Fin 5) :=
    let σ1 := if decide (l1Weight (f 2) = l1Weight (f 3)) && lexGt (key 2) (key 3) then Equiv.swap (2 : Fin 5) 3 else Equiv.refl _
    let f1 := fun i => f (σ1 i)
    let k1 := fun i => key (σ1 i)
    let σ2 := if decide (l1Weight (f1 3) = l1Weight (f1 4)) && lexGt (k1 3) (k1 4) then Equiv.swap (3 : Fin 5) 4 else Equiv.refl _
    let f2 := fun i => f1 (σ2 i)
    let k2 := fun i => k1 (σ2 i)
    let σ3 := if decide (l1Weight (f2 2) = l1Weight (f2 3)) && lexGt (k2 2) (k2 3) then Equiv.swap (2 : Fin 5) 3 else Equiv.refl _
    σ3.trans (σ2.trans σ1)
  have hsort_props : ∀ (f : Fin 5 → Fin a → ℤ) (key : Fin 5 → ℤ × ℤ),
      let σ := sort234 f key
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ i, l1Weight (f (σ i)) = l1Weight (f i)) ∧
      (l1Weight (f 2) = l1Weight (f 3) →
        (key (σ 2)).1 ≤ (key (σ 3)).1 ∧ ((key (σ 2)).1 = (key (σ 3)).1 → (key (σ 2)).2 ≤ (key (σ 3)).2)) ∧
      (l1Weight (f 3) = l1Weight (f 4) →
        (key (σ 3)).1 ≤ (key (σ 4)).1 ∧ ((key (σ 3)).1 = (key (σ 4)).1 → (key (σ 3)).2 ≤ (key (σ 4)).2)) := by
    intro f key
    dsimp only [sort234]
    set c1 := decide (l1Weight (f 2) = l1Weight (f 3)) && lexGt (key 2) (key 3)
    set σ1 := if c1 then Equiv.swap (2 : Fin 5) 3 else Equiv.refl _
    have hσ1_0 : σ1 0 = 0 := by dsimp only [σ1]; split_ifs <;> rfl
    have hσ1_1 : σ1 1 = 1 := by dsimp only [σ1]; split_ifs <;> rfl
    have hσ1_wt : ∀ i, l1Weight (f (σ1 i)) = l1Weight (f i) := fun i => by
      dsimp only [σ1]; split_ifs with hc
      · have hw : l1Weight (f 2) = l1Weight (f 3) := by
          simp only [c1, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
        fin_cases i <;> simp [Equiv.swap_apply_def, hw]
      · rfl
    set c2 := decide (l1Weight (f (σ1 3)) = l1Weight (f (σ1 4))) && lexGt (key (σ1 3)) (key (σ1 4))
    set σ2 := if c2 then Equiv.swap (3 : Fin 5) 4 else Equiv.refl _
    have hσ2_0 : σ2 0 = 0 := by dsimp only [σ2]; split_ifs <;> rfl
    have hσ2_1 : σ2 1 = 1 := by dsimp only [σ2]; split_ifs <;> rfl
    have hσ2_wt : ∀ i, l1Weight (f (σ1 (σ2 i))) = l1Weight (f i) := fun i => by
      rw [hσ1_wt]; dsimp only [σ2]; split_ifs with hc
      · have hw : l1Weight (f 3) = l1Weight (f 4) := by
          simp only [c2, Bool.and_eq_true, decide_eq_true_eq, hσ1_wt] at hc; exact hc.1
        fin_cases i <;> simp [Equiv.swap_apply_def, hw]
      · rfl
    set c3 := decide (l1Weight (f (σ1 (σ2 2))) = l1Weight (f (σ1 (σ2 3)))) &&
              lexGt (key (σ1 (σ2 2))) (key (σ1 (σ2 3)))
    set σ3 := if c3 then Equiv.swap (2 : Fin 5) 3 else Equiv.refl _
    have hσ3_0 : σ3 0 = 0 := by dsimp only [σ3]; split_ifs <;> rfl
    have hσ3_1 : σ3 1 = 1 := by dsimp only [σ3]; split_ifs <;> rfl
    have hσ3_wt : ∀ i, l1Weight (f (σ1 (σ2 (σ3 i)))) = l1Weight (f i) := fun i => by
      rw [hσ2_wt]; dsimp only [σ3]; split_ifs with hc
      · have hw : l1Weight (f 2) = l1Weight (f 3) := by
          simp only [c3, Bool.and_eq_true, decide_eq_true_eq, hσ2_wt] at hc; exact hc.1
        fin_cases i <;> simp [Equiv.swap_apply_def, hw]
      · rfl
    refine ⟨by simp [hσ3_0, hσ2_0, hσ1_0], by simp [hσ3_1, hσ2_1, hσ1_1], fun i => hσ3_wt i, ?_, ?_⟩
    · intro hw23
      have hnot_gt : lexGt (key (σ1 (σ2 (σ3 2)))) (key (σ1 (σ2 (σ3 3)))) = false := by
        dsimp only [σ3, c3]
        simp only [hσ2_wt 2, hσ2_wt 3, hw23, decide_true, Bool.true_and]
        cases hlg : lexGt (key (σ1 (σ2 2))) (key (σ1 (σ2 3))) with
        | false => simpa using hlg
        | true =>
          simp only [↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right, lexGt, decide_eq_false_iff_not] at hlg ⊢
          have hlg' := of_decide_eq_true hlg; omega
      simp only [lexGt, decide_eq_false_iff_not] at hnot_gt
      simp only [Equiv.trans_apply]
      exact ⟨by omega, fun heq => by omega⟩
    · intro hw34
      have h12_le : l1Weight (f 2) = l1Weight (f 3) →
          ¬ ((key (σ1 3)).1 < (key (σ1 2)).1 ∨ (key (σ1 3)).1 = (key (σ1 2)).1 ∧ (key (σ1 3)).2 < (key (σ1 2)).2) := by
        intro hw23
        dsimp only [σ1, c1]; simp only [hw23, decide_true, Bool.true_and]
        cases hlg : lexGt (key 2) (key 3) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]; simp only [lexGt, decide_eq_false_iff_not] at hlg; exact hlg
        | true => simp only [↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]; simp only [lexGt, decide_eq_true_eq] at hlg; omega
      have h34_after2 :
          ¬ ((key (σ1 (σ2 4))).1 < (key (σ1 (σ2 3))).1 ∨
             (key (σ1 (σ2 4))).1 = (key (σ1 (σ2 3))).1 ∧ (key (σ1 (σ2 4))).2 < (key (σ1 (σ2 3))).2) := by
        dsimp only [σ2, c2]; simp only [hσ1_wt 3, hσ1_wt 4, hw34, decide_true, Bool.true_and]
        cases hlg : lexGt (key (σ1 3)) (key (σ1 4)) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]; simp only [lexGt, decide_eq_false_iff_not] at hlg; exact hlg
        | true => simp only [↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]; simp only [lexGt, decide_eq_true_eq] at hlg; omega
      have h24_after2 : l1Weight (f 2) = l1Weight (f 3) →
          ¬ ((key (σ1 (σ2 4))).1 < (key (σ1 (σ2 2))).1 ∨
             (key (σ1 (σ2 4))).1 = (key (σ1 (σ2 2))).1 ∧ (key (σ1 (σ2 4))).2 < (key (σ1 (σ2 2))).2) := by
        intro hw23
        have h12 := h12_le hw23
        dsimp only [σ2, c2]; simp only [hσ1_wt 3, hσ1_wt 4, hw34, decide_true, Bool.true_and]
        cases hlg : lexGt (key (σ1 3)) (key (σ1 4)) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
          simp only [lexGt, decide_eq_false_iff_not] at hlg; omega
        | true =>
          simp only [↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4),
            Equiv.swap_apply_right]
          omega
      have h34_final :
          ¬ ((key (σ1 (σ2 (σ3 4)))).1 < (key (σ1 (σ2 (σ3 3)))).1 ∨
             (key (σ1 (σ2 (σ3 4)))).1 = (key (σ1 (σ2 (σ3 3)))).1 ∧ (key (σ1 (σ2 (σ3 4)))).2 < (key (σ1 (σ2 (σ3 3)))).2) := by
        dsimp only [σ3]
        by_cases hc : c3 = true
        · simp only [hc, ↓reduceIte, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 5) ≠ 2) (by decide : (4 : Fin 5) ≠ 3)]
          have hw23 : l1Weight (f 2) = l1Weight (f 3) := by
            simp only [c3, Bool.and_eq_true, decide_eq_true_eq, hσ2_wt 2, hσ2_wt 3] at hc; exact hc.1
          exact h24_after2 hw23
        · simp only [hc]; exact h34_after2
      simp only [Equiv.trans_apply]
      exact ⟨by omega, fun heq => by omega⟩
  by_cases h01 : dotZ (u 0) (u 1) = 0
  · let σA := sort234 u (fun i => (dotZ (u 0) (u i), 0))
    have hA := hsort_props u (fun i => (dotZ (u 0) (u i), 0))
    let flip1 : ℤ := if 0 ≤ dotZ (u 1) (u (σA 2)) then 1 else -1
    have hflip1 : flip1 = 1 ∨ flip1 = -1 := by dsimp only [flip1]; split_ifs <;> simp
    let swap34 : Equiv.Perm (Fin 5) :=
      if decide (l1Weight (h 3) = l1Weight (h 4)) &&
         decide (dotZ (u 0) (u (σA 3)) = dotZ (u 0) (u (σA 4))) &&
         decide (flip1 * dotZ (u 1) (u (σA 4)) < flip1 * dotZ (u 1) (u (σA 3)))
      then Equiv.swap (3 : Fin 5) 4 else Equiv.refl _
    let σ : Equiv.Perm (Fin 5) := swap34.trans σA
    let sgn : Fin 5 → ℤ := fun i => (if i = 1 then flip1 else 1) * s0 (σ i)
    have hσ0 : σ 0 = 0 := by
      change σA (swap34 0) = 0; have hsw0 : swap34 0 = 0 := by dsimp only [swap34]; split_ifs <;> rfl
      rw [hsw0, hA.1]
    have hσ1 : σ 1 = 1 := by
      change σA (swap34 1) = 1; have hsw1 : swap34 1 = 1 := by dsimp only [swap34]; split_ifs <;> rfl
      rw [hsw1, hA.2.1]
    have hσ2 : σ 2 = σA 2 := by
      change σA (swap34 2) = σA 2; have hsw2 : swap34 2 = 2 := by dsimp only [swap34]; split_ifs <;> rfl
      rw [hsw2]
    have hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => by
      dsimp only [sgn]; rcases hs0 (σ i) with ha | ha <;> rcases hflip1 with hb | hb <;> split_ifs <;> simp [ha, hb]
    have hσ_wt : ∀ i, l1Weight (h (σ i)) = l1Weight (h i) := fun i => by
      change l1Weight (h (σA (swap34 i))) = l1Weight (h i)
      rw [← hu_wt, hA.2.2.1, hu_wt]
      dsimp only [swap34]; split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        fin_cases i <;> simp [Equiv.swap_apply_def, hc.1.1]
      · rfl
    have hσ_jw : ∀ jw : ℕ, (∀ i j : Fin 5, i.1 < jw → jw ≤ j.1 → l1Weight (h i) < l1Weight (h j)) →
        ∀ i : Fin 5, i.1 < jw → (σ i).1 < jw := fun jw hstrict i hi => by
      by_contra hge; have := hstrict i (σ i) hi (by omega); have := hσ_wt i; omega
    have hh'_eq : ∀ i, signPermBasis h sgn σ i = (if i = 1 then flip1 else 1) • u (σ i) := fun i => by
      funext t; simp [signPermBasis, sgn, u, mul_assoc]
    have hdot_0j : ∀ j : Fin 5, j ≠ 1 → dotZ (signPermBasis h sgn σ 0) (signPermBasis h sgn σ j) = dotZ (u 0) (u (σ j)) := fun j hj => by
      rw [hh'_eq 0, hh'_eq j, hσ0]; simp [hj]
    have hdot_01 : dotZ (signPermBasis h sgn σ 0) (signPermBasis h sgn σ 1) = 0 := by
      rw [hh'_eq 0, hh'_eq 1, hσ0, hσ1]
      simp only [Fin.isValue, show (0 : Fin 5) ≠ 1 by decide, ↓reduceIte, one_smul]
      have h1 : dotZ (u 0) (flip1 • u 1) = flip1 * dotZ (u 0) (u 1) := by
        unfold dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp; ring
      rw [h1, h01, mul_zero]
    have hdot_1j : ∀ j : Fin 5, j ≠ 1 → dotZ (signPermBasis h sgn σ 1) (signPermBasis h sgn σ j) = flip1 * dotZ (u 1) (u (σ j)) := fun j hj => by
      rw [hh'_eq 1, hh'_eq j, hσ1]
      unfold dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp [hj]; ring
    refine ⟨sgn, σ, hsgn, hσ_wt, hσ_jw, by rw [hdot_01],
      by rw [hdot_0j 2 (by decide)]; exact hu_0j _,
      by rw [hdot_0j 3 (by decide)]; exact hu_0j _,
      by rw [hdot_0j 4 (by decide)]; exact hu_0j _,
      fun _ => by rw [hdot_1j 2 (by decide), hσ2]; dsimp only [flip1]; split_ifs <;> omega,
      ?_, ?_⟩
    · intro hw23
      rw [hdot_0j 2 (by decide), hdot_0j 3 (by decide), hdot_01]
      refine ⟨?_, fun hne => absurd rfl hne⟩
      have h23 := (hA.2.2.2.1 (by rw [hu_wt, hu_wt]; exact hw23)).1
      rw [hσ2]
      dsimp only [σ, swap34]; split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        change dotZ (u 0) (u (σA 2)) ≤ dotZ (u 0) (u (σA (Equiv.swap 3 4 3)))
        rw [Equiv.swap_apply_left, ← hc.1.2]; exact h23
      · simpa using h23
    · intro hw34
      rw [hdot_0j 3 (by decide), hdot_0j 4 (by decide), hdot_1j 3 (by decide), hdot_1j 4 (by decide)]
      have h34 := (hA.2.2.2.2 (by rw [hu_wt, hu_wt]; exact hw34)).1
      dsimp only [σ, swap34]; split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨le_of_eq hc.1.2.symm, fun _ => le_of_lt hc.2⟩
      · simp only [Equiv.trans_apply, Equiv.refl_apply]
        refine ⟨h34, fun heq => ?_⟩
        by_contra hlt; push Not at hlt
        apply hc; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hw34, heq⟩, hlt⟩
  · let σ := sort234 u (fun i => (dotZ (u 0) (u i), dotZ (u 1) (u i)))
    have hS := hsort_props u (fun i => (dotZ (u 0) (u i), dotZ (u 1) (u i)))
    let sgn : Fin 5 → ℤ := fun i => s0 (σ i)
    have hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => hs0 (σ i)
    have hσ_wt : ∀ i, l1Weight (h (σ i)) = l1Weight (h i) := fun i => by
      rw [← hu_wt, hS.2.2.1, hu_wt]
    have hσ_jw : ∀ jw : ℕ, (∀ i j : Fin 5, i.1 < jw → jw ≤ j.1 → l1Weight (h i) < l1Weight (h j)) →
        ∀ i : Fin 5, i.1 < jw → (σ i).1 < jw := fun jw hstrict i hi => by
      by_contra hge; have := hstrict i (σ i) hi (by omega); have := hσ_wt i; omega
    have hh'_eq : ∀ i, signPermBasis h sgn σ i = u (σ i) := fun i => rfl
    have hdot_0j : ∀ j : Fin 5, dotZ (signPermBasis h sgn σ 0) (signPermBasis h sgn σ j) = dotZ (u 0) (u (σ j)) := fun j => by
      rw [hh'_eq 0, hh'_eq j, hS.1]
    have hdot_1j : ∀ j : Fin 5, dotZ (signPermBasis h sgn σ 1) (signPermBasis h sgn σ j) = dotZ (u 1) (u (σ j)) := fun j => by
      rw [hh'_eq 1, hh'_eq j, hS.2.1]
    refine ⟨sgn, σ, hsgn, hσ_wt, hσ_jw,
      by rw [hdot_0j 1]; exact hu_0j _,
      by rw [hdot_0j 2]; exact hu_0j _,
      by rw [hdot_0j 3]; exact hu_0j _,
      by rw [hdot_0j 4]; exact hu_0j _,
      fun h01' => by rw [hdot_0j 1, hS.2.1] at h01'; exact absurd h01' h01,
      fun hw23 => by
        rw [hdot_0j 2, hdot_0j 3, hdot_1j 2, hdot_1j 3]
        have h23 := hS.2.2.2.1 (by rw [hu_wt, hu_wt]; exact hw23)
        exact ⟨h23.1, fun _ heq => h23.2 heq⟩,
      fun hw34 => by
        rw [hdot_0j 3, hdot_0j 4, hdot_1j 3, hdot_1j 4]
        exact hS.2.2.2.2 (by rw [hu_wt, hu_wt]; exact hw34)⟩

end Normalization

end LonelyRunner.RelationCapsSpecConeV5
