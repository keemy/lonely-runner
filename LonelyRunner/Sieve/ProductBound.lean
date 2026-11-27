module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Lattice Flag Speed-Product Bound (Allikvere 2026 §3 + Elementary Interval Cut)

This file proves general speed-product bounds for the Lonely Runner Conjecture,
valid for **all** `n ≥ 2` moving runners (requiring only standard axioms
`[propext, Classical.choice, Quot.sound]` and zero `sorry`).

## Main Contents
1. **Vector Algebra & Gram–Schmidt** (`dotVec`, `normSq`, `gramSchmidt`, `gramSchmidt_det_sq`,
   `babai_round`): generic orthogonalization over any ordered field `K` (`ℚ` and `ℝ`).
2. **Unimodular Extension** (`exists_unimodular_with_first_col`): any primitive vector in `ℤ^n`
   extends to a unimodular matrix `W ∈ GL_n(ℤ)`.
3. **Korkine–Zolotarev Basis** (`exists_kz_basis`): any lattice basis in `ℝ^n` admits a
   unimodular change of basis whose Gram–Schmidt squared lengths satisfy `t_{i+1} ≥ (3/4) t_i`.
4. **Rational Subspace Separation** (`exists_separated_on_rational_subspace`): Allikvere
   Lemma 3.3 / Giri–Kravitz induction over `ℚ` via exact cosine-squared maximization.
5. **Elementary Product Minimization** (`prod_gt_of_strict_prefix_and_ratio`): minimizing
   `∏ t_i` subject to `t_{i+1} ≥ (3/4) t_i` and `∑_{j ≤ r} t_j > ∑_{j ≤ r} c_j` when
   `c_{i+1} ≥ (4/3) c_i`, via compactness, block perturbation, Chebyshev's sum inequality,
   and exponential AM-GM (`Real.add_one_le_exp`).
6. **Weighted-Ellipsoid Flag Bound** (`exists_shift_abs_le_of_weighted_normSq`,
   `exists_shift_of_pairwise`, `flagBRho` / `flagKRho` freeze-3 `ρ = 4/5`,
   `exists_kannan2_residual`,
   `weighted_flag_bound`, `speed_product_bound`, `hasLR_of_dvd_speedProd_flag`):
   Euclidean `weighted_flag_bound` is unchanged. Kannan-2 D-norm uses Helly
   `exists_shift_of_pairwise` and `flagBRho_lt_of_gap_lt_rho80`.
   for any positive weights `q_i` satisfying `q_i v_j² + q_j v_i² ≤ (v_i + v_j)²` (`i ≠ j`),
   combining row scaling `Q^{-1/2}` with a 4-line Cauchy–Schwarz inclusion proves
   `(∏ q_i) * (∑ v_i² / q_i) * flagK n < 1`. Specializing `q_i = 1` recovers the Euclidean
   `Q = I` bound `(speedProd v : ℚ) ^ 2 * ((n : ℚ) * flagK n) ^ n < 1`.
7. **Speed-Adapted Ellipsoid `Q = diag(1 + 2 u_i - u_i²)` + Interval Cut `C1`**
   (`counterexample_interval_cut`, `ellipsoid_speed_product_bound`,
   `hasLR_of_dvd_speedProd_ellipsoid`):
   any counterexample with `n ≥ 3` satisfies `u_n < u_2 / (n - 2 u_2)`, pushing both `u_2`
   and `u_n` away from Allikvere's unconstrained simplex minimizer. Kernel-certified bounds
   yield `H₀ = 101` (`n = 6`, cutting `k = 7` to **8 primes ≤ 73**), `H₀ = 157` (`n = 7`,
   cutting `k = 8` to **12 primes ≤ 149**, dropping `151, 157`), and `H₀ = 228` (`n = 8`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Vector Algebra, Gram–Schmidt Orthogonalization, and Babai Rounding -/

section VectorAlgebra

/-- Standard Euclidean dot product on `Fin n → K`. -/
def dotVec {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) : K :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm `dotVec x x`. -/
def normSq {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K) : K :=
  dotVec x x

theorem dotVec_comm {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) :
    dotVec x y = dotVec y x := by
  unfold dotVec
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dotVec_zero_left {K : Type*} [CommRing K] {n : ℕ} (y : Fin n → K) :
    dotVec 0 y = 0 := by
  simp [dotVec]

theorem dotVec_zero_right {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K) :
    dotVec x 0 = 0 := by
  simp [dotVec]

theorem dotVec_add_left {K : Type*} [CommRing K] {n : ℕ} (x y z : Fin n → K) :
    dotVec (x + y) z = dotVec x z + dotVec y z := by
  simp [dotVec, add_mul, Finset.sum_add_distrib]

theorem dotVec_add_right {K : Type*} [CommRing K] {n : ℕ} (x y z : Fin n → K) :
    dotVec x (y + z) = dotVec x y + dotVec x z := by
  simp [dotVec, mul_add, Finset.sum_add_distrib]

theorem dotVec_sub_left {K : Type*} [CommRing K] {n : ℕ} (x y z : Fin n → K) :
    dotVec (x - y) z = dotVec x z - dotVec y z := by
  simp [dotVec, sub_mul, Finset.sum_sub_distrib]

theorem dotVec_sub_right {K : Type*} [CommRing K] {n : ℕ} (x y z : Fin n → K) :
    dotVec x (y - z) = dotVec x y - dotVec x z := by
  simp [dotVec, mul_sub, Finset.sum_sub_distrib]

theorem dotVec_smul_left {K : Type*} [CommRing K] {n : ℕ} (c : K) (x y : Fin n → K) :
    dotVec (c • x) y = c * dotVec x y := by
  simp [dotVec, Finset.mul_sum, mul_assoc]

theorem dotVec_smul_right {K : Type*} [CommRing K] {n : ℕ} (c : K) (x y : Fin n → K) :
    dotVec x (c • y) = c * dotVec x y := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm]

theorem dotVec_sum_left {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → K) (y : Fin n → K) :
    dotVec (∑ j ∈ s, f j) y = ∑ j ∈ s, dotVec (f j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec_add_left, ih]

theorem dotVec_sum_right {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : Fin n → K) (f : ι → Fin n → K) :
    dotVec x (∑ j ∈ s, f j) = ∑ j ∈ s, dotVec x (f j) := by
  rw [dotVec_comm, dotVec_sum_left]
  exact Finset.sum_congr rfl fun j _ => dotVec_comm _ _

theorem normSq_smul {K : Type*} [CommRing K] {n : ℕ} (c : K) (x : Fin n → K) :
    normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  rw [dotVec_smul_left, dotVec_smul_right]
  ring

theorem normSq_add {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) :
    normSq (x + y) = normSq x + 2 * dotVec x y + normSq y := by
  unfold normSq
  rw [dotVec_add_left, dotVec_add_right, dotVec_add_right, dotVec_comm y x]
  ring

theorem normSq_sub {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) :
    normSq (x - y) = normSq x - 2 * dotVec x y + normSq y := by
  unfold normSq
  rw [dotVec_sub_left, dotVec_sub_right, dotVec_sub_right, dotVec_comm y x]
  ring

theorem normSq_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (x : Fin n → K) : 0 ≤ normSq x := by
  unfold normSq dotVec
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem sq_le_normSq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (x : Fin n → K) (i : Fin n) : (x i) ^ 2 ≤ normSq x := by
  have h := Finset.single_le_sum (f := fun j : Fin n => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  simpa [normSq, dotVec, sq] using h

theorem normSq_eq_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {x : Fin n → K} : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hsq : (x i) ^ 2 ≤ 0 := h ▸ sq_le_normSq x i
    have h0 : (x i) ^ 2 = 0 := le_antisymm hsq (sq_nonneg (x i))
    exact sq_eq_zero_iff.mp h0
  · rintro rfl
    simp [normSq, dotVec]

theorem normSq_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne (normSq_nonneg x) (Ne.symm (mt normSq_eq_zero.mp hx))

theorem cauchy_schwarz_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (x y : Fin n → K) :
    (dotVec x y) ^ 2 ≤ normSq x * normSq y := by
  by_cases hy : y = 0
  · subst hy
    simp [dotVec_zero_right, normSq]
  · have hypos : 0 < normSq y := normSq_pos hy
    have hnn : 0 ≤ normSq (normSq y • x - dotVec x y • y) := normSq_nonneg _
    have hid : normSq (normSq y • x - dotVec x y • y) =
        normSq y * (normSq x * normSq y - (dotVec x y) ^ 2) := by
      rw [normSq_sub, normSq_smul, normSq_smul, dotVec_smul_left, dotVec_smul_right]
      change (normSq y) ^ 2 * normSq x - 2 * (normSq y * (dotVec x y * dotVec x y)) +
          (dotVec x y) ^ 2 * normSq y = _
      ring
    rw [hid] at hnn
    have hdiff : 0 ≤ normSq x * normSq y - (dotVec x y) ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hypos
    linarith

theorem cauchy_schwarz_eq_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {x y : Fin n → K} (hy : y ≠ 0) :
    (dotVec x y) ^ 2 = normSq x * normSq y ↔ x = (dotVec x y / normSq y) • y := by
  have hypos : 0 < normSq y := normSq_pos hy
  have hyne : normSq y ≠ 0 := ne_of_gt hypos
  constructor
  · intro heq
    have hzero : normSq (normSq y • x - dotVec x y • y) = 0 := by
      rw [normSq_sub, normSq_smul, normSq_smul, dotVec_smul_left, dotVec_smul_right]
      change (normSq y) ^ 2 * normSq x - 2 * (normSq y * (dotVec x y * dotVec x y)) +
          (dotVec x y) ^ 2 * normSq y = 0
      nlinarith
    have hv : normSq y • x - dotVec x y • y = 0 := normSq_eq_zero.mp hzero
    funext i
    have hi : normSq y * x i - dotVec x y * y i = 0 := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hyne]
    linarith
  · intro hx
    rw [hx, dotVec_smul_left, normSq_smul]
    change (dotVec x y / normSq y * normSq y) ^ 2 = (dotVec x y / normSq y) ^ 2 * normSq y * normSq y
    field_simp [hyne]

theorem normSq_sum_orthog {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin n → K) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dotVec (v i) (v j) = 0) :
    normSq (∑ i ∈ s, v i) = ∑ i ∈ s, normSq (v i) := by
  unfold normSq
  rw [dotVec_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dotVec_sum_right]
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    exact horth i hi j hj hji.symm
  · intro hni
    exact absurd hi hni

/-- Gram–Schmidt orthogonalization of `b : Fin d → Fin n → K` over any field `K`. -/
def gramSchmidt {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K) :
    Fin d → Fin n → K
  | i => fun coord =>
    b i coord -
      ∑ j : Fin d, if _h : j.1 < i.1 then
        (dotVec (b i) (gramSchmidt b j) / normSq (gramSchmidt b j)) * gramSchmidt b j coord
      else 0
termination_by i => i.1

/-- Gram–Schmidt projection coefficient `⟨b_i, b_j^*⟩ / ‖b_j^*‖²`. -/
def gsCoeff {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K) (i j : Fin d) : K :=
  dotVec (b i) (gramSchmidt b j) / normSq (gramSchmidt b j)

theorem gramSchmidt_apply {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K)
    (i : Fin d) (coord : Fin n) :
    gramSchmidt b i coord =
      b i coord - ∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j * gramSchmidt b j coord else 0 := by
  rw [gramSchmidt]
  rfl

theorem gramSchmidt_eq {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K) (i : Fin d) :
    gramSchmidt b i =
      b i - ∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0 := by
  funext coord
  rw [gramSchmidt_apply, Pi.sub_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem eq_sum_gramSchmidt {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K) (i : Fin d) :
    b i = gramSchmidt b i + ∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0 := by
  rw [gramSchmidt_eq]
  abel

theorem gramSchmidt_zero {K : Type*} [Field K] {n d : ℕ} (b : Fin (d + 1) → Fin n → K) :
    gramSchmidt b 0 = b 0 := by
  rw [gramSchmidt_eq]
  have h0 : (∑ j : Fin (d + 1), if j.1 < (0 : Fin (d + 1)).1 then
      gsCoeff b 0 j • gramSchmidt b j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp
  rw [h0, sub_zero]

/-- Each `gramSchmidt b i` is a linear combination of `b 0, …, b i` with coefficient `1` on `b i`. -/
theorem gramSchmidt_mem_span {K : Type*} [Field K] {n d : ℕ} (b : Fin d → Fin n → K) :
    ∀ i : Fin d, ∃ μ : Fin d → K,
      μ i = 1 ∧ (∀ j : Fin d, i.1 < j.1 → μ j = 0) ∧ gramSchmidt b i = ∑ j : Fin d, μ j • b j := by
  classical
  have hstrong : ∀ m : ℕ, ∀ i : Fin d, i.1 ≤ m →
      ∃ μ : Fin d → K, μ i = 1 ∧ (∀ j : Fin d, i.1 < j.1 → μ j = 0) ∧
        gramSchmidt b i = ∑ j : Fin d, μ j • b j := by
    intro m
    induction m with
    | zero =>
      intro i hi
      refine ⟨fun j => if j = i then 1 else 0, by simp, fun j hj => by
        have hne : j ≠ i := fun h => by subst h; omega
        simp [hne], ?_⟩
      rw [gramSchmidt_eq]
      have hsum0 : (∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : ¬ j.1 < i.1 := by omega
          simp [this]
      rw [hsum0, sub_zero]
      symm
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    | succ m ih =>
      intro i hi
      have hsub : ∀ j : Fin d, j.1 < i.1 →
          ∃ μ : Fin d → K, μ j = 1 ∧ (∀ k : Fin d, j.1 < k.1 → μ k = 0) ∧
            gramSchmidt b j = ∑ k : Fin d, μ k • b k :=
        fun j hj => ih j (by omega)
      let coeff : Fin d → Fin d → K := fun j k =>
        if h : j.1 < i.1 then (Classical.choose (hsub j h)) k else 0
      have hcoeff_hi : ∀ j : Fin d, j.1 < i.1 → ∀ k : Fin d, j.1 < k.1 → coeff j k = 0 := by
        intro j hj k hk
        simp only [coeff, hj, dite_true]
        exact (Classical.choose_spec (hsub j hj)).2.1 k hk
      have hcoeff_eq : ∀ j : Fin d, j.1 < i.1 →
          gramSchmidt b j = ∑ k : Fin d, coeff j k • b k := by
        intro j hj
        simp only [coeff, hj, dite_true]
        exact (Classical.choose_spec (hsub j hj)).2.2
      let μ : Fin d → K := fun k =>
        (if k = i then 1 else 0) -
          ∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j * coeff j k else 0
      refine ⟨μ, ?_, ?_, ?_⟩
      · dsimp only [μ]
        simp only [↓reduceIte]
        have hz : (∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j * coeff j i else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs with hj
            · rw [hcoeff_hi j hj i hj, mul_zero]
            · rfl
        rw [hz, sub_zero]
      · intro k hk
        dsimp only [μ]
        have hne : k ≠ i := fun h => by subst h; omega
        simp only [hne, ↓reduceIte, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j _ => by
          split_ifs with hj
          · rw [hcoeff_hi j hj k (by omega), mul_zero]
          · rfl
      · rw [gramSchmidt_eq]
        have h1 : (∑ k : Fin d, (if k = i then (1 : K) else 0) • b k) = b i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        have h2 : (∑ k : Fin d,
            (∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j * coeff j k else 0) • b k) =
            ∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · rw [hcoeff_eq j hj, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
          · simp
        have hsub_sum : ∑ k : Fin d, μ k • b k =
            (∑ k : Fin d, (if k = i then (1 : K) else 0) • b k) -
            (∑ k : Fin d,
              (∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j * coeff j k else 0) • b k) := by
          dsimp only [μ]
          simp_rw [sub_smul, Finset.sum_sub_distrib]
        rw [hsub_sum, h1, h2]
  exact fun i => hstrong i.1 i le_rfl

theorem gramSchmidt_ne_zero {K : Type*} [Field K] {n d : ℕ} {b : Fin d → Fin n → K}
    (hb : LinearIndependent K b) (i : Fin d) : gramSchmidt b i ≠ 0 := by
  intro h0
  obtain ⟨μ, hμi, _, hgs⟩ := gramSchmidt_mem_span b i
  rw [h0] at hgs
  have hzero := Fintype.linearIndependent_iff.mp hb μ hgs.symm i
  rw [hμi] at hzero
  exact one_ne_zero hzero

theorem gramSchmidt_normSq_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} {b : Fin d → Fin n → K} (hb : LinearIndependent K b) (i : Fin d) :
    0 < normSq (gramSchmidt b i) :=
  normSq_pos (gramSchmidt_ne_zero hb i)

theorem gramSchmidt_orthog_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} {b : Fin d → Fin n → K} (hb : LinearIndependent K b) :
    ∀ {i k : Fin d}, k.1 < i.1 → dotVec (gramSchmidt b i) (gramSchmidt b k) = 0 := by
  have hstrong : ∀ m : ℕ, ∀ i k : Fin d, i.1 ≤ m → k.1 < i.1 →
      dotVec (gramSchmidt b i) (gramSchmidt b k) = 0 := by
    intro m
    induction m with
    | zero =>
      intro i k hi hki
      omega
    | succ m ih =>
      intro i k hi hki
      rw [gramSchmidt_eq, dotVec_sub_left, dotVec_sum_left]
      have hsingle : (∑ j : Fin d,
          dotVec (if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0) (gramSchmidt b k)) =
          dotVec (gsCoeff b i k • gramSchmidt b k) (gramSchmidt b k) := by
        rw [Finset.sum_eq_single k]
        · simp [hki]
        · intro j _ hjk
          split_ifs with hji
          · rw [dotVec_smul_left]
            have horth : dotVec (gramSchmidt b j) (gramSchmidt b k) = 0 := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
              · rw [dotVec_comm]
                exact ih k j (by omega) hlt
              · exact ih j k (by omega) hgt
            rw [horth, mul_zero]
          · exact dotVec_zero_left _
        · intro hk'
          exact absurd (Finset.mem_univ k) hk'
      rw [hsingle, dotVec_smul_left]
      dsimp only [gsCoeff]
      change dotVec (b i) (gramSchmidt b k) -
          dotVec (b i) (gramSchmidt b k) / normSq (gramSchmidt b k) * normSq (gramSchmidt b k) = 0
      have hne : normSq (gramSchmidt b k) ≠ 0 := ne_of_gt (gramSchmidt_normSq_pos hb k)
      rw [div_mul_cancel₀ _ hne, sub_self]
  exact fun {i k} hki => hstrong i.1 i k le_rfl hki

theorem gramSchmidt_orthog {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} {b : Fin d → Fin n → K} (hb : LinearIndependent K b)
    {i k : Fin d} (hik : i ≠ k) : dotVec (gramSchmidt b i) (gramSchmidt b k) = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
  · rw [dotVec_comm]
    exact gramSchmidt_orthog_lt hb hlt
  · exact gramSchmidt_orthog_lt hb hgt

/-- If `b j.succ = b' j + c_j • b 0` with every `b' j` orthogonal to `b 0`, then
`gramSchmidt b j.succ = gramSchmidt b' j`. -/
theorem gramSchmidt_cons_orthog {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} {b : Fin (d + 1) → Fin n → K} (hb : LinearIndependent K b)
    (b' : Fin d → Fin n → K)
    (hdecomp : ∀ j : Fin d, ∃ c : K, b j.succ = b' j + c • b 0)
    (horth0 : ∀ j : Fin d, dotVec (b' j) (b 0) = 0) :
    ∀ j : Fin d, gramSchmidt b j.succ = gramSchmidt b' j := by
  have hb0_ne : normSq (b 0) ≠ 0 := ne_of_gt (normSq_pos (hb.ne_zero 0))
  have hgs'_orth0 : ∀ j : Fin d, dotVec (gramSchmidt b' j) (b 0) = 0 := by
    intro j
    obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span b' j
    rw [hgs, dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, horth0 k, mul_zero]
  have hstrong : ∀ m : ℕ, ∀ j : Fin d, j.1 ≤ m → gramSchmidt b j.succ = gramSchmidt b' j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j.1 = 0 := by omega
      obtain ⟨c, hc⟩ := hdecomp j
      rw [gramSchmidt_eq, gramSchmidt_eq, Fin.sum_univ_succ]
      have h0lt : (0 : Fin (d + 1)).1 < j.succ.1 := Nat.succ_pos j.1
      have hrest_b : (∑ k : Fin d, if k.succ.1 < j.succ.1 then
          gsCoeff b j.succ k.succ • gramSchmidt b k.succ else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ k.succ.1 < j.succ.1 := by rw [Fin.val_succ, Fin.val_succ, hj0]; omega
          simp only [hnot, ↓reduceIte]
      have hrest_b' : (∑ k : Fin d, if k.1 < j.1 then
          gsCoeff b' j k • gramSchmidt b' k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ k.1 < j.1 := by omega
          simp [hnot]
      simp only [h0lt, ↓reduceIte]
      rw [hrest_b, add_zero, hrest_b', sub_zero]
      have hcoeff0 : gsCoeff b j.succ 0 = c := by
        dsimp only [gsCoeff]
        rw [gramSchmidt_zero, hc, dotVec_add_left, horth0 j, zero_add, dotVec_smul_left]
        change c * normSq (b 0) / normSq (b 0) = c
        exact mul_div_cancel_right₀ c hb0_ne
      rw [hcoeff0, gramSchmidt_zero, hc, add_sub_cancel_right]
    | succ m ih =>
      intro j hj
      obtain ⟨c, hc⟩ := hdecomp j
      rw [gramSchmidt_eq, gramSchmidt_eq, Fin.sum_univ_succ]
      have h0lt : (0 : Fin (d + 1)).1 < j.succ.1 := Nat.succ_pos j.1
      simp only [h0lt, ↓reduceIte]
      have hcoeff0 : gsCoeff b j.succ 0 = c := by
        dsimp only [gsCoeff]
        rw [gramSchmidt_zero, hc, dotVec_add_left, horth0 j, zero_add, dotVec_smul_left]
        change c * normSq (b 0) / normSq (b 0) = c
        exact mul_div_cancel_right₀ c hb0_ne
      rw [hcoeff0, gramSchmidt_zero]
      have hsum_eq : (∑ k : Fin d, if k.succ.1 < j.succ.1 then
            gsCoeff b j.succ k.succ • gramSchmidt b k.succ else 0) =
          (∑ k : Fin d, if k.1 < j.1 then gsCoeff b' j k • gramSchmidt b' k else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt_iff : k.succ.1 < j.succ.1 ↔ k.1 < j.1 := by simp
        by_cases hkj : k.1 < j.1
        · have hkj' : k.succ.1 < j.succ.1 := hlt_iff.mpr hkj
          simp only [hkj', hkj, ↓reduceIte]
          have hih : gramSchmidt b k.succ = gramSchmidt b' k := ih k (by omega)
          rw [hih]
          congr 1
          dsimp only [gsCoeff]
          rw [hih, hc, dotVec_add_left, dotVec_smul_left, dotVec_comm (b 0), hgs'_orth0 k,
            mul_zero, add_zero]
        · have hkj' : ¬ k.succ.1 < j.succ.1 := mt hlt_iff.mp hkj
          simp only [hkj', hkj, ↓reduceIte]
      rw [hsum_eq, hc]
      abel
  exact fun j => hstrong j.1 j le_rfl

/-- Exact determinant identity: `(det M)² = ∏_j ‖col_j^*‖²`. -/
theorem gramSchmidt_det_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hcol : LinearIndependent K (fun j i => M i j)) :
    (M.det) ^ 2 = ∏ j : Fin n, normSq (gramSchmidt (fun j i => M i j) j) := by
  let col : Fin n → Fin n → K := fun j i => M i j
  let gs : Fin n → Fin n → K := gramSchmidt col
  let Mgs : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => gs j i
  let U : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun k j => if k.1 < j.1 then gsCoeff col j k else if k = j then 1 else 0
  have hMU : M = Mgs * U := by
    ext i j
    rw [Matrix.mul_apply]
    have hsplit : (∑ k : Fin n, Mgs i k * U k j) =
        gs j i + ∑ k : Fin n, if k.1 < j.1 then gsCoeff col j k * gs k i else 0 := by
      have hterm : ∀ k : Fin n, Mgs i k * U k j =
          (if k = j then gs j i else 0) +
          (if k.1 < j.1 then gsCoeff col j k * gs k i else 0) := by
        intro k
        dsimp only [Mgs, U, Matrix.of_apply]
        by_cases hlt : k.1 < j.1
        · have hne : k ≠ j := fun h => by subst h; omega
          simp [hlt, hne, mul_comm]
        · by_cases heq : k = j
          · subst heq; simp
          · simp [hlt, heq]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp
    rw [hsplit]
    have hbj := congrFun (eq_sum_gramSchmidt col j) i
    simpa [col, gs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      apply_ite (fun f : Fin n → K => f i)] using hbj
  have hU_tri : U.IsUpperTriangular := by
    intro k j hjk
    dsimp only [U, Matrix.of_apply]
    have h1 : ¬ k.1 < j.1 := not_lt.mpr (le_of_lt hjk)
    have h2 : k ≠ j := ne_of_gt hjk
    simp [h1, h2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  have hM_det : M.det = Mgs.det := by
    rw [hMU, Matrix.det_mul, hU_det, mul_one]
  have hgram : Mgs.transpose * Mgs = Matrix.diagonal (fun j => normSq (gs j)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hdot : (∑ k : Fin n, Mgs.transpose i k * Mgs k j) = dotVec (gs i) (gs j) := rfl
    rw [hdot]
    by_cases hij : i = j
    · subst hij; simp [normSq]
    · simp only [hij, ↓reduceIte]
      exact gramSchmidt_orthog hcol hij
  calc (M.det) ^ 2 = Mgs.det * Mgs.det := by rw [hM_det, sq]
    _ = Mgs.transpose.det * Mgs.det := by rw [Matrix.det_transpose]
    _ = (Mgs.transpose * Mgs).det := (Matrix.det_mul Mgs.transpose Mgs).symm
    _ = (Matrix.diagonal (fun j => normSq (gs j))).det := by rw [hgram]
    _ = ∏ j : Fin n, normSq (gs j) := Matrix.det_diagonal

/-- Parseval expansion of a linear combination of `e` in the Gram–Schmidt basis `gramSchmidt e`. -/
theorem normSq_sum_eq_sum_gs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} {e : Fin d → Fin n → K} (he : LinearIndependent K e) (c : Fin d → K) :
    normSq (∑ k : Fin d, c k • e k) =
      ∑ j : Fin d,
        (c j + ∑ k : Fin d, if j.1 < k.1 then c k * gsCoeff e k j else 0) ^ 2 *
          normSq (gramSchmidt e j) := by
  have hexp : (∑ k : Fin d, c k • e k) =
      ∑ j : Fin d, (c j + ∑ k : Fin d, if j.1 < k.1 then c k * gsCoeff e k j else 0) •
        gramSchmidt e j := by
    have h1 : (∑ k : Fin d, c k • e k) =
        (∑ k : Fin d, c k • gramSchmidt e k) +
        (∑ k : Fin d, ∑ j : Fin d,
          if j.1 < k.1 then (c k * gsCoeff e k j) • gramSchmidt e j else 0) := by
      have hterm : ∀ k : Fin d, c k • e k =
          c k • gramSchmidt e k +
            ∑ j : Fin d, if j.1 < k.1 then (c k * gsCoeff e k j) • gramSchmidt e j else 0 := by
        intro k
        conv_lhs => rw [eq_sum_gramSchmidt e k]
        rw [smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [mul_smul]
        · simp
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [h1, Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hexp, normSq_sum_orthog]
  · refine Finset.sum_congr rfl fun j _ => normSq_smul _ _
  · intro i _ j _ hij
    rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog he hij, mul_zero, mul_zero]

/-- **Babai nearest-plane rounding:** for any `r ≤ d` and `a : Fin r → ℝ`, there exist
integers `k : Fin r → ℤ` and remainders `θ : Fin r → ℝ` with `|θ j| ≤ 1/2` such that
`∑ (a j - k j) • b_j = ∑ θ j • b_j^*`. -/
theorem babai_round {n d : ℕ} (b : Fin d → Fin n → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ d) (a : Fin r → ℝ),
      ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ),
        (∀ j : Fin r, |θ j| ≤ 1 / 2) ∧
        (∑ j : Fin r, (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) =
          ∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  | succ r ih =>
    intro hr a
    let ilast : Fin d := ⟨r, by omega⟩
    let klast : ℤ := ⌊a (Fin.last r) + 1 / 2⌋
    let θlast : ℝ := a (Fin.last r) - (klast : ℝ)
    have hθlast : |θlast| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : (klast : ℝ) ≤ a (Fin.last r) + 1 / 2 := Int.floor_le _
      have h2 : a (Fin.last r) + 1 / 2 < (klast : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp only [θlast]
      constructor <;> linarith
    obtain ⟨μ, hμlast, hμhi, hgs_last⟩ := gramSchmidt_mem_span b ilast
    have hlt_sum : (∑ j : Fin d, if j.1 < r then μ j • b j else 0) =
        ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (j : Fin r) _ => (⟨j.1, by omega⟩ : Fin d))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    have hsplit : (∑ j : Fin d, μ j • b j) =
        b ilast + ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have hpart : (∑ j : Fin d, μ j • b j) =
          (∑ j : Fin d, if j = ilast then μ j • b j else 0) +
          (∑ j : Fin d, if j.1 < r then μ j • b j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy j.1 r with hlt | heq | hgt
        · have hne : j ≠ ilast := fun h => by
            have := congrArg Fin.val h; dsimp only [ilast] at this; omega
          simp [hlt, hne]
        · have heq' : j = ilast := Fin.ext heq
          simp [heq', ilast]
        · have hne : j ≠ ilast := fun h => by
            have := congrArg Fin.val h; dsimp only [ilast] at this; omega
          have hnlt : ¬ j.1 < r := by omega
          have h0 : μ j = 0 := hμhi j (by simpa [ilast] using hgt)
          simp [hne, hnlt, h0]
      rw [hpart, hlt_sum]
      congr 1
      simp [hμlast]
    have hblast : b ilast = gramSchmidt b ilast -
        ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      rw [hgs_last, hsplit]
      abel
    let a' : Fin r → ℝ := fun j => a j.castSucc - θlast * μ ⟨j.1, by omega⟩
    obtain ⟨k', θ', hθ', hsum'⟩ := ih (by omega) a'
    refine ⟨Fin.snoc k' klast, Fin.snoc θ' θlast, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using hθlast
      · intro i; simpa using hθ' i
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      have hterm_last : (a (Fin.last r) - (klast : ℝ)) • b ilast =
          θlast • gramSchmidt b ilast -
            ∑ j : Fin r, (θlast * μ ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩ := by
        change θlast • b ilast = _
        rw [hblast, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]
      change (∑ x : Fin r, (a x.castSucc - (k' x : ℝ)) • b ⟨x.1, by omega⟩) +
          (a (Fin.last r) - (klast : ℝ)) • b ilast =
        (∑ x : Fin r, θ' x • gramSchmidt b ⟨x.1, by omega⟩) + θlast • gramSchmidt b ilast
      rw [hterm_last, ← hsum']
      have hcomb : (∑ x : Fin r, (a x.castSucc - (k' x : ℝ)) • b ⟨x.1, by omega⟩) -
          (∑ j : Fin r, (θlast * μ ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩) =
          ∑ x : Fin r, (a' x - (k' x : ℝ)) • b ⟨x.1, by omega⟩ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [a']
        rw [← sub_smul]
        congr 1
        ring
      rw [← add_sub_assoc, add_sub_right_comm, hcomb]

/-- Kannan-2 plane integers `{-1, 0, 1}`. -/
def kannan2Coord (i : Fin 3) : ℤ :=
  (i.val : ℤ) - 1

/-- Add a 2D Kannan shift to a Babai integer vector of length `r ≥ 2`. -/
def addKannan2 {r : ℕ} (_hr : 2 ≤ r) (k : Fin r → ℤ) (δ0 δ1 : ℤ) :
    Fin r → ℤ :=
  fun j =>
    if j.val = 0 then k j + δ0
    else if j.val = 1 then k j + δ1
    else k j

theorem addKannan2_zero {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℤ) (δ0 δ1 : ℤ) :
    addKannan2 hr k δ0 δ1 ⟨0, by omega⟩ = k ⟨0, by omega⟩ + δ0 := by
  simp [addKannan2]

theorem addKannan2_one {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℤ) (δ0 δ1 : ℤ)
    (h1 : 1 < r) :
    addKannan2 hr k δ0 δ1 ⟨1, h1⟩ = k ⟨1, h1⟩ + δ1 := by
  simp [addKannan2]

theorem addKannan2_ge_two {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℤ) (δ0 δ1 : ℤ)
    {j : Fin r} (hj : 2 ≤ j.val) :
    addKannan2 hr k δ0 δ1 j = k j := by
  have hne0 : j.val ≠ 0 := by omega
  have hne1 : j.val ≠ 1 := by omega
  simp [addKannan2, hne0, hne1]

/-- Subtracting any integer combination of the basis from a Babai residual
stays a lattice residual: `Σ (a − (k+δ)) b = Σ θ g − Σ δ b`. -/
theorem babai_sub_int_span {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr : r ≤ d) (a : Fin r → ℝ) (δ : Fin r → ℤ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ),
      (∀ j : Fin r, |θ j| ≤ 1 / 2) ∧
        (∑ j : Fin r, (a j - ((k j + δ j : ℤ) : ℝ)) • b ⟨j.1, by omega⟩) =
          (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩) -
            ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ := by
  obtain ⟨k, θ, hθ, hsum⟩ := babai_round b r hr a
  refine ⟨k, θ, hθ, ?_⟩
  have hδ :
      ∑ j : Fin r, (a j - ((k j + δ j : ℤ) : ℝ)) • b ⟨j.1, by omega⟩ =
        ∑ j : Fin r, ((a j - (k j : ℝ)) - (δ j : ℝ)) •
          b ⟨j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  have hlin :
      ∑ j : Fin r, ((a j - (k j : ℝ)) - (δ j : ℝ)) • b ⟨j.1, by omega⟩ =
        (∑ j : Fin r, (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) -
          ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib]
  rw [hδ, hlin, hsum]

/-- Kannan-2: Babai residual minus `δ0 b₀ + δ1 b₁`. -/
theorem exists_kannan2_residual {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ) (δ0 δ1 : ℤ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ),
      (∀ j : Fin r, |θ j| ≤ 1 / 2) ∧
        (∑ j : Fin r, (a j - (addKannan2 hr2 k δ0 δ1 j : ℝ)) •
            b ⟨j.1, by omega⟩) =
          (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩) -
            ((δ0 : ℝ) • b ⟨0, by omega⟩ +
              (δ1 : ℝ) • b ⟨1, by omega⟩) := by
  let δ : Fin r → ℤ := fun j =>
    if j.val = 0 then δ0 else if j.val = 1 then δ1 else 0
  obtain ⟨k, θ, hθ, hsum⟩ := babai_sub_int_span b hr a δ
  refine ⟨k, θ, hθ, ?_⟩
  have hadd : ∀ j, addKannan2 hr2 k δ0 δ1 j = k j + δ j := by
    intro j
    by_cases h0 : j.val = 0
    · simp [addKannan2, δ, h0]
    · by_cases h1 : j.val = 1
      · simp [addKannan2, δ, h1]
      · simp [addKannan2, δ, h0, h1]
  have hsum' :
      ∑ j : Fin r, (a j - (addKannan2 hr2 k δ0 δ1 j : ℝ)) •
          b ⟨j.1, by omega⟩ =
        ∑ j : Fin r, (a j - ((k j + δ j : ℤ) : ℝ)) •
          b ⟨j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hadd]
  have hδsum :
      ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ =
        (δ0 : ℝ) • b ⟨0, by omega⟩ + (δ1 : ℝ) • b ⟨1, by omega⟩ := by
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hlt : i0 < i1 := by
      change (0 : ℕ) < 1
      exact Nat.zero_lt_one
    have hne : i0 ≠ i1 := ne_of_lt hlt
    let f : Fin r → Fin n → ℝ := fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩
    have h0 : δ i0 = δ0 := by simp [δ, i0]
    have h1 : δ i1 = δ1 := by simp [δ, i1]
    have hpair : ({i0, i1} : Finset (Fin r)).sum f = f i0 + f i1 :=
      Finset.sum_pair hne
    have hrest : ∀ x ∈ (Finset.univ : Finset (Fin r)),
        x ∉ ({i0, i1} : Finset (Fin r)) → f x = 0 := by
      intro x _ hx
      have hx' : x ≠ i0 ∧ x ≠ i1 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx
      have hne0 : x.val ≠ 0 := fun h => hx'.1 (Fin.ext h)
      have hne1 : x.val ≠ 1 := fun h => hx'.2 (Fin.ext h)
      simp [f, δ, hne0, hne1]
    have hsub : ({i0, i1} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : (Finset.univ : Finset (Fin r)).sum f =
        ({i0, i1} : Finset (Fin r)).sum f :=
      (Finset.sum_subset hsub hrest).symm
    calc
      ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ = Finset.univ.sum f := rfl
      _ = ({i0, i1} : Finset (Fin r)).sum f := hsum_pair
      _ = f i0 + f i1 := hpair
      _ = (δ0 : ℝ) • b ⟨0, by omega⟩ + (δ1 : ℝ) • b ⟨1, by omega⟩ := by
        simp [f, h0, h1, i0, i1]
  rw [hsum', hsum, hδsum]

end VectorAlgebra

/-! ### Section 2: Unimodular Extension in `ℤ^n` -/

section UnimodularExtension

/-- Equivalence placing `Fin 1 ⊕ Fin m` onto `Fin (m + 1)` (`inl 0 ↦ 0`, `inr j ↦ j.succ`). -/
def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr j => j.succ
  invFun i := Fin.cases (Sum.inl 0) Sum.inr i
  left_inv
    | Sum.inl ⟨0, _⟩ => rfl
    | Sum.inr _ => rfl
  right_inv i := by refine Fin.cases rfl (fun _ => rfl) i

/-- Equivalence placing `Fin 2 ⊕ Fin k` onto `Fin (k + 2)` (`inl 0 ↦ 0`, `inl 1 ↦ last`,
`inr j ↦ j + 1`). -/
def finTwoSumEquiv (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (k + 1)
    | Sum.inr j => ⟨j.1 + 1, by omega⟩
  invFun i :=
    if h0 : i.1 = 0 then Sum.inl 0
    else if hlast : i.1 = k + 1 then Sum.inl 1
    else Sum.inr ⟨i.1 - 1, by omega⟩
  left_inv x := by
    rcases x with a | j
    · fin_cases a <;> simp
    · have hne : j.1 ≠ k := Nat.ne_of_lt j.2
      simp [hne]
  right_inv i := by
    by_cases h0 : i.1 = 0
    · simp [h0]; exact Fin.ext h0.symm
    · by_cases hlast : i.1 = k + 1
      · simp [hlast]; exact Fin.ext hlast.symm
      · simp [h0, hlast]; exact Fin.ext (by dsimp; omega)

/-- Any primitive integer vector `v ∈ ℤ^n` (`n ≥ 1`) extends to a unimodular matrix
`W ∈ GL_n(ℤ)` (`|det W| = 1`) whose column `0` is `v`. -/
theorem exists_unimodular_with_first_col :
    ∀ {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℤ),
      Finset.univ.gcd (fun i => (v i).natAbs) = 1 →
      ∃ W : Matrix (Fin n) (Fin n) ℤ, |W.det| = 1 ∧ ∀ i : Fin n, W i ⟨0, hn⟩ = v i := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ v hprim
      have hgcd1 : (v 0).natAbs = 1 := by
        simpa using hprim
      refine ⟨Matrix.of fun _ _ => v 0, ?_, fun i => by fin_cases i; rfl⟩
      have hdet : (Matrix.of fun (_ _ : Fin 1) => v 0).det = v 0 := by
        simp
      rw [hdet, Int.abs_eq_natAbs, hgcd1]
      rfl
    | succ k =>
      intro _ v hprim
      let v' : Fin (k + 1) → ℤ := fun i => v i.castSucc
      let y : ℤ := v (Fin.last (k + 1))
      let g : ℕ := Finset.univ.gcd (fun i : Fin (k + 1) => (v' i).natAbs)
      have hcop : Nat.gcd g y.natAbs = 1 := by
        set d := Nat.gcd g y.natAbs
        have hd_g : d ∣ g := Nat.gcd_dvd_left _ _
        have hd_y : d ∣ y.natAbs := Nat.gcd_dvd_right _ _
        have hd_all : d ∣ Finset.univ.gcd (fun i : Fin (k + 2) => (v i).natAbs) := by
          apply Finset.dvd_gcd
          intro i _
          refine Fin.lastCases ?_ ?_ i
          · exact hd_y
          · intro j
            exact hd_g.trans (Finset.gcd_dvd (Finset.mem_univ j))
        rw [hprim] at hd_all
        exact Nat.dvd_one.mp hd_all
      by_cases hg0 : g = 0
      · -- Case `g = 0`: `v' = 0` and `|y| = 1`; swap row `0` and `last` and scale col `0` by `y`
        have hy_abs : y.natAbs = 1 := by simpa [hg0] using hcop
        have hv'_zero : ∀ i : Fin (k + 1), v' i = 0 := by
          intro i
          have hdvd : (0 : ℕ) ∣ (v' i).natAbs := hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i)
          exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdvd)
        let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 (Fin.last (k + 1))
        let P : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
          Matrix.submatrix (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ) σ id
        let D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
          Matrix.diagonal (fun i => if i = 0 then y else 1)
        refine ⟨P * D, ?_, ?_⟩
        · have hP_det : P.det = (Equiv.Perm.sign σ : ℤ) := by
            simpa [P] using Matrix.det_permute σ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
          have hP_abs : |P.det| = 1 := by
            rw [hP_det]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hD_det : D.det = y := by
            rw [Matrix.det_diagonal]
            rw [Finset.prod_eq_single (0 : Fin (k + 2))]
            · simp
            · intro i _ hi0; simp [hi0]
            · intro h0'; exact absurd (Finset.mem_univ 0) h0'
          have hD_abs : |D.det| = 1 := by
            rw [hD_det, Int.abs_eq_natAbs, hy_abs]; rfl
          rw [Matrix.det_mul, abs_mul, hP_abs, hD_abs, mul_one]
        · intro i
          change (P * D) i 0 = v i
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (k + 2))]
          · dsimp only [P, D, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
            simp only [↓reduceIte, Matrix.one_apply]
            refine Fin.lastCases ?_ ?_ i
            · have hσ : σ (Fin.last (k + 1)) = 0 := Equiv.swap_apply_right _ _
              dsimp only [y]
              rw [hσ]
              simp
            · intro j
              have hjne : j.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last j
              have hσne : σ j.castSucc ≠ 0 := by
                intro h
                have := σ.injective (h.trans (Equiv.swap_apply_right 0 (Fin.last (k + 1))).symm)
                exact hjne this
              simp [hσne, hv'_zero j, v']
          · intro j _ hj0
            simp [D, hj0]
          · intro h0'
            exact absurd (Finset.mem_univ 0) h0'
      · -- Case `g > 0`: divide `v'` by `g`, apply IH, and combine with a `2 × 2` Bezout block
        have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
        let u : Fin (k + 1) → ℤ := fun i => v' i / (g : ℤ)
        have hgu : ∀ i : Fin (k + 1), (g : ℤ) * u i = v' i := by
          intro i
          have hdvd : (g : ℤ) ∣ v' i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
          exact Int.mul_ediv_cancel' hdvd
        have hu_prim : Finset.univ.gcd (fun i : Fin (k + 1) => (u i).natAbs) = 1 := by
          set d := Finset.univ.gcd (fun i : Fin (k + 1) => (u i).natAbs)
          have hgd : g * d ∣ g := by
            apply Finset.dvd_gcd
            intro i _
            have h1 : d ∣ (u i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
            have h2 : g * (u i).natAbs = (v' i).natAbs := by
              rw [← hgu i, Int.natAbs_mul, Int.natAbs_natCast]
            rw [← h2]
            exact Nat.mul_dvd_mul_left g h1
          have hd1 : d ∣ 1 := by
            obtain ⟨c, hc⟩ := hgd
            refine ⟨c, ?_⟩
            have : g * 1 = g * (d * c) := by linarith
            exact Nat.mul_left_cancel hg_pos this
          exact Nat.dvd_one.mp hd1
        obtain ⟨U, hU_det, hU_col⟩ := ih (by omega) u hu_prim
        let a : ℤ := Int.gcdA (g : ℤ) y
        let b : ℤ := Int.gcdB (g : ℤ) y
        have hbez : a * (g : ℤ) + b * y = 1 := by
          have h1 := Int.gcd_eq_gcd_ab (g : ℤ) y
          have h2 : Int.gcd (g : ℤ) y = 1 := by
            simpa [Int.gcd] using hcop
          rw [h2, Int.ofNat_one] at h1
          dsimp only [a, b]
          linarith
        let e1 : Fin (k + 1) ⊕ Fin 1 ≃ Fin (k + 2) := finSumFinEquiv
        let U_ext : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
          Matrix.reindex e1 e1 (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ))
        let e2 : Fin 2 ⊕ Fin k ≃ Fin (k + 2) := finTwoSumEquiv k
        let B2 : Matrix (Fin 2) (Fin 2) ℤ := !![(g : ℤ), -b; y, a]
        let B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
          Matrix.reindex e2 e2 (Matrix.fromBlocks B2 0 0 (1 : Matrix (Fin k) (Fin k) ℤ))
        refine ⟨U_ext * B, ?_, ?_⟩
        · have hU_ext_det : U_ext.det = U.det := by
            dsimp only [U_ext]
            rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
          have hB_det : B.det = 1 := by
            dsimp only [B, B2]
            rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
              Matrix.det_fin_two]
            simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            linarith
          rw [Matrix.det_mul, hU_ext_det, hB_det, mul_one]
          exact hU_det
        · intro i
          change (U_ext * B) i 0 = v i
          have hBcol : ∀ j : Fin (k + 2),
              B j 0 = if j = 0 then (g : ℤ) else if j = Fin.last (k + 1) then y else 0 := by
            intro j
            have he2_0 : e2.symm 0 = Sum.inl 0 := by simp [e2, finTwoSumEquiv]
            dsimp only [B]
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, he2_0]
            by_cases hj0 : j = 0
            · subst hj0
              rw [he2_0]
              simp [B2]
            · by_cases hjl : j = Fin.last (k + 1)
              · subst hjl
                have he2_l : e2.symm (Fin.last (k + 1)) = Sum.inl 1 := by
                  simp [e2, finTwoSumEquiv]
                rw [he2_l]
                simp [B2, hj0]
              · have hj1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
                have hj2 : j.1 ≠ k + 1 := fun h => hjl (Fin.ext h)
                have he2_r : e2.symm j = Sum.inr ⟨j.1 - 1, by omega⟩ := by
                  apply e2.injective
                  simp only [Equiv.apply_symm_apply]
                  exact Fin.ext (by dsimp [e2, finTwoSumEquiv]; omega)
                rw [he2_r]
                simp [hj0, hjl]
          have hlast_ne0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            simp at this
          rw [Matrix.mul_apply]
          have hsum_B : (∑ j : Fin (k + 2), U_ext i j * B j 0) =
              U_ext i 0 * (g : ℤ) + U_ext i (Fin.last (k + 1)) * y := by
            have hterm : ∀ j : Fin (k + 2), U_ext i j * B j 0 =
                (if j = 0 then U_ext i 0 * (g : ℤ) else 0) +
                (if j = Fin.last (k + 1) then U_ext i (Fin.last (k + 1)) * y else 0) := by
              intro j
              rw [hBcol j]
              by_cases hj0 : j = 0
              · subst hj0; simp [hlast_ne0.symm]
              · by_cases hjl : j = Fin.last (k + 1)
                · subst hjl; simp [hj0]
                · simp [hj0, hjl]
            simp_rw [hterm, Finset.sum_add_distrib]
            simp
          rw [hsum_B]
          have he1_0 : e1.symm (0 : Fin (k + 2)) = Sum.inl (0 : Fin (k + 1)) := by
            apply e1.injective
            simp only [Equiv.apply_symm_apply]
            exact Fin.ext rfl
          have he1_last : e1.symm (Fin.last (k + 1)) = Sum.inr (0 : Fin 1) := by
            apply e1.injective
            simp [e1]
          refine Fin.lastCases ?_ ?_ i
          · simp only [U_ext, Matrix.reindex_apply, Matrix.submatrix_apply, he1_last, he1_0,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
              zero_add, Matrix.one_apply_eq, one_mul, y]
          · intro j
            have he1_j : e1.symm j.castSucc = Sum.inl j := by
              apply e1.injective
              simp [e1]
            simp only [U_ext, Matrix.reindex_apply, Matrix.submatrix_apply, he1_j, he1_0, he1_last,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
              add_zero]
            have hUj : U j 0 = u j := hU_col j
            rw [hUj, mul_comm, hgu j]

end UnimodularExtension

/-! ### Section 3: Korkine–Zolotarev Lattice Basis -/

section KZBasis

/-- Every full-rank integer lattice in `ℝ^n` (`d = m + 1 ≥ 1`) contains a shortest nonzero
lattice vector. Proved purely algebraically via a Gram–Schmidt coordinate box (no topology). -/
theorem exists_shortest_lattice_vec {m n : ℕ} {e : Fin (m + 1) → Fin n → ℝ}
    (he : LinearIndependent ℝ e) :
    ∃ x₀ : Fin (m + 1) → ℤ, x₀ ≠ 0 ∧
      ∀ x : Fin (m + 1) → ℤ, x ≠ 0 →
        normSq (∑ k, (x₀ k : ℝ) • e k) ≤ normSq (∑ k, (x k : ℝ) • e k) := by
  let M₀ : ℝ := normSq (e 0)
  have hM₀_pos : 0 < M₀ := normSq_pos (he.ne_zero 0)
  -- Descending induction bounding `|c j|` for any real combination of squared norm `≤ M₀`
  have hbound_aux : ∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c : Fin (m + 1) → ℝ, normSq (∑ k, c k • e k) ≤ M₀ →
        ∀ j : Fin (m + 1), m - j.1 ≤ s → |c j| ≤ B := by
    intro s
    induction s with
    | zero =>
      let B : ℝ := ∑ j : Fin (m + 1), (1 + M₀ / normSq (gramSchmidt e j))
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ =>
        add_nonneg zero_le_one (div_nonneg (le_of_lt hM₀_pos) (normSq_nonneg _))
      refine ⟨B, hB_nn, fun c hc j hj => ?_⟩
      have hjm : j.1 = m := by omega
      have hgs_sum := normSq_sum_eq_sum_gs he c
      have hsingle : (c j + ∑ k : Fin (m + 1), if j.1 < k.1 then c k * gsCoeff e k j else 0) ^ 2 *
          normSq (gramSchmidt e j) ≤ M₀ := by
        calc _ ≤ ∑ l : Fin (m + 1),
              (c l + ∑ k : Fin (m + 1), if l.1 < k.1 then c k * gsCoeff e k l else 0) ^ 2 *
                normSq (gramSchmidt e l) :=
            Finset.single_le_sum (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _))
              (Finset.mem_univ j)
          _ = normSq (∑ k, c k • e k) := hgs_sum.symm
          _ ≤ M₀ := hc
      have hno_hi : (∑ k : Fin (m + 1), if j.1 < k.1 then c k * gsCoeff e k j else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : ¬ j.1 < k.1 := by omega
          simp [this]
      rw [hno_hi, add_zero] at hsingle
      have htj_pos : 0 < normSq (gramSchmidt e j) := gramSchmidt_normSq_pos he j
      have hsq : (c j) ^ 2 ≤ M₀ / normSq (gramSchmidt e j) := (le_div_iff₀ htj_pos).mpr hsingle
      have habs : |c j| ≤ 1 + (c j) ^ 2 := by
        have h := sq_nonneg (|c j| - 1 / 2)
        have habsq : |c j| ^ 2 = (c j) ^ 2 := sq_abs (c j)
        nlinarith
      have hterm : 1 + M₀ / normSq (gramSchmidt e j) ≤ B :=
        Finset.single_le_sum
          (f := fun l : Fin (m + 1) => 1 + M₀ / normSq (gramSchmidt e l))
          (fun l _ => add_nonneg zero_le_one (div_nonneg (le_of_lt hM₀_pos) (normSq_nonneg _)))
          (Finset.mem_univ j)
      linarith
    | succ s ih =>
      obtain ⟨B, hB_nn, hB⟩ := ih
      let B' : ℝ :=
        (∑ j : Fin (m + 1), (1 + M₀ / normSq (gramSchmidt e j))) +
        B * (∑ j : Fin (m + 1), ∑ k : Fin (m + 1), |gsCoeff e k j|)
      have hB'_nn : 0 ≤ B' := add_nonneg
        (Finset.sum_nonneg fun j _ =>
          add_nonneg zero_le_one (div_nonneg (le_of_lt hM₀_pos) (normSq_nonneg _)))
        (mul_nonneg hB_nn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
      refine ⟨B', hB'_nn, fun c hc j hj => ?_⟩
      have hgs_sum := normSq_sum_eq_sum_gs he c
      let tail : ℝ := ∑ k : Fin (m + 1), if j.1 < k.1 then c k * gsCoeff e k j else 0
      have hsingle : (c j + tail) ^ 2 * normSq (gramSchmidt e j) ≤ M₀ := by
        calc _ ≤ ∑ l : Fin (m + 1),
              (c l + ∑ k : Fin (m + 1), if l.1 < k.1 then c k * gsCoeff e k l else 0) ^ 2 *
                normSq (gramSchmidt e l) :=
            Finset.single_le_sum (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _))
              (Finset.mem_univ j)
          _ = normSq (∑ k, c k • e k) := hgs_sum.symm
          _ ≤ M₀ := hc
      have htj_pos : 0 < normSq (gramSchmidt e j) := gramSchmidt_normSq_pos he j
      have hsq : (c j + tail) ^ 2 ≤ M₀ / normSq (gramSchmidt e j) :=
        (le_div_iff₀ htj_pos).mpr hsingle
      have habs_sum : |c j + tail| ≤ 1 + M₀ / normSq (gramSchmidt e j) := by
        have h := sq_nonneg (|c j + tail| - 1 / 2)
        have habsq : |c j + tail| ^ 2 = (c j + tail) ^ 2 := sq_abs _
        nlinarith
      have htail : |tail| ≤ B * ∑ k : Fin (m + 1), |gsCoeff e k j| := by
        calc |tail| ≤ ∑ k : Fin (m + 1), |if j.1 < k.1 then c k * gsCoeff e k j else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (m + 1), B * |gsCoeff e k j| := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs with hjk
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hB c hc k (by omega)) (abs_nonneg _)
              · rw [abs_zero]
                exact mul_nonneg hB_nn (abs_nonneg _)
          _ = B * ∑ k : Fin (m + 1), |gsCoeff e k j| := (Finset.mul_sum _ _ _).symm
      have hcj : |c j| ≤ |c j + tail| + |tail| := by
        have h := abs_sub (c j + tail) tail
        simpa using h
      have h1 : 1 + M₀ / normSq (gramSchmidt e j) ≤
          ∑ l : Fin (m + 1), (1 + M₀ / normSq (gramSchmidt e l)) :=
        Finset.single_le_sum
          (f := fun l : Fin (m + 1) => 1 + M₀ / normSq (gramSchmidt e l))
          (fun l _ => add_nonneg zero_le_one (div_nonneg (le_of_lt hM₀_pos) (normSq_nonneg _)))
          (Finset.mem_univ j)
      have h2 : ∑ k : Fin (m + 1), |gsCoeff e k j| ≤
          ∑ l : Fin (m + 1), ∑ k : Fin (m + 1), |gsCoeff e k l| :=
        Finset.single_le_sum
          (f := fun l : Fin (m + 1) => ∑ k : Fin (m + 1), |gsCoeff e k l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2' : B * ∑ k : Fin (m + 1), |gsCoeff e k j| ≤
          B * ∑ l : Fin (m + 1), ∑ k : Fin (m + 1), |gsCoeff e k l| :=
        mul_le_mul_of_nonneg_left h2 hB_nn
      dsimp only [B']
      linarith
  obtain ⟨B, hB_nn, hB⟩ := hbound_aux m
  let R : ℕ := 1 + Nat.ceil B
  let box : Finset (Fin (m + 1) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (m + 1) => Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0
  let e0 : Fin (m + 1) → ℤ := fun k => if k = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [e0] at this
  have he0_mem : e0 ∈ box := by
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨he0_ne, fun k => ?_⟩
    rw [Finset.mem_Icc]
    dsimp only [e0, R]
    split_ifs <;> omega
  have he0_norm : normSq (∑ k, (e0 k : ℝ) • e k) = M₀ := by
    have hsum : (∑ k : Fin (m + 1), (e0 k : ℝ) • e k) = e 0 := by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [e0]
      · intro k _ hk0; simp [e0, hk0]
      · intro h0'; exact absurd (Finset.mem_univ 0) h0'
    rw [hsum]
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    Finset.exists_min_image box (fun x => normSq (∑ k, (x k : ℝ) • e k)) ⟨e0, he0_mem⟩
  refine ⟨x₀, (Finset.mem_erase.mp hx₀_mem).1, fun x hx => ?_⟩
  by_cases hle : normSq (∑ k, (x k : ℝ) • e k) ≤ M₀
  · have hx_mem : x ∈ box := by
      rw [Finset.mem_erase, Fintype.mem_piFinset]
      refine ⟨hx, fun k => ?_⟩
      rw [Finset.mem_Icc]
      have hkB : |(x k : ℝ)| ≤ B := hB (fun j => (x j : ℝ)) hle k (by omega)
      have hBR : B ≤ (R : ℝ) := by
        dsimp only [R]
        have := Nat.le_ceil B
        push_cast
        linarith
      have hxk : |(x k : ℝ)| ≤ (R : ℝ) := le_trans hkB hBR
      have hxkZ : |x k| ≤ (R : ℤ) := by exact_mod_cast hxk
      exact abs_le.mp hxkZ
    exact hx₀_min x hx_mem
  · have h1 : normSq (∑ k, (x₀ k : ℝ) • e k) ≤ M₀ := by
      simpa [he0_norm] using hx₀_min e0 he0_mem
    linarith

/-- Helper: multiplying a linearly independent family by an invertible integer matrix
preserves linear independence over `ℝ`. -/
theorem linearIndependent_mul_unimodular {d n : ℕ} {e : Fin d → Fin n → ℝ}
    (he : LinearIndependent ℝ e) {U : Matrix (Fin d) (Fin d) ℤ} (hU : |U.det| = 1) :
    LinearIndependent ℝ (fun j => ∑ k : Fin d, (U k j : ℝ) • e k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hswap : (∑ k : Fin d, (∑ j : Fin d, c j * (U k j : ℝ)) • e k) = 0 := by
    calc (∑ k : Fin d, (∑ j : Fin d, c j * (U k j : ℝ)) • e k)
        = ∑ k : Fin d, ∑ j : Fin d, (c j * (U k j : ℝ)) • e k := by
          simp_rw [Finset.sum_smul]
      _ = ∑ j : Fin d, ∑ k : Fin d, (c j * (U k j : ℝ)) • e k := Finset.sum_comm
      _ = ∑ j : Fin d, c j • ∑ k : Fin d, (U k j : ℝ) • e k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
      _ = 0 := hc
  have hcol0 : ∀ k : Fin d, ∑ j : Fin d, (U.map (Int.cast (R := ℝ))) k j * c j = 0 := by
    intro k
    have hk := Fintype.linearIndependent_iff.mp he _ hswap k
    simpa [mul_comm] using hk
  have hdet_ne : (U.map (Int.cast (R := ℝ))).det ≠ 0 := by
    have hmap : (U.map (Int.cast (R := ℝ))).det = (U.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det U).symm
    rw [hmap]
    intro h0
    have hU0 : U.det = 0 := Int.cast_eq_zero.mp h0
    rw [hU0, abs_zero] at hU
    omega
  have hcol_li := Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
  have hcomb : ∑ j : Fin d, c j • (fun k => (U.map (Int.cast (R := ℝ))) k j) = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hcol0 k
  exact Fintype.linearIndependent_iff.mp hcol_li c hcomb

/-- **Korkine–Zolotarev Basis Existence:** every linearly independent family `e : Fin d → Fin n → ℝ`
admits a unimodular integer change of basis `T ∈ GL_d(ℤ)` whose Gram–Schmidt squared lengths
satisfy the Lovász/KZ inequality `t_{j+1} ≥ (3/4) t_j`. -/
theorem exists_kz_basis :
    ∀ {d n : ℕ} (e : Fin d → Fin n → ℝ), LinearIndependent ℝ e →
      ∃ T : Matrix (Fin d) (Fin d) ℤ, |T.det| = 1 ∧
        ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
          (3 : ℝ) / 4 * normSq (gramSchmidt (fun l => ∑ k, (T k l : ℝ) • e k) j) ≤
            normSq (gramSchmidt (fun l => ∑ k, (T k l : ℝ) • e k) ⟨j.1 + 1, hj⟩) := by
  intro d
  induction d with
  | zero =>
    intro n e _
    exact ⟨1, by simp, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro n e he
    -- Step 1: pick a shortest nonzero lattice vector `x₀`
    obtain ⟨x₀, hx₀_ne, hx₀_min⟩ := exists_shortest_lattice_vec he
    -- Step 2: `x₀` is primitive
    have hx₀_prim : Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs) = 1 := by
      set g := Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs)
      have hg_pos : 0 < g := by
        by_contra h0
        have hgz : g = 0 := by omega
        apply hx₀_ne
        funext k
        have hdvd : (0 : ℕ) ∣ (x₀ k).natAbs := hgz ▸ Finset.gcd_dvd (Finset.mem_univ k)
        exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdvd)
      by_contra hne1
      have hg2 : 2 ≤ g := by omega
      let x₁ : Fin (m + 1) → ℤ := fun k => x₀ k / (g : ℤ)
      have hgx₁ : ∀ k, (g : ℤ) * x₁ k = x₀ k := fun k =>
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ k)))
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0
        apply hx₀_ne
        funext k
        rw [← hgx₁ k, h0, Pi.zero_apply, mul_zero]
      have hvec : (∑ k, (x₀ k : ℝ) • e k) = (g : ℝ) • (∑ k, (x₁ k : ℝ) • e k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hgx₁ k]
        push_cast
        rw [mul_smul]
      have hle := hx₀_min x₁ hx₁_ne
      rw [hvec, normSq_smul] at hle
      have hpos : 0 < normSq (∑ k, (x₁ k : ℝ) • e k) := by
        apply normSq_pos
        intro h0
        apply hx₁_ne
        funext k
        have hk := Fintype.linearIndependent_iff.mp he (fun j => (x₁ j : ℝ)) h0 k
        exact Int.cast_eq_zero.mp hk
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      nlinarith
    -- Step 3: unimodular extension `U` with column 0 equal to `x₀`
    obtain ⟨U, hU_det, hU_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos m) x₀ hx₀_prim
    let f : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (U k l : ℝ) • e k
    have hf_li : LinearIndependent ℝ f := linearIndependent_mul_unimodular he hU_det
    have hf0_ne : normSq (f 0) ≠ 0 := ne_of_gt (normSq_pos (hf_li.ne_zero 0))
    -- Step 4: project `f l.succ` orthogonal to `f 0`
    let α : Fin m → ℝ := fun l => dotVec (f l.succ) (f 0) / normSq (f 0)
    let e' : Fin m → Fin n → ℝ := fun l => f l.succ - α l • f 0
    have he'_orth : ∀ l : Fin m, dotVec (e' l) (f 0) = 0 := by
      intro l
      dsimp only [e', α]
      rw [dotVec_sub_left, dotVec_smul_left]
      change dotVec (f l.succ) (f 0) - dotVec (f l.succ) (f 0) / normSq (f 0) * normSq (f 0) = 0
      rw [div_mul_cancel₀ _ hf0_ne, sub_self]
    have he'_li : LinearIndependent ℝ e' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb : (-(∑ l : Fin m, c l * α l)) • f 0 + ∑ l : Fin m, c l • f l.succ = 0 := by
        have h1 : (∑ l : Fin m, c l • e' l) =
            (∑ l : Fin m, c l • f l.succ) - (∑ l : Fin m, c l * α l) • f 0 := by
          dsimp only [e']
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
        rw [hc] at h1
        rw [neg_smul, neg_add_eq_zero]
        exact (sub_eq_zero.mp h1.symm).symm
      let c_full : Fin (m + 1) → ℝ := Fin.cons (-(∑ l : Fin m, c l * α l)) c
      have hfull : ∑ i : Fin (m + 1), c_full i • f i = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [c_full] using hcomb
      intro l
      simpa [c_full] using Fintype.linearIndependent_iff.mp hf_li c_full hfull l.succ
    -- Step 5: apply IH to `e'`
    obtain ⟨T', hT'_det, hT'_kz⟩ := ih e' he'_li
    let e_idx : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finOneSumEquiv m
    let T_block : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T')
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U * T_block
    have hT_block_det : T_block.det = T'.det := by
      dsimp only [T_block]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hT_det : |T.det| = 1 := by
      dsimp only [T]
      rw [Matrix.det_mul, abs_mul, hU_det, hT_block_det, hT'_det, mul_one]
    let b : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (T k l : ℝ) • e k
    let b' : Fin m → Fin n → ℝ := fun j => ∑ l, (T' l j : ℝ) • e' l
    have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he hT_det
    have hb0 : b 0 = f 0 := by
      have hT_col0 : ∀ k : Fin (m + 1), T k 0 = U k 0 := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h00 : T_block 0 0 = 1 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [this]; simp
        have hs0 : ∀ l : Fin m, T_block l.succ 0 = 0 := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [h1, h2]; simp
        simp [h00, hs0]
      dsimp only [b, f]
      exact Finset.sum_congr rfl fun k _ => by rw [hT_col0 k]
    have hb_succ : ∀ j : Fin m, b j.succ = ∑ l : Fin m, (T' l j : ℝ) • f l.succ := by
      intro j
      have hT_col : ∀ k : Fin (m + 1), T k j.succ = ∑ l : Fin m, U k l.succ * T' l j := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0j : T_block 0 j.succ = 0 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        have hlj : ∀ l : Fin m, T_block l.succ j.succ = T' l j := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        simp [h0j, hlj]
      dsimp only [b, f]
      simp_rw [hT_col, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, mul_smul]
    have hb_decomp : ∀ j : Fin m, ∃ c : ℝ, b j.succ = b' j + c • b 0 := by
      intro j
      refine ⟨∑ l : Fin m, (T' l j : ℝ) * α l, ?_⟩
      rw [hb_succ j, hb0]
      dsimp only [b', e']
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
      abel
    have hb'_orth0 : ∀ j : Fin m, dotVec (b' j) (b 0) = 0 := by
      intro j
      rw [hb0]
      dsimp only [b']
      rw [dotVec_sum_left]
      exact Finset.sum_eq_zero fun l _ => by rw [dotVec_smul_left, he'_orth l, mul_zero]
    have hgs_succ := gramSchmidt_cons_orthog hb_li b' hb_decomp hb'_orth0
    refine ⟨T, hT_det, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · -- `j = 0`: check `(3/4) * normSq (b 0) ≤ normSq (b' 0)` using nearest-integer rounding
      intro hj
      have hm1 : 0 < m := by omega
      let i0 : Fin m := ⟨0, hm1⟩
      have hidx1 : (⟨(0 : Fin (m + 1)).1 + 1, hj⟩ : Fin (m + 1)) = i0.succ := rfl
      rw [hidx1, gramSchmidt_zero, hgs_succ i0]
      have hgs0 : gramSchmidt b' i0 = b' i0 := by
        rw [gramSchmidt_eq]
        have hz : (∑ l : Fin m, if l.1 < i0.1 then gsCoeff b' i0 l • gramSchmidt b' l else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => by simp [i0]
        rw [hz, sub_zero]
      rw [hgs0]
      obtain ⟨c₀, hc₀⟩ := hb_decomp i0
      let r : ℤ := ⌊c₀ + 1 / 2⌋
      have hrem : |c₀ - (r : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        have h1 : (r : ℝ) ≤ c₀ + 1 / 2 := Int.floor_le _
        have h2 : c₀ + 1 / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
        constructor <;> linarith
      let xw : Fin (m + 1) → ℤ := fun k => T k i0.succ - r * T k 0
      have hxw_ne : xw ≠ 0 := by
        intro h0
        have hcomb : b i0.succ - (r : ℝ) • b 0 = 0 := by
          dsimp only [b]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk : T k i0.succ - r * T k 0 = 0 := congrFun h0 k
          have hkR : (T k i0.succ : ℝ) - (r : ℝ) * (T k 0 : ℝ) = 0 := by exact_mod_cast hk
          rw [← mul_smul, ← sub_smul, hkR, zero_smul]
        let coeff : Fin (m + 1) → ℝ := fun l =>
          if l = i0.succ then 1 else if l = 0 then -(r : ℝ) else 0
        have hlin : ∑ l : Fin (m + 1), coeff l • b l = 0 := by
          rw [Fin.sum_univ_succ]
          have hne0 : (0 : Fin (m + 1)) ≠ i0.succ := (Fin.succ_ne_zero i0).symm
          have hfirst : coeff 0 • b 0 = -(r : ℝ) • b 0 := by simp [coeff, hne0]
          have hrest : ∑ l : Fin m, coeff l.succ • b l.succ = b i0.succ := by
            rw [Finset.sum_eq_single i0]
            · simp [coeff]
            · intro l _ hli
              have h1 : l.succ ≠ i0.succ := fun h => hli (Fin.succ_injective _ h)
              have h2 : l.succ ≠ 0 := Fin.succ_ne_zero l
              simp [coeff, h1, h2]
            · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
          rw [hfirst, hrest]
          rw [neg_smul, add_comm, ← sub_eq_add_neg]
          exact hcomb
        have h10 := Fintype.linearIndependent_iff.mp hb_li coeff hlin i0.succ
        simp [coeff] at h10
      have hxw_vec : ∑ k, (xw k : ℝ) • e k = b' i0 + (c₀ - (r : ℝ)) • b 0 := by
        have h1 : ∑ k, (xw k : ℝ) • e k = b i0.succ - (r : ℝ) • b 0 := by
          dsimp only [xw, b]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast
          rw [sub_smul, mul_smul]
        rw [h1, hc₀, sub_smul]
        abel
      have hx0_vec : ∑ k, (x₀ k : ℝ) • e k = b 0 := by
        rw [hb0]
        dsimp only [f]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h0 : U k 0 = x₀ k := hU_col0 k
        rw [h0]
      have hmin := hx₀_min xw hxw_ne
      rw [hx0_vec, hxw_vec, normSq_add, dotVec_smul_right, hb'_orth0 i0, mul_zero, mul_zero,
        add_zero, normSq_smul] at hmin
      have hsq_le : (c₀ - (r : ℝ)) ^ 2 ≤ 1 / 4 := by
        have h1 : |c₀ - (r : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (c₀ - (r : ℝ))]) hrem
        rw [sq_abs] at h1
        linarith
      have hmul_le : (c₀ - (r : ℝ)) ^ 2 * normSq (b 0) ≤ (1 / 4) * normSq (b 0) :=
        mul_le_mul_of_nonneg_right hsq_le (normSq_nonneg _)
      linarith
    · -- `j = l.succ`: directly from IH on `b'`
      intro l hj
      have hl : l.1 + 1 < m := by simp at hj; omega
      have hidx : (⟨l.succ.1 + 1, hj⟩ : Fin (m + 1)) = (⟨l.1 + 1, hl⟩ : Fin m).succ := by
        ext; simp
      rw [hidx, hgs_succ l, hgs_succ ⟨l.1 + 1, hl⟩]
      exact hT'_kz l hl

end KZBasis

/-! ### Section 4: Separated Points on Rational Subspaces (Allikvere Lemma 3.3 / Giri–Kravitz) -/

section SeparatedRationalSubspace

/-- **Allikvere Lemma 3.3 / Giri–Kravitz Separation Lemma:**
if `LonelyRunnerPosInt m (1 / (m + 1))` holds for all `m ≤ n + 1 - q`, and `V ⊆ ℚ^n` is a
`q`-dimensional rational subspace (`1 ≤ q ≤ n`) with no coordinate vanishing identically on `V`,
then the `ℝ`-span of `V` contains a point `s` with `distToInt (s i) ≥ 1 / (n + 2 - q)` for all `i`.

Proved completely over `ℚ` using rational Gram–Schmidt orthogonal projections and the exact
algebraic identity `β(α + γ)² - γ²(α + 2γ + β) = (α + 2γ)(αβ - γ²) > 0`. -/
theorem exists_separated_on_rational_subspace :
    ∀ {q n : ℕ}, 1 ≤ q → q ≤ n →
      (∀ m ≤ n + 1 - q, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) →
      ∀ (V : Submodule ℚ (Fin n → ℚ)),
        Module.finrank ℚ V = q →
        (∀ i : Fin n, ∃ y ∈ V, y i ≠ 0) →
        ∃ (k : ℕ) (c : Fin k → ℝ) (y : Fin k → Fin n → ℚ),
          (∀ r, y r ∈ V) ∧
          ∀ i : Fin n,
            (1 : ℝ) / ((n + 2 - q : ℕ) : ℝ) ≤ distToInt (∑ r : Fin k, c r * (y r i : ℝ)) := by
  intro q
  induction q with
  | zero => intro _ hq; omega
  | succ q' ih =>
    cases q' with
    | zero =>
      -- Base case `q = 1`: `V = ℚ · w`, clear denominators, deduplicate `|z i|`, apply `hprev`
      intro n _ hqn hprev V hdim hnovan
      classical
      let B : Module.Basis (Fin 1) ℚ V := Module.finBasisOfFinrankEq ℚ V hdim
      let w : Fin n → ℚ := (B 0).1
      have hw_mem : w ∈ V := (B 0).2
      have hw_nz : ∀ i : Fin n, w i ≠ 0 := by
        intro i hwi
        obtain ⟨y, hyV, hyi⟩ := hnovan i
        have hrepr := B.sum_repr ⟨y, hyV⟩
        have hval := congrArg (Subtype.val : V → Fin n → ℚ) hrepr
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          SetLike.val_smul] at hval
        have hci : (B.repr ⟨y, hyV⟩ 0) * w i = y i := congrFun hval i
        rw [hwi, mul_zero] at hci
        exact hyi hci.symm
      let D : ℕ := ∏ i : Fin n, (w i).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ => (w i).pos
      have hD_dvd : ∀ i : Fin n, (w i).den ∣ D := fun i =>
        Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
      let z : Fin n → ℤ := fun i => (w i).num * ((D / (w i).den : ℕ) : ℤ)
      have hz_eq : ∀ i : Fin n, (z i : ℝ) = (D : ℝ) * (w i : ℝ) := by
        intro i
        have hden_ne : ((w i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
        have hmul_R : ((w i).den : ℝ) * ((D / (w i).den : ℕ) : ℝ) = (D : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (hD_dvd i)
        have hw_cast : (w i : ℝ) = ((w i).num : ℝ) / ((w i).den : ℝ) := Rat.cast_def (w i)
        dsimp only [z]
        rw [Int.cast_mul, Int.cast_natCast, hw_cast]
        field_simp [hden_ne]
        rw [mul_assoc, mul_comm ((D / (w i).den : ℕ) : ℝ), hmul_R]
      have hz_nz : ∀ i : Fin n, z i ≠ 0 := by
        intro i h0
        have hR : (D : ℝ) * (w i : ℝ) = 0 := by rw [← hz_eq i, h0, Int.cast_zero]
        have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
        exact hw_nz i (Rat.cast_eq_zero.mp ((mul_eq_zero.mp hR).resolve_left hD_ne))
      let S : Finset ℕ := Finset.univ.image (fun i : Fin n => (z i).natAbs)
      have hS_le : S.card ≤ n := by
        calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Fintype.card_fin n
      let emb := S.equivFin
      let u : Fin S.card → ℕ := fun idx => (emb.symm idx).1
      have hu_inj : Function.Injective u := fun a b hab => emb.symm.injective (Subtype.ext hab)
      have hu_pos : ∀ idx, 0 < u idx := by
        intro idx
        have hmem := (emb.symm idx).2
        rw [Finset.mem_image] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        dsimp only [u]
        rw [← hi]
        exact Int.natAbs_pos.mpr (hz_nz i)
      have hcard_bound : S.card ≤ n + 1 - 1 := by omega
      obtain ⟨t, _, ht_dist⟩ := hprev S.card hcard_bound u hu_inj hu_pos
      refine ⟨1, fun _ => (D : ℝ) * t, fun _ => w, fun _ => hw_mem, fun i => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hmem : (z i).natAbs ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let idx : Fin S.card := emb ⟨(z i).natAbs, hmem⟩
      have hidx : u idx = (z i).natAbs := by simp [u, idx]
      have hdi := ht_dist idx
      rw [hidx] at hdi
      have habs_mul : distToInt (((z i).natAbs : ℝ) * t) = distToInt (((D : ℝ) * t) * (w i : ℝ)) := by
        have h1 : ((z i).natAbs : ℝ) = |(z i : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, distToInt_abs_mul, hz_eq i]
        congr 1
        ring
      rw [← habs_mul]
      have hgap : (1 : ℝ) / ((n + 2 - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((S.card : ℝ) + 1) := by
        have hpos1 : (0 : ℝ) < ((n + 2 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n + 2 - 1 by omega)
        rw [div_le_div_iff₀ hpos1 (by positivity)]
        have : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hS_le
        have hsub : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
          have : n + 2 - 1 = n + 1 := by omega
          rw [this]; push_cast; rfl
        linarith
      exact le_trans hgap hdi
    | succ q0 =>
      -- Inductive step `q = q0 + 2 ≥ 2`
      intro n _ hqn hprev V hdim hnovan
      cases n with
      | zero => omega
      | succ m =>
        classical
        let B : Module.Basis (Fin (q0 + 2)) ℚ V := Module.finBasisOfFinrankEq ℚ V hdim
        let e : Fin (q0 + 2) → Fin (m + 1) → ℚ := fun r => (B r).1
        have he_li : LinearIndependent ℚ e :=
          B.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
        let gs : Fin (q0 + 2) → Fin (m + 1) → ℚ := gramSchmidt e
        have hgs_mem : ∀ r, gs r ∈ V := by
          intro r
          obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span e r
          rw [show gs r = ∑ j, μ j • e j from hgs]
          exact Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ (B j).2
        have hgs_pos : ∀ r, 0 < normSq (gs r) := gramSchmidt_normSq_pos he_li
        have hgs_orth : ∀ r s, r ≠ s → dotVec (gs r) (gs s) = 0 := fun _ _ h =>
          gramSchmidt_orthog he_li h
        have hgs_li_V : LinearIndependent ℚ (fun r : Fin (q0 + 2) => (⟨gs r, hgs_mem r⟩ : V)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc s
          have hval : ∑ r : Fin (q0 + 2), c r • gs r = 0 := by
            have := congrArg (Subtype.val : V → Fin (m + 1) → ℚ) hc
            simpa using this
          have hdot : dotVec (∑ r : Fin (q0 + 2), c r • gs r) (gs s) = 0 := by
            rw [hval, dotVec_zero_left]
          rw [dotVec_sum_left, Finset.sum_eq_single s] at hdot
          · rw [dotVec_smul_left] at hdot
            exact (mul_eq_zero.mp hdot).resolve_right (ne_of_gt (hgs_pos s))
          · intro r _ hrs
            rw [dotVec_smul_left, hgs_orth r s hrs, mul_zero]
          · intro hs'; exact absurd (Finset.mem_univ s) hs'
        let Bgs : Module.Basis (Fin (q0 + 2)) ℚ V :=
          basisOfLinearIndependentOfCardEqFinrank hgs_li_V (by simp [hdim])
        -- Rational orthogonal projections `a i ∈ V` of standard basis vectors `e_i` onto `V`
        let a : Fin (m + 1) → Fin (m + 1) → ℚ :=
          fun i => ∑ r : Fin (q0 + 2), (gs r i / normSq (gs r)) • gs r
        have ha_mem : ∀ i, a i ∈ V := fun i =>
          Submodule.sum_mem V fun r _ => Submodule.smul_mem V _ (hgs_mem r)
        have ha_dot : ∀ i, ∀ y ∈ V, dotVec (a i) y = y i := by
          intro i y hyV
          have hrepr := Bgs.sum_repr ⟨y, hyV⟩
          have hy_eq : y = ∑ s : Fin (q0 + 2), (Bgs.repr ⟨y, hyV⟩ s) • gs s := by
            have hval := congrArg (Subtype.val : V → Fin (m + 1) → ℚ) hrepr
            simpa [Bgs] using hval.symm
          conv_lhs => rw [hy_eq]
          dsimp only [a]
          rw [dotVec_sum_left]
          have hterm : ∀ r : Fin (q0 + 2),
              dotVec ((gs r i / normSq (gs r)) • gs r)
                (∑ s : Fin (q0 + 2), (Bgs.repr ⟨y, hyV⟩ s) • gs s) =
              (Bgs.repr ⟨y, hyV⟩ r) * gs r i := by
            intro r
            rw [dotVec_smul_left, dotVec_sum_right, Finset.sum_eq_single r]
            · rw [dotVec_smul_right]
              have hne : normSq (gs r) ≠ 0 := ne_of_gt (hgs_pos r)
              change gs r i / normSq (gs r) * (Bgs.repr ⟨y, hyV⟩ r * normSq (gs r)) = _
              field_simp [hne]
            · intro s _ hsr
              rw [dotVec_smul_right, hgs_orth r s hsr.symm, mul_zero]
            · intro hr'; exact absurd (Finset.mem_univ r) hr'
          simp_rw [hterm]
          have hyeval := congrFun hy_eq i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hyeval.symm
        have ha_ne : ∀ i, a i ≠ 0 := by
          intro i h0
          obtain ⟨y, hyV, hyi⟩ := hnovan i
          have := ha_dot i y hyV
          rw [h0, dotVec_zero_left] at this
          exact hyi this.symm
        have ha_pos : ∀ i, 0 < normSq (a i) := fun i => normSq_pos (ha_ne i)
        -- Cosine-squared score over `ℚ`
        let score : Fin (m + 1) × Fin (m + 1) → ℚ :=
          fun p => (dotVec (a p.1) (a p.2)) ^ 2 / (normSq (a p.1) * normSq (a p.2))
        have hscore_le : ∀ p, score p ≤ 1 := by
          intro p
          dsimp only [score]
          rw [div_le_one (mul_pos (ha_pos p.1) (ha_pos p.2))]
          exact cauchy_schwarz_sq (a p.1) (a p.2)
        let P : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p => score p < 1
        have hP_ne : P.Nonempty := by
          by_contra hP_empty
          rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
          have hall_eq : ∀ i : Fin (m + 1),
              a i = (dotVec (a i) (a 0) / normSq (a 0)) • a 0 := by
            intro i
            have hnot : (i, (0 : Fin (m + 1))) ∉ P := by rw [hP_empty]; exact Finset.notMem_empty _
            have hge : 1 ≤ score (i, 0) := by
              simpa [P] using hnot
            have hsc1 : score (i, 0) = 1 := le_antisymm (hscore_le (i, 0)) hge
            have hcs : (dotVec (a i) (a 0)) ^ 2 = normSq (a i) * normSq (a 0) := by
              have hpos0 : 0 < normSq (a i) * normSq (a 0) := mul_pos (ha_pos i) (ha_pos 0)
              exact (div_eq_one_iff_eq (ne_of_gt hpos0)).mp hsc1
            exact (cauchy_schwarz_eq_iff (ha_ne 0)).mp hcs
          -- Pick a nonzero `y ∈ V` orthogonal to `a 0` (since `dim V = q0 + 2 ≥ 2`)
          let φ0 : V →ₗ[ℚ] ℚ :=
            { toFun := fun y => dotVec (a 0) y.1
              map_add' := fun x y => dotVec_add_right _ _ _
              map_smul' := fun c x => by simp [dotVec_smul_right] }
          have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker φ0) := by
            have hrk := LinearMap.finrank_range_add_finrank_ker φ0
            have hr_le : Module.finrank ℚ (LinearMap.range φ0) ≤ 1 := by
              have h1 := Submodule.finrank_le (LinearMap.range φ0)
              simpa using h1
            omega
          have hker_ne : LinearMap.ker φ0 ≠ ⊥ := by
            intro hbot
            rw [hbot, finrank_bot] at hker_pos
            omega
          obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          have hy0 : y = 0 := by
            apply Subtype.ext
            funext i
            have h1 := ha_dot i y.1 y.2
            rw [hall_eq i, dotVec_smul_left] at h1
            have hdot0 : dotVec (a 0) y.1 = 0 := LinearMap.mem_ker.mp hy_ker
            rw [hdot0, mul_zero] at h1
            exact h1.symm
          exact hy_ne hy0
        obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image P score hP_ne
        let i₀ : Fin (m + 1) := p₀.1
        let j₀ : Fin (m + 1) := p₀.2
        have hsc_lt : score (i₀, j₀) < 1 := (Finset.mem_filter.mp hp₀_mem).2
        have hij_ne : i₀ ≠ j₀ := by
          intro heq
          have h1 : score (i₀, j₀) = 1 := by
            rw [heq]
            dsimp only [score]
            change (normSq (a j₀)) ^ 2 / (normSq (a j₀) * normSq (a j₀)) = 1
            have hne : normSq (a j₀) ≠ 0 := ne_of_gt (ha_pos j₀)
            field_simp [hne]
          linarith
        let ε : ℚ := if 0 ≤ dotVec (a i₀) (a j₀) then 1 else -1
        have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
        have hε_dot : 0 ≤ dotVec (a i₀) (ε • a j₀) := by
          rw [dotVec_smul_right]
          dsimp only [ε]
          split_ifs with h
          · linarith
          · linarith
        let u : Fin (m + 1) → ℚ := a i₀ + ε • a j₀
        have hu_mem : u ∈ V := Submodule.add_mem V (ha_mem i₀) (Submodule.smul_mem V ε (ha_mem j₀))
        have hu_pos : 0 < normSq u := by
          dsimp only [u]
          rw [normSq_add, normSq_smul, hε_sq, one_mul]
          linarith [ha_pos i₀, ha_pos j₀, hε_dot]
        -- Core algebraic identity: `u` makes strictly sharper angle with `a i₀` than `a j₀` does
        have hu_score : score (i₀, j₀) < (dotVec (a i₀) u) ^ 2 / (normSq (a i₀) * normSq u) ∧
            (dotVec (a i₀) u) ^ 2 / (normSq (a i₀) * normSq u) < 1 := by
          set α := normSq (a i₀)
          set β := normSq (a j₀)
          set γ := dotVec (a i₀) (ε • a j₀)
          have hα : 0 < α := ha_pos i₀
          have hβ : 0 < β := ha_pos j₀
          have hγ : 0 ≤ γ := hε_dot
          have hγ_sq : γ ^ 2 = (dotVec (a i₀) (a j₀)) ^ 2 := by
            dsimp only [γ]
            rw [dotVec_smul_right, mul_pow, hε_sq, one_mul]
          have hstrict : γ ^ 2 < α * β := by
            rw [hγ_sq]
            have h1 := hsc_lt
            dsimp only [score] at h1
            rwa [div_lt_one (mul_pos hα hβ)] at h1
          have hdot_u : dotVec (a i₀) u = α + γ := by
            dsimp only [u, α, γ]
            rw [dotVec_add_right]
            rfl
          have hnorm_u : normSq u = α + 2 * γ + β := by
            dsimp only [u, α, β, γ]
            rw [normSq_add, normSq_smul, hε_sq, one_mul]
          rw [hdot_u, hnorm_u]
          constructor
          · dsimp only [score]
            rw [← hγ_sq]
            rw [div_lt_div_iff₀ (mul_pos hα hβ) (mul_pos hα (by linarith))]
            have hid : β * (α + γ) ^ 2 - γ ^ 2 * (α + 2 * γ + β) = (α + 2 * γ) * (α * β - γ ^ 2) := by
              ring
            have hpos_diff : 0 < (α + 2 * γ) * (α * β - γ ^ 2) :=
              mul_pos (by linarith) (by linarith)
            nlinarith
          · rw [div_lt_one (mul_pos hα (by linarith))]
            have hid : α * (α + 2 * γ + β) - (α + γ) ^ 2 = α * β - γ ^ 2 := by ring
            linarith
        -- Define hyperplane `V' = { y ∈ V | dotVec u y = 0 }` of dimension `q0 + 1`
        let φ : V →ₗ[ℚ] ℚ :=
          { toFun := fun y => dotVec u y.1
            map_add' := fun x y => dotVec_add_right _ _ _
            map_smul' := fun c x => by simp [dotVec_smul_right] }
        have hrange_dim : Module.finrank ℚ (LinearMap.range φ) = 1 := by
          have hle : Module.finrank ℚ (LinearMap.range φ) ≤ 1 := by
            have := Submodule.finrank_le (LinearMap.range φ)
            simpa using this
          have hne_bot : LinearMap.range φ ≠ ⊥ := by
            intro hbot
            have hmem : φ ⟨u, hu_mem⟩ ∈ LinearMap.range φ := LinearMap.mem_range_self φ _
            rw [hbot, Submodule.mem_bot] at hmem
            have : normSq u = 0 := hmem
            linarith
          have hpos : 0 < Module.finrank ℚ (LinearMap.range φ) := by
            by_contra h0
            have hfz : Module.finrank ℚ (LinearMap.range φ) = 0 := by omega
            exact hne_bot (Submodule.finrank_eq_zero.mp hfz)
          omega
        have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = q0 + 1 := by
          have hrk := LinearMap.finrank_range_add_finrank_ker φ
          omega
        let V' : Submodule ℚ (Fin (m + 1) → ℚ) := (LinearMap.ker φ).map V.subtype
        have hV'_dim : Module.finrank ℚ V' = q0 + 1 := by
          dsimp only [V']
          rw [Submodule.finrank_map_subtype_eq]
          exact hker_dim
        have hV'_mem_iff : ∀ y, y ∈ V' ↔ y ∈ V ∧ dotVec u y = 0 := by
          intro y
          dsimp only [V']
          rw [Submodule.mem_map]
          constructor
          · rintro ⟨⟨x, hxV⟩, hxker, rfl⟩
            exact ⟨hxV, LinearMap.mem_ker.mp hxker⟩
          · rintro ⟨hyV, hdot⟩
            exact ⟨⟨y, hyV⟩, hdot, rfl⟩
        have hV'_rel : ∀ y ∈ V', y i₀ + ε * y j₀ = 0 := by
          intro y hy
          obtain ⟨hyV, hdot⟩ := (hV'_mem_iff y).mp hy
          have h1 : dotVec u y = dotVec (a i₀) y + ε * dotVec (a j₀) y := by
            dsimp only [u]
            rw [dotVec_add_left, dotVec_smul_left]
          rw [ha_dot i₀ y hyV, ha_dot j₀ y hyV] at h1
          linarith
        -- No coordinate `k` vanishes identically on `V'`
        have hV'_novan : ∀ k : Fin (m + 1), ∃ y ∈ V', y k ≠ 0 := by
          intro k
          by_contra hvan
          push Not at hvan
          let w : Fin (m + 1) → ℚ := a k - (dotVec (a k) u / normSq u) • u
          have hw_V : w ∈ V := Submodule.sub_mem V (ha_mem k) (Submodule.smul_mem V _ hu_mem)
          have hw_orth : dotVec u w = 0 := by
            dsimp only [w]
            rw [dotVec_sub_right, dotVec_smul_right, dotVec_comm u (a k)]
            change dotVec (a k) u - dotVec (a k) u / normSq u * normSq u = 0
            rw [div_mul_cancel₀ _ (ne_of_gt hu_pos), sub_self]
          have hw_V' : w ∈ V' := (hV'_mem_iff w).mpr ⟨hw_V, hw_orth⟩
          have hwk0 : dotVec (a k) w = 0 := by
            rw [ha_dot k w hw_V]
            exact hvan w hw_V'
          have hw_norm0 : normSq w = 0 := by
            unfold normSq
            conv_lhs => dsimp only [w]
            rw [dotVec_sub_left, dotVec_smul_left, hwk0, hw_orth, mul_zero, sub_zero]
          have hw0 : w = 0 := normSq_eq_zero.mp hw_norm0
          let c : ℚ := dotVec (a k) u / normSq u
          have hak_eq : a k = c • u := sub_eq_zero.mp hw0
          have hc_ne : c ≠ 0 := by
            intro hc0
            rw [hc0, zero_smul] at hak_eq
            exact ha_ne k hak_eq
          have hsc_eq : score (i₀, k) = (dotVec (a i₀) u) ^ 2 / (normSq (a i₀) * normSq u) := by
            dsimp only [score]
            rw [hak_eq, dotVec_smul_right, normSq_smul]
            have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
            have hden : normSq (a i₀) * normSq u ≠ 0 := ne_of_gt (mul_pos (ha_pos i₀) hu_pos)
            field_simp [hc2, hden]
          have hmemP : (i₀, k) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_eq ▸ hu_score.2⟩
          have hmax := hp₀_max (i₀, k) hmemP
          linarith [hu_score.1]
        -- Project `V'` onto `Fin m → ℚ` by deleting coordinate `j₀`
        let π : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
          { toFun := fun y r => y (j₀.succAbove r)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let W : Submodule ℚ (Fin m → ℚ) := V'.map π
        have hπ_inj : Function.Injective (π.comp V'.subtype) := by
          intro x₁ x₂ h
          apply Subtype.ext
          funext k
          by_cases hk : k = j₀
          · subst hk
            have h1 := hV'_rel x₁.1 x₁.2
            have h2 := hV'_rel x₂.1 x₂.2
            obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hij_ne
            have hi0 : x₁.1 i₀ = x₂.1 i₀ := by
              have hr := congrFun h r₀
              simpa [π, hr₀] using hr
            have hε_ne : ε ≠ 0 := by dsimp only [ε]; split_ifs <;> norm_num
            exact mul_left_cancel₀ hε_ne (by linarith)
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
            exact congrFun h r
        have hW_dim : Module.finrank ℚ W = q0 + 1 := by
          have hrange : W = LinearMap.range (π.comp V'.subtype) := by
            ext x
            simp [W, Submodule.mem_map, LinearMap.mem_range]
          rw [hrange, LinearMap.finrank_range_of_inj hπ_inj]
          exact hV'_dim
        have hW_novan : ∀ r : Fin m, ∃ z ∈ W, z r ≠ 0 := by
          intro r
          obtain ⟨y, hyV', hyr⟩ := hV'_novan (j₀.succAbove r)
          exact ⟨π y, Submodule.mem_map_of_mem hyV', hyr⟩
        have hprev' : ∀ l ≤ m + 1 - (q0 + 1), LonelyRunnerPosInt l ((1 : ℝ) / (l + 1)) := by
          intro l hl
          exact hprev l (by omega)
        obtain ⟨k, c, yW, hyW_mem, hyW_dist⟩ :=
          ih (by omega) (by omega) hprev' W hW_dim hW_novan
        -- Lift each `yW r ∈ W` back to `yV r ∈ V'`
        have hlift : ∀ r : Fin k, ∃ y ∈ V', π y = yW r := fun r =>
          (Submodule.mem_map.mp (hyW_mem r))
        let yV : Fin k → Fin (m + 1) → ℚ := fun r => Classical.choose (hlift r)
        have hyV_V' : ∀ r, yV r ∈ V' := fun r => (Classical.choose_spec (hlift r)).1
        have hyV_π : ∀ r, π (yV r) = yW r := fun r => (Classical.choose_spec (hlift r)).2
        refine ⟨k, c, yV, fun r => ((hV'_mem_iff (yV r)).mp (hyV_V' r)).1, fun idx => ?_⟩
        have hgap_eq : ((m + 1 + 2 - (q0 + 2) : ℕ) : ℝ) = ((m + 2 - (q0 + 1) : ℕ) : ℝ) := by
          congr 1; omega
        rw [hgap_eq]
        by_cases hidx : idx = j₀
        · subst hidx
          obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hij_ne
          have hsum_rel : (∑ r : Fin k, c r * (yV r j₀ : ℝ)) =
              -(ε : ℝ) * (∑ r : Fin k, c r * (yV r i₀ : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hrel := hV'_rel (yV r) (hyV_V' r)
            have hrelR : (yV r i₀ : ℝ) + (ε : ℝ) * (yV r j₀ : ℝ) = 0 := by exact_mod_cast hrel
            have hε2R : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε_sq
            have hmul_rel : (ε : ℝ) * ((yV r i₀ : ℝ) + (ε : ℝ) * (yV r j₀ : ℝ)) = 0 := by
              rw [hrelR, mul_zero]
            have hj : (yV r j₀ : ℝ) = -(ε : ℝ) * (yV r i₀ : ℝ) := by
              have hexp : (ε : ℝ) * (yV r i₀ : ℝ) + ((ε : ℝ) ^ 2) * (yV r j₀ : ℝ) = 0 := by
                linarith
              rw [hε2R, one_mul] at hexp
              linarith
            rw [hj]
            ring
          rw [hsum_rel]
          have hdist_eq : distToInt (-(ε : ℝ) * (∑ r : Fin k, c r * (yV r i₀ : ℝ))) =
              distToInt (∑ r : Fin k, c r * (yV r i₀ : ℝ)) := by
            dsimp only [ε]
            split_ifs <;> simp [distToInt_neg]
          rw [hdist_eq]
          have hconv : (∑ r : Fin k, c r * (yV r i₀ : ℝ)) =
              ∑ r : Fin k, c r * (yW r r₀ : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 : yV r (j₀.succAbove r₀) = yW r r₀ := congrFun (hyV_π r) r₀
            rw [hr₀] at h1
            rw [h1]
          rw [hconv]
          exact hyW_dist r₀
        · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hidx
          have hconv : (∑ r : Fin k, c r * (yV r (j₀.succAbove r₀) : ℝ)) =
              ∑ r : Fin k, c r * (yW r r₀ : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 : yV r (j₀.succAbove r₀) = yW r r₀ := congrFun (hyV_π r) r₀
            rw [h1]
          rw [hconv]
          exact hyW_dist r₀

end SeparatedRationalSubspace


/-! ### Section 5: Elementary Product Minimization -/

section ProductMinimization

/-- Monotonicity of finite products of nonnegative real numbers. -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs_nn (le_trans ha_nn ha_le)

/-- Continuity of finite products of continuous real-valued functions. -/
theorem continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of finite sums of continuous real-valued functions. -/
theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- 3-line exponential AM-GM: if `r i ≥ 0` and `∑ r i ≤ L`, then `∏ r i ≤ 1`. -/
theorem prod_le_one_of_sum_le {L : ℕ} {r : Fin L → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i : Fin L, r i ≤ (L : ℝ)) :
    ∏ i : Fin L, r i ≤ 1 := by
  calc ∏ i : Fin L, r i
      ≤ ∏ i : Fin L, Real.exp (r i - 1) := by
        refine prod_le_prod_nonneg Finset.univ (fun i _ => hr i) fun i _ => ?_
        have h := Real.add_one_le_exp (r i - 1)
        linarith
    _ = Real.exp (∑ i : Fin L, (r i - 1)) := (Real.exp_sum Finset.univ (fun i => r i - 1)).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        linarith
    _ = 1 := Real.exp_zero

/-- Integer/real AM-GM via `prod_le_one_of_sum_le`: `n^n * ∏ x_i ≤ (∑ x_i)^n`. -/
theorem pow_mul_prod_le_sum_pow {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    (n : ℝ) ^ n * ∏ i : Fin n, x i ≤ (∑ i : Fin n, x i) ^ n := by
  let S : ℝ := ∑ i : Fin n, x i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hx i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  let r : Fin n → ℝ := fun i => (n : ℝ) * x i / S
  have hr_nn : ∀ i, 0 ≤ r i := fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hx i))) (le_of_lt hS_pos)
  have hr_sum : ∑ i : Fin n, r i ≤ (n : ℝ) := by
    have h1 : ∑ i : Fin n, r i = (n : ℝ) := by
      dsimp only [r]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_inv_cancel_right₀ hS_ne (n : ℝ)
    linarith
  have hprod := prod_le_one_of_sum_le hr_nn hr_sum
  have hprod_eq : ∏ i : Fin n, r i = ((n : ℝ) ^ n * ∏ i : Fin n, x i) / S ^ n := by
    dsimp only [r]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq, div_le_one (pow_pos hS_pos n)] at hprod
  exact hprod

/-- Observation C: Chebyshev's sum inequality + AM-GM on a single constant-ratio block. -/
theorem block_prod_ge {L : ℕ} (hL : 0 < L) {g dvec : Fin L → ℝ}
    (hg_pos : ∀ i, 0 < g i)
    (hd_pos : ∀ i, 0 < dvec i)
    (hg_anti : ∀ i j : Fin L, i.1 ≤ j.1 → g j ≤ g i)
    (hr_anti : ∀ i j : Fin L, i.1 ≤ j.1 → dvec j / g j ≤ dvec i / g i)
    (hsum : ∑ i : Fin L, dvec i = ∑ i : Fin L, g i) :
    ∏ i : Fin L, dvec i ≤ ∏ i : Fin L, g i := by
  let r : Fin L → ℝ := fun i => dvec i / g i
  have hr_pos : ∀ i, 0 < r i := fun i => div_pos (hd_pos i) (hg_pos i)
  have hcheb_nn : 0 ≤ ∑ i : Fin L, ∑ j : Fin L, (g i - g j) * (r i - r j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases le_total i.1 j.1 with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hg_anti i j hij)) (sub_nonneg.mpr (hr_anti i j hij))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hg_anti j i hji)) (sub_nonpos.mpr (hr_anti j i hji))
  have hcheb_eq : (∑ i : Fin L, ∑ j : Fin L, (g i - g j) * (r i - r j)) =
      2 * (L : ℝ) * (∑ i : Fin L, g i * r i) - 2 * (∑ i : Fin L, g i) * (∑ j : Fin L, r j) := by
    have hinner : ∀ i : Fin L, (∑ j : Fin L, (g i - g j) * (r i - r j)) =
        (L : ℝ) * (g i * r i) - g i * (∑ j : Fin L, r j) -
          (∑ j : Fin L, g j) * r i + ∑ j : Fin L, g j * r j := by
      intro i
      have hexp : ∀ j : Fin L, (g i - g j) * (r i - r j) =
          (g i * r i - g i * r j - g j * r i) + g j * r j := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hgr_sum : ∑ i : Fin L, g i * r i = ∑ i : Fin L, g i := by
    have h1 : ∑ i : Fin L, g i * r i = ∑ i : Fin L, dvec i :=
      Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (dvec i) (ne_of_gt (hg_pos i))
    rw [h1, hsum]
  have hSg_pos : 0 < ∑ i : Fin L, g i :=
    Finset.sum_pos (fun i _ => hg_pos i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hsum_r_le : ∑ j : Fin L, r j ≤ (L : ℝ) := by
    rw [hcheb_eq, hgr_sum] at hcheb_nn
    nlinarith
  have hprod_r : ∏ i : Fin L, r i ≤ 1 :=
    prod_le_one_of_sum_le (fun i => le_of_lt (hr_pos i)) hsum_r_le
  have hprod_d : ∏ i : Fin L, dvec i = (∏ i : Fin L, g i) * (∏ i : Fin L, r i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ (dvec i) (ne_of_gt (hg_pos i))).symm
  rw [hprod_d]
  have hPg_nn : 0 ≤ ∏ i : Fin L, g i := Finset.prod_nonneg fun i _ => le_of_lt (hg_pos i)
  nlinarith

/-- Partial sum `∑_{j ≤ r} s j`. -/
def prefSum {d : ℕ} (s : Fin d → ℝ) (r : ℕ) : ℝ :=
  ∑ j : Fin d, if j.1 ≤ r then s j else 0

theorem prefSum_succ {d : ℕ} (s : Fin d → ℝ) {r : ℕ} (hr : r + 1 < d) :
    prefSum s (r + 1) = prefSum s r + s ⟨r + 1, hr⟩ := by
  unfold prefSum
  have hterm : ∀ j : Fin d, (if j.1 ≤ r + 1 then s j else 0) =
      (if j.1 ≤ r then s j else 0) + (if j = ⟨r + 1, hr⟩ then s j else 0) := by
    intro j
    by_cases h1 : j.1 ≤ r
    · have h2 : j.1 ≤ r + 1 := by omega
      have hne : j ≠ ⟨r + 1, hr⟩ := fun h => by subst h; simp at h1
      simp [h1, h2, hne]
    · by_cases h2 : j.1 = r + 1
      · have heq : j = ⟨r + 1, hr⟩ := Fin.ext h2
        simp [heq]
      · have hgt : ¬ j.1 ≤ r + 1 := by omega
        have hne : j ≠ ⟨r + 1, hr⟩ := fun h => h2 (congrArg Fin.val h)
        simp [h1, hgt, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

theorem prefSum_zero {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) :
    prefSum s 0 = s ⟨0, hd⟩ := by
  unfold prefSum
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro j _ hj0
    have : ¬ j.1 ≤ 0 := by
      intro hle
      exact hj0 (Fin.ext (by dsimp; omega))
    simp [this]
  · intro h0'; exact absurd (Finset.mem_univ _) h0'

/-- Compact feasible set for product minimization. -/
def prodMinSet {d : ℕ} (c : Fin d → ℝ) (M : ℝ) : Set (Fin d → ℝ) :=
  { s | (∀ i, 0 ≤ s i ∧ s i ≤ M) ∧
        (∀ i (hi : i.1 + 1 < d), (3 : ℝ) / 4 * s i ≤ s ⟨i.1 + 1, hi⟩) ∧
        (∀ r : Fin d, prefSum c r.1 ≤ prefSum s r.1) }

theorem isCompact_prodMinSet {d : ℕ} (c : Fin d → ℝ) (M : ℝ) :
    IsCompact (prodMinSet c M) := by
  have hbox : prodMinSet c M ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) M) :=
    fun s hs i _ => hs.1 i
  have h1 : IsClosed { s : Fin d → ℝ | ∀ i, 0 ≤ s i ∧ s i ≤ M } := by
    have heq : { s : Fin d → ℝ | ∀ i, 0 ≤ s i ∧ s i ≤ M } =
        ⋂ i : Fin d, ({ s | 0 ≤ s i } ∩ { s | s i ≤ M }) := by ext s; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed { s : Fin d → ℝ | ∀ i (hi : i.1 + 1 < d),
      (3 : ℝ) / 4 * s i ≤ s ⟨i.1 + 1, hi⟩ } := by
    have heq : { s : Fin d → ℝ | ∀ i (hi : i.1 + 1 < d),
        (3 : ℝ) / 4 * s i ≤ s ⟨i.1 + 1, hi⟩ } =
        ⋂ i : Fin d, ⋂ hi : i.1 + 1 < d, { s | (3 : ℝ) / 4 * s i ≤ s ⟨i.1 + 1, hi⟩ } := by
      ext s; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_le (continuous_const.mul (continuous_apply i))
        (continuous_apply (⟨i.1 + 1, hi⟩ : Fin d))
  have h3 : IsClosed { s : Fin d → ℝ | ∀ r : Fin d, prefSum c r.1 ≤ prefSum s r.1 } := by
    have heq : { s : Fin d → ℝ | ∀ r : Fin d, prefSum c r.1 ≤ prefSum s r.1 } =
        ⋂ r : Fin d, { s | prefSum c r.1 ≤ prefSum s r.1 } := by ext s; simp
    rw [heq]
    refine isClosed_iInter fun r => isClosed_le continuous_const ?_
    unfold prefSum
    refine continuous_finset_sum' Finset.univ
      (fun (j : Fin d) (s : Fin d → ℝ) => if j.1 ≤ r.1 then s j else 0) fun j _ => ?_
    by_cases hj : j.1 ≤ r.1
    · simp only [hj, ↓reduceIte]; exact continuous_apply j
    · simp only [hj, ↓reduceIte]; exact continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (h1.inter (h2.inter h3)) hbox

/-- Observation B (last block): a minimizer's final block `[a, d-1]` cannot have strict prefix
slack throughout, because scaling it down by `1 - η` strictly decreases `∏ s_i`. -/
theorem prodMin_obsB_last {d : ℕ} {c s : Fin d → ℝ} {M : ℝ}
    (hs_mem : s ∈ prodMinSet c M)
    (hs_min : ∀ y ∈ prodMinSet c M, ∏ i : Fin d, s i ≤ ∏ i : Fin d, y i)
    (hs_pos : ∀ i : Fin d, 0 < s i)
    {a b : Fin d} (hab : a.1 ≤ b.1) (_hb_last : b.1 = d - 1)
    (hJ_left : ∀ ha : 0 < a.1, (3 : ℝ) / 4 * s ⟨a.1 - 1, by omega⟩ < s a)
    (hJ_slack : ∀ r : Fin d, a.1 ≤ r.1 → prefSum c r.1 < prefSum s r.1) :
    False := by
  let η_left : ℝ := if ha : 0 < a.1 then (s a - (3 / 4) * s ⟨a.1 - 1, by omega⟩) / s a else 1 / 2
  have hη_left_pos : 0 < η_left := by
    dsimp only [η_left]
    split_ifs with ha
    · exact div_pos (sub_pos.mpr (hJ_left ha)) (hs_pos a)
    · norm_num
  let slackFn : Fin d → ℝ := fun r => if a.1 ≤ r.1 then prefSum s r.1 - prefSum c r.1 else 1
  let slack_min : ℝ := Finset.univ.inf' ⟨b, Finset.mem_univ b⟩ slackFn
  have hslack_min_pos : 0 < slack_min :=
    (Finset.lt_inf'_iff _).mpr fun r _ => by
      dsimp only [slackFn]
      split_ifs with har
      · exact sub_pos.mpr (hJ_slack r har)
      · exact one_pos
  let S_all : ℝ := ∑ j : Fin d, s j
  have hS_all_pos : 0 < S_all := Finset.sum_pos (fun j _ => hs_pos j) ⟨b, Finset.mem_univ b⟩
  let η : ℝ := min (1 / 2) (min η_left (slack_min / S_all))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hη_left_pos (div_pos hslack_min_pos hS_all_pos))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_l : η ≤ η_left := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_s : η ≤ slack_min / S_all := le_trans (min_le_right _ _) (min_le_right _ _)
  let s' : Fin d → ℝ := fun j => if a.1 ≤ j.1 then (1 - η) * s j else s j
  have hs'_mem : s' ∈ prodMinSet c M := by
    refine ⟨fun j => ?_, fun j hj => ?_, fun r => ?_⟩
    · dsimp only [s']
      split_ifs
      · constructor
        · exact mul_nonneg (by linarith) (le_of_lt (hs_pos j))
        · nlinarith [hs_pos j, (hs_mem.1 j).2]
      · exact hs_mem.1 j
    · by_cases hja : a.1 ≤ j.1
      · have hj1a : a.1 ≤ j.1 + 1 := by omega
        dsimp only [s']
        simp only [hja, hj1a, ↓reduceIte]
        have hr := hs_mem.2.1 j hj
        nlinarith
      · by_cases hj1a : a.1 ≤ j.1 + 1
        · have ha_pos : 0 < a.1 := by omega
          have hj_eq : j = ⟨a.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj1_eq : (⟨j.1 + 1, hj⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
          dsimp only [s']
          simp only [hja, hj1a, ↓reduceIte]
          rw [hj1_eq, hj_eq]
          have hη_le : η ≤ (s a - (3 / 4) * s ⟨a.1 - 1, by omega⟩) / s a := by
            simpa [η_left, ha_pos] using hη_l
          have h1 := (le_div_iff₀ (hs_pos a)).mp hη_le
          linarith
        · dsimp only [s']
          simp only [hja, hj1a, ↓reduceIte]
          exact hs_mem.2.1 j hj
    · by_cases hra : a.1 ≤ r.1
      · have hdiff : prefSum s r.1 - prefSum s' r.1 ≤ η * S_all := by
          unfold prefSum
          rw [← Finset.sum_sub_distrib]
          have h1 : ∑ j : Fin d, ((if j.1 ≤ r.1 then s j else 0) -
              (if j.1 ≤ r.1 then s' j else 0)) ≤ ∑ j : Fin d, η * s j := by
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp only [s']
            split_ifs <;> nlinarith [hs_pos j]
          rw [← Finset.mul_sum] at h1
          exact h1
        have hle_slack : slack_min ≤ prefSum s r.1 - prefSum c r.1 := by
          have h : slack_min ≤ slackFn r := Finset.inf'_le slackFn (Finset.mem_univ r)
          dsimp only [slackFn] at h
          split_ifs at h
          exact h
        have hηS : η * S_all ≤ slack_min := (le_div_iff₀ hS_all_pos).mp hη_s
        linarith
      · have hsame : prefSum s' r.1 = prefSum s r.1 := by
          unfold prefSum
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hjr
          · dsimp only [s']; split_ifs; omega; rfl
          · rfl
        rw [hsame]
        exact hs_mem.2.2 r
  have hPs'_lt : (∏ i : Fin d, s' i) < ∏ i : Fin d, s i := by
    rw [← Finset.mul_prod_erase Finset.univ s' (Finset.mem_univ b),
        ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ b)]
    have hrest_nn : ∀ j ∈ Finset.univ.erase b, 0 ≤ s' j := fun j _ => by
      dsimp only [s']
      split_ifs
      · exact mul_nonneg (by linarith) (le_of_lt (hs_pos j))
      · exact le_of_lt (hs_pos j)
    have hrest_le : (∏ j ∈ Finset.univ.erase b, s' j) ≤ ∏ j ∈ Finset.univ.erase b, s j := by
      refine prod_le_prod_nonneg _ hrest_nn fun j _ => ?_
      dsimp only [s']
      split_ifs
      · nlinarith [hs_pos j]
      · exact le_rfl
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase b, s j := Finset.prod_pos fun j _ => hs_pos j
    have hsb' : s' b = (1 - η) * s b := by dsimp only [s']; split_ifs; rfl
    rw [hsb']
    have h1 : (1 - η) * s b * ∏ j ∈ Finset.univ.erase b, s' j ≤
        (1 - η) * s b * ∏ j ∈ Finset.univ.erase b, s j :=
      mul_le_mul_of_nonneg_left hrest_le (mul_nonneg (by linarith) (le_of_lt (hs_pos b)))
    have h2 : (1 - η) * s b * ∏ j ∈ Finset.univ.erase b, s j <
        s b * ∏ j ∈ Finset.univ.erase b, s j := by
      have hprod_pos : 0 < η * (s b * ∏ j ∈ Finset.univ.erase b, s j) :=
        mul_pos hη_pos (mul_pos (hs_pos b) hrest_pos)
      linarith
    linarith
  linarith [hs_min s' hs'_mem]

/-- Observation B (interior block): if a non-final block `J = [a, b]` has strict prefix slack
throughout, perturbing `J` by `1 + δ/S_J` and the next block `J' = [b+1, b']` by `1 - δ/S_{J'}`
satisfies `P(δ) P(-δ) < P(0)²`, contradicting minimality. -/
theorem prodMin_obsB_interior {d : ℕ} {c s : Fin d → ℝ} {M : ℝ}
    (hM_pos : 0 < M)
    (hs_mem : s ∈ prodMinSet c M)
    (hs_min : ∀ y ∈ prodMinSet c M, ∏ i : Fin d, s i ≤ ∏ i : Fin d, y i)
    (hs_pos : ∀ i : Fin d, 0 < s i)
    (hs_lt_M : ∀ i : Fin d, s i < M)
    {a b b' : Fin d} (hab : a.1 ≤ b.1) (hblast : b.1 + 1 < d) (hbb' : b.1 + 1 ≤ b'.1)
    (hJ_left : ∀ ha : 0 < a.1, (3 : ℝ) / 4 * s ⟨a.1 - 1, by omega⟩ < s a)
    (hb_gap : (3 : ℝ) / 4 * s b < s ⟨b.1 + 1, hblast⟩)
    (hb'_gap : ∀ hb' : b'.1 + 1 < d, (3 : ℝ) / 4 * s b' < s ⟨b'.1 + 1, hb'⟩)
    (hJ_slack : ∀ r : Fin d, a.1 ≤ r.1 → r.1 ≤ b.1 → prefSum c r.1 < prefSum s r.1)
    (hJ'_slack : ∀ r : Fin d, b.1 + 1 ≤ r.1 → r.1 < b'.1 → prefSum c r.1 < prefSum s r.1) :
    False := by
  let b1 : Fin d := ⟨b.1 + 1, hblast⟩
  let SJ : ℝ := ∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then s j else 0
  let SJ' : ℝ := ∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then s j else 0
  have hSJ_pos : 0 < SJ := by
    have hle := Finset.single_le_sum
      (f := fun j : Fin d => if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then s j else 0)
      (fun j _ => by split_ifs; exact le_of_lt (hs_pos j); exact le_rfl) (Finset.mem_univ b)
    split_ifs at hle
    · linarith [hs_pos b]
    · omega
  have hSJ'_pos : 0 < SJ' := by
    have hle := Finset.single_le_sum
      (f := fun j : Fin d => if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then s j else 0)
      (fun j _ => by split_ifs; exact le_of_lt (hs_pos j); exact le_rfl) (Finset.mem_univ b1)
    split_ifs at hle
    · linarith [hs_pos b1]
    · dsimp only [b1] at *; omega
  let sPert : ℝ → Fin d → ℝ := fun δ j =>
    if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then (1 + δ / SJ) * s j
    else if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then (1 - δ / SJ') * s j
    else s j
  have hSmin_pos : 0 < min SJ SJ' := lt_min hSJ_pos hSJ'_pos
  -- 1. Box bounds `[0, M]`
  have hδ_bounds : ∃ δ₁ > 0, ∀ δ : ℝ, |δ| ≤ δ₁ → ∀ j : Fin d, 0 ≤ sPert δ j ∧ sPert δ j ≤ M := by
    let gapM : ℝ := Finset.univ.inf' ⟨b, Finset.mem_univ b⟩ fun j => M - s j
    have hgapM_pos : 0 < gapM :=
      (Finset.lt_inf'_iff _).mpr fun j _ => sub_pos.mpr (hs_lt_M j)
    let δ₁ : ℝ := min (min SJ SJ' / 2) (gapM * min SJ SJ' / (2 * M))
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    refine ⟨δ₁, hδ₁_pos, fun δ hδ j => ?_⟩
    have hδ_S : |δ| ≤ min SJ SJ' / 2 := le_trans hδ (min_le_left _ _)
    have hδ_M : |δ| ≤ gapM * min SJ SJ' / (2 * M) := le_trans hδ (min_le_right _ _)
    have hdivJ : |δ / SJ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hSJ_pos, div_le_iff₀ hSJ_pos]
      linarith [min_le_left SJ SJ']
    have hdivJ' : |δ / SJ'| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hSJ'_pos, div_le_iff₀ hSJ'_pos]
      linarith [min_le_right SJ SJ']
    have hdivJ_M : |δ / SJ| * s j ≤ M - s j := by
      have h1 : gapM ≤ M - s j := Finset.inf'_le (fun k : Fin d => M - s k) (Finset.mem_univ j)
      have h2 : |δ| / SJ ≤ gapM / (2 * M) := by
        rw [div_le_div_iff₀ hSJ_pos (by positivity)]
        have hle : |δ| * (2 * M) ≤ gapM * min SJ SJ' := (le_div_iff₀ (by positivity)).mp hδ_M
        have hmin : gapM * min SJ SJ' ≤ gapM * SJ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hgapM_pos)
        linarith
      rw [abs_div, abs_of_pos hSJ_pos]
      have h3 : (|δ| / SJ) * s j ≤ (gapM / (2 * M)) * M :=
        mul_le_mul h2 (le_of_lt (hs_lt_M j)) (le_of_lt (hs_pos j)) (by positivity)
      have h4 : (gapM / (2 * M)) * M = gapM / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    have hdivJ'_M : |δ / SJ'| * s j ≤ M - s j := by
      have h1 : gapM ≤ M - s j := Finset.inf'_le (fun k : Fin d => M - s k) (Finset.mem_univ j)
      have h2 : |δ| / SJ' ≤ gapM / (2 * M) := by
        rw [div_le_div_iff₀ hSJ'_pos (by positivity)]
        have hle : |δ| * (2 * M) ≤ gapM * min SJ SJ' := (le_div_iff₀ (by positivity)).mp hδ_M
        have hmin : gapM * min SJ SJ' ≤ gapM * SJ' :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hgapM_pos)
        linarith
      rw [abs_div, abs_of_pos hSJ'_pos]
      have h3 : (|δ| / SJ') * s j ≤ (gapM / (2 * M)) * M :=
        mul_le_mul h2 (le_of_lt (hs_lt_M j)) (le_of_lt (hs_pos j)) (by positivity)
      have h4 : (gapM / (2 * M)) * M = gapM / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    dsimp only [sPert]
    split_ifs
    · have h1 := abs_le.mp hdivJ
      constructor
      · exact mul_nonneg (by linarith) (le_of_lt (hs_pos j))
      · have h2 : (δ / SJ) * s j ≤ |δ / SJ| * s j :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt (hs_pos j))
        linarith
    · have h1 := abs_le.mp hdivJ'
      constructor
      · exact mul_nonneg (by linarith) (le_of_lt (hs_pos j))
      · have h2 : -(δ / SJ') * s j ≤ |δ / SJ'| * s j :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (le_of_lt (hs_pos j))
        linarith
    · exact hs_mem.1 j
  -- 2. Ratio constraints `(3/4) * s_j ≤ s_{j+1}`
  have hδ_ratios : ∃ δ₂ > 0, ∀ δ : ℝ, |δ| ≤ δ₂ →
      ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * sPert δ j ≤ sPert δ ⟨j.1 + 1, hj⟩ := by
    have hsingle_rat : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
        ∃ δj > 0, ∀ δ : ℝ, |δ| ≤ δj → (3 : ℝ) / 4 * sPert δ j ≤ sPert δ ⟨j.1 + 1, hj⟩ := by
      intro j hj
      by_cases h1 : a.1 ≤ j.1 ∧ j.1 ≤ b.1
      · by_cases h1' : j.1 < b.1
        · refine ⟨min SJ SJ' / 2, by positivity, fun δ hδ => ?_⟩
          have hscale_nn : 0 ≤ 1 + δ / SJ := by
            have : |δ / SJ| ≤ 1 / 2 := by
              rw [abs_div, abs_of_pos hSJ_pos, div_le_iff₀ hSJ_pos]
              linarith [min_le_left SJ SJ']
            linarith [(abs_le.mp this).1]
          dsimp only [sPert]
          split_ifs
          · have hr := hs_mem.2.1 j hj; nlinarith
          all_goals omega
        · -- `j = b`, `j + 1 = b + 1`
          have hjb : j = b := Fin.ext (by omega)
          have hjb1 : (⟨j.1 + 1, hj⟩ : Fin d) = b1 := Fin.ext (by dsimp [b1]; omega)
          let gap : ℝ := s b1 - (3 : ℝ) / 4 * s b
          have hgap : 0 < gap := sub_pos.mpr hb_gap
          let denom : ℝ := (3 / 4) * s b / SJ + s b1 / SJ'
          have hdenom : 0 < denom :=
            add_pos (div_pos (mul_pos (by norm_num) (hs_pos b)) hSJ_pos)
              (div_pos (hs_pos b1) hSJ'_pos)
          refine ⟨gap / denom, div_pos hgap hdenom, fun δ hδ => ?_⟩
          have hsj : sPert δ j = (1 + δ / SJ) * s b := by
            dsimp only [sPert]; split_ifs; rw [hjb]
          have hsj1 : sPert δ ⟨j.1 + 1, hj⟩ = (1 - δ / SJ') * s b1 := by
            dsimp only [sPert]; split_ifs
            · omega
            · rw [hjb1]
            · omega
          rw [hsj, hsj1]
          have hle : |δ| * denom ≤ gap := (le_div_iff₀ hdenom).mp hδ
          have h1' : δ * denom ≤ |δ| * denom :=
            mul_le_mul_of_nonneg_right (le_abs_self δ) (le_of_lt hdenom)
          have hdiff : (1 - δ / SJ') * s b1 - (3 / 4) * ((1 + δ / SJ) * s b) =
              gap - δ * denom := by dsimp only [gap, denom]; ring
          linarith
      · by_cases h2 : b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1
        · by_cases h2' : j.1 < b'.1
          · refine ⟨min SJ SJ' / 2, by positivity, fun δ hδ => ?_⟩
            have hscale_nn : 0 ≤ 1 - δ / SJ' := by
              have : |δ / SJ'| ≤ 1 / 2 := by
                rw [abs_div, abs_of_pos hSJ'_pos, div_le_iff₀ hSJ'_pos]
                linarith [min_le_right SJ SJ']
              linarith [(abs_le.mp this).2]
            dsimp only [sPert]
            split_ifs <;> first | (have hr := hs_mem.2.1 j hj; nlinarith) | omega
          · -- `j = b'`, `j + 1 = b' + 1`
            have hjb' : j = b' := Fin.ext (by omega)
            have hstrict : (3 : ℝ) / 4 * s j < s ⟨j.1 + 1, hj⟩ := by
              have hb'1 : b'.1 + 1 < d := by omega
              have h := hb'_gap hb'1
              have hs1 : s j = s b' := congrArg s hjb'
              have hs2 : s ⟨j.1 + 1, hj⟩ = s ⟨b'.1 + 1, hb'1⟩ :=
                congrArg s (Fin.ext (by dsimp; omega))
              rw [hs1, hs2]; exact h
            let gap : ℝ := s ⟨j.1 + 1, hj⟩ - (3 : ℝ) / 4 * s j
            have hgap : 0 < gap := sub_pos.mpr hstrict
            let denom : ℝ := (3 / 4) * s j / SJ'
            have hdenom : 0 < denom := div_pos (mul_pos (by norm_num) (hs_pos j)) hSJ'_pos
            refine ⟨gap / denom, div_pos hgap hdenom, fun δ hδ => ?_⟩
            have hsj : sPert δ j = (1 - δ / SJ') * s j := by
              dsimp only [sPert]; split_ifs; rfl
            have hsj1 : sPert δ ⟨j.1 + 1, hj⟩ = s ⟨j.1 + 1, hj⟩ := by
              dsimp only [sPert]; split_ifs <;> first | rfl | omega
            rw [hsj, hsj1]
            have hle : |δ| * denom ≤ gap := (le_div_iff₀ hdenom).mp hδ
            have h1' : (-δ) * denom ≤ |δ| * denom :=
              mul_le_mul_of_nonneg_right (neg_le_abs δ) (le_of_lt hdenom)
            have hdiff : s ⟨j.1 + 1, hj⟩ - (3 / 4) * ((1 - δ / SJ') * s j) =
                gap - (-δ) * denom := by dsimp only [gap, denom]; ring
            linarith
        · by_cases h3 : a.1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ b.1
          · -- `j = a - 1`, `j + 1 = a`
            have ha_pos : 0 < a.1 := by omega
            have hstrict : (3 : ℝ) / 4 * s j < s ⟨j.1 + 1, hj⟩ := by
              have h := hJ_left ha_pos
              have hs1 : s j = s ⟨a.1 - 1, by omega⟩ := congrArg s (Fin.ext (by dsimp; omega))
              have hs2 : s ⟨j.1 + 1, hj⟩ = s a := congrArg s (Fin.ext (by dsimp; omega))
              rw [hs1, hs2]; exact h
            let gap : ℝ := s ⟨j.1 + 1, hj⟩ - (3 : ℝ) / 4 * s j
            have hgap : 0 < gap := sub_pos.mpr hstrict
            let denom : ℝ := s ⟨j.1 + 1, hj⟩ / SJ
            have hdenom : 0 < denom := div_pos (hs_pos _) hSJ_pos
            refine ⟨gap / denom, div_pos hgap hdenom, fun δ hδ => ?_⟩
            have hsj : sPert δ j = s j := by
              dsimp only [sPert]; split_ifs; rfl
            have hsj1 : sPert δ ⟨j.1 + 1, hj⟩ = (1 + δ / SJ) * s ⟨j.1 + 1, hj⟩ := by
              dsimp only [sPert]; split_ifs; rfl
            rw [hsj, hsj1]
            have hle : |δ| * denom ≤ gap := (le_div_iff₀ hdenom).mp hδ
            have h1' : (-δ) * denom ≤ |δ| * denom :=
              mul_le_mul_of_nonneg_right (neg_le_abs δ) (le_of_lt hdenom)
            have hdiff : (1 + δ / SJ) * s ⟨j.1 + 1, hj⟩ - (3 / 4) * s j =
                gap - (-δ) * denom := by dsimp only [gap, denom]; ring
            linarith
          · refine ⟨1, one_pos, fun δ _ => ?_⟩
            have hsj : sPert δ j = s j := by
              dsimp only [sPert]; split_ifs; rfl
            have hsj1 : sPert δ ⟨j.1 + 1, hj⟩ = s ⟨j.1 + 1, hj⟩ := by
              dsimp only [sPert]; split_ifs <;> first | rfl | omega
            rw [hsj, hsj1]
            exact hs_mem.2.1 j hj
    let δfun : Fin d → ℝ := fun j =>
      if hj : j.1 + 1 < d then Classical.choose (hsingle_rat j hj) else 1
    have hδfun_pos : ∀ j, 0 < δfun j := fun j => by
      dsimp only [δfun]
      split_ifs with hj
      · exact (Classical.choose_spec (hsingle_rat j hj)).1
      · exact one_pos
    let δ₂ : ℝ := Finset.univ.inf' ⟨b, Finset.mem_univ b⟩ δfun
    refine ⟨δ₂, (Finset.lt_inf'_iff _).mpr fun j _ => hδfun_pos j, fun δ hδ j hj => ?_⟩
    have hle : |δ| ≤ Classical.choose (hsingle_rat j hj) := by
      have h1 : δ₂ ≤ δfun j := Finset.inf'_le δfun (Finset.mem_univ j)
      simp only [δfun, hj, ↓reduceDIte] at h1
      linarith
    exact (Classical.choose_spec (hsingle_rat j hj)).2 δ hle
  -- 3. Prefix constraints
  have hδ_prefs : ∃ δ₃ > 0, ∀ δ : ℝ, |δ| ≤ δ₃ →
      ∀ r : Fin d, prefSum c r.1 ≤ prefSum (sPert δ) r.1 := by
    have hsingle_pref : ∀ r : Fin d, ∃ δr > 0, ∀ δ : ℝ, |δ| ≤ δr →
        prefSum c r.1 ≤ prefSum (sPert δ) r.1 := by
      intro r
      by_cases hlo : r.1 < a.1
      · refine ⟨1, one_pos, fun δ _ => ?_⟩
        have hsame : prefSum (sPert δ) r.1 = prefSum s r.1 := by
          unfold prefSum
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hjr
          · have h1 : ¬ (a.1 ≤ j.1 ∧ j.1 ≤ b.1) := by omega
            have h2 : ¬ (b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1) := by omega
            dsimp only [sPert]; simp only [h1, h2, ↓reduceIte]
          · rfl
        rw [hsame]; exact hs_mem.2.2 r
      · by_cases hhi : b'.1 ≤ r.1
        · refine ⟨1, one_pos, fun δ _ => ?_⟩
          have hsame : prefSum (sPert δ) r.1 = prefSum s r.1 := by
            have hdiff : prefSum (sPert δ) r.1 - prefSum s r.1 = 0 := by
              unfold prefSum
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ j : Fin d,
                  (if j.1 ≤ r.1 then sPert δ j else 0) - (if j.1 ≤ r.1 then s j else 0) =
                  (if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then (δ / SJ) * s j else 0) -
                  (if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then (δ / SJ') * s j else 0) := by
                intro j
                by_cases hjr : j.1 ≤ r.1
                · simp only [hjr, ↓reduceIte]
                  dsimp only [sPert]
                  split_ifs <;> first | (exfalso; omega) | ring
                · simp only [hjr, ↓reduceIte, sub_self]
                  split_ifs <;> first | (exfalso; omega) | ring
              simp_rw [hterm, Finset.sum_sub_distrib]
              have hsum1 : (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then (δ / SJ) * s j else 0) = δ := by
                have h1 : (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then (δ / SJ) * s j else 0) =
                    (δ / SJ) * SJ := by
                  dsimp only [SJ]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                rw [h1, div_mul_cancel₀ _ (ne_of_gt hSJ_pos)]
              have hsum2 : (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then (δ / SJ') * s j else 0) = δ := by
                have h2 : (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then (δ / SJ') * s j else 0) =
                    (δ / SJ') * SJ' := by
                  dsimp only [SJ']; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                rw [h2, div_mul_cancel₀ _ (ne_of_gt hSJ'_pos)]
              rw [hsum1, hsum2, sub_self]
            linarith
          rw [hsame]; exact hs_mem.2.2 r
        · have hslack : 0 < prefSum s r.1 - prefSum c r.1 := by
            by_cases hrb : r.1 ≤ b.1
            · exact sub_pos.mpr (hJ_slack r (by omega) hrb)
            · exact sub_pos.mpr (hJ'_slack r (by omega) (by omega))
          let gap : ℝ := prefSum s r.1 - prefSum c r.1
          refine ⟨gap / 2, by linarith, fun δ hδ => ?_⟩
          have hdiff : |prefSum (sPert δ) r.1 - prefSum s r.1| ≤ 2 * |δ| := by
            unfold prefSum
            rw [← Finset.sum_sub_distrib]
            have hbound : ∑ j : Fin d, |(if j.1 ≤ r.1 then sPert δ j else 0) -
                (if j.1 ≤ r.1 then s j else 0)| ≤
                (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then |δ / SJ| * s j else 0) +
                (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then |δ / SJ'| * s j else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hjr : j.1 ≤ r.1
              · simp only [hjr, ↓reduceIte]
                dsimp only [sPert]
                split_ifs
                all_goals first
                  | omega
                  | (have hsub : (1 + δ / SJ) * s j - s j = (δ / SJ) * s j := by ring
                     rw [hsub, abs_mul, abs_of_pos (hs_pos j), add_zero])
                  | (have hsub : (1 - δ / SJ') * s j - s j = -(δ / SJ') * s j := by ring
                     rw [hsub, abs_mul, abs_neg, abs_of_pos (hs_pos j), zero_add])
                  | simp
              · simp only [hjr, ↓reduceIte, sub_self, abs_zero]
                refine add_nonneg ?_ ?_ <;>
                  (split_ifs; exact mul_nonneg (abs_nonneg _) (le_of_lt (hs_pos j)); exact le_rfl)
            have hsum1 : (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then |δ / SJ| * s j else 0) = |δ| := by
              have h1 : (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then |δ / SJ| * s j else 0) =
                  |δ / SJ| * SJ := by
                dsimp only [SJ]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [h1, abs_div, abs_of_pos hSJ_pos, div_mul_cancel₀ _ (ne_of_gt hSJ_pos)]
            have hsum2 : (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then |δ / SJ'| * s j else 0) = |δ| := by
              have h2 : (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then |δ / SJ'| * s j else 0) =
                  |δ / SJ'| * SJ' := by
                dsimp only [SJ']; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [h2, abs_div, abs_of_pos hSJ'_pos, div_mul_cancel₀ _ (ne_of_gt hSJ'_pos)]
            calc |∑ j : Fin d, ((if j.1 ≤ r.1 then sPert δ j else 0) - (if j.1 ≤ r.1 then s j else 0))|
                ≤ ∑ j : Fin d, |(if j.1 ≤ r.1 then sPert δ j else 0) - (if j.1 ≤ r.1 then s j else 0)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then |δ / SJ| * s j else 0) +
                  (∑ j : Fin d, if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then |δ / SJ'| * s j else 0) := hbound
              _ = |δ| + |δ| := by rw [hsum1, hsum2]
              _ = 2 * |δ| := by ring
          have hneg := (abs_le.mp hdiff).1
          linarith
    let δ₃ : ℝ := Finset.univ.inf' ⟨b, Finset.mem_univ b⟩ fun r => Classical.choose (hsingle_pref r)
    refine ⟨δ₃, (Finset.lt_inf'_iff _).mpr fun r _ => (Classical.choose_spec (hsingle_pref r)).1,
      fun δ hδ r => (Classical.choose_spec (hsingle_pref r)).2 δ
        (le_trans hδ (Finset.inf'_le (fun r' : Fin d => Classical.choose (hsingle_pref r')) (Finset.mem_univ r)))⟩
  -- 4. Combine `δ` and compare `P(δ) * P(-δ) < P(0)²`
  obtain ⟨δ₁, hδ₁, hbnd⟩ := hδ_bounds
  obtain ⟨δ₂, hδ₂, hrat⟩ := hδ_ratios
  obtain ⟨δ₃, hδ₃, hprf⟩ := hδ_prefs
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ (min SJ SJ' / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (by positivity))
  have hδ_le1 : |δ| ≤ δ₁ := by rw [abs_of_pos hδ_pos]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le2 : |δ| ≤ δ₂ := by rw [abs_of_pos hδ_pos]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le3 : |δ| ≤ δ₃ := by rw [abs_of_pos hδ_pos]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_half : δ ≤ min SJ SJ' / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmem_pos : sPert δ ∈ prodMinSet c M := ⟨hbnd δ hδ_le1, hrat δ hδ_le2, hprf δ hδ_le3⟩
  have hmem_neg : sPert (-δ) ∈ prodMinSet c M := ⟨hbnd (-δ) (by simpa using hδ_le1),
    hrat (-δ) (by simpa using hδ_le2), hprf (-δ) (by simpa using hδ_le3)⟩
  have hmin_pos : (∏ j : Fin d, s j) ≤ ∏ j : Fin d, sPert δ j := hs_min _ hmem_pos
  have hmin_neg : (∏ j : Fin d, s j) ≤ ∏ j : Fin d, sPert (-δ) j := hs_min _ hmem_neg
  have hPs_pos : 0 < ∏ j : Fin d, s j := Finset.prod_pos fun j _ => hs_pos j
  let fac : Fin d → ℝ := fun j =>
    if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then 1 - (δ / SJ) ^ 2
    else if b.1 + 1 ≤ j.1 ∧ j.1 ≤ b'.1 then 1 - (δ / SJ') ^ 2
    else 1
  have hprod_mul : (∏ j : Fin d, sPert δ j) * (∏ j : Fin d, sPert (-δ) j) =
      (∏ j : Fin d, s j) ^ 2 * ∏ j : Fin d, fac j := by
    rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [sPert, fac]
    split_ifs <;> ring
  have hfac_bnd : ∀ j : Fin d, 0 ≤ fac j ∧ fac j ≤ 1 := by
    intro j
    have h1 : 0 < 1 - (δ / SJ) ^ 2 ∧ 1 - (δ / SJ) ^ 2 < 1 := by
      have hlt : δ / SJ ≤ 1 / 2 := by rw [div_le_iff₀ hSJ_pos]; linarith [min_le_left SJ SJ']
      have hpos_d : 0 < δ / SJ := div_pos hδ_pos hSJ_pos
      constructor <;> nlinarith
    have h2 : 0 < 1 - (δ / SJ') ^ 2 ∧ 1 - (δ / SJ') ^ 2 < 1 := by
      have hlt : δ / SJ' ≤ 1 / 2 := by rw [div_le_iff₀ hSJ'_pos]; linarith [min_le_right SJ SJ']
      have hpos_d : 0 < δ / SJ' := div_pos hδ_pos hSJ'_pos
      constructor <;> nlinarith
    dsimp only [fac]
    split_ifs <;> constructor <;> linarith
  have hfac_b_lt : fac b < 1 := by
    dsimp only [fac]
    split_ifs
    · have hpos_d : 0 < δ / SJ := div_pos hδ_pos hSJ_pos
      nlinarith
    · omega
    · omega
  have hfactor_lt : (∏ j : Fin d, fac j) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ b)]
    have hrest_le : (∏ j ∈ Finset.univ.erase b, fac j) ≤ 1 := by
      calc (∏ j ∈ Finset.univ.erase b, fac j)
          ≤ ∏ _j ∈ Finset.univ.erase b, (1 : ℝ) :=
            prod_le_prod_nonneg _ (fun j _ => (hfac_bnd j).1) (fun j _ => (hfac_bnd j).2)
        _ = 1 := Finset.prod_const_one
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase b, fac j :=
      Finset.prod_nonneg fun j _ => (hfac_bnd j).1
    have hfac_b_nn : 0 ≤ fac b := (hfac_bnd b).1
    nlinarith
  have hPs2 : 0 < (∏ j : Fin d, s j) ^ 2 := sq_pos_of_pos hPs_pos
  have hlt_sq : (∏ j : Fin d, sPert δ j) * (∏ j : Fin d, sPert (-δ) j) < (∏ j : Fin d, s j) ^ 2 := by
    rw [hprod_mul]
    nlinarith
  nlinarith

/-- **Weak Product Minimization (Allikvere Lemma 3.6):**
if `c_i > 0`, `c_{i+1} ≥ (4/3) c_i`, `t_i ≥ 0`, `t_{i+1} ≥ (3/4) t_i`, and every prefix sum of
`t` dominates `c`, then `∏ c_i ≤ ∏ t_i`. -/
theorem prod_ge_of_prefix_and_ratio_le {d : ℕ} (hd : 1 ≤ d) {c t : Fin d → ℝ}
    (hc_pos : ∀ i : Fin d, 0 < c i)
    (hc_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * c i ≤ c ⟨i.1 + 1, hi⟩)
    (ht_nn : ∀ i : Fin d, 0 ≤ t i)
    (ht_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (3 : ℝ) / 4 * t i ≤ t ⟨i.1 + 1, hi⟩)
    (hpref : ∀ r : Fin d, prefSum c r.1 ≤ prefSum t r.1) :
    ∏ i : Fin d, c i ≤ ∏ i : Fin d, t i := by
  let M : ℝ := 1 + (∑ i : Fin d, t i) + (∑ i : Fin d, c i)
  have hSc_pos : 0 < ∑ i : Fin d, c i :=
    Finset.sum_pos (fun i _ => hc_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hSt_nn : 0 ≤ ∑ i : Fin d, t i := Finset.sum_nonneg fun i _ => ht_nn i
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have ht_mem : t ∈ prodMinSet c M := by
    refine ⟨fun i => ⟨ht_nn i, ?_⟩, ht_ratio, hpref⟩
    have hle : t i ≤ ∑ j : Fin d, t j := Finset.single_le_sum (fun j _ => ht_nn j) (Finset.mem_univ i)
    dsimp only [M]; linarith
  let P : (Fin d → ℝ) → ℝ := fun s => ∏ i : Fin d, s i
  have hP_cont : Continuous P := continuous_finset_prod' Finset.univ (fun i (s : Fin d → ℝ) => s i)
    (fun i _ => continuous_apply i)
  obtain ⟨s, hs_mem, hs_min⟩ :=
    (isCompact_prodMinSet c M).exists_isMinOn ⟨t, ht_mem⟩ hP_cont.continuousOn
  have hPs_le_Pt : P s ≤ P t := hs_min ht_mem
  suffices hPc_le_Ps : ∏ i : Fin d, c i ≤ P s from le_trans hPc_le_Ps hPs_le_Pt
  -- Claim 1: every `s i > 0`
  have hs_pos : ∀ i : Fin d, 0 < s i := by
    have haux : ∀ k : ℕ, ∀ hk : k < d, 0 < s ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := hs_mem.2.2 ⟨0, hk⟩
        rw [prefSum_zero hk, prefSum_zero hk] at h0
        linarith [hc_pos ⟨0, hk⟩]
      | succ k ih =>
        intro hk
        have hprev_pos := ih (by omega)
        have hrat := hs_mem.2.1 ⟨k, by omega⟩ hk
        linarith
    exact fun i => haux i.1 i.2
  -- Claim 2: no coordinate hits the upper cap `M`
  have hs_lt_M : ∀ i : Fin d, s i < M := by
    intro i
    rcases lt_or_eq_of_le (hs_mem.1 i).2 with hlt | heq
    · exact hlt
    · exfalso
      let ε : ℝ := min (M / 4) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_M4 : ε ≤ M / 4 := min_le_left _ _
      have hε_half : ε ≤ 1 / 2 := min_le_right _ _
      let s' : Fin d → ℝ := Function.update s i (s i - ε)
      have hs'_mem : s' ∈ prodMinSet c M := by
        refine ⟨fun j => ?_, fun j hj => ?_, fun r => ?_⟩
        · by_cases hji : j = i
          · subst hji; simp only [s', Function.update_self]; constructor <;> linarith
          · simp only [s', Function.update_of_ne hji]; exact hs_mem.1 j
        · by_cases h1 : j = i
          · subst h1
            have hne : (⟨j.1 + 1, hj⟩ : Fin d) ≠ j := fun h => by
              have := congrArg Fin.val h; simp at this
            simp only [s', Function.update_self, Function.update_of_ne hne]
            linarith [hs_mem.2.1 j hj]
          · by_cases h2 : (⟨j.1 + 1, hj⟩ : Fin d) = i
            · rw [h2]
              simp only [s', Function.update_self, Function.update_of_ne h1]
              have hleM := (hs_mem.1 j).2
              linarith
            · simp only [s', Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs_mem.2.1 j hj
        · by_cases hir : i.1 ≤ r.1
          · have hge_si : s' i ≤ prefSum s' r.1 := by
              unfold prefSum
              have hsingle := Finset.single_le_sum
                (f := fun j : Fin d => if j.1 ≤ r.1 then s' j else 0)
                (fun j _ => by
                  split_ifs
                  · by_cases hji : j = i
                    · subst hji; simp only [s', Function.update_self]; linarith
                    · simp only [s', Function.update_of_ne hji]; exact (hs_mem.1 j).1
                  · exact le_rfl) (Finset.mem_univ i)
              simpa [hir] using hsingle
            have hpref_c : prefSum c r.1 ≤ ∑ j : Fin d, c j := by
              unfold prefSum
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · exact le_rfl
              · exact le_of_lt (hc_pos j)
            simp only [s', Function.update_self] at hge_si
            dsimp only [M] at heq
            linarith
          · have hsame : prefSum s' r.1 = prefSum s r.1 := by
              unfold prefSum
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs with hjr
              · have hji : j ≠ i := fun h => by subst h; exact hir hjr
                simp [s', Function.update_of_ne hji]
              · rfl
            rw [hsame]
            exact hs_mem.2.2 r
      have hPs'_lt : P s' < P s := by
        dsimp only [P]
        rw [← Finset.mul_prod_erase Finset.univ s' (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)]
        have hrest_eq : (∏ j ∈ Finset.univ.erase i, s' j) = ∏ j ∈ Finset.univ.erase i, s j :=
          Finset.prod_congr rfl fun j hj => by
            simp [s', Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hrest_eq]
        have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, s j := Finset.prod_pos fun j _ => hs_pos j
        simp only [s', Function.update_self]
        nlinarith
      have hmin : P s ≤ P s' := hs_min hs'_mem
      linarith
  -- Claim 3 (Obs A): no ratio-tight interior index can be prefix-tight
  have hobsA : ∀ r : Fin d, ∀ hr : r.1 + 1 < d,
      s ⟨r.1 + 1, hr⟩ = (3 : ℝ) / 4 * s r → prefSum c r.1 < prefSum s r.1 := by
    intro r hr hrat
    rcases lt_or_eq_of_le (hs_mem.2.2 r) with hlt | heq
    · exact hlt
    · exfalso
      have hsr_le : s r ≤ c r := by
        cases hrv : r.1 with
        | zero =>
          have h0 : r = ⟨0, hd⟩ := Fin.ext hrv
          rw [h0] at heq ⊢
          rw [prefSum_zero hd, prefSum_zero hd] at heq
          linarith
        | succ r0 =>
          have hprev_pref := hs_mem.2.2 ⟨r0, by omega⟩
          have hr_eq : r = ⟨r0 + 1, by omega⟩ := Fin.ext hrv
          have hps := prefSum_succ s (r := r0) (by omega)
          have hpc := prefSum_succ c (r := r0) (by omega)
          rw [hr_eq] at heq ⊢
          linarith
      have hsnext_ge : c ⟨r.1 + 1, hr⟩ ≤ s ⟨r.1 + 1, hr⟩ := by
        have hnext := hs_mem.2.2 ⟨r.1 + 1, hr⟩
        have hps := prefSum_succ s hr
        have hpc := prefSum_succ c hr
        linarith
      have hcr := hc_ratio r hr
      have hcp := hc_pos r
      linarith
  -- Find block start `a ≤ b` and block end `b' ≥ b`
  let isEnd (b : Fin d) : Prop :=
    ∀ hb : b.1 + 1 < d, (3 : ℝ) / 4 * s b < s ⟨b.1 + 1, hb⟩
  have hex_block_start : ∀ b : Fin d, ∃ a : Fin d, a.1 ≤ b.1 ∧
      (∀ k : Fin d, a.1 ≤ k.1 → ∀ hk : k.1 + 1 ≤ b.1,
        s ⟨k.1 + 1, by omega⟩ = (3 : ℝ) / 4 * s k) ∧
      (∀ ha : 0 < a.1, (3 : ℝ) / 4 * s ⟨a.1 - 1, by omega⟩ < s a) := by
    intro b
    have haux : ∀ m : ℕ, ∀ hm : m < d, ∃ a : Fin d, a.1 ≤ m ∧
        (∀ k : Fin d, a.1 ≤ k.1 → ∀ hk : k.1 + 1 ≤ m,
          s ⟨k.1 + 1, by omega⟩ = (3 : ℝ) / 4 * s k) ∧
        (∀ ha : 0 < a.1, (3 : ℝ) / 4 * s ⟨a.1 - 1, by omega⟩ < s a) := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨⟨0, hm⟩, le_rfl, fun _ _ hk => by omega, fun ha => by dsimp at ha; omega⟩
      | succ m ih =>
        intro hm
        rcases lt_or_eq_of_le (hs_mem.2.1 ⟨m, by omega⟩ hm) with hlt | heq
        · refine ⟨⟨m + 1, hm⟩, le_rfl, fun _ ha hk => by dsimp at ha; omega, fun _ => ?_⟩
          simpa using hlt
        · obtain ⟨a, ham, hchain, hleft⟩ := ih (by omega)
          refine ⟨a, by omega, fun k ha hk => ?_, hleft⟩
          by_cases hkm : k.1 = m
          · have h1 : s ⟨k.1 + 1, by omega⟩ = s ⟨m + 1, hm⟩ :=
              congrArg s (Fin.ext (by dsimp; omega))
            have h2 : s k = s ⟨m, by omega⟩ :=
              congrArg s (Fin.ext (by dsimp; omega))
            rw [h1, h2]
            exact heq.symm
          · exact hchain k ha (by omega)
    exact haux b.1 b.2
  have hex_block_end : ∀ a : Fin d, ∃ b : Fin d, a.1 ≤ b.1 ∧
      (∀ k : Fin d, a.1 ≤ k.1 → ∀ hk : k.1 + 1 ≤ b.1,
        s ⟨k.1 + 1, by omega⟩ = (3 : ℝ) / 4 * s k) ∧
      isEnd b := by
    intro a
    have haux : ∀ rem : ℕ, ∀ m : ℕ, ∀ hm : m < d, d - 1 - m ≤ rem →
        ∃ b : Fin d, m ≤ b.1 ∧
          (∀ k : Fin d, m ≤ k.1 → ∀ hk : k.1 + 1 ≤ b.1,
            s ⟨k.1 + 1, by omega⟩ = (3 : ℝ) / 4 * s k) ∧
          isEnd b := by
      intro rem
      induction rem with
      | zero =>
        intro m hm hrem
        refine ⟨⟨m, hm⟩, le_rfl, fun _ h1 h2 => by dsimp at h2; omega, fun hb => by dsimp at hb; omega⟩
      | succ rem ih =>
        intro m hm hrem
        by_cases hm1 : m + 1 < d
        · rcases lt_or_eq_of_le (hs_mem.2.1 ⟨m, hm⟩ hm1) with hlt | heq
          · refine ⟨⟨m, hm⟩, le_rfl, fun _ h1 h2 => by dsimp at h2; omega, fun _ => hlt⟩
          · obtain ⟨b, hmb, hchain, hend⟩ := ih (m + 1) hm1 (by omega)
            refine ⟨b, by omega, fun k hmk hkb => ?_, hend⟩
            by_cases hkm : k.1 = m
            · have h1 : s ⟨k.1 + 1, by omega⟩ = s ⟨m + 1, hm1⟩ :=
                congrArg s (Fin.ext (by dsimp; omega))
              have h2 : s k = s ⟨m, hm⟩ :=
                congrArg s (Fin.ext (by dsimp; omega))
              rw [h1, h2]
              exact heq.symm
            · exact hchain k (by omega) hkb
        · refine ⟨⟨m, hm⟩, le_rfl, fun _ h1 h2 => by dsimp at h2; omega, fun hb => absurd hb hm1⟩
    exact haux d a.1 a.2 (by omega)
  -- Claim 4 (Obs B): every block end is prefix-tight
  have hobsB : ∀ b : Fin d, isEnd b → prefSum s b.1 = prefSum c b.1 := by
    intro b hb_end
    rcases eq_or_lt_of_le (hs_mem.2.2 b) with heq | hstrict_b
    · exact heq.symm
    · exfalso
      obtain ⟨a, hab, hJ_chain, hJ_left⟩ := hex_block_start b
      have hJ_slack : ∀ r : Fin d, a.1 ≤ r.1 → r.1 ≤ b.1 → prefSum c r.1 < prefSum s r.1 := by
        intro r har hrb
        rcases eq_or_lt_of_le hrb with hr_eq | hr_lt
        · have : r = b := Fin.ext hr_eq
          exact this ▸ hstrict_b
        · exact hobsA r (by omega) (hJ_chain r har (by omega))
      by_cases hblast : b.1 + 1 < d
      · obtain ⟨b', hb1b', hJ'_chain, hJ'_end⟩ := hex_block_end ⟨b.1 + 1, hblast⟩
        exact prodMin_obsB_interior hM_pos hs_mem (fun y hy => hs_min hy) hs_pos hs_lt_M
          hab hblast hb1b' hJ_left (hb_end hblast) hJ'_end hJ_slack
          (fun r hr1 hr2 => hobsA r (by omega) (hJ'_chain r hr1 (by omega)))
      · exact prodMin_obsB_last hs_mem (fun y hy => hs_min hy) hs_pos hab (by omega) hJ_left
          (fun r har => hJ_slack r har (by omega))
  -- Claim 5: strong induction over block ends applying Observation C (`block_prod_ge`)
  have hprod_end : ∀ m : ℕ, ∀ b : Fin d, b.1 ≤ m → isEnd b →
      (∏ j : Fin d, if j.1 ≤ b.1 then c j else 1) ≤
      (∏ j : Fin d, if j.1 ≤ b.1 then s j else 1) := by
    intro m
    induction m with
    | zero =>
      intro b hb_le hb_end
      have hb0 : b = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
      have htight := hobsB b hb_end
      rw [hb0, prefSum_zero hd, prefSum_zero hd] at htight
      have hprod_eq : ∀ f : Fin d → ℝ,
          (∏ j : Fin d, if j.1 ≤ b.1 then f j else 1) = f ⟨0, hd⟩ := fun f => by
        rw [Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
        · simp [hb0]
        · intro j _ hj0
          have : ¬ j.1 ≤ b.1 := by
            intro hle; exact hj0 (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h0'; exact absurd (Finset.mem_univ _) h0'
      rw [hprod_eq c, hprod_eq s, htight]
    | succ m ih =>
      intro b hb_le hb_end
      obtain ⟨a, hab, hchain, hleft⟩ := hex_block_start b
      let L : ℕ := b.1 - a.1 + 1
      have hL_pos : 0 < L := by omega
      let g : Fin L → ℝ := fun i => s ⟨a.1 + i.1, by omega⟩
      let dvec : Fin L → ℝ := fun i => c ⟨b.1 - i.1, by omega⟩
      have hg_pos : ∀ i, 0 < g i := fun i => hs_pos _
      have hd_pos : ∀ i, 0 < dvec i := fun i => hc_pos _
      have hg_step : ∀ i : Fin L, ∀ hi : i.1 + 1 < L,
          g ⟨i.1 + 1, hi⟩ = (3 : ℝ) / 4 * g i := fun i hi => by
        have h := hchain ⟨a.1 + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have h1 : g ⟨i.1 + 1, hi⟩ = s ⟨(⟨a.1 + i.1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ :=
          congrArg s (Fin.ext (by dsimp; omega))
        rw [h1]
        exact h
      have hg_anti : ∀ i j : Fin L, i.1 ≤ j.1 → g j ≤ g i := by
        intro i j hij
        have hstep : ∀ k : ℕ, ∀ h : i.1 + k < L, g ⟨i.1 + k, h⟩ ≤ g i := by
          intro k
          induction k with
          | zero => intro h; exact le_of_eq (congrArg g (Fin.ext (by simp)))
          | succ k ihk =>
            intro h
            have h1 := hg_step ⟨i.1 + k, by omega⟩ (by dsimp; omega)
            have h2 := ihk (by omega)
            have hpos := hg_pos ⟨i.1 + k, by omega⟩
            have heq : (⟨i.1 + (k + 1), h⟩ : Fin L) = ⟨(⟨i.1 + k, by omega⟩ : Fin L).1 + 1, by dsimp; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; linarith
        have hj_eq : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        exact hstep (j.1 - i.1) (by omega)
      have hr_step : ∀ i : Fin L, ∀ hi : i.1 + 1 < L,
          dvec ⟨i.1 + 1, hi⟩ / g ⟨i.1 + 1, hi⟩ ≤ dvec i / g i := by
        intro i hi
        rw [hg_step i hi]
        have hcr := hc_ratio ⟨b.1 - (i.1 + 1), by omega⟩ (by dsimp; omega)
        have hidx_eq : (⟨(⟨b.1 - (i.1 + 1), by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) =
            ⟨b.1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_eq] at hcr
        change c ⟨b.1 - (i.1 + 1), by omega⟩ / ((3 : ℝ) / 4 * g i) ≤
            c ⟨b.1 - i.1, by omega⟩ / g i
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (hg_pos i)) (hg_pos i)]
        have hgi := hg_pos i
        nlinarith
      have hr_anti : ∀ i j : Fin L, i.1 ≤ j.1 → dvec j / g j ≤ dvec i / g i := by
        intro i j hij
        have hstep : ∀ k : ℕ, ∀ h : i.1 + k < L,
            dvec ⟨i.1 + k, h⟩ / g ⟨i.1 + k, h⟩ ≤ dvec i / g i := by
          intro k
          induction k with
          | zero => intro h; exact le_of_eq (by congr 2)
          | succ k ihk =>
            intro h
            have h1 := hr_step ⟨i.1 + k, by omega⟩ (by dsimp; omega)
            have heq : (⟨i.1 + (k + 1), h⟩ : Fin L) = ⟨(⟨i.1 + k, by omega⟩ : Fin L).1 + 1, by dsimp; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]
            exact le_trans h1 (ihk (by omega))
        have hj_eq : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        exact hstep (j.1 - i.1) (by omega)
      have hblock_sum_g : ∑ i : Fin L, g i =
          ∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then s j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (i : Fin L) _ => (⟨a.1 + i.1, by omega⟩ : Fin d))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1 - a.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      have hblock_sum_d : ∑ i : Fin L, dvec i =
          ∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then c j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (i : Fin L) _ => (⟨b.1 - i.1, by omega⟩ : Fin d))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨⟨b.1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      have hblock_prod_g : ∏ i : Fin L, g i =
          ∏ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then s j else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun (i : Fin L) _ => (⟨a.1 + i.1, by omega⟩ : Fin d))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1 - a.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      have hblock_prod_d : ∏ i : Fin L, dvec i =
          ∏ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then c j else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun (i : Fin L) _ => (⟨b.1 - i.1, by omega⟩ : Fin d))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨⟨b.1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      by_cases ha0 : a.1 = 0
      · have hsum_eq : ∑ i : Fin L, dvec i = ∑ i : Fin L, g i := by
          rw [hblock_sum_d, hblock_sum_g]
          have h1 : ∀ f : Fin d → ℝ,
              (∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then f j else 0) = prefSum f b.1 := fun f => by
            unfold prefSum
            refine Finset.sum_congr rfl fun j _ => by simp [ha0]
          rw [h1 c, h1 s, hobsB b hb_end]
        have hbp := block_prod_ge hL_pos hg_pos hd_pos hg_anti hr_anti hsum_eq
        rw [hblock_prod_d, hblock_prod_g] at hbp
        have hpeq : ∀ f : Fin d → ℝ,
            (∏ j : Fin d, if j.1 ≤ b.1 then f j else 1) =
            (∏ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then f j else 1) := fun f =>
          Finset.prod_congr rfl fun j _ => by simp [ha0]
        rw [hpeq c, hpeq s]
        exact hbp
      · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
        let a' : Fin d := ⟨a.1 - 1, by omega⟩
        have ha'_end : isEnd a' := fun h => by
          have h1 : (⟨a'.1 + 1, h⟩ : Fin d) = a := Fin.ext (by dsimp [a']; omega)
          rw [h1]
          exact hleft ha_pos
        have hprev_prod := ih a' (by dsimp [a']; omega) ha'_end
        have htight_a' := hobsB a' ha'_end
        have htight_b := hobsB b hb_end
        have hsplit_sum : ∀ f : Fin d → ℝ,
            prefSum f b.1 = prefSum f a'.1 + ∑ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then f j else 0 := by
          intro f
          unfold prefSum
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have ha'v : a'.1 = a.1 - 1 := rfl
          split_ifs <;> first | (exfalso; omega) | ring
        have hsum_eq : ∑ i : Fin L, dvec i = ∑ i : Fin L, g i := by
          rw [hblock_sum_d, hblock_sum_g]
          linarith [hsplit_sum c, hsplit_sum s]
        have hbp := block_prod_ge hL_pos hg_pos hd_pos hg_anti hr_anti hsum_eq
        rw [hblock_prod_d, hblock_prod_g] at hbp
        have hsplit_prod : ∀ f : Fin d → ℝ,
            (∏ j : Fin d, if j.1 ≤ b.1 then f j else 1) =
            (∏ j : Fin d, if j.1 ≤ a'.1 then f j else 1) *
            (∏ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then f j else 1) := by
          intro f
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have ha'v : a'.1 = a.1 - 1 := rfl
          split_ifs <;> first | (exfalso; omega) | ring
        rw [hsplit_prod c, hsplit_prod s]
        have hnn1 : 0 ≤ ∏ j : Fin d, if j.1 ≤ a'.1 then c j else 1 :=
          Finset.prod_nonneg fun j _ => by split_ifs; exact le_of_lt (hc_pos j); exact zero_le_one
        have hnn2 : 0 ≤ ∏ j : Fin d, if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then c j else 1 :=
          Finset.prod_nonneg fun j _ => by split_ifs; exact le_of_lt (hc_pos j); exact zero_le_one
        exact mul_le_mul hprev_prod hbp hnn2 (le_trans hnn1 hprev_prod)
  let blast : Fin d := ⟨d - 1, by omega⟩
  have hblast_end : isEnd blast := fun hb => by dsimp [blast] at hb; omega
  have hfinal := hprod_end (d - 1) blast le_rfl hblast_end
  have hall : ∀ f : Fin d → ℝ, (∏ j : Fin d, if j.1 ≤ blast.1 then f j else 1) = ∏ j : Fin d, f j :=
    fun f => Finset.prod_congr rfl fun j _ => by
      have : j.1 ≤ blast.1 := by dsimp [blast]; omega
      simp [this]
  rw [hall c, hall s] at hfinal
  exact hfinal

/-- **Strict Product Minimization:** strict prefix inequalities yield strict product inequality
`∏ c_i < ∏ t_i`. -/
theorem prod_gt_of_strict_prefix_and_ratio {d : ℕ} (hd : 1 ≤ d) {c t : Fin d → ℝ}
    (hc_pos : ∀ i : Fin d, 0 < c i)
    (hc_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * c i ≤ c ⟨i.1 + 1, hi⟩)
    (ht_pos : ∀ i : Fin d, 0 < t i)
    (ht_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (3 : ℝ) / 4 * t i ≤ t ⟨i.1 + 1, hi⟩)
    (hpref : ∀ r : Fin d, prefSum c r.1 < prefSum t r.1) :
    ∏ i : Fin d, c i < ∏ i : Fin d, t i := by
  have hpref_pos : ∀ r : Fin d, 0 < prefSum t r.1 := fun r => by
    have h1 := hpref r
    have h2 : 0 ≤ prefSum c r.1 := Finset.sum_nonneg fun j _ => by
      split_ifs; exact le_of_lt (hc_pos j); exact le_rfl
    linarith
  let ratios : Fin d → ℝ := fun r => prefSum c r.1 / prefSum t r.1
  let ρ : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ ratios
  have hρ_lt1 : ρ < 1 :=
    (Finset.sup'_lt_iff _).mpr fun r _ => (div_lt_one (hpref_pos r)).mpr (hpref r)
  have hρ_nn : 0 ≤ ρ := by
    have h0 : ratios ⟨0, hd⟩ ≤ ρ := Finset.le_sup' ratios (Finset.mem_univ _)
    have hnn : 0 ≤ ratios ⟨0, hd⟩ :=
      div_nonneg (Finset.sum_nonneg fun j _ => by
        split_ifs; exact le_of_lt (hc_pos j); exact le_rfl) (le_of_lt (hpref_pos _))
    linarith
  let θ : ℝ := (1 + ρ) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  let t' : Fin d → ℝ := fun i => θ * t i
  have ht'_pref : ∀ r : Fin d, prefSum c r.1 ≤ prefSum t' r.1 := by
    intro r
    have hscale : prefSum t' r.1 = θ * prefSum t r.1 := by
      unfold prefSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [t']
    rw [hscale]
    have h1 : prefSum c r.1 / prefSum t r.1 ≤ ρ := Finset.le_sup' ratios (Finset.mem_univ r)
    have h2 : prefSum c r.1 ≤ ρ * prefSum t r.1 := (div_le_iff₀ (hpref_pos r)).mp h1
    have hρθ : ρ ≤ θ := by dsimp only [θ]; linarith
    nlinarith [hpref_pos r]
  have hle := prod_ge_of_prefix_and_ratio_le hd hc_pos hc_ratio
    (fun i => le_of_lt (mul_pos hθ_pos (ht_pos i)))
    (fun i hi => by nlinarith [ht_ratio i hi, hθ_pos])
    ht'_pref
  have hprod_t' : ∏ i : Fin d, t' i = θ ^ d * ∏ i : Fin d, t i := by
    dsimp only [t']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_t'] at hle
  have hθd_lt1 : θ ^ d < 1 := pow_lt_one₀ (le_of_lt hθ_pos) hθ_lt1 (by omega)
  have hPt_pos : 0 < ∏ i : Fin d, t i := Finset.prod_pos fun i _ => ht_pos i
  nlinarith

end ProductMinimization

/-! ### Section 6: Euclidean Flag Constants & General Speed-Product Bound -/

section SpeedProductBound

/-- Prefix threshold `B_r = (2r / ((n + 1)(n + 1 - r)))²` for `n` moving runners. -/
def flagB (n r : ℕ) : ℚ :=
  ((2 * (r : ℚ)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (r : ℚ)))) ^ 2

/-- Marginal prefix increment `c_r = B_{r+1} - B_r` for `0 ≤ r < n - 1`. -/
def flagC (n r : ℕ) : ℚ :=
  flagB n (r + 1) - flagB n r

/-- Euclidean flag constant `K_n = ∏_{r=0}^{n-2} c_r ∈ ℚ`. -/
def flagK (n : ℕ) : ℚ :=
  ∏ r : Fin (n - 1), flagC n r.1

theorem prefSum_flagC (n : ℕ) (r : Fin (n - 1)) :
    prefSum (fun j : Fin (n - 1) => (flagC n j.1 : ℝ)) r.1 = (flagB n (r.1 + 1) : ℝ) := by
  have haux : ∀ m : ℕ, ∀ hm : m < n - 1,
      prefSum (fun j : Fin (n - 1) => (flagC n j.1 : ℝ)) m = (flagB n (m + 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [prefSum_zero (by omega)]
      simp [flagC, flagB]
    | succ m ih =>
      intro hm
      rw [prefSum_succ _ hm, ih (by omega)]
      dsimp only [flagC]
      push_cast
      ring
  exact haux r.1 r.2

/-- Prefix threshold: Euclidean `flagB` for `s ≤ 3`, else `flagB / ρ²`
with `ρ = 4/5`. Freeze 3 is the Kannan-2 D-norm splice. -/
def flagBRho (n s : ℕ) : ℚ :=
  if s ≤ 3 then flagB n s else flagB n s * (25 / 16)

def flagCRho (n r : ℕ) : ℚ :=
  flagBRho n (r + 1) - flagBRho n r

def flagKRho (n : ℕ) : ℚ :=
  ∏ r : Fin (n - 1), flagCRho n r.1

theorem flagBRho_le_three {n s : ℕ} (hs : s ≤ 3) :
    flagBRho n s = flagB n s := by
  simp [flagBRho, hs]

theorem flagBRho_gt_three {n s : ℕ} (hs : 3 < s) :
    flagBRho n s = flagB n s * (25 / 16) := by
  have : ¬ s ≤ 3 := Nat.not_le.mpr hs
  simp [flagBRho, this]

theorem prefSum_flagCRho (n : ℕ) (r : Fin (n - 1)) :
    prefSum (fun j : Fin (n - 1) => (flagCRho n j.1 : ℝ)) r.1 =
      (flagBRho n (r.1 + 1) : ℝ) := by
  have haux : ∀ m : ℕ, ∀ hm : m < n - 1,
      prefSum (fun j : Fin (n - 1) => (flagCRho n j.1 : ℝ)) m =
        (flagBRho n (m + 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [prefSum_zero (by omega)]
      simp [flagCRho, flagBRho, flagB]
    | succ m ih =>
      intro hm
      rw [prefSum_succ _ hm, ih (by omega)]
      dsimp only [flagCRho]
      push_cast
      ring
  exact haux r.1 r.2

/-- Uniform C1 Kannan-2 Helly at `ρ = 4/5` holds for prefixes `s > 6`
(rank `≥ 5` mid-stars): two-scale L1 covering stays `< 1` for all
`0 < t ≤ 1`, and `4/3` on `flagCRho6` holds at `n = 12`. Freeze 3 is
kept above for the min-S neighbourhood theorems.

At `n = 12`, `s = 7`, last-only concentrated leftovers only force
`E > flagB 6 + flagB 7`, which is `1.5%` below `flagB 7 · 25/16`. Helly
at `ρ = 4/5` still implies the stronger bound, so the splice uses the
provable sum. -/
def flagBRho6 (n s : ℕ) : ℚ :=
  if s ≤ 6 then flagB n s
  else if n = 12 ∧ s = 7 then flagB 12 6 + flagB 12 7
  else flagB n s * (25 / 16)

def flagCRho6 (n r : ℕ) : ℚ :=
  flagBRho6 n (r + 1) - flagBRho6 n r

def flagKRho6 (n : ℕ) : ℚ :=
  ∏ r : Fin (n - 1), flagCRho6 n r.1

theorem flagBRho6_le_six {n s : ℕ} (hs : s ≤ 6) :
    flagBRho6 n s = flagB n s := by
  simp [flagBRho6, hs]

theorem flagBRho6_twelve_seven :
    flagBRho6 12 7 = flagB 12 6 + flagB 12 7 := by
  have : ¬ (7 : ℕ) ≤ 6 := by omega
  simp [flagBRho6, this]

theorem flagBRho6_gt_six {n s : ℕ} (hs : 6 < s)
    (hnot7 : n ≠ 12 ∨ s ≠ 7) :
    flagBRho6 n s = flagB n s * (25 / 16) := by
  have h6 : ¬ s ≤ 6 := Nat.not_le.mpr hs
  have h7 : ¬ (n = 12 ∧ s = 7) := fun h =>
    match hnot7 with
    | Or.inl hn => hn h.1
    | Or.inr hs7 => hs7 h.2
  simp [flagBRho6, h6, h7]

theorem flagBRho6_le_flagB_mul_rho80 {n s : ℕ} (hs : 6 < s) :
    flagBRho6 n s ≤ flagB n s * (25 / 16) := by
  by_cases h7 : n = 12 ∧ s = 7
  · rcases h7 with ⟨rfl, rfl⟩
    rw [flagBRho6_twelve_seven]
    dsimp [flagB]
    norm_num
  · rw [flagBRho6_gt_six hs (by
      cases (not_and_or.mp h7) with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h)]

theorem prefSum_flagCRho6 (n : ℕ) (r : Fin (n - 1)) :
    prefSum (fun j : Fin (n - 1) => (flagCRho6 n j.1 : ℝ)) r.1 =
      (flagBRho6 n (r.1 + 1) : ℝ) := by
  have haux : ∀ m : ℕ, ∀ hm : m < n - 1,
      prefSum (fun j : Fin (n - 1) => (flagCRho6 n j.1 : ℝ)) m =
        (flagBRho6 n (m + 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [prefSum_zero (by omega)]
      simp [flagCRho6, flagBRho6, flagB]
    | succ m ih =>
      intro hm
      rw [prefSum_succ _ hm, ih (by omega)]
      dsimp only [flagCRho6]
      push_cast
      ring
  exact haux r.1 r.2

/-- **Elementary Cauchy–Schwarz Ellipsoid Inclusion (bypasses polar bodies & support functions):**
if `q_i v_j² + q_j v_i² ≤ (v_i + v_j)²` for all `i ≠ j` (with `v_i, q_i > 0`), then for any
`e : Fin n → ℝ` there exists a shift `c : ℝ` such that
`|e k + c * v k| ≤ √(∑ i, (e i)² / q i)` for all `k`. -/
theorem exists_shift_abs_le_of_weighted_normSq {n : ℕ} (hn : 0 < n)
    {v q e : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hq : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j → q i * (v j) ^ 2 + q j * (v i) ^ 2 ≤ (v i + v j) ^ 2) :
    ∃ c : ℝ, ∀ k : Fin n, |e k + c * v k| ≤ Real.sqrt (∑ i : Fin n, (e i) ^ 2 / q i) := by
  let S : ℝ := ∑ i : Fin n, (e i) ^ 2 / q i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hq i))
  let ε : ℝ := Real.sqrt S
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg S
  have hε_sq : ε ^ 2 = S := Real.sq_sqrt hS_nn
  have hpair : ∀ i j : Fin n, (-ε - e j) / v j ≤ (ε - e i) / v i := by
    intro i j
    rw [div_le_div_iff₀ (hv j) (hv i)]
    suffices hdiff : v j * e i - v i * e j ≤ ε * (v i + v j) by linarith
    by_cases hij : i = j
    · subst hij
      have : 0 ≤ ε * (v i + v i) := mul_nonneg hε_nn (by linarith [hv i])
      linarith
    · have hqi := hq i
      have hqj := hq j
      have hcs : (v j * e i - v i * e j) ^ 2 ≤
          (q i * (v j) ^ 2 + q j * (v i) ^ 2) * ((e i) ^ 2 / q i + (e j) ^ 2 / q j) := by
        have hmul : (q i * q j) * ((q i * (v j) ^ 2 + q j * (v i) ^ 2) *
            ((e i) ^ 2 / q i + (e j) ^ 2 / q j) - (v j * e i - v i * e j) ^ 2) =
            (q i * v j * e j + q j * v i * e i) ^ 2 := by
          field_simp [ne_of_gt hqi, ne_of_gt hqj]
          ring
        have hnn : 0 ≤ (q i * q j) * ((q i * (v j) ^ 2 + q j * (v i) ^ 2) *
            ((e i) ^ 2 / q i + (e j) ^ 2 / q j) - (v j * e i - v i * e j) ^ 2) := by
          rw [hmul]; exact sq_nonneg _
        have hdiff_nn : 0 ≤ (q i * (v j) ^ 2 + q j * (v i) ^ 2) *
            ((e i) ^ 2 / q i + (e j) ^ 2 / q j) - (v j * e i - v i * e j) ^ 2 :=
          nonneg_of_mul_nonneg_right hnn (mul_pos hqi hqj)
        linarith
      have hsub_sum : (e i) ^ 2 / q i + (e j) ^ 2 / q j ≤ S := by
        have h1 : ∑ k ∈ ({i, j} : Finset (Fin n)), (e k) ^ 2 / q k ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => div_nonneg (sq_nonneg _) (le_of_lt (hq k)))
        rwa [Finset.sum_pair hij] at h1
      have hle1 : (q i * (v j) ^ 2 + q j * (v i) ^ 2) * ((e i) ^ 2 / q i + (e j) ^ 2 / q j) ≤
          (v i + v j) ^ 2 * S := by
        have h1 : 0 ≤ q i * (v j) ^ 2 + q j * (v i) ^ 2 := by positivity
        have h2 : (q i * (v j) ^ 2 + q j * (v i) ^ 2) * ((e i) ^ 2 / q i + (e j) ^ 2 / q j) ≤
            (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S := mul_le_mul_of_nonneg_left hsub_sum h1
        have h3 : (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S ≤ (v i + v j) ^ 2 * S :=
          mul_le_mul_of_nonneg_right (hpw i j hij) hS_nn
        linarith
      have hsq_le : (v j * e i - v i * e j) ^ 2 ≤ (ε * (v i + v j)) ^ 2 := by
        calc (v j * e i - v i * e j) ^ 2 ≤ (v i + v j) ^ 2 * S := le_trans hcs hle1
          _ = (v i + v j) ^ 2 * ε ^ 2 := by rw [hε_sq]
          _ = (ε * (v i + v j)) ^ 2 := by ring
      have hrhs_nn : 0 ≤ ε * (v i + v j) := mul_nonneg hε_nn (by linarith [hv i, hv j])
      nlinarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.inf' hne (fun i => (ε - e i) / v i)
  refine ⟨c, fun k => ?_⟩
  have hhi : c ≤ (ε - e k) / v k := Finset.inf'_le _ (Finset.mem_univ k)
  have hlo : (-ε - e k) / v k ≤ c := Finset.le_inf' hne _ (fun i _ => hpair i k)
  have h1 : c * v k ≤ ε - e k := (le_div_iff₀ (hv k)).mp hhi
  have h2 : -ε - e k ≤ c * v k := (div_le_iff₀ (hv k)).mp hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pairwise Helly bound ⇒ a 1-parameter shift with `‖e + c v‖_∞ ≤ ε`.
This is the D-norm decoder used by Kannan-2 (`ρ = 4/5`); Cauchy–Schwarz
inclusion above is the Euclidean `ρ = 1` special case. -/
theorem exists_shift_of_pairwise {n : ℕ} (hn : 0 < n)
    {v e : Fin n → ℝ} {ε : ℝ}
    (hv : ∀ i, 0 < v i) (_hε : 0 ≤ ε)
    (hpair : ∀ i j, |v i * e j - v j * e i| ≤ ε * (v i + v j)) :
    ∃ c : ℝ, ∀ k : Fin n, |e k + c * v k| ≤ ε := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hintervals : ∀ i j,
      (-ε - e j) / v j ≤ (ε - e i) / v i := by
    intro i j
    rw [div_le_div_iff₀ (hv j) (hv i)]
    have h2 : v j * e i - v i * e j ≤ ε * (v i + v j) := by
      have := abs_le.mp (hpair i j)
      linarith
    linarith
  let c : ℝ := Finset.univ.inf' hne (fun i => (ε - e i) / v i)
  refine ⟨c, fun k => ?_⟩
  have hhi : c ≤ (ε - e k) / v k := Finset.inf'_le _ (Finset.mem_univ k)
  have hlo : (-ε - e k) / v k ≤ c :=
    Finset.le_inf' hne _ (fun i _ => hintervals i k)
  have h1 : c * v k ≤ ε - e k := (le_div_iff₀ (hv k)).mp hhi
  have h2 : -ε - e k ≤ c * v k := (div_le_iff₀ (hv k)).mp hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Adding a multiple of `v` does not change D-norm. Kannan-2's extra-slow
leftover on equal mids is of this form. -/
theorem exists_shift_iff_add_smul_v {n : ℕ} {e v : Fin n → ℝ} {ε lam : ℝ} :
    (∃ c, ∀ k : Fin n, |e k + lam * v k + c * v k| ≤ ε) ↔
      (∃ c, ∀ k : Fin n, |e k + c * v k| ≤ ε) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨lam + c, fun k => ?_⟩
    have : e k + (lam + c) * v k = e k + lam * v k + c * v k := by ring
    rw [this]
    exact hc k
  · rintro ⟨c, hc⟩
    refine ⟨c - lam, fun k => ?_⟩
    have : e k + lam * v k + (c - lam) * v k = e k + c * v k := by ring
    rw [this]
    exact hc k

/-- `(2 D)² ≤ (16/25) E` from `D ≤ (4/5)(1/2) √E`. -/
theorem two_mul_d_sq_le_of_rho80 {E D : ℝ} (hE : 0 ≤ E) (hD0 : 0 ≤ D)
    (hD : D ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) :
    (2 * D) ^ 2 ≤ (16 / 25 : ℝ) * E := by
  have h2 : 2 * D ≤ (4 / 5 : ℝ) * Real.sqrt E := by
    have hmul : 2 * ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) =
        (4 / 5 : ℝ) * Real.sqrt E := by ring
    nlinarith
  have hsq : (2 * D) ^ 2 ≤ ((4 / 5 : ℝ) * Real.sqrt E) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have hEsq : ((4 / 5 : ℝ) * Real.sqrt E) ^ 2 = (16 / 25 : ℝ) * E := by
    rw [mul_pow, Real.sq_sqrt hE]
    ring
  linarith

/-- Gap-packing form of `flagB`: `B_s = (2 s / ((n+1)(n+1-s)))²`. -/
theorem flagB_eq_two_mul_gap (n s : ℕ) :
    (flagB n s : ℝ) =
      (2 * ((s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ))))) ^ 2 := by
  dsimp [flagB]
  push_cast
  ring

/-- Kannan-2 splice algebra: `gap < D ≤ (4/5)(1/2)√E` implies
`flagBRho n s < E` for `s > 3`. -/
theorem flagBRho_lt_of_gap_lt_rho80 {n s : ℕ} {E D : ℝ}
    (hs : 3 < s) (hsn : s < n + 1) (hE : 0 ≤ E) (hD0 : 0 ≤ D)
    (hD : D ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)
    (hgap : (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ))) < D) :
    (flagBRho n s : ℝ) < E := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < ((n : ℝ) + 1) - (s : ℝ) := by
    have : (s : ℝ) < (n : ℝ) + 1 := by
      have h' : (s : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hsn
      simpa [Nat.cast_succ] using h'
    linarith
  have hden : (0 : ℝ) < ((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ)) :=
    mul_pos hn1 hn2
  let gap : ℝ := (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ)))
  have hB : (flagB n s : ℝ) = (2 * gap) ^ 2 := flagB_eq_two_mul_gap n s
  have h2g : (2 * gap) ^ 2 < (2 * D) ^ 2 := by
    have h2 : 0 ≤ 2 * gap :=
      mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden))
    nlinarith
  have hDE := two_mul_d_sq_le_of_rho80 hE hD0 hD
  have hRho : (flagBRho n s : ℝ) = (flagB n s : ℝ) * (25 / 16 : ℝ) := by
    rw [flagBRho_gt_three hs]
    push_cast
    ring
  have h25 : (2 * D) ^ 2 * (25 / 16 : ℝ) ≤ E := by
    have : (16 / 25 : ℝ) * E * (25 / 16 : ℝ) = E := by ring
    nlinarith
  rw [hRho, hB]
  nlinarith

/-- Step 5 ρ-splice: Helly pairwise covering at `ρ = 4/5` plus the interval-cut
gap against that same cap yields `flagBRho n s < E`. Euclidean Step 5 is the
`ρ = 1` Cauchy–Schwarz special case and is unchanged below. -/
theorem helly_shift_beats_flagBRho {n s : ℕ} {v e : Fin n → ℝ} {E : ℝ}
    (hn : 0 < n) (hs : 3 < s) (hsn : s < n + 1)
    (hv : ∀ i, 0 < v i) (hE : 0 ≤ E)
    (hpair : ∀ i j : Fin n,
      |v i * e j - v j * e i| ≤
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j))
    (hgap : (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ))) <
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) :
    (∃ c : ℝ, ∀ k : Fin n,
        |e k + c * v k| ≤
          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) ∧
      (flagBRho n s : ℝ) < E := by
  have hε : 0 ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨exists_shift_of_pairwise hn hv hε hpair, ?_⟩
  exact flagBRho_lt_of_gap_lt_rho80 hs hsn hE hε le_rfl hgap

/-- Kannan-2 splice algebra at freeze 6: `gap < D ≤ (4/5)(1/2)√E`
implies `flagBRho6 n s < E` for `s > 6`. -/
theorem flagBRho6_lt_of_gap_lt_rho80 {n s : ℕ} {E D : ℝ}
    (hs : 6 < s) (hsn : s < n + 1) (hE : 0 ≤ E) (hD0 : 0 ≤ D)
    (hD : D ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)
    (hgap : (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ))) < D) :
    (flagBRho6 n s : ℝ) < E := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < ((n : ℝ) + 1) - (s : ℝ) := by
    have : (s : ℝ) < (n : ℝ) + 1 := by
      have h' : (s : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hsn
      simpa [Nat.cast_succ] using h'
    linarith
  have hden : (0 : ℝ) < ((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ)) :=
    mul_pos hn1 hn2
  let gap : ℝ := (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ)))
  have hB : (flagB n s : ℝ) = (2 * gap) ^ 2 := flagB_eq_two_mul_gap n s
  have h2g : (2 * gap) ^ 2 < (2 * D) ^ 2 := by
    have h2 : 0 ≤ 2 * gap :=
      mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden))
    nlinarith
  have hDE := two_mul_d_sq_le_of_rho80 hE hD0 hD
  have hRho : (flagBRho6 n s : ℝ) ≤ (flagB n s : ℝ) * (25 / 16 : ℝ) := by
    have h := flagBRho6_le_flagB_mul_rho80 (n := n) (s := s) hs
    have hR : (((flagBRho6 n s : ℚ) : ℝ) ≤
        ((flagB n s * (25 / 16) : ℚ) : ℝ)) := Rat.cast_le.mpr h
    simpa using hR
  have h25 : (2 * D) ^ 2 * (25 / 16 : ℝ) ≤ E := by
    have : (16 / 25 : ℝ) * E * (25 / 16 : ℝ) = E := by ring
    nlinarith
  have hBRho : (flagBRho6 n s : ℝ) ≤ (2 * gap) ^ 2 * (25 / 16 : ℝ) := by
    rw [hB] at hRho
    exact hRho
  nlinarith [hBRho, h2g, hDE, h25]

theorem helly_shift_beats_flagBRho6 {n s : ℕ} {v e : Fin n → ℝ} {E : ℝ}
    (hn : 0 < n) (hs : 6 < s) (hsn : s < n + 1)
    (hv : ∀ i, 0 < v i) (hE : 0 ≤ E)
    (hpair : ∀ i j : Fin n,
      |v i * e j - v j * e i| ≤
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j))
    (hgap : (s : ℝ) / (((n : ℝ) + 1) * (((n : ℝ) + 1) - (s : ℝ))) <
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) :
    (∃ c : ℝ, ∀ k : Fin n,
        |e k + c * v k| ≤
          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) ∧
      (flagBRho6 n s : ℝ) < E := by
  have hε : 0 ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨exists_shift_of_pairwise hn hv hε hpair, ?_⟩
  exact flagBRho6_lt_of_gap_lt_rho80 hs hsn hE hε le_rfl hgap

/- The n=12 two-scale unimodular LLL W-GS product vs flagKRho is
twoScaleLLL_prod_gt_flagKRho_twelve in ZonotopeKannan.lean. Freeze-6
`flagKRho6` is the uniform C1 splice (`weighted_flag_bound_rho` in
`ProductBoundRho.lean`). Euclidean weighted_flag_bound below is unchanged. -/

/-- **Weighted-Ellipsoid Lattice Flag Covolume Bound (Allikvere 2026 §3, streamlined):**
for any `n ≥ 2` and any positive diagonal weights `q : Fin n → ℝ` satisfying
`q_i v_j² + q_j v_i² ≤ (v_i + v_j)²` (`i ≠ j`), assuming `LonelyRunnerPosInt m (1 / (m + 1))`
for all `m < n`, any primitive positive counterexample `v : Fin n → ℕ` satisfies
`(∏ i, q i) * (∑ i, (v i : ℝ)² / q i) * flagK n < 1`. -/
theorem weighted_flag_bound {n : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagK n : ℝ) < 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hce_all : ∀ τ : ℝ, ∃ i : Fin (d + 1),
      distToInt ((v i : ℝ) * τ) < (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    by_contra hall
    push Not at hall
    apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨τ, hall⟩
  let vZ : Fin (d + 1) → ℤ := fun i => (v i : ℤ)
  let vR : Fin (d + 1) → ℝ := fun i => (v i : ℝ)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (hrQ_pos i)
  have hs_sq : ∀ i, (s i) ^ 2 = (q i)⁻¹ := fun i => by
    dsimp only [s]; rw [inv_pow, hrQ_sq i]
  have hrQ_mul_s : ∀ i, rQ i * s i = 1 := fun i => mul_inv_cancel₀ (ne_of_gt (hrQ_pos i))
  let vS : Fin (d + 1) → ℝ := fun i => s i * vR i
  have hvS_ne : vS ≠ 0 := by
    intro h0
    have h0' : vS 0 = 0 := congrFun h0 0
    have hposR : (0 : ℝ) < vS 0 := mul_pos (hs_pos 0) (Nat.cast_pos.mpr (hv_pos 0))
    linarith
  have hvS_norm_pos : 0 < normSq vS := normSq_pos hvS_ne
  have hvS_norm_eq : normSq vS = ∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i := by
    unfold normSq dotVec
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vS, vR]
    have h1 : (s i * (v i : ℝ)) * (s i * (v i : ℝ)) = (s i) ^ 2 * (v i : ℝ) ^ 2 := by ring
    rw [h1, hs_sq i, div_eq_inv_mul]
  have hvZ_prim : Finset.univ.gcd (fun i : Fin (d + 1) => (vZ i).natAbs) = 1 := by
    simpa [vZ, speedGcd] using hprim
  -- Step 1: Unimodular extension `W` with column `0` equal to `vZ`, row-scaled by `s = Q^{-1/2}`
  obtain ⟨W, hW_det, hW_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos d) vZ hvZ_prim
  let projVS : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun u => u - (dotVec u vS / normSq vS) • vS
  have hprojVS_orth : ∀ u, dotVec (projVS u) vS = 0 := fun u => by
    dsimp only [projVS]
    rw [dotVec_sub_left, dotVec_smul_left]
    change dotVec u vS - dotVec u vS / normSq vS * normSq vS = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hvS_norm_pos), sub_self]
  let zR : Fin d → Fin (d + 1) → ℝ := fun j i => (W i j.succ : ℝ)
  let zS : Fin d → Fin (d + 1) → ℝ := fun j i => s i * zR j i
  let e : Fin d → Fin (d + 1) → ℝ := fun j => projVS (zS j)
  let WR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * W.map Int.cast
  have hWR_det_ne : WR.det ≠ 0 := by
    dsimp only [WR]
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hmap : (W.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (W.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap]
    refine mul_ne_zero (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i)) ?_
    intro h0
    have hW0 : W.det = 0 := Int.cast_eq_zero.mp h0
    rw [hW0, abs_zero] at hW_det
    omega
  have hWR_col_li : LinearIndependent ℝ (fun j i => WR i j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hWR_det_ne
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c0 : ℝ := -(∑ j : Fin d, c j * (dotVec (zS j) vS / normSq vS))
    let cfull : Fin (d + 1) → ℝ := Fin.cons c0 c
    have hlin : ∑ j : Fin (d + 1), cfull j • (fun i => WR i j) = 0 := by
      rw [Fin.sum_univ_succ]
      have hcol0_eq : (fun i => WR i 0) = vS := by
        funext i
        dsimp only [WR, vS, vR]
        rw [Matrix.diagonal_mul]
        change s i * (W i ⟨0, Nat.succ_pos d⟩ : ℝ) = s i * (v i : ℝ)
        rw [hW_col0 i]; simp [vZ]
      have hcolS_eq : ∀ j : Fin d, (fun i => WR i j.succ) = zS j := fun j => by
        funext i
        dsimp only [WR, zS, zR]
        rw [Matrix.diagonal_mul]
        rfl
      simp only [cfull, Fin.cons_zero, Fin.cons_succ]
      rw [hcol0_eq]
      have hsumS : (∑ j : Fin d, c j • (fun i => WR i j.succ)) = ∑ j : Fin d, c j • zS j :=
        Finset.sum_congr rfl fun j _ => by rw [hcolS_eq j]
      rw [hsumS]
      have h1 : (∑ j : Fin d, c j • e j) = (∑ j : Fin d, c j • zS j) + c0 • vS := by
        dsimp only [e, projVS, c0]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, neg_smul]
        abel
      rw [add_comm (c0 • vS), ← h1]
      exact hc
    intro j
    simpa [cfull] using Fintype.linearIndependent_iff.mp hWR_col_li cfull hlin j.succ
  -- Step 2: KZ basis `T ∈ GL_d(ℤ)` for the `Q^{-1/2}`-scaled projected lattice `e`
  obtain ⟨T, hT_det, hT_kz⟩ := exists_kz_basis e he_li
  let b : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (T k j : ℝ) • e k
  have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he_li hT_det
  -- Step 3: Lift `T` to unimodular `Zmat = W * diag(1, T)` and row-scaled `M = diag(s) * Zmat`
  let e_idx : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finOneSumEquiv d
  let T_block : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T)
  let Zmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := W * T_block
  have hT_block_det : T_block.det = T.det := by
    dsimp only [T_block]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hZmat_det : |Zmat.det| = 1 := by
    dsimp only [Zmat]
    rw [Matrix.det_mul, abs_mul, hW_det, hT_block_det, hT_det, mul_one]
  let Zcol : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => (Zmat i j : ℝ)
  let ZcolS : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => s i * Zcol j i
  have hZcol0 : Zcol 0 = vR := by
    funext i
    dsimp only [Zcol, Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h00 : T_block 0 0 = 1 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have : e_idx.symm 0 = Sum.inl 0 := rfl
      rw [this]; simp
    have hs0 : ∀ k : Fin d, T_block k.succ 0 = 0 := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
      rw [h1, h2]; simp
    have hW0 : W i 0 = vZ i := hW_col0 i
    simp [h00, hs0, hW0, vZ, vR]
  have hZcolS0 : ZcolS 0 = vS := by
    funext i; dsimp only [ZcolS, vS]; rw [hZcol0]
  have hZcol_succ : ∀ j : Fin d, Zcol j.succ = ∑ k : Fin d, (T k j : ℝ) • zR k := by
    intro j
    funext i
    dsimp only [Zcol, Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0j : T_block 0 j.succ = 0 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    have hkj : ∀ k : Fin d, T_block k.succ j.succ = T k j := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    simp only [h0j, mul_zero, zero_add, hkj, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zR]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZcolS_succ : ∀ j : Fin d, ZcolS j.succ = ∑ k : Fin d, (T k j : ℝ) • zS k := by
    intro j
    funext i
    dsimp only [ZcolS, zS]
    rw [hZcol_succ j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hZ_decomp : ∀ j : Fin d, ∃ α : ℝ, ZcolS j.succ = b j + α • ZcolS 0 := by
    intro j
    refine ⟨∑ k : Fin d, (T k j : ℝ) * (dotVec (zS k) vS / normSq vS), ?_⟩
    rw [hZcolS_succ j, hZcolS0]
    dsimp only [b, e, projVS]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
    abel
  have hb_orth0 : ∀ j : Fin d, dotVec (b j) (ZcolS 0) = 0 := by
    intro j
    rw [hZcolS0]
    dsimp only [b, e]
    rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hprojVS_orth _, mul_zero]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * Zmat.map Int.cast
  have hM_col : (fun j i => M i j) = ZcolS := by
    funext j i
    dsimp only [M, ZcolS, Zcol]
    rw [Matrix.diagonal_mul]
    rfl
  have hM_det_sq : (M.det) ^ 2 = ∏ i : Fin (d + 1), (q i)⁻¹ := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_diagonal, mul_pow]
    have hmap : (Zmat.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (Zmat.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Zmat).symm
    rw [hmap, mul_comm, ← sq_abs (Zmat.det : ℝ)]
    have habs : |(Zmat.det : ℝ)| = 1 := by exact_mod_cast hZmat_det
    rw [habs, one_pow, one_mul, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hs_sq i
  have hZcolS_li : LinearIndependent ℝ ZcolS := by
    rw [← hM_col]
    apply Matrix.linearIndependent_cols_of_det_ne_zero (A := M)
    intro h0
    rw [h0, zero_pow (by norm_num)] at hM_det_sq
    have hpos : 0 < ∏ i : Fin (d + 1), (q i)⁻¹ :=
      Finset.prod_pos fun i _ => inv_pos.mpr (hq_pos i)
    linarith
  -- Step 4: Exact covolume identity `(∏ q_i) * (∑ v_i² / q_i) * ∏ t_j = 1`
  let t : Fin d → ℝ := fun j => normSq (gramSchmidt b j)
  have ht_pos : ∀ j : Fin d, 0 < t j := gramSchmidt_normSq_pos hb_li
  have hgs_Z_succ := gramSchmidt_cons_orthog hZcolS_li b hZ_decomp hb_orth0
  have hdet_id : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin d, t j) = 1 := by
    have h1 : (M.det) ^ 2 = ∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j) := by
      have h := gramSchmidt_det_sq M (by rw [hM_col]; exact hZcolS_li)
      simpa [hM_col] using h
    rw [hM_det_sq] at h1
    have h2 : (∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j)) =
        (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * ∏ j : Fin d, t j := by
      rw [Fin.prod_univ_succ, gramSchmidt_zero, hZcolS0, hvS_norm_eq]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [hgs_Z_succ j]
    have hprod_inv : (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin d, t j)
        = (∏ i : Fin (d + 1), q i) *
          ((∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)) := by ring
      _ = (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) := by rw [← h2, ← h1]
      _ = 1 := hprod_inv
  -- Step 5: Prefix sum inequalities `flagB (d + 1) (r + 1) < ∑_{j ≤ r} t j`
  have hpref_strict : ∀ r : Fin d,
      prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) r.1 < prefSum t r.1 := by
    intro r
    have hpref_c : prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) r.1 =
        (flagB (d + 1) (r.1 + 1) : ℝ) := by
      have h := prefSum_flagC (d + 1) ⟨r.1, by omega⟩
      simpa using h
    rw [hpref_c]
    let qdim : ℕ := r.1 + 2
    have hq_le : qdim ≤ d + 1 := by omega
    let colQ : Fin qdim → Fin (d + 1) → ℚ := fun m i => (Zmat i ⟨m.1, by omega⟩ : ℚ)
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Zmat.map Int.cast
    have hMQ_det_ne : MQ.det ≠ 0 := by
      have hmap : MQ.det = (Zmat.det : ℚ) := ((Int.castRingHom ℚ).map_det Zmat).symm
      rw [hmap]
      intro h0
      have hZ0 : Zmat.det = 0 := Int.cast_eq_zero.mp h0
      rw [hZ0, abs_zero] at hZmat_det
      omega
    have hcolQ_li : LinearIndependent ℚ colQ := by
      have hfull := Matrix.linearIndependent_cols_of_det_ne_zero hMQ_det_ne
      let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun m => ⟨m.1, by omega⟩, fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      exact hfull.comp emb emb.injective
    let Vr : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (Set.range colQ)
    have hVr_dim : Module.finrank ℚ Vr = qdim := by
      rw [finrank_span_eq_card hcolQ_li, Fintype.card_fin]
    have hVr_novan : ∀ i : Fin (d + 1), ∃ y ∈ Vr, y i ≠ 0 := by
      intro i
      refine ⟨colQ 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
      have h0 : colQ 0 i = (v i : ℚ) := by
        have hZ0 := congrFun hZcol0 i
        dsimp only [Zcol, vR] at hZ0
        have hZ0Z : Zmat i 0 = (v i : ℤ) := by exact_mod_cast hZ0
        dsimp only [colQ]
        change (Zmat i 0 : ℚ) = (v i : ℚ)
        rw [hZ0Z]; simp
      rw [h0]
      exact Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i))
    have hprev_r : ∀ m ≤ (d + 1) + 1 - qdim, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
      intro m hm
      exact hprev m (by omega)
    obtain ⟨k, c, yQ, hyQ_mem, hyQ_dist⟩ :=
      exists_separated_on_rational_subspace (by omega) hq_le hprev_r Vr hVr_dim hVr_novan
    have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ m : Fin qdim, coeff m • colQ m := by
      intro j
      have hmem := hyQ_mem j
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨f, hf⟩ := hmem
      refine ⟨fun m => f m, ?_⟩
      rw [← hf]
      exact Finsupp.sum_fintype f (fun m a => a • colQ m) (fun m => zero_smul ℚ (colQ m))
    let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
    have hcoeffQ_eq : ∀ j : Fin k, yQ j = ∑ m : Fin qdim, coeffQ j m • colQ m :=
      fun j => Classical.choose_spec (hrep j)
    let a : Fin qdim → ℝ := fun m => ∑ j : Fin k, c j * (coeffQ j m : ℝ)
    have hs_eq : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        a 0 * vR i + ∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
      intro i
      have h1 : (∑ j : Fin k, c j * (yQ j i : ℝ)) =
          ∑ m : Fin qdim, a m * (colQ m i : ℝ) := by
        have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
            ∑ m : Fin qdim, (c j * (coeffQ j m : ℝ)) * (colQ m i : ℝ) := by
          intro j
          rw [hcoeffQ_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
      rw [h1]
      change (∑ m : Fin ((r.1 + 1) + 1), a m * (colQ m i : ℝ)) = _
      rw [Fin.sum_univ_succ]
      have hcol0 : (colQ 0 i : ℝ) = vR i := by
        have h0 : Zcol 0 i = vR i := congrFun hZcol0 i
        simpa [colQ, Zcol] using h0
      rw [hcol0]
      congr 1
    -- Babai round the `r + 1` coefficients `a l.succ` against the scaled KZ basis `b`
    obtain ⟨kZ, θ, hθ_le, hbabai⟩ :=
      babai_round b (r.1 + 1) (by omega) (fun l : Fin (r.1 + 1) => a l.succ)
    let evecS : Fin (d + 1) → ℝ :=
      ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
    have hevecS_norm : normSq evecS ≤ (1 / 4) * prefSum t r.1 := by
      have hevec_gs : evecS = ∑ l : Fin (r.1 + 1), θ l • gramSchmidt b ⟨l.1, by omega⟩ := hbabai
      rw [hevec_gs, normSq_sum_orthog]
      · have h1 : (∑ l : Fin (r.1 + 1), normSq (θ l • gramSchmidt b ⟨l.1, by omega⟩)) ≤
            ∑ l : Fin (r.1 + 1), (1 / 4) * t ⟨l.1, by omega⟩ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [normSq_smul]
          have hsq : (θ l) ^ 2 ≤ 1 / 4 := by
            have h := sq_le_sq' (by linarith [abs_nonneg (θ l), hθ_le l]) (hθ_le l)
            rw [sq_abs] at h; linarith
          exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
        rw [← Finset.mul_sum] at h1
        have hpref_t : ∑ l : Fin (r.1 + 1), t ⟨l.1, by omega⟩ = prefSum t r.1 := by
          unfold prefSum
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (l : Fin (r.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin d))
            (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rwa [hpref_t] at h1
      · intro i _ j _ hij
        rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb_li (by
          intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]
    -- Unscale `evec i = √(q i) * evecS i` and shift along `vR` using Cauchy–Schwarz inclusion
    let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
    have hevec_wsq : (∑ i : Fin (d + 1), (evec i) ^ 2 / q i) = normSq evecS := by
      unfold normSq dotVec
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [evec]
      rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i)), sq]
    obtain ⟨cshift, hcshift⟩ := exists_shift_abs_le_of_weighted_normSq (Nat.succ_pos d)
      (v := vR) (q := q) (e := evec) (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw
    let α : Fin d → ℝ := fun l => Classical.choose (hZ_decomp l)
    have hα_eq : ∀ l : Fin d, ZcolS l.succ = b l + α l • vS := fun l => by
      rw [← hZcolS0]; exact Classical.choose_spec (hZ_decomp l)
    have hZ_unscaled : ∀ l : Fin d, ∀ i : Fin (d + 1),
        Zcol l.succ i = rQ i * b l i + α l * vR i := by
      intro l i
      have h1 := congrFun (hα_eq l) i
      dsimp only [ZcolS, vS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg (fun x => rQ i * x) h1
      have hL : rQ i * (s i * Zcol l.succ i) = Zcol l.succ i := by
        rw [← mul_assoc, hrQ_mul_s i, one_mul]
      have hR : rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * vR i := by
        calc rQ i * (b l i + α l * (s i * vR i))
            = rQ i * b l i + α l * ((rQ i * s i) * vR i) := by ring
          _ = rQ i * b l i + α l * vR i := by rw [hrQ_mul_s i, one_mul]
      linarith
    let τ₀ : ℝ := a 0 + ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
    let τ : ℝ := τ₀ - cshift
    let mZ : Fin (d + 1) → ℤ := fun i =>
      ∑ l : Fin (r.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
    have hsplit_s : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := by
      intro i
      rw [hs_eq i]
      have hmZ_cast : (mZ i : ℝ) = ∑ l : Fin (r.1 + 1), (kZ l : ℝ) * Zcol ⟨l.1 + 1, by omega⟩ i := by
        dsimp only [mZ, Zcol]
        push_cast
        rfl
      have hdiff_sum : (∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i) -
          (mZ i : ℝ) =
          evec i + (∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩) * vR i := by
        rw [hmZ_cast, ← Finset.sum_sub_distrib, Finset.sum_mul]
        dsimp only [evec, evecS]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hZl : Zcol ⟨l.1 + 1, by omega⟩ i =
            rQ i * b ⟨l.1, by omega⟩ i + α ⟨l.1, by omega⟩ * vR i := by
          simpa [Fin.succ] using hZ_unscaled ⟨l.1, by omega⟩ i
        rw [hZl]
        ring
      dsimp only [τ, τ₀, vR] at hdiff_sum ⊢
      linarith
    obtain ⟨i₀, hi₀_lt⟩ := hce_all τ
    have hdist_s : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
        distToInt (∑ j : Fin k, c j * (yQ j i₀ : ℝ)) := hyQ_dist i₀
    rw [hsplit_s i₀, distToInt_intCast_add] at hdist_s
    have htri : distToInt ((v i₀ : ℝ) * τ + (evec i₀ + cshift * vR i₀)) ≤
        distToInt ((v i₀ : ℝ) * τ) + |evec i₀ + cshift * vR i₀| :=
      le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
    have hgap_sub : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < |evec i₀ + cshift * vR i₀| := by linarith
    have hlhs_eq : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) =
        ((r.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
      have hsub_nat : (d + 1) + 2 - qdim = (d + 1 + 1) - (r.1 + 1) := by dsimp only [qdim]; omega
      rw [hsub_nat]
      have hcast_sub : (((d + 1 + 1) - (r.1 + 1) : ℕ) : ℝ) =
          (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast_sub]
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
      ring
    rw [hlhs_eq] at hgap_sub
    have hgap_pos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      exact div_pos (by positivity) (mul_pos hd1_pos hd2_pos)
    have hshift_le : |evec i₀ + cshift * vR i₀| ≤ Real.sqrt (normSq evecS) := by
      rw [← hevec_wsq]; exact hcshift i₀
    have hgap_lt_sqrt : ((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) <
        Real.sqrt (normSq evecS) := lt_of_lt_of_le hgap_sub hshift_le
    have hsq_lt : (2 * (((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 <
        4 * normSq evecS := by
      have h1 : (2 * (((r.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 <
          (2 * Real.sqrt (normSq evecS)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (normSq evecS)]
      have h2 : (2 * Real.sqrt (normSq evecS)) ^ 2 = 4 * normSq evecS := by
        rw [mul_pow, Real.sq_sqrt (normSq_nonneg evecS)]; ring
      linarith
    have hB_eq : (flagB (d + 1) (r.1 + 1) : ℝ) =
        (2 * (((r.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 := by
      dsimp only [flagB]
      push_cast
      ring
    rw [hB_eq]
    linarith
  -- Step 6: Strict product minimization (`prod_gt_of_strict_prefix_and_ratio`)
  have hc_pos_R : ∀ j : Fin d, 0 < (flagC (d + 1) j.1 : ℝ) := fun j => by
    have h := hc_pos ⟨j.1, by omega⟩
    dsimp only at h
    exact_mod_cast h
  have hc_ratio_R : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (4 : ℝ) / 3 * (flagC (d + 1) j.1 : ℝ) ≤ (flagC (d + 1) (j.1 + 1) : ℝ) := fun j hj => by
    have h := hc_ratio ⟨j.1, by omega⟩ (by dsimp; omega)
    dsimp only at h
    have hR : (((4 : ℚ) / 3 * flagC (d + 1) j.1 : ℚ) : ℝ) ≤ ((flagC (d + 1) (j.1 + 1) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h
    simpa using hR
  have hprod_lt : (flagK (d + 1) : ℝ) < ∏ j : Fin d, t j := by
    have hK_eq : (flagK (d + 1) : ℝ) = ∏ j : Fin d, (flagC (d + 1) j.1 : ℝ) := by
      dsimp only [flagK]
      rw [Rat.cast_prod]
      rfl
    rw [hK_eq]
    exact prod_gt_of_strict_prefix_and_ratio hd1 hc_pos_R hc_ratio_R ht_pos hT_kz hpref_strict
  have hfactor_pos : 0 < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) (by rw [← hvS_norm_eq]; exact hvS_norm_pos)
  have hlt := mul_lt_mul_of_pos_left hprod_lt hfactor_pos
  linarith

/-- **Euclidean Lattice Flag Speed-Product Bound (Allikvere 2026 §3 with `Q = I`):**
for any `n ≥ 2` satisfying `flagC n r > 0` and `flagC n (r + 1) ≥ (4/3) * flagC n r`,
assuming `LonelyRunnerPosInt m (1 / (m + 1))` holds for all `m < n`, any primitive positive
counterexample `v : Fin n → ℕ` (`speedGcd v = 1`, `¬ HasLR v`) satisfies the exact rational bound
`(speedProd v : ℚ) ^ 2 * ((n : ℚ) * flagK n) ^ n < 1`. -/
theorem speed_product_bound {n : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((n : ℚ) * flagK n) ^ n) < 1 := by
  have hwf := weighted_flag_bound hn hprev hc_pos hc_ratio hv_pos hprim hce
    (q := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (fun i j _ => by
      have hi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hv_pos i)
      have hj : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hv_pos j)
      nlinarith)
  simp only [Finset.prod_const_one, one_mul, div_one] at hwf
  have hK_pos_R : (0 : ℝ) < (flagK n : ℝ) := by
    dsimp only [flagK]
    rw [Rat.cast_prod]
    exact Finset.prod_pos fun j _ => by exact_mod_cast hc_pos j
  have hsum_pos : (0 : ℝ) < ∑ i : Fin n, (v i : ℝ) ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (Nat.cast_pos.mpr (hv_pos i)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hamgm : (n : ℝ) ^ n * ∏ i : Fin n, (v i : ℝ) ^ 2 ≤ (∑ i : Fin n, (v i : ℝ) ^ 2) ^ n :=
    pow_mul_prod_le_sum_pow (by omega) (fun i => sq_pos_of_pos (Nat.cast_pos.mpr (hv_pos i)))
  have hprod_sq_eq : (∏ i : Fin n, (v i : ℝ) ^ 2) = ((speedProd v : ℕ) : ℝ) ^ 2 := by
    unfold speedProd
    rw [Finset.prod_pow, Nat.cast_prod]
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) * (((n : ℝ) * (flagK n : ℝ)) ^ n) < 1 := by
    have h1 : (((speedProd v : ℕ) : ℝ) ^ 2) * (((n : ℝ) * (flagK n : ℝ)) ^ n) =
        (flagK n : ℝ) ^ n * ((n : ℝ) ^ n * ∏ i : Fin n, (v i : ℝ) ^ 2) := by
      rw [hprod_sq_eq, mul_pow]; ring
    have h2 : (flagK n : ℝ) ^ n * ((n : ℝ) ^ n * ∏ i : Fin n, (v i : ℝ) ^ 2) ≤
        (flagK n : ℝ) ^ n * (∑ i : Fin n, (v i : ℝ) ^ 2) ^ n :=
      mul_le_mul_of_nonneg_left hamgm (pow_nonneg (le_of_lt hK_pos_R) _)
    have h3 : (flagK n : ℝ) ^ n * (∑ i : Fin n, (v i : ℝ) ^ 2) ^ n =
        ((∑ i : Fin n, (v i : ℝ) ^ 2) * (flagK n : ℝ)) ^ n := by rw [mul_pow]; ring
    have h4 : ((∑ i : Fin n, (v i : ℝ) ^ 2) * (flagK n : ℝ)) ^ n < 1 :=
      pow_lt_one₀ (mul_nonneg (le_of_lt hsum_pos) (le_of_lt hK_pos_R)) hwf (by omega)
    linarith
  exact_mod_cast hfinal_R

/-- **Sieve Contradiction Wrapper (for `Assembly.lean`, Euclidean `Q = I`):**
if `D ∣ speedProd v` for some `D` exceeding the Euclidean flag threshold
`1 ≤ (D : ℚ) ^ 2 * ((n : ℚ) * flagK n) ^ n`, then `HasLR v`. -/
theorem hasLR_of_dvd_speedProd_flag {n D : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1)
    (hdvd : D ∣ speedProd v)
    (hD : 1 ≤ ((D : ℚ) ^ 2) * (((n : ℚ) * flagK n) ^ n)) :
    HasLR v := by
  by_contra hce
  have hlt := speed_product_bound hn hprev hc_pos hc_ratio hv_pos hprim hce
  have hprod_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv_pos i
  have hD_le : D ≤ speedProd v := Nat.le_of_dvd hprod_pos hdvd
  have hD_leQ : (D : ℚ) ≤ (speedProd v : ℚ) := Nat.cast_le.mpr hD_le
  have hK_nn : 0 ≤ ((n : ℚ) * flagK n) ^ n := by
    have hK_pos : 0 < flagK n := Finset.prod_pos fun r _ => hc_pos r
    exact pow_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hK_pos)) n
  have hsq_le : (D : ℚ) ^ 2 ≤ (speedProd v : ℚ) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    nlinarith
  have hmul_le : ((D : ℚ) ^ 2) * (((n : ℚ) * flagK n) ^ n) ≤
      ((speedProd v : ℚ) ^ 2) * (((n : ℚ) * flagK n) ^ n) :=
    mul_le_mul_of_nonneg_right hsq_le hK_nn
  linarith

end SpeedProductBound

/-! ### Section 7: Speed-Adapted Ellipsoid (`Q = diag(1 + 2u_i - u_i²)`) + Interval Cut `C1` -/

section ShapeFactorBound

/-- Allikvere's speed-adapted ellipsoid weight `q(x) = 1 + 2x - x²`. -/
def shapeQ (x : ℝ) : ℝ := 1 + 2 * x - x ^ 2

/-- Normalized weight `w(x) = x² / q(x)`. -/
noncomputable def shapeW (x : ℝ) : ℝ := x ^ 2 / shapeQ x

theorem shapeQ_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < shapeQ x := by
  unfold shapeQ; nlinarith

theorem shapeQ_one : shapeQ 1 = 2 := by unfold shapeQ; norm_num

theorem shapeW_one : shapeW 1 = 1 / 2 := by unfold shapeW shapeQ; norm_num

theorem shapeQ_mono {x y : ℝ} (hxy : x ≤ y) (hy1 : y ≤ 1) : shapeQ x ≤ shapeQ y := by
  unfold shapeQ; nlinarith

theorem shapeQ_pairwise {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    shapeQ u * v ^ 2 + shapeQ v * u ^ 2 ≤ (u + v) ^ 2 := by
  unfold shapeQ
  have h : (u + v) ^ 2 - ((1 + 2 * u - u ^ 2) * v ^ 2 + (1 + 2 * v - v ^ 2) * u ^ 2) =
      2 * u * v * (1 - u) * (1 - v) := by ring
  have hnn : 0 ≤ 2 * u * v * (1 - u) * (1 - v) := by
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : 0 ≤ 1 - v := by linarith
    positivity
  linarith

theorem hasDerivAt_shapeQ (x : ℝ) : HasDerivAt shapeQ (2 - 2 * x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2 * t) (0 + 2 * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h3 := h1.sub h2
  have hfn : (fun t : ℝ => ((1 : ℝ) + 2 * t) - t ^ 2) = shapeQ := by
    funext t; unfold shapeQ; ring
  have hd : (0 : ℝ) + 2 * 1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 - 2 * x := by push_cast; ring
  rw [← hfn, ← hd]
  exact h3

theorem shapeW_mul_shapeQ_pow {x : ℝ} {M k : ℕ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hk : k ≤ M) :
    (shapeQ x) ^ (M - k) * x ^ (2 * k) = (shapeW x) ^ k * (shapeQ x) ^ M := by
  have hq : 0 < shapeQ x := shapeQ_pos hx0 hx1
  dsimp only [shapeW]
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero k (ne_of_gt hq))]
  calc (shapeQ x) ^ (M - k) * x ^ (2 * k) * (shapeQ x) ^ k
      = x ^ (2 * k) * ((shapeQ x) ^ (M - k) * (shapeQ x) ^ k) := by ring
    _ = x ^ (2 * k) * (shapeQ x) ^ M := by rw [← pow_add, Nat.sub_add_cancel hk]

theorem shapeQ_C1_pow_eq {n K : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let y : ℝ := x / ((n : ℝ) - 2 * x)
    ((shapeQ y) ^ n / y ^ 2) ^ K =
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K) /
        (x ^ (2 * K) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1))) := by
  intro y
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - 2 * x := by linarith
  have hq_y : shapeQ y = ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) / ((n : ℝ) - 2 * x) ^ 2 := by
    dsimp only [shapeQ, y]
    field_simp [ne_of_gt hden_pos]
    ring
  have h2Kn : 2 * (n * K) = 2 * K * (n - 1) + 2 * K := by
    have : n = (n - 1) + 1 := by omega
    calc 2 * (n * K) = 2 * (((n - 1) + 1) * K) := by rw [← this]
      _ = 2 * K * (n - 1) + 2 * K := by ring
  have hne_x : x ^ (2 * K) ≠ 0 := pow_ne_zero _ (ne_of_gt hx0)
  have hne_d1 : ((n : ℝ) - 2 * x) ^ (2 * K) ≠ 0 := pow_ne_zero _ (ne_of_gt hden_pos)
  have hne_d2 : ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≠ 0 := pow_ne_zero _ (ne_of_gt hden_pos)
  have hy_pow : (y ^ 2) ^ K = x ^ (2 * K) / ((n : ℝ) - 2 * x) ^ (2 * K) := by
    dsimp only [y]; rw [← pow_mul, div_pow]
  have hnum_pow : ((shapeQ y) ^ n) ^ K =
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K) / ((n : ℝ) - 2 * x) ^ (2 * (n * K)) := by
    rw [← pow_mul, hq_y, div_pow, ← pow_mul]
  rw [div_pow, hnum_pow, hy_pow, div_div_div_eq, h2Kn, pow_add]
  field_simp [hne_x, hne_d1, hne_d2]

/-- Integer-weighted AM-GM over a finite index set (via `Real.add_one_le_exp`). -/
theorem weighted_amgm_finset {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (x : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) (hx : ∀ i ∈ s, 0 < x i)
    (hs : s.Nonempty) :
    (∑ i ∈ s, (p i : ℝ)) ^ (∑ i ∈ s, p i) * (∏ i ∈ s, (x i / (p i : ℝ)) ^ (p i)) ≤
      (∑ i ∈ s, x i) ^ (∑ i ∈ s, p i) := by
  let M : ℕ := ∑ i ∈ s, p i
  let MR : ℝ := ∑ i ∈ s, (p i : ℝ)
  have hMR_eq : MR = (M : ℝ) := by dsimp only [MR, M]; push_cast; rfl
  have hM_pos : 0 < M := Finset.sum_pos hp hs
  have hMR_pos : 0 < MR := by rw [hMR_eq]; exact Nat.cast_pos.mpr hM_pos
  let S : ℝ := ∑ i ∈ s, x i
  have hS_pos : 0 < S := Finset.sum_pos hx hs
  have hterm : ∀ i ∈ s, (MR * x i / ((p i : ℝ) * S)) ^ (p i) ≤
      Real.exp (MR / S * x i - (p i : ℝ)) := by
    intro i hi
    have hpi_pos : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (hp i hi)
    have hxi_pos : 0 < x i := hx i hi
    have hbase : MR * x i / ((p i : ℝ) * S) ≤ Real.exp (MR * x i / ((p i : ℝ) * S) - 1) := by
      have h := Real.add_one_le_exp (MR * x i / ((p i : ℝ) * S) - 1)
      linarith
    have hpow : (MR * x i / ((p i : ℝ) * S)) ^ (p i) ≤
        (Real.exp (MR * x i / ((p i : ℝ) * S) - 1)) ^ (p i) :=
      pow_le_pow_left₀ (by positivity) hbase (p i)
    rw [← Real.exp_natCast_mul] at hpow
    have harg : (p i : ℝ) * (MR * x i / ((p i : ℝ) * S) - 1) = MR / S * x i - (p i : ℝ) := by
      field_simp [ne_of_gt hpi_pos, ne_of_gt hS_pos]
    rwa [harg] at hpow
  have hprod_le : (∏ i ∈ s, (MR * x i / ((p i : ℝ) * S)) ^ (p i)) ≤ 1 := by
    calc (∏ i ∈ s, (MR * x i / ((p i : ℝ) * S)) ^ (p i))
        ≤ ∏ i ∈ s, Real.exp (MR / S * x i - (p i : ℝ)) :=
          prod_le_prod_nonneg s (fun i hi => pow_nonneg (by
            have hpi_pos : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (hp i hi)
            have hxi_pos : 0 < x i := hx i hi
            positivity) _) hterm
      _ = Real.exp (∑ i ∈ s, (MR / S * x i - (p i : ℝ))) := (Real.exp_sum s _).symm
      _ = Real.exp (MR / S * S - MR) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = Real.exp 0 := by
          rw [div_mul_cancel₀ _ (ne_of_gt hS_pos), sub_self]
      _ = 1 := Real.exp_zero
  have hprod_eq : (∏ i ∈ s, (MR * x i / ((p i : ℝ) * S)) ^ (p i)) =
      (MR ^ M * ∏ i ∈ s, (x i / (p i : ℝ)) ^ (p i)) / S ^ M := by
    have h1 : ∀ i ∈ s, (MR * x i / ((p i : ℝ) * S)) ^ (p i) =
        (MR / S) ^ (p i) * (x i / (p i : ℝ)) ^ (p i) := fun i hi => by
      have hpi_ne : (p i : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hp i hi))
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      rw [← mul_pow]
      congr 1
      field_simp [hpi_ne, hS_ne]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      div_pow, div_mul_eq_mul_div]
  rw [hprod_eq, div_le_one (pow_pos hS_pos M)] at hprod_le
  exact hprod_le

/-- If `x ∈ [δ, 1 - δ]` (with `0 ≤ δ ≤ 1/2`), then `δ ≤ distToInt x`. -/
theorem distToInt_ge_of_mem_Icc {δ x : ℝ} (hδ1 : δ ≤ x) (hδ2 : x ≤ 1 - δ) :
    δ ≤ distToInt x := by
  rw [distToInt_eq_abs_sub_round]
  rcases le_or_gt (round x) 0 with h | h
  · have hR : (round x : ℝ) ≤ 0 := by exact_mod_cast h
    have : x - (round x : ℝ) ≥ δ := by linarith
    exact le_trans this (le_abs_self _)
  · have h1 : (1 : ℤ) ≤ round x := by omega
    have hR : (1 : ℝ) ≤ (round x : ℝ) := by exact_mod_cast h1
    have : (round x : ℝ) - x ≥ δ := by linarith
    calc δ ≤ (round x : ℝ) - x := this
      _ = -(x - (round x : ℝ)) := by ring
      _ ≤ |x - (round x : ℝ)| := neg_le_abs _

/-- **Elementary Interval Cut `C1`:**
for any counterexample `v : Fin n → ℕ` (`n ≥ 3`, `v_i > 0`, `¬ HasLR v`), letting `i₁` maximize
`v`, `iₙ ≠ i₁` minimize `v` off `i₁`, and `i₂ ∉ {i₁, iₙ}` maximize `v` off `{i₁, iₙ}`, the
normalized speeds `u_j = v_j / v_{i₁}` satisfy `uₙ < u₂ / (n - 2 u₂)` (and `uₙ < 1 / (n - 2)`). -/
theorem counterexample_interval_cut {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    ∃ i₁ i₂ iₙ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ iₙ ∧ i₂ ≠ iₙ ∧
      (∀ j : Fin n, v j ≤ v i₁) ∧
      (∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂) ∧
      ((v iₙ : ℝ) / (v i₁ : ℝ)) <
        ((v i₂ : ℝ) / (v i₁ : ℝ)) / ((n : ℝ) - 2 * ((v i₂ : ℝ) / (v i₁ : ℝ))) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ v hne
  let s1 : Finset (Fin n) := Finset.univ.erase i₁
  have hs1_card : s1.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  have hs1_ne : s1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨iₙ, hiₙ_mem, hiₙ_min⟩ := Finset.exists_min_image s1 v hs1_ne
  let s2 : Finset (Fin n) := s1.erase iₙ
  have hs2_card : s2.card = n - 2 := by
    rw [Finset.card_erase_of_mem hiₙ_mem, hs1_card]; omega
  have hs2_ne : s2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image s2 v hs2_ne
  have h1n : i₁ ≠ iₙ := (Finset.mem_erase.mp hiₙ_mem).1.symm
  have h2n : i₂ ≠ iₙ := (Finset.mem_erase.mp hi₂_mem).1
  have hi₂_s1 : i₂ ∈ s1 := (Finset.mem_erase.mp hi₂_mem).2
  have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_s1).1.symm
  have hall_max : ∀ j : Fin n, v j ≤ v i₁ := fun j => hi₁_max j (Finset.mem_univ j)
  have hall_mid : ∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂ := by
    intro j hj
    have hjs1 : j ∈ s1 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    refine ⟨hiₙ_min j hjs1, ?_⟩
    by_cases hjn : j = iₙ
    · subst hjn; exact hiₙ_min i₂ hi₂_s1
    · exact hi₂_max j (Finset.mem_erase.mpr ⟨hjn, hjs1⟩)
  refine ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, ?_⟩
  let u₂ : ℝ := (v i₂ : ℝ) / (v i₁ : ℝ)
  let uₙ : ℝ := (v iₙ : ℝ) / (v i₁ : ℝ)
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  have hv2_pos : (0 : ℝ) < (v i₂ : ℝ) := Nat.cast_pos.mpr (hv_pos i₂)
  have hvn_pos : (0 : ℝ) < (v iₙ : ℝ) := Nat.cast_pos.mpr (hv_pos iₙ)
  have hu2_pos : 0 < u₂ := div_pos hv2_pos hv1_pos
  have hu2_le1 : u₂ ≤ 1 := (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i₂)
  have hun_pos : 0 < uₙ := div_pos hvn_pos hv1_pos
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - 2 * u₂ := by linarith
  by_contra hnot
  push Not at hnot
  -- Then `u₂ / (n - 2 * u₂) ≤ uₙ`, so `2 ≤ n / u₂ - 1 / uₙ`
  have hlen_ineq : 2 ≤ (n : ℝ) / u₂ - 1 / uₙ := by
    have h1 : u₂ ≤ uₙ * ((n : ℝ) - 2 * u₂) := (div_le_iff₀ hden_pos).mp hnot
    have h2 : 2 * u₂ * uₙ ≤ (n : ℝ) * uₙ - u₂ := by linarith
    have h3 : (n : ℝ) / u₂ - 1 / uₙ = ((n : ℝ) * uₙ - u₂) / (u₂ * uₙ) := by
      field_simp [ne_of_gt hu2_pos, ne_of_gt hun_pos]
    rw [h3, le_div_iff₀ (mul_pos hu2_pos hun_pos)]
    linarith
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hδ_pos : 0 < δ := div_pos one_pos hn1_pos
  let a : ℝ := δ / (v iₙ : ℝ)
  let b : ℝ := (1 - δ) / (v i₂ : ℝ)
  have ha_pos : 0 < a := div_pos hδ_pos hvn_pos
  have hgap_ab : 2 * δ ≤ (v i₁ : ℝ) * b - (v i₁ : ℝ) * a := by
    have h1 : (v i₁ : ℝ) * b - (v i₁ : ℝ) * a = δ * ((n : ℝ) / u₂ - 1 / uₙ) := by
      dsimp only [a, b, δ, u₂, uₙ]
      field_simp [ne_of_gt hv1_pos, ne_of_gt hv2_pos, ne_of_gt hvn_pos, ne_of_gt hn1_pos]
      ring
    rw [h1]
    nlinarith
  -- Construct an explicit witness `τ ∈ [a, b]`
  have hgood_other : ∀ τ : ℝ, a ≤ τ → τ ≤ b → ∀ j : Fin n, j ≠ i₁ →
      δ ≤ distToInt ((v j : ℝ) * τ) := by
    intro τ hτa hτb j hj
    obtain ⟨hlo_j, hhi_j⟩ := hall_mid j hj
    have hlo_jR : (v iₙ : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hlo_j
    have hhi_jR : (v j : ℝ) ≤ (v i₂ : ℝ) := by exact_mod_cast hhi_j
    apply distToInt_ge_of_mem_Icc
    · calc δ = (v iₙ : ℝ) * a := by dsimp only [a]; field_simp [ne_of_gt hvn_pos]
        _ ≤ (v j : ℝ) * τ := mul_le_mul hlo_jR hτa (le_of_lt ha_pos) (by positivity)
    · calc (v j : ℝ) * τ ≤ (v i₂ : ℝ) * b :=
            mul_le_mul hhi_jR hτb (le_trans (le_of_lt ha_pos) hτa) (by positivity)
        _ = 1 - δ := by dsimp only [b]; field_simp [ne_of_gt hv2_pos]
  apply hce
  by_cases ha_good : δ ≤ distToInt ((v i₁ : ℝ) * a)
  · refine ⟨a, ha_pos, fun j => ?_⟩
    by_cases hj : j = i₁
    · subst hj; simpa [δ] using ha_good
    · simpa [δ] using hgood_other a le_rfl (by nlinarith) j hj
  · push Not at ha_good
    let k : ℤ := round ((v i₁ : ℝ) * a)
    have hk_lt : |(v i₁ : ℝ) * a - (k : ℝ)| < δ := by
      rwa [distToInt_eq_abs_sub_round] at ha_good
    have hk_bounds := abs_lt.mp hk_lt
    let τ : ℝ := ((k : ℝ) + δ) / (v i₁ : ℝ)
    have ha_lt_τ : a < τ := by
      dsimp only [τ]
      rw [lt_div_iff₀ hv1_pos]
      linarith [hk_bounds.2]
    have hτ_le_b : τ ≤ b := by
      dsimp only [τ]
      rw [div_le_iff₀ hv1_pos]
      linarith [hk_bounds.1, hgap_ab]
    have hτ_pos : 0 < τ := lt_trans ha_pos ha_lt_τ
    refine ⟨τ, hτ_pos, fun j => ?_⟩
    by_cases hj : j = i₁
    · rw [hj]
      have hmul : (v i₁ : ℝ) * τ = (k : ℝ) + δ := by
        dsimp only [τ]; field_simp [ne_of_gt hv1_pos]
      rw [hmul, distToInt_intCast_add]
      apply distToInt_ge_of_mem_Icc le_rfl
      rw [le_sub_iff_add_le]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
      have h2 : 2 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn1_pos]; linarith
      linarith
    · simpa [δ] using hgood_other τ (le_of_lt ha_lt_τ) hτ_le_b j hj

/-- `y ↦ (shapeQ y)^n / y^2` is antitone on `(0, 1 / (n - 2)]` for all `n ≥ 3`. -/
theorem shapeA_antitoneOn {n : ℕ} (hn : 3 ≤ n) :
    AntitoneOn (fun y : ℝ => (shapeQ y) ^ n / y ^ 2) (Set.Ioc 0 (1 / ((n : ℝ) - 2))) := by
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlim_le1 : 1 / ((n : ℝ) - 2) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  let f : ℝ → ℝ := fun y => (shapeQ y) ^ n / y ^ 2
  let f' : ℝ → ℝ := fun y =>
    (2 * (shapeQ y) ^ (n - 1) / y ^ 3) * (-((n : ℝ) - 1) * y ^ 2 + ((n : ℝ) - 2) * y - 1)
  have hderiv : ∀ y : ℝ, 0 < y → HasDerivAt f (f' y) y := by
    intro y hy
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hq := hasDerivAt_shapeQ y
    have hnum := hq.pow (m + 1)
    have hden := hasDerivAt_pow 2 y
    have hq_div := hnum.div hden (pow_ne_zero 2 (ne_of_gt hy))
    convert hq_div using 1
    simp only [Pi.pow_apply, f', shapeQ]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    push_cast
    field_simp [ne_of_gt hy]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun y hy => (hderiv y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (hderiv y (interior_subset hy).1).hasDerivWithinAt)
    (fun y hy => ?_)
  have hy_mem : y ∈ Set.Ioc 0 (1 / ((n : ℝ) - 2)) := interior_subset hy
  have hy0 : 0 < y := hy_mem.1
  have hy_le : y ≤ 1 / ((n : ℝ) - 2) := hy_mem.2
  have hy1 : y ≤ 1 := le_trans hy_le hlim_le1
  have hq_pos : 0 < shapeQ y := shapeQ_pos hy0 hy1
  have hfac_pos : 0 ≤ 2 * (shapeQ y) ^ (n - 1) / y ^ 3 := by positivity
  have hquad_le : -((n : ℝ) - 1) * y ^ 2 + ((n : ℝ) - 2) * y - 1 ≤ 0 := by
    have h1 : ((n : ℝ) - 2) * y ≤ 1 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mp hy_le
      linarith
    have h2 : 0 ≤ ((n : ℝ) - 1) * y ^ 2 := by nlinarith
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos hfac_pos hquad_le

/-- **Master Speed-Adapted Ellipsoid + Interval Cut `C1` Bound (Allikvere 2026 §3 + `C1`):**
given any `n ≥ 3`, integer scaling `K ≥ 1` (`M = n * K`), positive integer weights `p₁, p₂, pm`
with `p₁ + p₂ + (n - 3) * pm = M`, and rational constants `Cm, Cp, H₀ > 0` certifying the
two separated 1-variable inequalities and rational combination `hH`, every primitive positive
counterexample `v : Fin n → ℕ` (assuming `LonelyRunnerPosInt m (1/(m+1))` for `m < n`)
satisfies `(speedProd v : ℚ) ^ 2 * (H₀ * flagK n) ^ n < 1`. -/
theorem ellipsoid_speed_product_bound {n K p₁ p₂ pm : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ : ℚ} (hCm_pos : 0 < Cm) (hCp_pos : 0 < Cp) (_hH₀_pos : 0 < H₀)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) < 1 := by
  let M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hp1_le_M : p₁ ≤ M := by omega
  have hp2_le_M : p₂ ≤ M := by omega
  have hpm_le_M : pm ≤ M :=
    calc pm ≤ K := hpm_le
      _ = 1 * K := (one_mul K).symm
      _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => shapeQ_pos (hu_pos i) (hu_le1 i)
  have hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    have h1 := shapeQ_pairwise (le_of_lt (hu_pos i)) (hu_le1 i) (le_of_lt (hu_pos j)) (hu_le1 j)
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v i₁ : ℝ))
    have hvi : u i * (v i₁ : ℝ) = (v i : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hvj : u j * (v i₁ : ℝ) = (v j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hL : (q i * (u j) ^ 2 + q j * (u i) ^ 2) * (v i₁ : ℝ) ^ 2 =
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 := by
      dsimp only [q]
      calc (shapeQ (u i) * (u j) ^ 2 + shapeQ (u j) * (u i) ^ 2) * (v i₁ : ℝ) ^ 2
          = shapeQ (u i) * (u j * (v i₁ : ℝ)) ^ 2 + shapeQ (u j) * (u i * (v i₁ : ℝ)) ^ 2 := by ring
        _ = shapeQ (u i) * (v j : ℝ) ^ 2 + shapeQ (u j) * (v i : ℝ) ^ 2 := by rw [hvi, hvj]
    have hR : (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
      calc (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = (u i * (v i₁ : ℝ) + u j * (v i₁ : ℝ)) ^ 2 := by ring
        _ = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by rw [hvi, hvj]
    linarith
  have hwf := weighted_flag_bound (by omega) hprev hc_pos hc_ratio hv_pos hprim hce hq_pos hpw
  have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
      (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shapeW, q, u]
    field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
  rw [hsum_scale] at hwf
  -- Step 1: Separate `∑ shapeW (u i)` via `weighted_amgm_finset` on `s = univ.erase iₙ`
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  let p : Fin n → ℕ := fun i => if i = i₁ then p₁ else if i = i₂ then p₂ else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by
    dsimp only [p]; split_ifs <;> assumption
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i =>
    div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hp_sum : ∑ i ∈ s, p i = M := by
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s']
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = p₂ := by simp [p, h12.symm]
    have hmid_eq : ∑ i ∈ smid, p i = (n - 3) * pm := by
      have hcongr : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hmid_eq]; omega
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by
    rw [← Nat.cast_sum, hp_sum]
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos
    (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  rw [hp_sum, hp_sumR] at hamgm
  have hsum_le_univ : ∑ i ∈ s, shapeW (u i) ≤ ∑ i : Fin n, shapeW (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => le_of_lt (hw_pos i))
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) hsum_le_univ M)
  -- Step 2: Split products over `i₁`, `i₂`, `smid`, `iₙ`
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s']
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) = (shapeW (u i₂)) ^ p₂ / (p₂ : ℝ) ^ p₂ := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - 3) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3]
    ring
  have hprod_q : (∏ i : Fin n, q i) ^ M =
      (2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1, shapeQ_one]
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]
    ring
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]
    ring
  -- Step 3: Bound the middle coordinates via `hmid`
  have hmid_prod : (Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm : ℝ) := by
      rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos))
        (pow_nonneg (le_of_lt (hu_pos i)) _)) fun i _ => ?_
    have h1 := hmid (u i) (hu_pos i) (hu_le1 i)
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hu_pos i)) (2 * pm))
    have hL : (Cm : ℝ) * (u i) ^ (2 * K - 2 * pm) * (u i) ^ (2 * pm) = (Cm : ℝ) * (u i) ^ (2 * K) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hR : (shapeQ (u i)) ^ (M - pm) * (u i) ^ (2 * pm) = (shapeW (u i)) ^ pm * (q i) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i) (hu_le1 i) hpm_le_M
    linarith
  -- Step 4: Bound `(u i₂, u iₙ)` via `C1` + `shapeA_antitoneOn` + `hpair`
  have hpair_prod : (Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]
      rw [div_le_div_iff₀ hden2_pos (by linarith)]
      nlinarith [hu_le1 i₂]
    have hun_lt_y2 : u iₙ < y₂ := hC1
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hun_lt_y2) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hun_lt_y2)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _))
        hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]
      rw [div_pow, ← pow_mul, ← pow_mul]
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hp_ineq := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
    -- Divide `hp_ineq` by `u₂^(2K - 2p₂) * (n - 2 u₂)^(2K(n-1))` and combine with `hanti_K`
    have hstep1 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
      have hden_all : 0 < (u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
        mul_pos (pow_pos (hu_pos i₂) _) (pow_pos hden2_pos _)
      rw [mul_div_assoc', le_div_iff₀ hden_all]
      have hpow_u : (u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂) =
          (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
        congr 1; omega
      calc (Cp : ℝ) * (u i₂) ^ (2 * K) * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))
          = (Cp : ℝ) * ((u i₂) ^ (2 * K) * (u i₂) ^ (2 * K)) *
              ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) := by ring
        _ = (Cp : ℝ) * (u i₂) ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) *
              (u i₂) ^ (2 * p₂) := by rw [← hpow_u]; ring
        _ ≤ (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
              (u i₂) ^ (2 * p₂) :=
            mul_le_mul_of_nonneg_right hp_ineq (pow_nonneg (le_of_lt (hu_pos i₂)) _)
        _ = (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) *
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M := by ring
    have hstep2 : (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) =
        (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i₂) (hu_le1 i₂) hp2_le_M
    have hstep3 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      calc (Cp : ℝ) * (u i₂) ^ (2 * K)
          ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) *
            (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
              ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
            rw [← hstep2]; exact hstep1
        _ ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) :=
            mul_le_mul_of_nonneg_left hanti_K (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _)
              (pow_nonneg (le_of_lt (hq_pos i₂)) _))
    rw [mul_div_assoc', le_div_iff₀ (pow_pos (hu_pos iₙ) _)] at hstep3
    linarith
  -- Step 5: Combine everything into `H₀^M * (∏ u_i)^(2K) ≤ (∑ w)^M * (∏ q)^M`
  have hH_R : (H₀ : ℝ) ^ M * ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) ≤
      (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hH
    simpa [M] using h
  have hden_p_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm) := by
    have h1 : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1
    have h2 : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp2
    have h3 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr hpm
    positivity
  have hpow2 : ((1 / 2 : ℝ) ^ p₁) * (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p₁) := by
    have h2eq : (2 : ℝ) ^ M = (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (M - p₁) := by
      rw [← pow_add, Nat.add_sub_of_le hp1_le_M]
    rw [h2eq, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p₁ (by norm_num)), one_mul]
  have hbig_M : (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := by
    have h1 : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have hmul_q := mul_le_mul_of_nonneg_right hamgm_univ
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hq_pos i)) M)
      rw [hprod_w, hprod_q] at hmul_q
      have hmul_den := mul_le_mul_of_nonneg_left hmul_q (le_of_lt hden_p_pos)
      have hL_simp : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((M : ℝ) ^ M *
            (((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
              ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm))) *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by
        field_simp [ne_of_gt hden_p_pos]
        rw [← hpow2]; ring
      rw [hL_simp] at hmul_den
      have hcomb : ((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
          ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) ≤
          ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
          ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) :=
        mul_le_mul hmid_prod hpair_prod
          (mul_nonneg (mul_nonneg (by exact_mod_cast le_of_lt hCp_pos)
            (pow_nonneg (le_of_lt (hu_pos i₂)) _)) (pow_nonneg (le_of_lt (hu_pos iₙ)) _))
          (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hw_pos i)) _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) _))
      have hcomb2 := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) M)
          (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M - p₁)))
      have hL_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
          (∏ i : Fin n, u i) ^ (2 * K) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
              ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K))) := by
        rw [hprod_u]; ring
      have hR_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
              ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by ring
      have hq_back : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by rw [← hprod_q]
      linarith
    have h2 : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have h3 := mul_le_mul_of_nonneg_right hH_R
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hu_pos i)) (2 * K))
      linarith
    exact le_of_mul_le_mul_left h2 hden_p_pos
  -- Step 6: Take `K`-th root and combine with `hwf^n < 1`
  have hbig_n : (H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2 ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
      (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))
        (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))) n) ?_
    calc ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) ^ K
        = (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) := by
          dsimp only [M]; rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := hbig_M
      _ = (((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n) ^ K := by
          dsimp only [M]; rw [← pow_mul, mul_pow]
  have hprod_v_eq : ((speedProd v : ℕ) : ℝ) = (v i₁ : ℝ) ^ n * (∏ i : Fin n, u i) := by
    unfold speedProd
    rw [Nat.cast_prod]
    have h1 : (v i₁ : ℝ) ^ n = ∏ _i : Fin n, (v i₁ : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [u]; field_simp [ne_of_gt hv1_pos]
  have hK_pos_R : (0 : ℝ) < (flagK n : ℝ) := by
    dsimp only [flagK]; rw [Rat.cast_prod]
    exact Finset.prod_pos fun j _ => by exact_mod_cast hc_pos j
  have hwf_nn : 0 ≤ (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) *
      (flagK n : ℝ) := by
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))))
      (le_of_lt hK_pos_R)
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (flagK n : ℝ)) ^ n) < 1 := by
    calc (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (flagK n : ℝ)) ^ n)
        = (v i₁ : ℝ) ^ (2 * n) * (flagK n : ℝ) ^ n * ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) := by
          rw [hprod_v_eq, mul_pow, mul_pow, ← pow_mul, mul_comm n 2]; ring
      _ ≤ (v i₁ : ℝ) ^ (2 * n) * (flagK n : ℝ) ^ n *
          ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n :=
          mul_le_mul_of_nonneg_left hbig_n
            (mul_nonneg (pow_nonneg (le_of_lt hv1_pos) _) (pow_nonneg (le_of_lt hK_pos_R) _))
      _ = ((∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (flagK n : ℝ)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ < 1 := pow_lt_one₀ hwf_nn hwf (by omega)
  exact_mod_cast hfinal_R

/-- **Sieve Contradiction Wrapper (Speed-Adapted Ellipsoid + `C1`):**
if `D ∣ speedProd v` and `1 ≤ (D : ℚ) ^ 2 * (H₀ * flagK n) ^ n`, then `HasLR v`. -/
theorem hasLR_of_dvd_speedProd_ellipsoid {n D : ℕ} {H₀ : ℚ}
    (hH₀_pos : 0 < H₀)
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (hbound : ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) < 1)
    (hdvd : D ∣ speedProd v)
    (hD : 1 ≤ ((D : ℚ) ^ 2) * ((H₀ * flagK n) ^ n)) :
    HasLR v := by
  by_contra hce
  have hlt := hbound hce
  have hprod_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv_pos i
  have hD_leQ : (D : ℚ) ≤ (speedProd v : ℚ) := Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hdvd)
  have hK_nn : 0 ≤ (H₀ * flagK n) ^ n := by
    have hK_pos : 0 < flagK n := Finset.prod_pos fun r _ => hc_pos r
    exact pow_nonneg (mul_nonneg (le_of_lt hH₀_pos) (le_of_lt hK_pos)) n
  have hsq_le : (D : ℚ) ^ 2 ≤ (speedProd v : ℚ) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    nlinarith
  have hmul_le : ((D : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) ≤
      ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) :=
    mul_le_mul_of_nonneg_right hsq_le hK_nn
  linarith

/-- Generic 1D bracket helper for the middle factor `C * x^B ≤ (shapeQ x)^A` on `(0, 1]`. -/
theorem mid_bound_of_brackets {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {r₁l r₁h r₂l r₂h C : ℝ}
    (hr1l : 0 < r₁l) (hr1 : r₁l ≤ r₁h) (hr12 : r₁h ≤ r₂l) (hr2 : r₂l ≤ r₂h) (hr2h : r₂h ≤ 1)
    (hneg1 : ∀ x : ℝ, 0 < x → x ≤ r₁l →
      -(2 * (A : ℝ) - (B : ℝ)) * x ^ 2 + 2 * ((A : ℝ) - (B : ℝ)) * x - (B : ℝ) ≤ 0)
    (hpos2 : ∀ x : ℝ, r₁h ≤ x → x ≤ r₂l →
      0 ≤ -(2 * (A : ℝ) - (B : ℝ)) * x ^ 2 + 2 * ((A : ℝ) - (B : ℝ)) * x - (B : ℝ))
    (hneg3 : ∀ x : ℝ, r₂h ≤ x → x ≤ 1 →
      -(2 * (A : ℝ) - (B : ℝ)) * x ^ 2 + 2 * ((A : ℝ) - (B : ℝ)) * x - (B : ℝ) ≤ 0)
    (hbox1 : C * r₁h ^ B ≤ (shapeQ r₁l) ^ A)
    (hbox2 : C * r₂h ^ B ≤ (shapeQ r₂l) ^ A)
    (hat1 : C ≤ (2 : ℝ) ^ A) :
    ∀ x : ℝ, 0 < x → x ≤ 1 → C * x ^ B ≤ (shapeQ x) ^ A := by
  let f : ℝ → ℝ := fun x => (shapeQ x) ^ A / x ^ B
  let f' : ℝ → ℝ := fun x =>
    ((shapeQ x) ^ (A - 1) / x ^ (B + 1)) *
      (-(2 * (A : ℝ) - (B : ℝ)) * x ^ 2 + 2 * ((A : ℝ) - (B : ℝ)) * x - (B : ℝ))
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    obtain ⟨A', rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
    obtain ⟨B', rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
    have hq := hasDerivAt_shapeQ x
    have hnum := hq.pow (A' + 1)
    have hden := hasDerivAt_pow (B' + 1) x
    convert hnum.div hden (pow_ne_zero (B' + 1) (ne_of_gt hx)) using 1
    simp only [Pi.pow_apply, f', shapeQ]
    have hsub : A' + 1 - 1 = A' := by omega
    rw [hsub]; push_cast
    field_simp [ne_of_gt hx]
    ring
  have hC_box1 : C ≤ (shapeQ r₁l) ^ A / r₁h ^ B :=
    (le_div_iff₀ (pow_pos (lt_of_lt_of_le hr1l hr1) B)).mpr hbox1
  have hC_r1l : C ≤ f r₁l := le_trans hC_box1 (div_le_div_of_nonneg_left
    (pow_nonneg (le_of_lt (shapeQ_pos hr1l (by linarith))) A) (pow_pos hr1l B)
    (pow_le_pow_left₀ (le_of_lt hr1l) hr1 B))
  have hC_r1h : C ≤ f r₁h := le_trans hC_box1 (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_of_lt (shapeQ_pos hr1l (by linarith))) (shapeQ_mono hr1 (by linarith)) A)
    (pow_nonneg (le_of_lt (lt_of_lt_of_le hr1l hr1)) B))
  have hC_1 : C ≤ f 1 := by dsimp only [f]; rw [shapeQ_one, one_pow, div_one]; exact hat1
  intro x hx0 hx1
  suffices hfx : C ≤ f x by exact (le_div_iff₀ (pow_pos hx0 B)).mp hfx
  by_cases h1 : x ≤ r₁l
  · have hanti : AntitoneOn f (Set.Ioc 0 r₁l) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
        (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht).1).hasDerivWithinAt)
        (fun t ht => by
          have htm := interior_subset ht
          have ht0 : 0 < t := htm.1
          have hqpos := shapeQ_pos ht0 (by linarith [htm.2])
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg1 t ht0 htm.2))
    exact le_trans hC_r1l (hanti ⟨hx0, h1⟩ ⟨hr1l, le_rfl⟩ h1)
  · by_cases h2 : x ≤ r₁h
    · have hqle : (shapeQ r₁l) ^ A ≤ (shapeQ x) ^ A :=
        pow_le_pow_left₀ (le_of_lt (shapeQ_pos hr1l (by linarith))) (shapeQ_mono (by linarith) hx1) A
      have hxle : x ^ B ≤ r₁h ^ B := pow_le_pow_left₀ (le_of_lt hx0) h2 B
      exact le_trans hC_box1 (le_trans (div_le_div_of_nonneg_left
        (pow_nonneg (le_of_lt (shapeQ_pos hr1l (by linarith))) A) (pow_pos hx0 B) hxle)
        (div_le_div_of_nonneg_right hqle (pow_nonneg (le_of_lt hx0) B)))
    · by_cases h3 : x ≤ r₂l
      · have hmono : MonotoneOn f (Set.Icc r₁h r₂l) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
            (fun t ht => (hderiv t (by linarith [(interior_subset ht).1])).hasDerivWithinAt)
            (fun t ht => by
              have htm := interior_subset ht
              have ht0 : 0 < t := by linarith [htm.1]
              have hqpos := shapeQ_pos ht0 (by linarith [htm.2])
              exact mul_nonneg (by positivity) (hpos2 t htm.1 htm.2))
        exact le_trans hC_r1h (hmono ⟨le_rfl, hr12⟩ ⟨by linarith, h3⟩ (by linarith))
      · by_cases h4 : x ≤ r₂h
        · have hC_box2 : C ≤ (shapeQ r₂l) ^ A / r₂h ^ B :=
            (le_div_iff₀ (pow_pos (by linarith) B)).mpr hbox2
          have hqle : (shapeQ r₂l) ^ A ≤ (shapeQ x) ^ A :=
            pow_le_pow_left₀ (le_of_lt (shapeQ_pos (by linarith) (by linarith)))
              (shapeQ_mono (by linarith) hx1) A
          have hxle : x ^ B ≤ r₂h ^ B := pow_le_pow_left₀ (le_of_lt hx0) h4 B
          exact le_trans hC_box2 (le_trans (div_le_div_of_nonneg_left
            (pow_nonneg (le_of_lt (shapeQ_pos (by linarith) (by linarith))) A) (pow_pos hx0 B) hxle)
            (div_le_div_of_nonneg_right hqle (pow_nonneg (le_of_lt hx0) B)))
        · have hanti3 : AntitoneOn f (Set.Icc r₂h 1) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
              (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
              (fun t ht => (hderiv t (by linarith [(interior_subset ht).1])).hasDerivWithinAt)
              (fun t ht => by
                have htm := interior_subset ht
                have ht0 : 0 < t := by linarith [htm.1]
                have hqpos := shapeQ_pos ht0 htm.2
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg3 t htm.1 htm.2))
          exact le_trans hC_1 (hanti3 ⟨by linarith, hx1⟩ ⟨hr2h, le_rfl⟩ hx1)

/-- Degree-5 derivative numerator for the `(u₂, uₙ)` pair factor. -/
def pairDerivPoly (n M Ap Bp Cp : ℕ) (x : ℝ) : ℝ :=
  2 * (Ap : ℝ) * (1 - x) * x * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) * ((n : ℝ) - 2 * x) -
  2 * (M : ℝ) * ((n : ℝ) + x) * x * shapeQ x * ((n : ℝ) - 2 * x) -
  (Bp : ℝ) * shapeQ x * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) * ((n : ℝ) - 2 * x) +
  2 * (Cp : ℝ) * x * shapeQ x * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2)

/-- Generic 1D bracket helper for the `(u₂, uₙ)` pair factor on `(0, 1]`. -/
theorem pair_bound_of_brackets {n M Ap Bp Cp : ℕ}
    (hn : 3 ≤ n) (hM : 1 ≤ M) (hAp : 1 ≤ Ap) (hBp : 1 ≤ Bp) (hCp : 1 ≤ Cp)
    {z₁l z₁h z₂l z₂h C : ℝ}
    (hz1l : 0 < z₁l) (hz1 : z₁l ≤ z₁h) (hz12 : z₁h ≤ z₂l) (hz2 : z₂l ≤ z₂h) (hz2h : z₂h ≤ 1)
    (hneg1 : ∀ x : ℝ, 0 < x → x ≤ z₁l → pairDerivPoly n M Ap Bp Cp x ≤ 0)
    (hpos2 : ∀ x : ℝ, z₁h ≤ x → x ≤ z₂l → 0 ≤ pairDerivPoly n M Ap Bp Cp x)
    (hneg3 : ∀ x : ℝ, z₂h ≤ x → x ≤ 1 → pairDerivPoly n M Ap Bp Cp x ≤ 0)
    (hbox1 : C * z₁h ^ Bp * ((n : ℝ) - 2 * z₁l) ^ Cp ≤
      (shapeQ z₁l) ^ Ap * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * z₁h - z₁h ^ 2) ^ M)
    (hbox2 : C * z₂h ^ Bp * ((n : ℝ) - 2 * z₂l) ^ Cp ≤
      (shapeQ z₂l) ^ Ap * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * z₂h - z₂h ^ 2) ^ M)
    (hat1 : C * ((n : ℝ) - 2) ^ Cp ≤ (2 : ℝ) ^ Ap * ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) ^ M) :
    ∀ x : ℝ, 0 < x → x ≤ 1 →
      C * x ^ Bp * ((n : ℝ) - 2 * x) ^ Cp ≤
        (shapeQ x) ^ Ap * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ M := by
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let R : ℝ → ℝ := fun x => (n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2
  let L : ℝ → ℝ := fun x => (n : ℝ) - 2 * x
  have hR_pos : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 < R x := fun x hx0 hx1 => by
    dsimp only [R]; nlinarith
  have hL_pos : ∀ x : ℝ, x ≤ 1 → 0 < L x := fun x hx1 => by
    dsimp only [L]; linarith
  have hR_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → R y ≤ R x := fun x y hx0 hxy => by
    dsimp only [R]; nlinarith
  have hL_anti : ∀ x y : ℝ, x ≤ y → L y ≤ L x := fun x y hxy => by
    dsimp only [L]; linarith
  let f : ℝ → ℝ := fun x => (shapeQ x) ^ Ap * (R x) ^ M / (x ^ Bp * (L x) ^ Cp)
  let f' : ℝ → ℝ := fun x =>
    ((shapeQ x) ^ (Ap - 1) * (R x) ^ (M - 1) / (x ^ (Bp + 1) * (L x) ^ (Cp + 1))) *
      pairDerivPoly n M Ap Bp Cp x
  have hderiv : ∀ x : ℝ, 0 < x → x ≤ 1 → HasDerivAt f (f' x) x := by
    intro x hx0 hx1
    obtain ⟨Ap', rfl⟩ : ∃ k, Ap = k + 1 := ⟨Ap - 1, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    obtain ⟨Bp', rfl⟩ : ∃ k, Bp = k + 1 := ⟨Bp - 1, by omega⟩
    obtain ⟨Cp', rfl⟩ : ∃ k, Cp = k + 1 := ⟨Cp - 1, by omega⟩
    have hq := hasDerivAt_shapeQ x
    have hR : HasDerivAt R (-2 * (n : ℝ) - 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 - 2 * (n : ℝ) * t) (0 - 2 * (n : ℝ) * 1) x :=
        (hasDerivAt_const x ((n : ℝ) ^ 2)).sub ((hasDerivAt_id x).const_mul (2 * (n : ℝ)))
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have h3 := h1.sub h2
      have hfn : (fun t : ℝ => ((n : ℝ) ^ 2 - 2 * (n : ℝ) * t) - t ^ 2) = R := rfl
      have hd : (0 : ℝ) - 2 * (n : ℝ) * 1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) = -2 * (n : ℝ) - 2 * x := by
        push_cast; ring
      rw [← hfn, ← hd]; exact h3
    have hL : HasDerivAt L (-2) x := by
      have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) - 2 * t) (0 - 2 * 1) x :=
        (hasDerivAt_const x (n : ℝ)).sub ((hasDerivAt_id x).const_mul 2)
      have hfn : (fun t : ℝ => (n : ℝ) - 2 * t) = L := rfl
      have hd : (0 : ℝ) - 2 * 1 = -2 := by ring
      rw [← hfn, ← hd]; exact h1
    have hnum := (hq.pow (Ap' + 1)).mul (hR.pow (M' + 1))
    have hden := (hasDerivAt_pow (Bp' + 1) x).mul (hL.pow (Cp' + 1))
    have hden_ne : x ^ (Bp' + 1) * (L x) ^ (Cp' + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (ne_of_gt hx0)) (pow_ne_zero _ (ne_of_gt (hL_pos x hx1)))
    convert hnum.div hden hden_ne using 1
    simp only [Pi.pow_apply, Pi.mul_apply, f', pairDerivPoly, R, L, shapeQ]
    have h1 : Ap' + 1 - 1 = Ap' := by omega
    have h2 : M' + 1 - 1 = M' := by omega
    have h3 : Bp' + 1 - 1 = Bp' := by omega
    have h4 : Cp' + 1 - 1 = Cp' := by omega
    rw [h1, h2, h3, h4]
    push_cast
    have hLx_ne : (n : ℝ) - 2 * x ≠ 0 := ne_of_gt (hL_pos x hx1)
    field_simp [ne_of_gt hx0, hLx_ne]
    ring
  have hbox_le_f : ∀ a b x : ℝ, 0 < a → a ≤ x → x ≤ b → b ≤ 1 →
      C * b ^ Bp * (L a) ^ Cp ≤ (shapeQ a) ^ Ap * (R b) ^ M → C ≤ f x := by
    intro a b x ha hax hxb hb hbox
    have hx0 : 0 < x := lt_of_lt_of_le ha hax
    have hx1 : x ≤ 1 := le_trans hxb hb
    have hden_x : 0 < x ^ Bp * (L x) ^ Cp :=
      mul_pos (pow_pos hx0 Bp) (pow_pos (hL_pos x hx1) Cp)
    rw [show C ≤ f x ↔ C * (x ^ Bp * (L x) ^ Cp) ≤ (shapeQ x) ^ Ap * (R x) ^ M from
      le_div_iff₀ hden_x]
    have hnum_le : (shapeQ a) ^ Ap * (R b) ^ M ≤ (shapeQ x) ^ Ap * (R x) ^ M :=
      mul_le_mul
        (pow_le_pow_left₀ (le_of_lt (shapeQ_pos ha (le_trans hax hx1))) (shapeQ_mono hax hx1) Ap)
        (pow_le_pow_left₀ (le_of_lt (hR_pos b (lt_of_lt_of_le hx0 hxb) hb))
          (hR_anti x b (le_of_lt hx0) hxb) M)
        (pow_nonneg (le_of_lt (hR_pos b (lt_of_lt_of_le hx0 hxb) hb)) M)
        (pow_nonneg (le_of_lt (shapeQ_pos hx0 hx1)) Ap)
    have hden_le : x ^ Bp * (L x) ^ Cp ≤ b ^ Bp * (L a) ^ Cp :=
      mul_le_mul (pow_le_pow_left₀ (le_of_lt hx0) hxb Bp)
        (pow_le_pow_left₀ (le_of_lt (hL_pos x hx1)) (hL_anti a x hax) Cp)
        (pow_nonneg (le_of_lt (hL_pos x hx1)) Cp) (pow_nonneg (by linarith) Bp)
    rcases le_or_gt 0 C with hC_nn | hC_neg
    · calc C * (x ^ Bp * (L x) ^ Cp)
          ≤ C * (b ^ Bp * (L a) ^ Cp) := mul_le_mul_of_nonneg_left hden_le hC_nn
        _ = C * b ^ Bp * (L a) ^ Cp := by ring
        _ ≤ (shapeQ a) ^ Ap * (R b) ^ M := hbox
        _ ≤ (shapeQ x) ^ Ap * (R x) ^ M := hnum_le
    · have hL_neg : C * (x ^ Bp * (L x) ^ Cp) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC_neg) (le_of_lt hden_x)
      have hR_nn : 0 ≤ (shapeQ x) ^ Ap * (R x) ^ M :=
        mul_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hx0 hx1)) Ap)
          (pow_nonneg (le_of_lt (hR_pos x hx0 hx1)) M)
      linarith
  have hC_z1l : C ≤ f z₁l := hbox_le_f z₁l z₁h z₁l hz1l le_rfl hz1 (by linarith) hbox1
  have hC_z1h : C ≤ f z₁h := hbox_le_f z₁l z₁h z₁h hz1l hz1 le_rfl (by linarith) hbox1
  have hC_1 : C ≤ f 1 := by
    simp only [f, R, L, shapeQ_one, one_pow, mul_one, one_mul]
    rw [le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < (n : ℝ) - 2) Cp)]
    exact hat1
  intro x hx0 hx1
  suffices hfx : C ≤ f x by
    have hden_x : 0 < x ^ Bp * (L x) ^ Cp :=
      mul_pos (pow_pos hx0 Bp) (pow_pos (hL_pos x hx1) Cp)
    have h1 := (le_div_iff₀ hden_x).mp hfx
    dsimp only [R, L] at h1; linarith
  by_cases h1 : x ≤ z₁l
  · have hanti : AntitoneOn f (Set.Ioc 0 z₁l) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
        (fun t ht => (hderiv t ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht).1 (by linarith [(interior_subset ht).2])).hasDerivWithinAt)
        (fun t ht => by
          have htm := interior_subset ht
          have ht0 : 0 < t := htm.1
          have ht1 : t ≤ 1 := by linarith [htm.2]
          have hqpos := shapeQ_pos ht0 ht1
          have hRpos := hR_pos t ht0 ht1
          have hLpos := hL_pos t ht1
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg1 t ht0 htm.2))
    exact le_trans hC_z1l (hanti ⟨hx0, h1⟩ ⟨hz1l, le_rfl⟩ h1)
  · by_cases h2 : x ≤ z₁h
    · exact hbox_le_f z₁l z₁h x hz1l (by linarith) h2 (by linarith) hbox1
    · by_cases h3 : x ≤ z₂l
      · have hmono : MonotoneOn f (Set.Icc z₁h z₂l) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun t ht => (hderiv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
            (fun t ht => (hderiv t (by linarith [(interior_subset ht).1])
              (by linarith [(interior_subset ht).2])).hasDerivWithinAt)
            (fun t ht => by
              have htm := interior_subset ht
              have ht0 : 0 < t := by linarith [htm.1]
              have ht1 : t ≤ 1 := by linarith [htm.2]
              have hqpos := shapeQ_pos ht0 ht1
              have hRpos := hR_pos t ht0 ht1
              have hLpos := hL_pos t ht1
              exact mul_nonneg (by positivity) (hpos2 t htm.1 htm.2))
        exact le_trans hC_z1h (hmono ⟨le_rfl, hz12⟩ ⟨by linarith, h3⟩ (by linarith))
      · by_cases h4 : x ≤ z₂h
        · exact hbox_le_f z₂l z₂h x (by linarith) (by linarith) h4 hz2h hbox2
        · have hanti3 : AntitoneOn f (Set.Icc z₂h 1) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
              (fun t ht => (hderiv t (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
              (fun t ht => (hderiv t (by linarith [(interior_subset ht).1])
                (interior_subset ht).2).hasDerivWithinAt)
              (fun t ht => by
                have htm := interior_subset ht
                have ht0 : 0 < t := by linarith [htm.1]
                have hqpos := shapeQ_pos ht0 htm.2
                have hRpos := hR_pos t ht0 htm.2
                have hLpos := hL_pos t htm.2
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg3 t htm.1 htm.2))
          exact le_trans hC_1 (hanti3 ⟨by linarith, hx1⟩ ⟨hz2h, le_rfl⟩ hx1)

/-! ### Section 8: Verified Certificates for `n = 6, 7, 8` (`k = 7, 8, 9` Runners) -/

/-- Verified monotonicity certificates for `n = 6, 7, 8` (`k = 7, 8, 9` runners). -/
theorem flagC_pos_six : ∀ r : Fin 5, 0 < flagC 6 r.1 := by
  intro r; fin_cases r <;> norm_num [flagC, flagB]

theorem flagC_ratio_six :
    ∀ r : Fin 5, ∀ _hr : r.1 + 1 < 5, (4 : ℚ) / 3 * flagC 6 r.1 ≤ flagC 6 (r.1 + 1) := by
  intro r hr; fin_cases r <;> first | omega | norm_num [flagC, flagB]

theorem flagC_pos_seven : ∀ r : Fin 6, 0 < flagC 7 r.1 := by
  intro r; fin_cases r <;> norm_num [flagC, flagB]

theorem flagC_ratio_seven :
    ∀ r : Fin 6, ∀ _hr : r.1 + 1 < 6, (4 : ℚ) / 3 * flagC 7 r.1 ≤ flagC 7 (r.1 + 1) := by
  intro r hr; fin_cases r <;> first | omega | norm_num [flagC, flagB]

theorem flagC_pos_eight : ∀ r : Fin 7, 0 < flagC 8 r.1 := by
  intro r; fin_cases r <;> norm_num [flagC, flagB]

theorem flagC_ratio_eight :
    ∀ r : Fin 7, ∀ _hr : r.1 + 1 < 7, (4 : ℚ) / 3 * flagC 8 r.1 ≤ flagC 8 (r.1 + 1) := by
  intro r hr; fin_cases r <;> first | omega | norm_num [flagC, flagB]

/-- Exact rational threshold certificate (`Q = I`, backward-compatible) for `n = 6` (`k = 7`):
`420 * ∏_{p ∈ {41,47,53,59,61,67,71,73,79,83}} p` exceeds the Euclidean flag bound. -/
theorem flag_threshold_six :
    1 ≤ (((420 * 41 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 : ℕ) : ℚ) ^ 2) *
      (((6 : ℚ) * flagK 6) ^ 6) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Exact rational threshold certificate (`Q = I`, backward-compatible) for `n = 7` (`k = 8`):
`840 * ∏_{p ∈ {47,71,79,97,101,103,107,127,131,137,139,149,151,157}} p` exceeds the
Euclidean flag bound. -/
theorem flag_threshold_seven :
    1 ≤ (((840 * 47 * 71 * 79 * 97 * 101 * 103 * 107 * 127 * 131 * 137 * 139 * 149 * 151 * 157 : ℕ) : ℚ) ^ 2) *
      (((7 : ℚ) * flagK 7) ^ 7) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 6` (`k = 7` runners, `H₀ = 101`):**
`(speedProd v : ℚ) ^ 2 * (101 * flagK 6) ^ 6 < 1`. -/
theorem ellipsoid_speed_product_bound_six
    (hprev : ∀ m < 6, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 6 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((101 : ℚ) * flagK 6) ^ 6) < 1 := by
  refine ellipsoid_speed_product_bound (K := 3) (p₁ := 12) (p₂ := 3) (pm := 1)
    (Cm := 116423) (Cp := 77007253800) (H₀ := 101)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev flagC_pos_six flagC_ratio_six hv_pos hprim hce
  · -- Middle factor: `A = 17`, `B = 4`, exact roots `1/5` and `2/3`
    exact mid_bound_of_brackets (A := 17) (B := 4) (r₁l := 1 / 5) (r₁h := 1 / 5)
      (r₂l := 2 / 3) (r₂h := 2 / 3) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 18`, `Ap = 15`, `Bp = 6`, `Cp = 30`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 6) (M := 18) (Ap := 15) (Bp := 6) (Cp := 30)
      (z₁l := 39 / 100) (z₁h := 2 / 5) (z₂l := 3 / 4) (z₂h := 19 / 25)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 100 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 100 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 6 18 15 6 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            -((1296 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
              (107244 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
              (2606013 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
              (686084337 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
              (13214573847 / 25000000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
              (1526475537 / 500000000 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1296 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
          (107244 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
          (2606013 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
          (686084337 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
          (13214573847 / 25000000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
          (1526475537 / 500000000 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 5 : ℝ) := by linarith
        have hb : 0 ≤ (3 / 4 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            (6048 / 625 : ℝ) * ((3 / 4 : ℝ) - x) ^ 5 +
            (299292 / 625 : ℝ) * (x - (2 / 5 : ℝ)) * ((3 / 4 : ℝ) - x) ^ 4 +
            (647073 / 500 : ℝ) * (x - (2 / 5 : ℝ)) ^ 2 * ((3 / 4 : ℝ) - x) ^ 3 +
            (477099 / 400 : ℝ) * (x - (2 / 5 : ℝ)) ^ 3 * ((3 / 4 : ℝ) - x) ^ 2 +
            (118503 / 320 : ℝ) * (x - (2 / 5 : ℝ)) ^ 4 * ((3 / 4 : ℝ) - x) +
            (567 / 256 : ℝ) * (x - (2 / 5 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 25 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            -((16142328 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (116391528 / 390625 : ℝ) * (x - (19 / 25 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (19235376 / 15625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (1225584 / 625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (34488 / 25 : ℝ) * (x - (19 / 25 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (360 : ℝ) * (x - (19 / 25 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16142328 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (116391528 / 390625 : ℝ) * (x - (19 / 25 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (19235376 / 15625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (1225584 / 625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (34488 / 25 : ℝ) * (x - (19 / 25 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (360 : ℝ) * (x - (19 / 25 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **8-Prime Threshold Certificate for `k = 7` (`n = 6` moving):**
only `{41, 47, 53, 59, 61, 67, 71, 73}` (all strict level-1, dropping both `79` and `83`). -/
theorem flag_ellipsoid_threshold_six :
    1 ≤ (((420 * 41 * 47 * 53 * 59 * 61 * 67 * 71 * 73 : ℕ) : ℚ) ^ 2) *
      (((101 : ℚ) * flagK 6) ^ 6) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 7` (`k = 8` runners, `H₀ = 157`):**
`(speedProd v : ℚ) ^ 2 * (157 * flagK 7) ^ 7 < 1`. -/
theorem ellipsoid_speed_product_bound_seven
    (hprev : ∀ m < 7, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 7 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((157 : ℚ) * flagK 7) ^ 7) < 1 := by
  refine ellipsoid_speed_product_bound (K := 5) (p₁ := 27) (p₂ := 4) (pm := 1)
    (Cm := 13554481815) (Cp := 921118332029731733327) (H₀ := 157)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev flagC_pos_seven flagC_ratio_seven hv_pos hprim hce
  · -- Middle factor: `A = 34`, `B = 8`, exact roots `1/5` and `2/3`
    exact mid_bound_of_brackets (A := 34) (B := 8) (r₁l := 1 / 5) (r₁h := 1 / 5)
      (r₂l := 2 / 3) (r₂h := 2 / 3) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 35`, `Ap = 31`, `Bp = 12`, `Cp = 60`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 7) (M := 35) (Ap := 31) (Bp := 12) (Cp := 60)
      (z₁l := 39 / 100) (z₁h := 2 / 5) (z₂l := 7 / 10) (z₂h := 71 / 100)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 100 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 100 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 7 35 31 12 60 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            -((4116 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
              (340599 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
              (8275617 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
              (2182006821 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
              (5350844247 / 3125000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
              (7149891357 / 250000000 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (4116 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
          (340599 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
          (8275617 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
          (2182006821 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
          (5350844247 / 3125000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
          (7149891357 / 250000000 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 5 : ℝ) := by linarith
        have hb : 0 ≤ (7 / 10 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            (6388 / 625 : ℝ) * ((7 / 10 : ℝ) - x) ^ 5 +
            (733358 / 625 : ℝ) * (x - (2 / 5 : ℝ)) * ((7 / 10 : ℝ) - x) ^ 4 +
            (2079001 / 625 : ℝ) * (x - (2 / 5 : ℝ)) ^ 2 * ((7 / 10 : ℝ) - x) ^ 3 +
            (4003349 / 1250 : ℝ) * (x - (2 / 5 : ℝ)) ^ 3 * ((7 / 10 : ℝ) - x) ^ 2 +
            (667919 / 625 : ℝ) * (x - (2 / 5 : ℝ)) ^ 4 * ((7 / 10 : ℝ) - x) +
            (72373 / 2500 : ℝ) * (x - (2 / 5 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (71 / 100 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            -((677961213 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (11957526383 / 12500000 : ℝ) * (x - (71 / 100 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (1128910833 / 250000 : ℝ) * (x - (71 / 100 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (9613599 / 1250 : ℝ) * (x - (71 / 100 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (141222 / 25 : ℝ) * (x - (71 / 100 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (1520 : ℝ) * (x - (71 / 100 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (677961213 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (11957526383 / 12500000 : ℝ) * (x - (71 / 100 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (1128910833 / 250000 : ℝ) * (x - (71 / 100 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (9613599 / 1250 : ℝ) * (x - (71 / 100 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (141222 / 25 : ℝ) * (x - (71 / 100 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (1520 : ℝ) * (x - (71 / 100 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **12-Prime Threshold Certificate for `k = 8` (`n = 7` moving):**
`{47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149}` (all strict level-1,
dropping the two slowest primes `151` and `157`). -/
theorem flag_ellipsoid_threshold_seven :
    1 ≤ (((840 * 47 * 71 * 79 * 97 * 101 * 103 * 107 * 127 * 131 * 137 * 139 * 149 : ℕ) : ℚ) ^ 2) *
      (((157 : ℚ) * flagK 7) ^ 7) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 8` (`k = 9` runners, `H₀ = 228`):**
`(speedProd v : ℚ) ^ 2 * (228 * flagK 8) ^ 8 < 1`. -/
theorem ellipsoid_speed_product_bound_eight
    (hprev : ∀ m < 8, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 8 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((228 : ℚ) * flagK 8) ^ 8) < 1 := by
  refine ellipsoid_speed_product_bound (K := 5) (p₁ := 31) (p₂ := 4) (pm := 1)
    (Cm := 52178495930) (Cp := 39898707439965704629625) (H₀ := 228)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev flagC_pos_eight flagC_ratio_eight hv_pos hprim hce
  · -- Middle factor: `A = 39`, `B = 8`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 39) (B := 8) (r₁l := 5 / 32) (r₁h := 11 / 70)
      (r₂l := 7 / 10) (r₂h := 3 / 4) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (5 / 32 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (5 / 32 : ℝ) ^ 2 := by norm_num
        suffices h : (5 / 32 : ℝ) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (5 / 32 : ℝ) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((8 : ℝ) * ((5 / 32 : ℝ) - x) ^ 2 +
              (101 / 16 : ℝ) * x * ((5 / 32 : ℝ) - x) +
              (11 / 512 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8 : ℝ) * ((5 / 32 : ℝ) - x) ^ 2 +
          (101 / 16 : ℝ) * x * ((5 / 32 : ℝ) - x) + (11 / 512 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 70 : ℝ) := by linarith
        have hb : 0 ≤ (7 / 10 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            (1 / 70 : ℝ) * ((7 / 10 : ℝ) - x) ^ 2 +
            (761 / 35 : ℝ) * (x - (11 / 70 : ℝ)) * ((7 / 10 : ℝ) - x) +
            (11 / 10 : ℝ) * (x - (11 / 70 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (3 / 4 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((7 / 8 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (25 / 2 : ℝ) * (x - (3 / 4 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (3 / 4 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (7 / 8 : ℝ) * ((1 : ℝ) - x) ^ 2 +
          (25 / 2 : ℝ) * (x - (3 / 4 : ℝ)) * ((1 : ℝ) - x) +
          (16 : ℝ) * (x - (3 / 4 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 40`, `Ap = 36`, `Bp = 12`, `Cp = 70`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 8) (M := 40) (Ap := 36) (Bp := 12) (Cp := 70)
      (z₁l := 7 / 25) (z₁h := 2 / 7) (z₂l := 4 / 5) (z₂h := 5 / 6)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (7 / 25 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (7 / 25 : ℝ) ^ 5 := by norm_num
        suffices h : (7 / 25 : ℝ) ^ 5 * pairDerivPoly 8 40 36 12 70 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (7 / 25 : ℝ) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            -((6144 : ℝ) * ((7 / 25 : ℝ) - x) ^ 5 +
              (547584 / 25 : ℝ) * x * ((7 / 25 : ℝ) - x) ^ 4 +
              (18181984 / 625 : ℝ) * x ^ 2 * ((7 / 25 : ℝ) - x) ^ 3 +
              (266961276 / 15625 : ℝ) * x ^ 3 * ((7 / 25 : ℝ) - x) ^ 2 +
              (1480133104 / 390625 : ℝ) * x ^ 4 * ((7 / 25 : ℝ) - x) +
              (69676616 / 1953125 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6144 : ℝ) * ((7 / 25 : ℝ) - x) ^ 5 +
          (547584 / 25 : ℝ) * x * ((7 / 25 : ℝ) - x) ^ 4 +
          (18181984 / 625 : ℝ) * x ^ 2 * ((7 / 25 : ℝ) - x) ^ 3 +
          (266961276 / 15625 : ℝ) * x ^ 3 * ((7 / 25 : ℝ) - x) ^ 2 +
          (1480133104 / 390625 : ℝ) * x ^ 4 * ((7 / 25 : ℝ) - x) +
          (69676616 / 1953125 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 7 : ℝ) := by linarith
        have hb : 0 ≤ (4 / 5 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            (88992 / 2401 : ℝ) * ((4 / 5 : ℝ) - x) ^ 5 +
            (79790976 / 12005 : ℝ) * (x - (2 / 7 : ℝ)) * ((4 / 5 : ℝ) - x) ^ 4 +
            (159050592 / 8575 : ℝ) * (x - (2 / 7 : ℝ)) ^ 2 * ((4 / 5 : ℝ) - x) ^ 3 +
            (106909632 / 6125 : ℝ) * (x - (2 / 7 : ℝ)) ^ 3 * ((4 / 5 : ℝ) - x) ^ 2 +
            (24815232 / 4375 : ℝ) * (x - (2 / 7 : ℝ)) ^ 4 * ((4 / 5 : ℝ) - x) +
            (94464 / 625 : ℝ) * (x - (2 / 7 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (5 / 6 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            -((355351 / 1944 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (861293 / 324 : ℝ) * (x - (5 / 6 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (55019 / 6 : ℝ) * (x - (5 / 6 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (40031 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (26692 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (2248 : ℝ) * (x - (5 / 6 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (355351 / 1944 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (861293 / 324 : ℝ) * (x - (5 / 6 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (55019 / 6 : ℝ) * (x - (5 / 6 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (40031 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (26692 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (2248 : ℝ) * (x - (5 / 6 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

end ShapeFactorBound

end LonelyRunner
