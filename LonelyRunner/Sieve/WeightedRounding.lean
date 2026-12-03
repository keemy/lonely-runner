module

public import Mathlib
public import LonelyRunner.Sieve.Basic
public import LonelyRunner.Sieve.BaseDiv

@[expose] public section

/-!
# Weighted Subspace Rounding (T6), Rational Budget (T7), Babai Rounding, and Flag Bounds

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), porting and integrating the following modules into this
repository's `LonelyRunner.distToInt`, `LonelyRunner.HasLR`, `speedProd`, and `speedGcd` APIs:

* `lean/LRC17/LonelyRunner/Defs.lean`: `dist1`, `IsCounterexample`, `IsPrimitive`, `LRC`, `HypH`,
  bridged cleanly to `LonelyRunner.distToInt` and `LonelyRunner.HasLR`.
* `lean/LRC17/LonelyRunner/Rounding.lean`: abstract inner-product rounding core (`rounding_core`,
  `proj_norm_le`).
* `lean/LRC17/LonelyRunner/ProductBound.lean`: weighted inner product `wInner`/`wNormSq`, Euclidean
  isometry `weightEquiv`, complete T6 leverage-score and coordinate-rounding bounds, and
  product / log-product assembly.
* `lean/LRC17/LonelyRunner/Budget.lean`: exact rational T7 `Budget` decision procedure with
  `Decidable` instances and real equivalence (`Budget.AllOK_iff`).
* `lean/LRC17/LonelyRunner/FlagBound.lean`: `speedWeight`, Cauchy–Schwarz / Lemma R+ margin bounds,
  Theorem G (`theorem_G_T1`, `theorem_G_T1_tSum_gt`, `theorem_G_T3w`), and Lemma X (`X2`)
  parallel-class shape & log-product bounds (`lemma_X2_shape`, `lemma_X2_log_prod_le`).
* `lean/LRC17/LonelyRunner/NearestPlane.lean` §1: Babai nearest-plane rounding
  (`babai_nearest_plane`, `nearest_plane_weighted`) and discharged Theorem G endpoints
  (`theorem_G_T1_of_gs`, `theorem_G_T1_tSum_gt_of_gs`).
-/

namespace LonelyRunner.WeightedRounding

open scoped RealInnerProductSpace BigOperators

/-! ## §0  Bridges to `LonelyRunner.distToInt` and `LonelyRunner.HasLR` -/

section Bridges

/-- Distance from a real number `x` to the nearest integer: `|x - round x|`. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

theorem dist1_eq_distToInt (x : ℝ) : dist1 x = distToInt x := by
  unfold dist1
  exact (distToInt_eq_abs_sub_round x).symm

theorem distToInt_eq_dist1 (x : ℝ) : distToInt x = dist1 x :=
  (dist1_eq_distToInt x).symm

theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + m) = distToInt x :=
  distToInt_add_intCast x m

theorem dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

/-- `dist1 x ≤ |x - z|` for every integer `z`. -/
theorem dist1_le_abs_sub_int (x : ℝ) (z : ℤ) : dist1 x ≤ |x - z| := round_le x z

/-- `dist1 (x + m) = dist1 x` for every integer `m`. -/
theorem dist1_add_int (x : ℝ) (m : ℤ) : dist1 (x + m) = dist1 x := by
  rw [dist1_eq_distToInt, dist1_eq_distToInt, distToInt_add_int]

/-- `dist1 (-x) = dist1 x`. -/
theorem dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  rw [dist1_eq_distToInt, dist1_eq_distToInt, distToInt_neg]

/-- Any real time witness `t : ℝ` for `distToInt (t * v_i)` yields a positive-time `HasLR v`
witness by shifting `t` by `-⌊t⌋ + 1`. -/
theorem hasLR_of_exists_real_time {n : ℕ} {v : Fin n → ℕ}
    (h : ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ distToInt (t * (v i : ℝ))) :
    HasLR v := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t + ((-⌊t⌋ + 1 : ℤ) : ℝ), ?_, fun i => ?_⟩
  · have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    push_cast
    linarith
  · have heq : (v i : ℝ) * (t + ((-⌊t⌋ + 1 : ℤ) : ℝ)) =
        t * (v i : ℝ) + (((v i : ℤ) * (-⌊t⌋ + 1) : ℤ) : ℝ) := by
      rw [mul_comm (v i : ℝ)]
      push_cast
      ring
    rw [heq, distToInt_add_int]
    simpa [Nat.cast_add, Nat.cast_one] using ht i

theorem hasLR_of_exists_dist1 {n : ℕ} {v : Fin n → ℕ}
    (h : ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v i : ℝ))) :
    HasLR v := by
  apply hasLR_of_exists_real_time
  simpa only [dist1_eq_distToInt] using h

theorem hasLR_iff_exists_dist1 {n : ℕ} (v : Fin n → ℕ) :
    HasLR v ↔ ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v i : ℝ)) := by
  constructor
  · rintro ⟨t, _, ht⟩
    refine ⟨t, fun i => ?_⟩
    rw [dist1_eq_distToInt, mul_comm]
    simpa [Nat.cast_add, Nat.cast_one] using ht i
  · exact hasLR_of_exists_dist1

/-- A counterexample to Lonely Runner: positive integer speeds failing `HasLR`. -/
def IsCounterexample {n : ℕ} (v : Fin n → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

/-- Primitive speed tuple: the only common divisor of all coordinates is `1`. -/
def IsPrimitive {n : ℕ} (v : Fin n → ℕ) : Prop :=
  ∀ d : ℕ, (∀ i, d ∣ v i) → d = 1

theorem isPrimitive_iff_speedGcd_eq_one {n : ℕ} (v : Fin n → ℕ) :
    IsPrimitive v ↔ speedGcd v = 1 := by
  constructor
  · intro h
    exact h (speedGcd v) (fun i => speedGcd_dvd v i)
  · intro h d hd
    have hdvd : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hd i
    rw [h] at hdvd
    exact Nat.dvd_one.mp hdvd

theorem baseLcm_dvd_speedProd_of_isCounterexample {n : ℕ} {v : Fin n → ℕ}
    (hv : IsCounterexample v) : baseLcm n ∣ speedProd v :=
  baseLcm_dvd_speedProd_of_not_hasLR hv.2

/-- `LRC m`: every `m` distinct positive integers admit a lonely time with gap `1 / (m + 1)`. -/
def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- Hypothesis `(H_K)`: `LRC m` holds for all `m < K`. -/
def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

end Bridges

/-! ## §1  Abstract Rounding Core (`Rounding.lean`) -/

section RoundingCore

/-- Core of the rounding lemma: for a subspace `L`, vector `e`, and `p ∈ L` with `e - p ⊥ L`,
every `y ∈ L` satisfies `⟨y, e⟩ = ⟨y, p⟩`, `|⟨y, e⟩| ≤ ‖y‖ * ‖p‖`, and `⟨p, e⟩ = ‖p‖ ^ 2`. -/
theorem rounding_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℝ E) (e p y : E) (hp : p ∈ L)
    (hperp : ∀ z ∈ L, inner ℝ z (e - p) = 0) (hy : y ∈ L) :
    inner ℝ y e = inner ℝ y p ∧ |inner ℝ y e| ≤ ‖y‖ * ‖p‖ ∧ inner ℝ p e = ‖p‖ ^ 2 := by
  have h1 : inner ℝ y e = inner ℝ y p := by
    have h := hperp y hy
    rw [inner_sub_right] at h
    linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact abs_real_inner_le_norm y p
  · have h := hperp p hp
    rw [inner_sub_right] at h
    have h2 : inner ℝ p p = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
    linarith

/-- The orthogonal projection does not increase the norm: `‖Π e‖ ≤ ‖e‖`. -/
theorem proj_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℝ E) (e p : E) (hp : p ∈ L) (hperp : ∀ z ∈ L, inner ℝ z (e - p) = 0) :
    ‖p‖ ≤ ‖e‖ := by
  have hpe : inner ℝ p e = ‖p‖ ^ 2 := (rounding_core L e p p hp hperp hp).2.2
  have h3 : ‖p‖ ^ 2 ≤ ‖p‖ * ‖e‖ := by
    rw [← hpe]
    exact real_inner_le_norm p e
  by_contra hlt
  push Not at hlt
  have hp0 : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg e) hlt
  have h4 : ‖p‖ * ‖e‖ < ‖p‖ * ‖p‖ := mul_lt_mul_of_pos_left hlt hp0
  nlinarith [h3, h4]

end RoundingCore

/-! ## §2  Weighted Inner Product, Complete T6, and Product Bounds (`ProductBound.lean`) -/

section WeightedInner

variable {n : ℕ}

/-- Weighted inner product `⟨x, y⟩_q = ∑ k, x k * y k / q k` on `Fin n → ℝ`. -/
noncomputable def wInner (q : Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k / q k

/-- Weighted squared norm `‖x‖_q² = ⟨x, x⟩_q`. -/
noncomputable def wNormSq (q : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  wInner q x x

theorem wInner_comm (q x y : Fin n → ℝ) : wInner q x y = wInner q y x := by
  unfold wInner
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem wInner_add_right (q x y z : Fin n → ℝ) :
    wInner q x (y + z) = wInner q x y + wInner q x z := by
  unfold wInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  ring

theorem wInner_add_left (q x y z : Fin n → ℝ) :
    wInner q (x + y) z = wInner q x z + wInner q y z := by
  rw [wInner_comm q (x + y) z, wInner_add_right, wInner_comm q z x, wInner_comm q z y]

theorem wInner_smul_right (q : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    wInner q x (c • y) = c * wInner q x y := by
  unfold wInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem wInner_sub_left (q x y z : Fin n → ℝ) :
    wInner q (x - y) z = wInner q x z - wInner q y z := by
  unfold wInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem wInner_smul_left (q : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    wInner q (c • x) y = c * wInner q x y := by
  rw [wInner_comm, wInner_smul_right, wInner_comm]

theorem wNormSq_nonneg {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) :
    0 ≤ wNormSq q x := by
  unfold wNormSq wInner
  exact Finset.sum_nonneg fun k _ => div_nonneg (mul_self_nonneg (x k)) (hq k).le

/-- Linear equivalence `Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` defined by
`(Φ x)_k = x_k / √(q_k)`, with inverse `(Φ⁻¹ z)_k = z_k * √(q_k)`. -/
noncomputable def weightEquiv (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) :
    (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k => x k / Real.sqrt (q k))
  invFun z := fun k => z.ofLp k * Real.sqrt (q k)
  map_add' x y := by
    ext k
    simp [add_div]
  map_smul' c x := by
    ext k
    simp [mul_div_assoc]
  left_inv x := by
    ext k
    have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    simp [div_mul_cancel₀ _ hsq]
  right_inv z := by
    ext k
    have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    simp [mul_div_cancel_right₀ _ hsq]

@[simp]
theorem weightEquiv_apply (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) (k : Fin n) :
    (weightEquiv q hq x).ofLp k = x k / Real.sqrt (q k) := rfl

@[simp]
theorem weightEquiv_symm_apply (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (weightEquiv q hq).symm z k = z.ofLp k * Real.sqrt (q k) := rfl

/-- `weightEquiv` turns `wInner q` into the standard Euclidean inner product. -/
theorem wInner_eq_inner (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x y : Fin n → ℝ) :
    wInner q x y = inner ℝ (weightEquiv q hq x) (weightEquiv q hq y) := by
  unfold wInner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [weightEquiv_apply, RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt (q k) * Real.sqrt (q k) = q k := Real.mul_self_sqrt (hq k).le
  calc
    x k * y k / q k = (x k * y k) / (Real.sqrt (q k) * Real.sqrt (q k)) := by rw [hsq]
    _ = y k / Real.sqrt (q k) * (x k / Real.sqrt (q k)) := by ring

/-- `wNormSq q x = ‖weightEquiv q hq x‖²`. -/
theorem wNormSq_eq_norm_sq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) :
    wNormSq q x = ‖weightEquiv q hq x‖ ^ 2 := by
  unfold wNormSq
  rw [wInner_eq_inner q hq x x, real_inner_self_eq_norm_sq]

theorem wNormSq_eq_zero_iff {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) {x : Fin n → ℝ} :
    wNormSq q x = 0 ↔ x = 0 := by
  rw [wNormSq_eq_norm_sq q hq, sq_eq_zero_iff, norm_eq_zero]
  exact (weightEquiv q hq).map_eq_zero_iff

/-- Weighted orthogonal complement `v^⊥` of a vector `v` under `wInner q`. -/
def wOrthogonal (q : Fin n → ℝ) (v : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | wInner q v x = 0}
  add_mem' {x y} hx hy := by
    show wInner q v (x + y) = 0
    rw [wInner_add_right, hx, hy, add_zero]
  zero_mem' := by
    show wInner q v 0 = 0
    unfold wInner
    simp
  smul_mem' c {x} hx := by
    show wInner q v (c • x) = 0
    rw [wInner_smul_right, hx, mul_zero]

/-- Projection of `y` off `v` in the `wInner q` inner product: `y - τ* v` where
`τ* = ⟨y, v⟩_q / ‖v‖_q²` (or `0` when `v = 0`). -/
noncomputable def wProjOff (q : Fin n → ℝ) (v y : Fin n → ℝ) : Fin n → ℝ :=
  y - (wInner q y v / wNormSq q v) • v

/-- `wProjOff q v` packaged as an `ℝ`-linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
noncomputable def wProjOffLinear (q v : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := wProjOff q v
  map_add' x y := by
    unfold wProjOff
    rw [wInner_add_left, add_div, add_smul]
    abel
  map_smul' r x := by
    unfold wProjOff
    rw [wInner_smul_left, mul_div_assoc, mul_smul]
    simp [smul_sub]

@[simp]
theorem wProjOffLinear_apply (q v y : Fin n → ℝ) :
    wProjOffLinear q v y = wProjOff q v y := rfl

theorem wProjOff_self {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v : Fin n → ℝ) :
    wProjOff q v v = 0 := by
  unfold wProjOff
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · have hnv : wNormSq q v ≠ 0 := fun h => hv0 ((wNormSq_eq_zero_iff hq).mp h)
    change v - (wNormSq q v / wNormSq q v) • v = 0
    rw [div_self hnv, one_smul, sub_self]

theorem wProjOff_mem_inf {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v y : Fin n → ℝ} (hv : v ∈ V) (hy : y ∈ V) :
    wProjOff q v y ∈ V ⊓ wOrthogonal q v := by
  refine ⟨V.sub_mem hy (V.smul_mem _ hv), ?_⟩
  show wInner q v (y - (wInner q y v / wNormSq q v) • v) = 0
  rw [wInner_comm, wInner_sub_left, wInner_smul_left]
  by_cases hv0 : v = 0
  · subst hv0
    unfold wInner
    simp
  · have hnv : wNormSq q v ≠ 0 := by
      intro h
      exact hv0 ((wNormSq_eq_zero_iff hq).mp h)
    unfold wNormSq at hnv ⊢
    rw [div_mul_cancel₀ _ hnv, sub_self]

end WeightedInner

section T6Complete

variable {n : ℕ}

/-- Inner product with the `k`-th standard basis vector `e_k` in `EuclideanSpace ℝ (Fin n)`. -/
private theorem inner_single_one (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    inner ℝ z (EuclideanSpace.single k (1 : ℝ)) = z.ofLp k := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem norm_single_one (k : Fin n) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_one]
    simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

/-- Orthogonal projection of `e` onto a subspace `K` of `EuclideanSpace ℝ (Fin n)` satisfies the
hypotheses of `rounding_core`. -/
private theorem starProjection_perp (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ K, inner ℝ z (e - K.starProjection e) = 0 := by
  intro z hz
  have hmem : e - K.starProjection e ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal e
  exact (Submodule.mem_orthogonal K _).mp hmem z hz

/-- Expansion of the orthogonal projection onto a finite-dimensional subspace `K` in an
orthonormal basis of `K`. -/
private theorem starProjection_eq_sum_onb (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    K.starProjection v =
      ∑ j : Fin (Module.finrank ℝ K),
        inner ℝ ((stdOrthonormalBasis ℝ K j : K) : EuclideanSpace ℝ (Fin n)) v •
          ((stdOrthonormalBasis ℝ K j : K) : EuclideanSpace ℝ (Fin n)) := by
  set b := stdOrthonormalBasis ℝ K
  let pv : K := ⟨K.starProjection v, Submodule.starProjection_apply_mem K v⟩
  have hrepr : ∑ j, inner ℝ (b j) pv • b j = pv := b.sum_repr' pv
  have hval := congrArg (Subtype.val : K → EuclideanSpace ℝ (Fin n)) hrepr
  simp only [Submodule.coe_sum, SetLike.val_smul] at hval
  change (pv : EuclideanSpace ℝ (Fin n)) = _
  rw [← hval]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hcore := rounding_core K v (K.starProjection v)
    ((b j : K) : EuclideanSpace ℝ (Fin n)) (Submodule.starProjection_apply_mem K v)
    (starProjection_perp K v) (b j).2
  exact hcore.1.symm

/-- Trace identity for any subspace `K` of `EuclideanSpace ℝ (Fin n)`:
`∑ k, ⟨P_K e_k, e_k⟩ = dim K`. -/
theorem sum_inner_starProjection_single (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ k : Fin n, inner ℝ (K.starProjection (EuclideanSpace.single k (1 : ℝ)))
      (EuclideanSpace.single k (1 : ℝ)) =
      (Module.finrank ℝ K : ℝ) := by
  set b := stdOrthonormalBasis ℝ K
  have hterm : ∀ k : Fin n,
      inner ℝ (K.starProjection (EuclideanSpace.single k (1 : ℝ)))
        (EuclideanSpace.single k (1 : ℝ)) =
      ∑ j : Fin (Module.finrank ℝ K), (((b j : K) : EuclideanSpace ℝ (Fin n)).ofLp k) ^ 2 := by
    intro k
    rw [starProjection_eq_sum_onb K (EuclideanSpace.single k (1 : ℝ))]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, inner_single_one, sq]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hnorm : ∀ j : Fin (Module.finrank ℝ K),
      ∑ k : Fin n, (((b j : K) : EuclideanSpace ℝ (Fin n)).ofLp k) ^ 2 = 1 := by
    intro j
    have h1 : ‖((b j : K) : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 j
    have hsq := EuclideanSpace.norm_sq_eq ((b j : K) : EuclideanSpace ℝ (Fin n))
    rw [h1, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  simp_rw [hnorm]
  simp

/-- Coordinate restriction `x ↦ x|_F` as a linear map `(Fin n → ℝ) →ₗ[ℝ] (F → ℝ)`. -/
def restrictToF (F : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x i := x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate projection onto `F` in `EuclideanSpace ℝ (Fin n)`. -/
private def coordProj (F : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun k => if k ∈ F then z.ofLp k else 0)
  map_add' x y := by
    ext k
    by_cases hk : k ∈ F <;> simp [hk]
  map_smul' c x := by
    ext k
    by_cases hk : k ∈ F <;> simp [hk]

private theorem norm_coordProj_le (F : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    ‖coordProj F z‖ ≤ ‖z‖ := by
  have hsq : ‖coordProj F z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ F
    · simp [coordProj, hk]
    · simp [coordProj, hk, sq_nonneg]
  nlinarith [norm_nonneg (coordProj F z), norm_nonneg z]

private theorem inner_coordProj_single_of_mem {F : Finset (Fin n)} {k : Fin n} (hk : k ∈ F)
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (coordProj F z) (EuclideanSpace.single k (1 : ℝ)) =
      inner ℝ z (EuclideanSpace.single k (1 : ℝ)) := by
  rw [inner_single_one, inner_single_one]
  simp [coordProj, hk]

/-- The image of `L` under `weightEquiv q hq` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def weightedSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  L.map (weightEquiv q hq).toLinearMap

/-- The leverage score `h_k = ⟨P e_k, e_k⟩` of coordinate `k` with respect to subspace `L` and
positive weights `q`, where `P` is the orthogonal projection onto `Φ(L)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leverageScore (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) : ℝ :=
  inner ℝ ((weightedSubspace q hq L).starProjection (EuclideanSpace.single k (1 : ℝ)))
    (EuclideanSpace.single k (1 : ℝ))

/-- Equivalently, `h_k = ‖P e_k‖²`. -/
theorem leverageScore_eq_norm_sq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    leverageScore q hq L k =
      ‖(weightedSubspace q hq L).starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
  unfold leverageScore
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  exact (rounding_core K e (K.starProjection e) (K.starProjection e)
    (Submodule.starProjection_apply_mem K e) (starProjection_perp K e)
    (Submodule.starProjection_apply_mem K e)).2.2

/-- **T6, Claim 1 (Bounds):** `0 ≤ h_k ≤ 1` for every coordinate `k`. -/
theorem leverageScore_bounds (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    0 ≤ leverageScore q hq L k ∧ leverageScore q hq L k ≤ 1 := by
  rw [leverageScore_eq_norm_sq]
  refine ⟨sq_nonneg _, ?_⟩
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  have hle : ‖K.starProjection e‖ ≤ ‖e‖ :=
    proj_norm_le K e (K.starProjection e)
      (Submodule.starProjection_apply_mem K e) (starProjection_perp K e)
  rw [norm_single_one] at hle
  nlinarith [norm_nonneg (K.starProjection e)]

theorem leverageScore_nonneg (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    0 ≤ leverageScore q hq L k :=
  (leverageScore_bounds q hq L k).1

theorem leverageScore_le_one (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    leverageScore q hq L k ≤ 1 :=
  (leverageScore_bounds q hq L k).2

/-- **T6, Claim 2 (Trace identity):** `∑ k, h_k = dim L`. -/
theorem sum_leverageScore (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∑ k : Fin n, leverageScore q hq L k = (Module.finrank ℝ L : ℝ) := by
  unfold leverageScore
  rw [sum_inner_starProjection_single]
  congr 1
  exact LinearEquiv.finrank_map_eq (weightEquiv q hq) L

/-- Finrank of `Φ(L)` projected onto coordinates `F` equals the finrank of `L|_F`. -/
private theorem finrank_coordProj_weightedSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    Module.finrank ℝ ((weightedSubspace q hq L).map (coordProj F)) =
      Module.finrank ℝ (L.map (restrictToF F)) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (coordProj F).comp (weightEquiv q hq).toLinearMap
  have hmap : (weightedSubspace q hq L).map (coordProj F) = L.map f := by
    unfold weightedSubspace
    exact (Submodule.map_comp (weightEquiv q hq).toLinearMap (coordProj F) L).symm
  rw [hmap, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  have hker : LinearMap.ker (f.domRestrict L) = LinearMap.ker ((restrictToF F).domRestrict L) := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, f, LinearMap.comp_apply]
    constructor
    · intro h0
      ext ⟨k, hk⟩
      have hk0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp k) h0
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hk, ↓reduceIte,
        WithLp.ofLp_zero, Pi.zero_apply] at hk0
      change x k / Real.sqrt (q k) = 0 at hk0
      have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
      exact (div_eq_zero_iff.mp hk0).resolve_right hsq
    · intro h0
      ext k
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with hk
      · have hk0 := congrFun h0 ⟨k, hk⟩
        simp only [restrictToF, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk0
        change x k / Real.sqrt (q k) = 0
        rw [hk0, zero_div]
      · rfl
  have hrf := LinearMap.finrank_range_add_finrank_ker (f.domRestrict L)
  have hrg := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict L)
  rw [hker] at hrf
  omega

/-- **T6, Claim 3 (Rank bound on any subset `F`):**
`∑_{k ∈ F} h_k ≤ rank(L|_F)`. -/
theorem sum_leverageScore_subset_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq L k ≤ (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) := by
  set K := weightedSubspace q hq L
  set M := K.map (coordProj F)
  have hpt : ∀ k ∈ F,
      leverageScore q hq L k ≤
        inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
          (EuclideanSpace.single k (1 : ℝ)) := by
    intro k hk
    set e := EuclideanSpace.single k (1 : ℝ)
    set p : EuclideanSpace ℝ (Fin n) := K.starProjection e
    set r : EuclideanSpace ℝ (Fin n) := M.starProjection e
    have hpM : coordProj F p ∈ M :=
      Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem K e)
    have hcoreM := rounding_core M e r (coordProj F p)
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e) hpM
    have hcoreM_r := rounding_core M e r r
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e)
      (Submodule.starProjection_apply_mem M e)
    have hle1 : ‖p‖ ^ 2 ≤ ‖p‖ * ‖r‖ := by
      calc
        ‖p‖ ^ 2 = leverageScore q hq L k := (leverageScore_eq_norm_sq q hq L k).symm
        _ = inner ℝ p e := rfl
        _ = inner ℝ (coordProj F p) e := (inner_coordProj_single_of_mem hk p).symm
        _ = inner ℝ (coordProj F p) r := hcoreM.1
        _ ≤ ‖coordProj F p‖ * ‖r‖ := real_inner_le_norm (coordProj F p) r
        _ ≤ ‖p‖ * ‖r‖ := mul_le_mul_of_nonneg_right (norm_coordProj_le F p) (norm_nonneg r)
    have hpr : ‖p‖ ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      have hp0 : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg r) hlt
      have hmul : ‖p‖ * ‖r‖ < ‖p‖ * ‖p‖ := mul_lt_mul_of_pos_left hlt hp0
      nlinarith [hle1, hmul]
    rw [leverageScore_eq_norm_sq, hcoreM_r.2.2]
    nlinarith [norm_nonneg p, norm_nonneg r]
  have hnonneg : ∀ k : Fin n,
      0 ≤ inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
        (EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    set e := EuclideanSpace.single k (1 : ℝ)
    set r : EuclideanSpace ℝ (Fin n) := M.starProjection e
    have hcore := rounding_core M e r r
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e)
      (Submodule.starProjection_apply_mem M e)
    rw [hcore.2.2]
    exact sq_nonneg _
  calc
    ∑ k ∈ F, leverageScore q hq L k
        ≤ ∑ k ∈ F, inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
            (EuclideanSpace.single k (1 : ℝ)) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ k : Fin n, inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
            (EuclideanSpace.single k (1 : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg hnonneg
    _ = (Module.finrank ℝ M : ℝ) := sum_inner_starProjection_single M
    _ = (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) := by
          exact_mod_cast finrank_coordProj_weightedSubspace q hq L F

/-- **T6, Claim 3 (Corollary for ambient subspace `V ≥ L`):**
`∑_{k ∈ F} h_k ≤ rank(V|_F)`. -/
theorem sum_leverageScore_subset_le_of_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq L k ≤ (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) := by
  refine (sum_leverageScore_subset_le q hq L F).trans ?_
  exact_mod_cast Submodule.finrank_mono (Submodule.map_mono hLV)

/-- **T6, Claim 4 (Coordinate rounding bound):**
For every `y ∈ L` and every coordinate `k : Fin n`,
`|y k| ≤ √(wNormSq q y) * √(q k * h_k)`. -/
theorem coord_rounding_bound (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) (k : Fin n) :
    |y k| ≤ Real.sqrt (wNormSq q y) * Real.sqrt (q k * leverageScore q hq L k) := by
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  set p : EuclideanSpace ℝ (Fin n) := K.starProjection e
  set z : EuclideanSpace ℝ (Fin n) := weightEquiv q hq y
  have hz : z ∈ K := Submodule.mem_map_of_mem hy
  have hcore := rounding_core K e p z (Submodule.starProjection_apply_mem K e)
    (starProjection_perp K e) hz
  have hinner : inner ℝ z e = y k / Real.sqrt (q k) := by
    rw [inner_single_one]
    rfl
  have hsq_pos : 0 < Real.sqrt (q k) := Real.sqrt_pos.mpr (hq k)
  have habs : |y k| / Real.sqrt (q k) ≤ ‖z‖ * ‖p‖ := by
    have h1 := hcore.2.1
    rw [hinner, abs_div, abs_of_pos hsq_pos] at h1
    exact h1
  have hmul : |y k| ≤ ‖z‖ * (Real.sqrt (q k) * ‖p‖) := by
    have h1 := (div_le_iff₀ hsq_pos).mp habs
    linarith
  have hz_eq : ‖z‖ = Real.sqrt (wNormSq q y) := by
    rw [wNormSq_eq_norm_sq q hq y, Real.sqrt_sq (norm_nonneg z)]
  have hp_eq : Real.sqrt (q k) * ‖p‖ = Real.sqrt (q k * leverageScore q hq L k) := by
    rw [leverageScore_eq_norm_sq q hq L k, Real.sqrt_mul (hq k).le, Real.sqrt_sq (norm_nonneg p)]
  rw [hz_eq, hp_eq] at hmul
  exact hmul

/-- **T6, Claim 4 (Instantiation on `V ∩ v^⊥`):**
For `y, v ∈ V`, the projected residual `y' = y - τ* v ∈ V ∩ v^⊥` satisfies the coordinate rounding
bound with leverage scores of `L = V ⊓ wOrthogonal q v`. -/
theorem coord_rounding_bound_projOff (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v y : Fin n → ℝ} (hv : v ∈ V) (hy : y ∈ V) (k : Fin n) :
    |wProjOff q v y k| ≤
      Real.sqrt (wNormSq q (wProjOff q v y)) *
        Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q v) k) :=
  coord_rounding_bound q hq (V ⊓ wOrthogonal q v) (wProjOff_mem_inf hq V hv hy) k

end T6Complete

section ProductBoundAssembly

/-- `log (∏ i, (v i : ℝ)) = ∑ i, log (v i : ℝ)` for positive natural coordinates. -/
theorem log_prod_eq_sum_log {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) :
    Real.log (∏ i : Fin K, (v i : ℝ)) = ∑ i : Fin K, Real.log (v i : ℝ) :=
  Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'

/-- Direct exponential bridge: if `∏ v_i < exp B`, then `log (∏ v_i) < B`. -/
theorem log_prod_lt_of_prod_lt_exp {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (B : ℝ)
    (hprod : ∏ i : Fin K, (v i : ℝ) < Real.exp B) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B := by
  have hpos : 0 < ∏ i : Fin K, (v i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast hv i
  exact (Real.log_lt_iff_lt_exp hpos).mpr hprod

/-- Coordinatewise log-product bridge: if `v_i ≤ M_i` for all `i` and `∑ log M_i < B`, then
`log (∏ v_i) < B`. -/
theorem log_prod_lt_of_coord_le {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (M : Fin K → ℝ) (hM : ∀ i, (v i : ℝ) ≤ M i) (B : ℝ)
    (hsum : ∑ i : Fin K, Real.log (M i) < B) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B := by
  rw [log_prod_eq_sum_log v hv]
  have hle : ∑ i : Fin K, Real.log (v i : ℝ) ≤ ∑ i : Fin K, Real.log (M i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Real.log_le_log (by exact_mod_cast hv i) (hM i)
  exact lt_of_le_of_lt hle hsum

/-- Elementary unweighted AM-GM on any nonempty `Finset`:
`∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card` for `f ≥ 0`. -/
theorem prod_le_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹) f
    hw_nonneg hw_sum hf
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hpow := pow_le_pow_left₀ hprod_nonneg hamgm s.card
  have hlhs : (∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi), inv_mul_cancel₀ hcard_ne, Real.rpow_one]
  have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- **T6 Leverage AM-GM (global):**
For `0 < n`, `∏ k, h_k ≤ (dim L / n)^n`. -/
theorem prod_leverageScore_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∏ k : Fin n, leverageScore q hq L k ≤ ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hn⟩⟩
  have h := prod_le_avg_pow (Finset.univ : Finset (Fin n)) hs (leverageScore q hq L)
    (fun k _ => leverageScore_nonneg q hq L k)
  rw [sum_leverageScore q hq L, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **T6 Leverage AM-GM (subset / flag version):**
For any nonempty `F : Finset (Fin n)`,
`∏ k ∈ F, h_k ≤ (rank(L|_F) / |F|)^|F|`. -/
theorem prod_leverageScore_subset_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) (hF : F.Nonempty) :
    ∏ k ∈ F, leverageScore q hq L k ≤
      ((Module.finrank ℝ (L.map (restrictToF F)) : ℝ) / (F.card : ℝ)) ^ F.card := by
  have h := prod_le_avg_pow F hF (leverageScore q hq L)
    (fun k _ => leverageScore_nonneg q hq L k)
  have hsum := sum_leverageScore_subset_le q hq L F
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have havg_nonneg : 0 ≤ (∑ k ∈ F, leverageScore q hq L k) / (F.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq L k) hcard_pos.le
  have havg_le : (∑ k ∈ F, leverageScore q hq L k) / (F.card : ℝ) ≤
      (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) / (F.card : ℝ) :=
    div_le_div_of_nonneg_right hsum hcard_pos.le
  exact h.trans (pow_le_pow_left₀ havg_nonneg havg_le F.card)

/-- **Weighted leverage AM-GM:**
`∏ k, (q_k * h_k) ≤ (∏ k, q_k) * (dim L / n)^n`. -/
theorem prod_weighted_leverageScore_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∏ k : Fin n, (q k * leverageScore q hq L k) ≤
      (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_leverageScore_le hn q hq L)
    (Finset.prod_nonneg fun k _ => (hq k).le)

/-- **T6 Coordinate Product Bound (squared form):**
For `0 < n` and `y ∈ L`,
`(∏ k, |y k|)² ≤ (wNormSq q y)^n * (∏ k, q_k) * (dim L / n)^n`. -/
theorem prod_abs_coord_sq_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) :
    (∏ k : Fin n, |y k|) ^ 2 ≤
      (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  have hcoord : ∀ k : Fin n, |y k| ^ 2 ≤ wNormSq q y * (q k * leverageScore q hq L k) := by
    intro k
    have h1 := coord_rounding_bound q hq L hy k
    have h2 := pow_le_pow_left₀ (abs_nonneg (y k)) h1 2
    rw [mul_pow, Real.sq_sqrt (wNormSq_nonneg hq y),
      Real.sq_sqrt (mul_nonneg (hq k).le (leverageScore_nonneg q hq L k))] at h2
    exact h2
  calc
    (∏ k : Fin n, |y k|) ^ 2 = ∏ k : Fin n, |y k| ^ 2 := by rw [← Finset.prod_pow]
    _ ≤ ∏ k : Fin n, (wNormSq q y * (q k * leverageScore q hq L k)) := by
          gcongr with k _
          exact hcoord k
    _ = (wNormSq q y) ^ n * ∏ k : Fin n, (q k * leverageScore q hq L k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (wNormSq q y) ^ n * ((∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_left (prod_weighted_leverageScore_le hn q hq L)
            (pow_nonneg (wNormSq_nonneg hq y) n)
    _ = (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
          ring

/-- **T6 Coordinate Product Bound:**
For `0 < n` and `y ∈ L`,
`∏ k, |y k| ≤ √((wNormSq q y)^n * (∏ k, q_k) * (dim L / n)^n)`. -/
theorem prod_abs_coord_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) :
    ∏ k : Fin n, |y k| ≤
      Real.sqrt ((wNormSq q y) ^ n * (∏ k : Fin n, q k) *
        ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n) := by
  have hnonneg : 0 ≤ ∏ k : Fin n, |y k| := Finset.prod_nonneg fun k _ => abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (prod_abs_coord_sq_le hn q hq L hy)

/-- **T6 Log-Product Bound:**
If `y ∈ L` has coordinate lower bounds `0 < c k ≤ |y k|` for all `k` (with `0 < n`, `y ≠ 0`,
and `0 < dim L`), then
`log (∏ k, c k) ≤ (n / 2) * log (wNormSq q y) + (1 / 2) * ∑ k, log (q k) + (n / 2) * log (dim L / n)`. -/
theorem log_prod_le_of_rounding {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L)
    (c : Fin n → ℝ) (hc_pos : ∀ k, 0 < c k) (hc_le : ∀ k, c k ≤ |y k|) :
    Real.log (∏ k : Fin n, c k) ≤
      (n : ℝ) / 2 * Real.log (wNormSq q y) +
        (1 / 2 : ℝ) * ∑ k : Fin n, Real.log (q k) +
        (n : ℝ) / 2 * Real.log ((Module.finrank ℝ L : ℝ) / (n : ℝ)) := by
  have hprod_c_pos : 0 < ∏ k : Fin n, c k := Finset.prod_pos fun k _ => hc_pos k
  have hprod_le : ∏ k : Fin n, c k ≤ ∏ k : Fin n, |y k| := by
    gcongr with k _
    · intro k _
      exact (hc_pos k).le
    · exact hc_le k
  have hsq : (∏ k : Fin n, c k) ^ 2 ≤
      (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n :=
    (pow_le_pow_left₀ hprod_c_pos.le hprod_le 2).trans (prod_abs_coord_sq_le hn q hq L hy)
  have hsq_pos : 0 < (∏ k : Fin n, c k) ^ 2 := pow_pos hprod_c_pos 2
  have hq_prod_pos : 0 < ∏ k : Fin n, q k := Finset.prod_pos fun k _ => hq k
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := hc_le ⟨0, hn⟩
    rw [hy0, Pi.zero_apply, abs_zero] at h0
    linarith [hc_pos ⟨0, hn⟩]
  have hw_pos : 0 < wNormSq q y :=
    lt_of_le_of_ne (wNormSq_nonneg hq y) (fun h => hy_ne ((wNormSq_eq_zero_iff hq).mp h.symm))
  have hdim_pos : 0 < Module.finrank ℝ L := by
    have : Nontrivial L := ⟨⟨⟨y, hy⟩, 0, fun h => hy_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hratio_pos : 0 < (Module.finrank ℝ L : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hdim_pos) (Nat.cast_pos.mpr hn)
  have hlog := Real.log_le_log hsq_pos hsq
  rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hw_pos n) hq_prod_pos).ne'
      (pow_pos hratio_pos n).ne',
    Real.log_mul (pow_pos hw_pos n).ne' hq_prod_pos.ne',
    Real.log_pow, Real.log_pow,
    Real.log_prod fun k _ => (hq k).ne'] at hlog
  push_cast at hlog
  linarith

end ProductBoundAssembly

/-! ## §3  Rational T7 Budget (`Budget.lean`) -/

namespace Budget

/-- `a + 2 R √c ≤ ρ ↔ a ≤ ρ ∧ 4 R² c ≤ (ρ - a)²` for `R, c ≥ 0`. -/
theorem sqrt_budget_iff (a R c ρ : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) :
    a + 2 * R * Real.sqrt c ≤ ρ ↔ (a ≤ ρ ∧ 4 * R ^ 2 * c ≤ (ρ - a) ^ 2) := by
  have hs : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hX : 0 ≤ 2 * R * Real.sqrt c := mul_nonneg (mul_nonneg (by norm_num) hR) hs
  have e : (2 * R * Real.sqrt c) ^ 2 = 4 * R ^ 2 * c := by
    calc (2 * R * Real.sqrt c) ^ 2 = 4 * R ^ 2 * (Real.sqrt c ^ 2) := by ring
      _ = 4 * R ^ 2 * c := by rw [hsq]
  constructor
  · intro h
    have h3 : 0 ≤ (ρ - a - 2 * R * Real.sqrt c) * (ρ - a + 2 * R * Real.sqrt c) :=
      mul_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    nlinarith [h3, e]
  · rintro ⟨h1, h2⟩
    by_contra hlt
    push Not at hlt
    have h3 : 0 < (2 * R * Real.sqrt c - (ρ - a)) * (2 * R * Real.sqrt c + (ρ - a)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h3, e]

/-- `√2 · R ≤ b ↔ 2 R² ≤ b²` for `R, b ≥ 0`. -/
theorem sqrt2_iff (R b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b) :
    Real.sqrt 2 * R ≤ b ↔ 2 * R ^ 2 ≤ b ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
    calc (Real.sqrt 2 * R) ^ 2 = Real.sqrt 2 ^ 2 * R ^ 2 := by ring
      _ = 2 * R ^ 2 := by rw [h2]
  have hx : 0 ≤ Real.sqrt 2 * R := mul_nonneg hs hR
  constructor
  · intro h
    have h3 : 0 ≤ (b - Real.sqrt 2 * R) * (b + Real.sqrt 2 * R) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h3, e]
  · intro h
    by_contra hlt
    push Not at hlt
    have h3 : 0 < (Real.sqrt 2 * R - b) * (Real.sqrt 2 * R + b) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h3, e]

/-- "Within budget at level `j`" for a flat of size `k` and rank `ρ`, with `m = min ρ j`. -/
def WithinBudget (g R : ℝ) (k ρ m : ℕ) : Prop :=
  2 * g * (k : ℝ) + 2 * R * Real.sqrt (2 * (k : ℝ) * (m : ℝ)) ≤ (ρ : ℝ)

/-- The same condition after isolating the square root and squaring; exact rationals. -/
def withinQ (g R : ℚ) (k ρ m : ℕ) : Prop :=
  2 * g * (k : ℚ) ≤ (ρ : ℚ) ∧ 8 * R ^ 2 * (k : ℚ) * (m : ℚ) ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2

instance (g R : ℚ) (k ρ m : ℕ) : Decidable (withinQ g R k ρ m) := by
  unfold withinQ; infer_instance

/-- Correctness of the rational test for one flat. -/
theorem withinQ_iff (g R : ℚ) (hR : 0 ≤ R) (k ρ m : ℕ) :
    withinQ g R k ρ m ↔ WithinBudget (g : ℝ) (R : ℝ) k ρ m := by
  unfold withinQ WithinBudget
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hc : (0 : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by positivity
  rw [sqrt_budget_iff _ _ _ _ hR' hc]
  have e1 : (2 * g * (k : ℚ) ≤ (ρ : ℚ)) ↔ (2 * (g : ℝ) * (k : ℝ) ≤ (ρ : ℝ)) := by
    constructor <;> intro h <;> exact_mod_cast h
  have e3 : 4 * (R : ℝ) ^ 2 * (2 * (k : ℝ) * (m : ℝ)) = 8 * (R : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) := by
    ring
  have e2 : (8 * R ^ 2 * (k : ℚ) * (m : ℚ) ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2) ↔
      (4 * (R : ℝ) ^ 2 * (2 * (k : ℝ) * (m : ℝ)) ≤ ((ρ : ℝ) - 2 * (g : ℝ) * (k : ℝ)) ^ 2) := by
    rw [e3]
    constructor <;> intro h <;> exact_mod_cast h
  rw [e1, e2]

/-- `g = 1/(n+1)`. -/
def gq (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

/-- The denominator of `δ`: `n + 1 - j - σ` with `σ = a/8`. -/
def den (n j a : ℕ) : ℚ := (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / 8

/-- `δ = 1/(n+1-j-σ)`. -/
def deltaq (n j a : ℕ) : ℚ := 1 / den n j a

/-- `R_δ = δ - g`. -/
def Rq (n j a : ℕ) : ℚ := deltaq n j a - gq n

/-- The budget test for `(n, j, s)` at `σ = a/8`, for flats of rank `≥ ρmin`. -/
def AllOK (ρmin n j s a : ℕ) : Prop :=
  2 < den n j a ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinQ (gq n) (Rq n j a) k ρ (min ρ j)) ∧
  withinQ (gq n) (Rq n j a) (n - s) (j - s + 1) (min (j - s + 1) j) ∧
  (1 ≤ s → 2 * Rq n j a ^ 2 ≤ (1 / 2 - gq n) ^ 2)

instance (ρmin n j s a : ℕ) : Decidable (AllOK ρmin n j s a) := by
  unfold AllOK; infer_instance

/-- `R_δ ≥ 0` (i.e. `δ ≥ g`) as soon as `δ` is defined and `< 1/2`. -/
theorem Rq_nonneg {n j a : ℕ} (h : 2 < den n j a) : 0 ≤ Rq n j a := by
  unfold Rq deltaq gq
  have hpos : (0 : ℚ) < den n j a := by linarith
  have hle : den n j a ≤ (n : ℚ) + 1 := by
    unfold den
    have h1 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have h2 : (0 : ℚ) ≤ (a : ℚ) / 8 := by positivity
    linarith
  have h3 := one_div_le_one_div_of_le hpos hle
  linarith

theorem half_sub_gq_nonneg {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) ≤ 1 / 2 - ((gq n : ℚ) : ℝ) := by
  have h : gq n ≤ 1 / 2 := by
    unfold gq
    apply one_div_le_one_div_of_le (by norm_num)
    have h1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h' : ((gq n : ℚ) : ℝ) ≤ 1 / 2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h
  linarith

/-- **Correctness of the decision procedure (T7).** `AllOK` holds exactly when `δ < 1/2` and all
the real inequalities (with square roots) of the budget test hold. -/
theorem AllOK_iff (ρmin n j s a : ℕ) (hn : 1 ≤ n) :
    AllOK ρmin n j s a ↔
      (2 < den n j a ∧
       (∀ ρ k : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 → 1 ≤ k → k ≤ n - j - 2 + ρ →
          WithinBudget ((gq n : ℚ) : ℝ) ((Rq n j a : ℚ) : ℝ) k ρ (min ρ j)) ∧
       WithinBudget ((gq n : ℚ) : ℝ) ((Rq n j a : ℚ) : ℝ) (n - s) (j - s + 1)
          (min (j - s + 1) j) ∧
       (1 ≤ s → Real.sqrt 2 * ((Rq n j a : ℚ) : ℝ) ≤ 1 / 2 - ((gq n : ℚ) : ℝ))) := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hR := Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨h0, ?_, (withinQ_iff _ _ hR _ _ _).mp h2, ?_⟩
    · intro ρ k hρ1 hρ2 hk1 hk2
      exact (withinQ_iff _ _ hR _ _ _).mp
        (h1 ρ (Finset.mem_Icc.mpr ⟨hρ1, hρ2⟩) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
    · intro hs
      rw [sqrt2_iff _ _ hR' (half_sub_gq_nonneg hn)]
      have h4 := h3 hs
      simpa using (Rat.cast_le (K := ℝ)).mpr h4
  · rintro ⟨h0, h1, h2, h3⟩
    have hR := Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨h0, ?_, (withinQ_iff _ _ hR _ _ _).mpr h2, ?_⟩
    · intro ρ hρ k hk
      rw [Finset.mem_Icc] at hρ hk
      exact (withinQ_iff _ _ hR _ _ _).mpr (h1 ρ k hρ.1 hρ.2 hk.1 hk.2)
    · intro hs
      have h4 := (sqrt2_iff _ _ hR' (half_sub_gq_nonneg hn)).mp (h3 hs)
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using h4)

end Budget

/-! ## §4  Flag-Level Bounds (`FlagBound.lean`) -/

section FlagBound

/-! ### 4.1  Speed-weight properties (`speedWeight`) -/

/-- The speed-adapted metric weight `q(u) = 1 + 2u - u²` for normalized speed `u ∈ (0, 1]`. -/
def speedWeight (u : ℝ) : ℝ := 1 + 2 * u - u ^ 2

/-- On `[0, 1]`, `1 ≤ speedWeight u`. -/
theorem one_le_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ speedWeight u := by
  unfold speedWeight
  nlinarith

/-- On `[0, 1]`, `0 < speedWeight u`. -/
theorem speedWeight_pos_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_of_lt_of_le zero_lt_one (one_le_speedWeight hu0 hu1)

/-- For `0 < u ≤ 1`, `1 < speedWeight u ∧ speedWeight u ≤ 2`. -/
theorem speedWeight_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 < speedWeight u ∧ speedWeight u ≤ 2 := by
  unfold speedWeight
  refine ⟨?_, ?_⟩
  · have h : 0 < u * (2 - u) := mul_pos hu0 (by linarith)
    nlinarith
  · have h : 0 ≤ (1 - u) ^ 2 := sq_nonneg (1 - u)
    nlinarith

theorem one_lt_speedWeight {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 < speedWeight u :=
  (speedWeight_bounds hu0 hu1).1

theorem speedWeight_le_two {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    speedWeight u ≤ 2 :=
  (speedWeight_bounds hu0 hu1).2

theorem speedWeight_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_trans zero_lt_one (one_lt_speedWeight hu0 hu1)

/-- Key rational inequality for Lemma X(X2): for `0 ≤ u ≤ 1`, `u² / (1 + 2u - u²) ≤ 1 / 2`,
since `1 + 2u - u² - 2u² = (1 - u)(1 + 3u) ≥ 0`. -/
theorem sq_div_speedWeight_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / speedWeight u ≤ 1 / 2 := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  rw [div_le_iff₀ hq_pos]
  unfold speedWeight
  have hfac : 0 ≤ (1 - u) * (1 + 3 * u) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Since `0 < speedWeight u ≤ 2` on `[0, 1]`, `u² ≤ 2 * (u² / speedWeight u)`. -/
theorem sq_le_two_mul_sq_div_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 ≤ 2 * (u ^ 2 / speedWeight u) := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  have hq_le : speedWeight u ≤ 2 := by
    unfold speedWeight
    nlinarith [sq_nonneg (1 - u)]
  rw [← mul_div_assoc, le_div_iff₀ hq_pos]
  nlinarith [sq_nonneg u, hq_le]

/-! ### 4.2  Cauchy–Schwarz + Lemma R+ margin bound -/

/-- Elementary Cauchy–Schwarz inequality for `1` and `a` on any `Finset`:
`(∑ i ∈ F, a i)² ≤ |F| * ∑ i ∈ F, (a i)²`, proved via `∑_{i,j ∈ F} (a_i - a_j)² ≥ 0`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (F : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ F, a i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ F, ∑ j ∈ F, (a i - a j) ^ 2 =
        2 * ((F.card : ℝ) * (∑ i ∈ F, a i ^ 2) - (∑ i ∈ F, a i) ^ 2) := by
    have hinner : ∀ i : ι,
        ∑ j ∈ F, (a i - a j) ^ 2 =
          (F.card : ℝ) * a i ^ 2 - 2 * a i * (∑ j ∈ F, a j) + ∑ j ∈ F, a j ^ 2 := by
      intro i
      have h1 : ∀ j : ι, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 := fun j => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmul : ∑ x ∈ F, 2 * a x * (∑ j ∈ F, a j) = 2 * (∑ i ∈ F, a i) ^ 2 := by
      rw [← Finset.sum_mul]
      have h2 : ∑ x ∈ F, 2 * a x = 2 * ∑ x ∈ F, a x := (Finset.mul_sum F a 2).symm
      rw [h2]
      ring
    rw [hmul]
    ring
  linarith

/-- Subset weighted leverage sum bound: for `0 < q_k ≤ 2`, `L ≤ V`, `finrank L ≤ j`, and
`rank(V|_F) ≤ ρ`, `∑_{k ∈ F} q_k * h_k ≤ 2 * min ρ j`. -/
theorem sum_cost_subset_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    ∑ k ∈ F, q k * leverageScore q hq L k ≤ 2 * (min ρ j : ℝ) := by
  have h1 : ∑ k ∈ F, q k * leverageScore q hq L k ≤ 2 * ∑ k ∈ F, leverageScore q hq L k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (hq2 k) (leverageScore_nonneg q hq L k)
  have hsub_ρ : ∑ k ∈ F, leverageScore q hq L k ≤ (ρ : ℝ) := by
    refine (sum_leverageScore_subset_le_of_le q hq hLV F).trans ?_
    exact_mod_cast hF
  have hsub_j : ∑ k ∈ F, leverageScore q hq L k ≤ (j : ℝ) := by
    calc
      ∑ k ∈ F, leverageScore q hq L k
          ≤ ∑ k : Fin n, leverageScore q hq L k :=
            Finset.sum_le_univ_sum_of_nonneg fun k => leverageScore_nonneg q hq L k
      _ = (Module.finrank ℝ L : ℝ) := sum_leverageScore q hq L
      _ ≤ (j : ℝ) := by exact_mod_cast hL
  have hmin : ∑ k ∈ F, leverageScore q hq L k ≤ (min ρ j : ℝ) :=
    le_min hsub_ρ hsub_j
  linarith

/-- **Cauchy–Schwarz + Lemma R+ square-root cost bound:**
`∑_{k ∈ F} √(q_k * h_k) ≤ √(2 * |F| * min ρ j)`. -/
theorem sum_sqrt_cost_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) ≤
      Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ)) := by
  have hc_nonneg : ∀ k : Fin n, 0 ≤ q k * leverageScore q hq L k :=
    fun k => mul_nonneg (hq k).le (leverageScore_nonneg q hq L k)
  have hcs := sq_sum_le_card_mul_sum_sq F (fun k => Real.sqrt (q k * leverageScore q hq L k))
  have hsq_eq :
      ∑ k ∈ F, (Real.sqrt (q k * leverageScore q hq L k)) ^ 2 =
        ∑ k ∈ F, q k * leverageScore q hq L k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hc_nonneg k)
  rw [hsq_eq] at hcs
  have hcost := sum_cost_subset_le q hq hq2 hLV hL F hF
  have hsq_le :
      (∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k)) ^ 2 ≤
        2 * (F.card : ℝ) * (min ρ j : ℝ) := by
    have hmul : (F.card : ℝ) * ∑ k ∈ F, q k * leverageScore q hq L k ≤
        (F.card : ℝ) * (2 * (min ρ j : ℝ)) :=
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg F.card)
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Independence-polytope margin bound (connecting `leverageScore` to `Budget.WithinBudget`):**
If `Budget.WithinBudget g R_δ F.card ρ (min ρ j)` holds (with `0 ≤ R_δ`), then the margin vector
`m_k = 2g + 2 R_δ √(q_k * h_k)` satisfies `∑_{k ∈ F} m_k ≤ ρ`. -/
theorem margin_sum_le_of_withinBudget {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    {g R_δ : ℝ} (hR : 0 ≤ R_δ)
    (hbud : Budget.WithinBudget g R_δ F.card ρ (min ρ j)) :
    ∑ k ∈ F, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) ≤ (ρ : ℝ) := by
  unfold Budget.WithinBudget at hbud
  rw [Nat.cast_min] at hbud
  have hsqrt := sum_sqrt_cost_le q hq hq2 hLV hL F hF
  have hsum_eq :
      ∑ k ∈ F, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) =
        2 * g * (F.card : ℝ) +
          2 * R_δ * ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hmul :
      2 * R_δ * ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) ≤
        2 * R_δ * Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt (by linarith)
  linarith

/-- Full Theorem G(T1) margin vector on `Fin n`: `1` on the coloop set `S`, and
`2g + 2 R_δ √(q_k * h_k)` off `S`. -/
noncomputable def flagMargin {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) (g R_δ : ℝ) (k : Fin n) : ℝ :=
  if k ∈ S then 1 else 2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)

theorem flagMargin_nonneg {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n))
    {g R_δ : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R_δ) (k : Fin n) :
    0 ≤ flagMargin q hq L S g R_δ k := by
  unfold flagMargin
  split_ifs
  · norm_num
  · positivity

/-- For any subset `E : Finset (Fin n)`, splitting `E` into `E ∩ S` (coloops) and `E \ S` shows
that `∑_{k ∈ E} flagMargin k ≤ |E ∩ S| + ρ` whenever `E \ S` has rank `≤ ρ` and satisfies
`WithinBudget`. -/
theorem margin_with_coloops_sum_le {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (S E : Finset (Fin n))
    (hES : Module.finrank ℝ (V.map (restrictToF (E \ S))) ≤ ρ)
    {g R_δ : ℝ} (hR : 0 ≤ R_δ)
    (hbud : Budget.WithinBudget g R_δ (E \ S).card ρ (min ρ j)) :
    ∑ k ∈ E, flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := by
  have hsplit :
      ∑ k ∈ E, flagMargin q hq L S g R_δ k =
        (∑ k ∈ E ∩ S, flagMargin q hq L S g R_δ k) +
          ∑ k ∈ E \ S, flagMargin q hq L S g R_δ k := by
    have hcov : (E ∩ S) ∪ (E \ S) = E := by
      ext k
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (E ∩ S) (E \ S) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2
    rw [← Finset.sum_union hdisj, hcov]
  have hon : ∑ k ∈ E ∩ S, flagMargin q hq L S g R_δ k = ((E ∩ S).card : ℝ) := by
    have hcongr : ∀ k ∈ E ∩ S, flagMargin q hq L S g R_δ k = 1 := by
      intro k hk
      unfold flagMargin
      simp [(Finset.mem_inter.mp hk).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hoff_eq :
      ∑ k ∈ E \ S, flagMargin q hq L S g R_δ k =
        ∑ k ∈ E \ S, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold flagMargin
    simp [(Finset.mem_sdiff.mp hk).2]
  have hoff := margin_sum_le_of_withinBudget q hq hq2 hLV hL (E \ S) hES hR hbud
  rw [hsplit, hon, hoff_eq, Nat.cast_add]
  linarith

/-! ### 4.3  Rounding-to-witness step of Theorem G -/

/-- `dist1 (x - z) = dist1 x` for every integer `z`. -/
theorem dist1_sub_int (x : ℝ) (z : ℤ) : dist1 (x - z) = dist1 x := by
  have h : x - (z : ℝ) = x + ((-z : ℤ) : ℝ) := by push_cast; ring
  rw [h, dist1_add_int]

/-- Triangle inequality for `dist1`: `dist1 a - |a - b| ≤ dist1 b`. -/
theorem dist1_sub_le (a b : ℝ) : dist1 a - |a - b| ≤ dist1 b := by
  have h1 : dist1 a ≤ |a - (round b : ℝ)| := dist1_le_abs_sub_int a (round b)
  have h2 : |a - (round b : ℝ)| ≤ |a - b| + |b - (round b : ℝ)| := by
    have heq : a - (round b : ℝ) = (a - b) + (b - (round b : ℝ)) := by ring
    rw [heq]
    exact abs_add_le (a - b) (b - (round b : ℝ))
  unfold dist1 at h1 ⊢
  linarith

/-- Equivalent additive form of the `dist1` triangle inequality. -/
theorem dist1_le_add_abs_sub (a b : ℝ) : dist1 a ≤ dist1 b + |a - b| := by
  linarith [dist1_sub_le a b]

/-- Pointwise rounding-to-witness core of **Theorem G (T1)**: given a single torus point `θ ∈ V`
and an integer vector `z : Fin n → ℤ` with `θ - z ∈ V` and residual norm `≤ R²` (`0 ≤ R ≤ R_δ`),
the projection time `τ*` produces a Lonely Runner witness for `v`, contradicting `IsCounterexample v`. -/
theorem theorem_G_T1_at_point {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (θ : Fin n → ℝ)
    (hθ_off : ∀ k ∉ S,
      1 / ((n : ℝ) + 1) +
        R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
          dist1 (θ k))
    (hθ_on : ∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (z : Fin n → ℤ)
    (hyV : (θ - fun k => (z k : ℝ)) ∈ V)
    (hnorm : wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set y : Fin n → ℝ := θ - fun k => (z k : ℝ)
  set L : Submodule ℝ (Fin n → ℝ) := V ⊓ wOrthogonal q vR
  set τ : ℝ := wInner q y vR / wNormSq q vR
  set g : ℝ := 1 / ((n : ℝ) + 1)
  have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
  have hsqrt_norm : Real.sqrt (wNormSq q (wProjOff q vR y)) ≤ R_δ := by
    calc
      Real.sqrt (wNormSq q (wProjOff q vR y))
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = R := Real.sqrt_sq hR0
      _ ≤ R_δ := hRR
  apply hv.2
  apply hasLR_of_exists_real_time
  refine ⟨τ, fun k => ?_⟩
  rw [← dist1_eq_distToInt]
  have hproj_k : wProjOff q vR y k = y k - τ * vR k := rfl
  have hcoord := coord_rounding_bound_projOff q hq V hvV hyV k
  rw [hproj_k] at hcoord
  have herr : |y k - τ * vR k| ≤ R_δ * Real.sqrt (q k * leverageScore q hq L k) :=
    hcoord.trans (mul_le_mul_of_nonneg_right hsqrt_norm (Real.sqrt_nonneg _))
  have hdist_y : dist1 (y k) = dist1 (θ k) := dist1_sub_int (θ k) (z k)
  have htri : dist1 (θ k) - |y k - τ * vR k| ≤ dist1 (τ * vR k) := by
    rw [← hdist_y]
    exact dist1_sub_le (y k) (τ * vR k)
  by_cases hk : k ∈ S
  · have hSne : S.Nonempty := ⟨k, hk⟩
    have hS_bound := hS hSne
    have hqh_le_two : q k * leverageScore q hq L k ≤ 2 := by
      calc
        q k * leverageScore q hq L k
            ≤ q k * 1 := mul_le_mul_of_nonneg_left (leverageScore_le_one q hq L k) (hq k).le
        _ = q k := mul_one _
        _ ≤ 2 := hq2 k
    have hsqrt_le : Real.sqrt (q k * leverageScore q hq L k) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hqh_le_two
    have herr_S : |y k - τ * vR k| ≤ 1 / 2 - g := by
      calc
        |y k - τ * vR k|
            ≤ R_δ * Real.sqrt (q k * leverageScore q hq L k) := herr
        _ ≤ R_δ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt 2 * R_δ := mul_comm _ _
        _ ≤ 1 / 2 - g := hS_bound
    have hon := hθ_on k hk
    linarith
  · have hoff := hθ_off k hk
    linarith

/-- **Theorem G (T1):** If `v` is a counterexample, `V` contains `(v k : ℝ)`, Lemma W+ supplies a
torus margin point `θ ∈ V` with margins `g + R_δ √(q_k h_k)` off `S` and `1/2` on `S`, and
nearest-plane lattice approximation holds on `V` with radius `R ≤ R_δ` (`0 ≤ R`), then `False`. -/
theorem theorem_G_T1 {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  rcases hmargin with ⟨θ, hθV, hθ_off, hθ_on⟩
  rcases hround θ hθV with ⟨z, hyV, hnorm⟩
  exact theorem_G_T1_at_point hv q hq hq2 V hvV S hR0 hRR θ hθ_off hθ_on hS z hyV hnorm

/-- Contrapositive radius lower bound from **Theorem G (T1)**: under nearest-plane rounding at
radius `R ≥ 0` and Lemma W+ at `R_δ`, necessarily `R_δ < R`. -/
theorem theorem_G_T1_lt_R {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    R_δ < R := by
  by_contra hle
  exact theorem_G_T1 hv q hq hq2 V hvV S hR0 (not_lt.mp hle) hmargin hS hround

/-- Contrapositive Gram–Schmidt sum bound from **Theorem G (T1)** (`tSum = 4 * R ^ 2`):
when `1 / (n + 1) ≤ δ` and `tSum = 4 * R ^ 2` (`0 ≤ R`), `4 * (δ - 1 / (n + 1)) ^ 2 < tSum`. -/
theorem theorem_G_T1_four_sq_lt {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R δ tSum : ℝ} (hR0 : 0 ≤ R) (hgδ : 1 / ((n : ℝ) + 1) ≤ δ) (htSum : tSum = 4 * R ^ 2)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < tSum := by
  have hlt : δ - 1 / ((n : ℝ) + 1) < R :=
    theorem_G_T1_lt_R hv q hq hq2 V hvV S hR0 hmargin hS hround
  have hnonneg : 0 ≤ δ - 1 / ((n : ℝ) + 1) := sub_nonneg.mpr hgδ
  have hsq : (δ - 1 / ((n : ℝ) + 1)) ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hlt hnonneg (by decide)
  linarith

/-- Direct `tSum` form (`tSum = t_1 + ⋯ + t_j`, rounding bound `wNormSq ≤ tSum / 4`):
if `0 ≤ tSum` and `1 / (n + 1) ≤ δ`, then `4 * (δ - 1 / (n + 1)) ^ 2 < tSum`. -/
theorem theorem_G_T1_tSum_gt {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {δ tSum : ℝ} (htSum0 : 0 ≤ tSum) (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ tSum / 4) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < tSum := by
  set R : ℝ := Real.sqrt tSum / 2
  have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg tSum) (by norm_num)
  have hRsq : R ^ 2 = tSum / 4 := by
    change (Real.sqrt tSum / 2) ^ 2 = tSum / 4
    rw [div_pow, Real.sq_sqrt htSum0]
    norm_num
  have htSum_eq : tSum = 4 * R ^ 2 := by linarith
  refine theorem_G_T1_four_sq_lt hv q hq hq2 V hvV S hR0 hgδ htSum_eq hmargin hS ?_
  intro θ hθ
  rcases hround θ hθ with ⟨z, hzV, hznorm⟩
  exact ⟨z, hzV, by rwa [hRsq]⟩

/-- **Theorem G (T3w)** — parallel-class contraction variant: if `θ ∈ V` has margin `≥ ML` on `C`
(with `√2 * R_δ ≤ ML - g`), margin `≥ 1/2` on `S` (with `√2 * R_δ ≤ 1/2 - g` when `S.Nonempty`),
and margin `≥ g + R_δ √(q_k h_k)` outside `C ∪ S`, then nearest-plane rounding at `R ≤ R_δ`
contradicts `IsCounterexample v`. -/
theorem theorem_G_T3w {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S C : Finset (Fin n))
    {R R_δ ML : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k, k ∉ S → k ∉ C →
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ C, ML ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hC : C.Nonempty → Real.sqrt 2 * R_δ ≤ ML - 1 / ((n : ℝ) + 1))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  rcases hmargin with ⟨θ, hθV, hθ_out, hθ_C, hθ_S⟩
  refine theorem_G_T1 hv q hq hq2 V hvV S hR0 hRR ⟨θ, hθV, ?_, hθ_S⟩ hS hround
  intro k hkS
  by_cases hkC : k ∈ C
  · set L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
    have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
    have hqh_le_two : q k * leverageScore q hq L k ≤ 2 := by
      calc
        q k * leverageScore q hq L k
            ≤ q k * 1 := mul_le_mul_of_nonneg_left (leverageScore_le_one q hq L k) (hq k).le
        _ = q k := mul_one _
        _ ≤ 2 := hq2 k
    have hsqrt_le : Real.sqrt (q k * leverageScore q hq L k) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hqh_le_two
    have h1 : R_δ * Real.sqrt (q k * leverageScore q hq L k) ≤ ML - 1 / ((n : ℝ) + 1) := by
      calc
        R_δ * Real.sqrt (q k * leverageScore q hq L k)
            ≤ R_δ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt 2 * R_δ := mul_comm _ _
        _ ≤ ML - 1 / ((n : ℝ) + 1) := hC ⟨k, hkC⟩
    have h2 := hθ_C k hkC
    linarith
  · exact hθ_out k hkS hkC

/-! ### 4.4  Lemma X(X2): parallel-class shape inequality -/

/-- Part 1 of **Lemma X(X2)**: for normalized speeds `u : Fin n → ℝ` in `(0, 1]`, subset
`C : Finset (Fin n)`, `e = n - C.card`, `X = ∑_{k ∈ C} u_k² / q_k`, `Y = ∑_{k ∈ Cᶜ} u_k² / q_k`,
and `ρ_C = X / (X + Y) ∈ (0, 1)`, we have `∑_{k ∈ C} u_k² ≤ e * ρ_C / (1 - ρ_C)`. -/
theorem lemma_X2_sum_sq_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n))
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    ∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C) := by
  have hterm_nonneg : ∀ k : Fin n, 0 ≤ (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_nonneg (sq_nonneg (u k)) (speedWeight_pos (hu k).1 (hu k).2).le
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hXY_pos : 0 < X + Y := by
    by_contra hle
    push Not at hle
    have hX_eq0 : X = 0 := le_antisymm (by linarith) hX0
    rw [hX_eq0, zero_div] at hρ_eq
    linarith [hρ.1]
  have hrel : X * (1 - ρ_C) = Y * ρ_C := by
    rw [hρ_eq]
    field_simp [hXY_pos.ne']
    ring
  have hY_le : 2 * Y ≤ (e : ℝ) := by
    have hcard_compl : Cᶜ.card = e := by
      rw [Finset.card_compl, Fintype.card_fin, he]
    have hsum : Y ≤ ∑ _k ∈ Cᶜ, (1 / 2 : ℝ) := by
      rw [hY]
      exact Finset.sum_le_sum fun k _ => sq_div_speedWeight_le_half (hu k).1.le (hu k).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard_compl] at hsum
    linarith
  have hsum_le_2X : ∑ k ∈ C, (u k) ^ 2 ≤ 2 * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sq_le_two_mul_sq_div_speedWeight (hu k).1.le (hu k).2
  have h1_sub_pos : 0 < 1 - ρ_C := sub_pos.mpr hρ.2
  rw [le_div_iff₀ h1_sub_pos]
  calc
    (∑ k ∈ C, (u k) ^ 2) * (1 - ρ_C)
        ≤ (2 * X) * (1 - ρ_C) := mul_le_mul_of_nonneg_right hsum_le_2X h1_sub_pos.le
    _ = 2 * (X * (1 - ρ_C)) := by ring
    _ = (2 * Y) * ρ_C := by rw [hrel]; ring
    _ ≤ (e : ℝ) * ρ_C := mul_le_mul_of_nonneg_right hY_le hρ.1.le

/-- **Lemma X(X2) — Parallel-class shape inequality (`lemma_X2_shape`):**
For normalized speeds `u : Fin n → ℝ` with `0 < u_k ≤ 1`, nonempty `C : Finset (Fin n)`
(`0 < C.card`), `e = n - C.card`, `X = ∑_{k ∈ C} u_k² / speedWeight u_k`,
`Y = ∑_{k ∈ Cᶜ} u_k² / speedWeight u_k`, and `ρ_C = X / (X + Y)` with `0 < ρ_C < 1`:
1. `∑ k ∈ C, (u k) ^ 2 ≤ e * ρ_C / (1 - ρ_C)`
2. `∏ k : Fin n, (u k) ^ 2 ≤ (e * ρ_C / (C.card * (1 - ρ_C))) ^ C.card`. -/
theorem lemma_X2_shape {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : 0 < C.card)
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    (∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C)) ∧
      (∏ k : Fin n, (u k) ^ 2 ≤ ((e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C))) ^ C.card) := by
  have hpart1 := lemma_X2_sum_sq_le u hu C he hX hY hρ_eq hρ
  refine ⟨hpart1, ?_⟩
  have hsplit : (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2) = ∏ k : Fin n, (u k) ^ 2 :=
    Finset.prod_compl_mul_prod C (fun k => (u k) ^ 2)
  have hcompl_le_one : ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ 1 := by
    calc
      ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ ∏ _k ∈ Cᶜ, (1 : ℝ) := by
        gcongr with k _
        exact pow_le_one₀ (hu k).1.le (hu k).2
      _ = 1 := Finset.prod_const_one
  have hprod_C_nonneg : 0 ≤ ∏ k ∈ C, (u k) ^ 2 :=
    Finset.prod_nonneg fun k _ => sq_nonneg (u k)
  have hprod_le_C : ∏ k : Fin n, (u k) ^ 2 ≤ ∏ k ∈ C, (u k) ^ 2 := by
    rw [← hsplit]
    calc
      (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2)
          ≤ 1 * (∏ k ∈ C, (u k) ^ 2) :=
            mul_le_mul_of_nonneg_right hcompl_le_one hprod_C_nonneg
      _ = ∏ k ∈ C, (u k) ^ 2 := one_mul _
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC
  have hamgm := prod_le_avg_pow C hC_ne (fun k => (u k) ^ 2) (fun k _ => sq_nonneg (u k))
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC
  have havg_nonneg : 0 ≤ (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg (u k)) hcard_pos.le
  have havg_le :
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) ≤
        (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
    calc
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ)
          ≤ ((e : ℝ) * ρ_C / (1 - ρ_C)) / (C.card : ℝ) :=
            div_le_div_of_nonneg_right hpart1 hcard_pos.le
      _ = (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
            rw [div_div, mul_comm (1 - ρ_C) (C.card : ℝ)]
  exact hprod_le_C.trans (hamgm.trans (pow_le_pow_left₀ havg_nonneg havg_le C.card))

/-- Weight share `ρ_C = (∑_{k ∈ C} u_k² / q_k) / (∑_k u_k² / q_k)` of a parallel class `C`. -/
noncomputable def classWeightShare {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) / ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k)

/-- If both `C` and `Cᶜ` are nonempty and `0 < u_k ≤ 1`, then `0 < classWeightShare u C < 1`
holds automatically. -/
theorem classWeightShare_bounds {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    0 < classWeightShare u C ∧ classWeightShare u C < 1 := by
  have hterm_pos : ∀ k : Fin n, 0 < (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_pos (sq_pos_of_pos (hu k).1) (speedWeight_pos (hu k).1 (hu k).2)
  have hX_pos : 0 < ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hC
  have hY_pos : 0 < ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hCc
  have htot :
      ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k) =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
          ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  unfold classWeightShare
  rw [htot]
  refine ⟨div_pos hX_pos (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Logarithmic bridge from **Lemma X(X2)**: for positive natural speeds `v : Fin n → ℕ`
bounded by `M` (`∀ k, (v k : ℝ) ≤ M`, `0 < M`), with `u_k = v_k / M`, nonempty `C` and `Cᶜ`:
`log (∏ k, v_k) ≤ n * log M + (C.card / 2) * log ((n - C.card) * ρ_C / (C.card * (1 - ρ_C)))`. -/
theorem lemma_X2_log_prod_le {n : ℕ} (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    {M : ℝ} (hM : ∀ k, (v k : ℝ) ≤ M)
    (C : Finset (Fin n)) (hC : 0 < C.card) (hCc : Cᶜ.Nonempty) :
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M
    let ρ_C : ℝ := classWeightShare u C
    Real.log (∏ k : Fin n, (v k : ℝ)) ≤
      (n : ℝ) * Real.log M +
        ((C.card : ℝ) / 2) *
          Real.log (((n - C.card : ℕ) : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C))) := by
  intro u ρ_C
  rcases Finset.card_pos.mp hC with ⟨k0, hk0⟩
  have hv0_pos : (0 : ℝ) < (v k0 : ℝ) := Nat.cast_pos.mpr (hv k0)
  have hM_pos : 0 < M := lt_of_lt_of_le hv0_pos (hM k0)
  have hu : ∀ k : Fin n, 0 < u k ∧ u k ≤ 1 := by
    intro k
    refine ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos, (div_le_one hM_pos).mpr (hM k)⟩
  have hρ_bounds : 0 < ρ_C ∧ ρ_C < 1 :=
    classWeightShare_bounds u hu C ⟨k0, hk0⟩ hCc
  have htot :
      ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k) =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
          ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  have hρ_eq :
      ρ_C =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) /
          ((∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
            ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k)) := by
    change classWeightShare u C = _
    unfold classWeightShare
    rw [htot]
  have hshape := (lemma_X2_shape u hu C hC rfl rfl rfl hρ_eq hρ_bounds).2
  have hprod_u_pos : 0 < ∏ k : Fin n, (u k) ^ 2 :=
    Finset.prod_pos fun k _ => sq_pos_of_pos (hu k).1
  have he_pos : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by
    have hlt_card : C.card < n := by
      have hcompl_pos : 0 < Cᶜ.card := hCc.card_pos
      rw [Finset.card_compl, Fintype.card_fin] at hcompl_pos
      omega
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt_card)
  have hbase_pos :
      0 < ((n - C.card : ℕ) : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) :=
    div_pos (mul_pos he_pos hρ_bounds.1)
      (mul_pos (Nat.cast_pos.mpr hC) (sub_pos.mpr hρ_bounds.2))
  have hlog_u := Real.log_le_log hprod_u_pos hshape
  rw [Real.log_pow] at hlog_u
  have hlog_lhs :
      Real.log (∏ k : Fin n, (u k) ^ 2) =
        2 * Real.log (∏ k : Fin n, (v k : ℝ)) - 2 * (n : ℝ) * Real.log M := by
    have hu_sq : (∏ k : Fin n, (u k) ^ 2) = (∏ k : Fin n, u k) ^ 2 :=
      Finset.prod_pow Finset.univ 2 u
    have hprod_u_eq : (∏ k : Fin n, u k) = (∏ k : Fin n, (v k : ℝ)) / M ^ n := by
      simp only [u, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, ← div_eq_mul_inv]
    have hprod_v_pos : 0 < ∏ k : Fin n, (v k : ℝ) :=
      Finset.prod_pos fun k _ => Nat.cast_pos.mpr (hv k)
    rw [hu_sq, Real.log_pow, hprod_u_eq,
      Real.log_div hprod_v_pos.ne' (pow_pos hM_pos n).ne', Real.log_pow]
    push_cast
    ring
  rw [hlog_lhs] at hlog_u
  linarith

end FlagBound

/-! ## §5  Babai Nearest-Plane Rounding (`NearestPlane.lean` §1) -/

section NearestPlane

/-- Distance from any real `α` to `round α` is at most `1 / 2`. -/
private theorem abs_sub_round_le_half (α : ℝ) : |α - (round α : ℝ)| ≤ 1 / 2 := by
  have h1 : |α - (round α : ℝ)| ≤ |α - (⌊α⌋ : ℝ)| := round_le α ⌊α⌋
  have h2 : |α - (round α : ℝ)| ≤ |α - ((⌊α⌋ + 1 : ℤ) : ℝ)| := round_le α (⌊α⌋ + 1)
  have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
  have hlt : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
  rw [abs_of_nonneg (sub_nonneg.mpr hfl)] at h1
  have hneg : α - ((⌊α⌋ + 1 : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
  rw [abs_of_nonpos hneg] at h2
  push_cast at h2
  linarith

/-- Under the Gram–Schmidt triangular relation `b k - bStar k ∈ span {b i | i < k}`, the prefix
spans of `b` and `bStar` coincide at every index `k`. -/
theorem span_prefix_eq_span_bStar {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (b bStar : Fin j → E)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}))
    (k : Fin j) :
    Submodule.span ℝ (b '' {i : Fin j | i ≤ k}) =
      Submodule.span ℝ (bStar '' {i : Fin j | i ≤ k}) := by
  have h_le_bStar : ∀ n : ℕ, ∀ i : Fin j, i.val = n →
      b i ∈ Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hbStar_mem : bStar i ∈ Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) :=
        Submodule.subset_span ⟨i, Set.mem_ofPred.mpr le_rfl, rfl⟩
      have hsub : Submodule.span ℝ (b '' {m : Fin j | m < i}) ≤
          Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        have hm_lt : m.val < n := hi ▸ hm
        have hm_mem := ih m.val hm_lt m rfl
        have hset : {r : Fin j | r ≤ m} ⊆ {r : Fin j | r ≤ i} :=
          fun r (hr : r ≤ m) => le_trans hr (le_of_lt hm)
        exact Submodule.span_mono (Set.image_mono hset) hm_mem
      have hdiff := hsub (hgs i)
      have heq : b i = (b i - bStar i) + bStar i := (sub_add_cancel (b i) (bStar i)).symm
      rw [heq]
      exact Submodule.add_mem _ hdiff hbStar_mem
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hset : {m : Fin j | m ≤ i} ⊆ {m : Fin j | m ≤ k} :=
      fun m (hm : m ≤ i) => le_trans hm hi
    exact Submodule.span_mono (Set.image_mono hset) (h_le_bStar i.val i rfl)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hbi : b i ∈ Submodule.span ℝ (b '' {m : Fin j | m ≤ k}) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    have hset : {m : Fin j | m < i} ⊆ {m : Fin j | m ≤ k} :=
      fun m (hm : m < i) => le_trans (le_of_lt hm) hi
    have hdiff : b i - bStar i ∈ Submodule.span ℝ (b '' {m : Fin j | m ≤ k}) :=
      Submodule.span_mono (Set.image_mono hset) (hgs i)
    have heq : bStar i = b i - (b i - bStar i) := (sub_sub_cancel (b i) (bStar i)).symm
    rw [heq]
    exact Submodule.sub_mem _ hbi hdiff

/-- Full-range span equality `span(range b) = span(range bStar)` from the Gram–Schmidt triangular
condition. -/
theorem span_range_eq_span_bStar {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (b bStar : Fin j → E)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k})) :
    Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range bStar) := by
  cases j with
  | zero =>
    simp [Set.range_eq_empty]
  | succ j =>
    have hb : Set.range b = b '' {i : Fin (j + 1) | i ≤ Fin.last j} := by
      ext y
      simp [Fin.le_last]
    have hbStar : Set.range bStar = bStar '' {i : Fin (j + 1) | i ≤ Fin.last j} := by
      ext y
      simp [Fin.le_last]
    rw [hb, hbStar]
    exact span_prefix_eq_span_bStar b bStar hgs (Fin.last j)

/-- **Babai's Nearest-Plane Rounding (`babai_nearest_plane`, Allikvere Prop. 3.4):**
In any real inner product space `E`, if `b : Fin j → E` and `bStar : Fin j → E` satisfy pairwise
orthogonality `∀ i < k, ⟪bStar i, bStar k⟫ = 0` and the Gram–Schmidt triangular relation
`b k - bStar k ∈ span {b i | i < k}`, then for every `x ∈ span(range b)` there exists an integer
vector `c : Fin j → ℤ` such that
`‖x - ∑ i, (c i : ℝ) • b i‖² ≤ (1 / 4) * ∑ i, ‖bStar i‖²`. -/
theorem babai_nearest_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (b bStar : Fin j → E)
    (horth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}))
    {x : E} (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ c : Fin j → ℤ,
      ‖x - ∑ i : Fin j, (c i : ℝ) • b i‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin j, ‖bStar i‖ ^ 2 := by
  induction j generalizing x with
  | zero =>
    have hrange : Set.range b = ∅ := Set.range_eq_empty b
    rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hx
    refine ⟨Fin.elim0, ?_⟩
    simp [hx]
  | succ j ih =>
    let b' : Fin j → E := b ∘ Fin.castSucc
    let bStar' : Fin j → E := bStar ∘ Fin.castSucc
    have horth' : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStar' i) (bStar' k) = 0 :=
      fun i k hik => horth (Fin.castSucc_lt_castSucc_iff.mpr hik)
    have hgs' : ∀ k : Fin j, b' k - bStar' k ∈ Submodule.span ℝ (b' '' {i : Fin j | i < k}) := by
      intro k
      have himg : b '' {i : Fin (j + 1) | i < Fin.castSucc k} = b' '' {i : Fin j | i < k} := by
        ext y
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : i.val < k.val := hi
          exact ⟨⟨i.val, hi'.trans k.isLt⟩, hi', rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.mpr hi, rfl⟩
      rw [← himg]
      exact hgs (Fin.castSucc k)
    have hrange_split : Set.range b = insert (b (Fin.last j)) (Set.range b') := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact Or.inr ⟨i', rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i', rfl⟩)
        · exact ⟨Fin.last j, rfl⟩
        · exact ⟨Fin.castSucc i', rfl⟩
    rw [hrange_split, Submodule.mem_span_insert] at hx
    rcases hx with ⟨α, x₀, hx₀, rfl⟩
    let m : ℤ := round α
    have hm_abs : |α - (m : ℝ)| ≤ 1 / 2 := abs_sub_round_le_half α
    have hm_sq : (α - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
      have hsq : |α - (m : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      rw [sq_abs] at hsq
      linarith
    have himg_last : b '' {i : Fin (j + 1) | i < Fin.last j} = Set.range b' := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, rfl⟩
    have hdiff_last : b (Fin.last j) - bStar (Fin.last j) ∈ Submodule.span ℝ (Set.range b') := by
      rw [← himg_last]
      exact hgs (Fin.last j)
    let x' : E := (α - (m : ℝ)) • (b (Fin.last j) - bStar (Fin.last j)) + x₀
    have hx' : x' ∈ Submodule.span ℝ (Set.range b') :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hdiff_last) hx₀
    rcases ih b' bStar' horth' hgs' hx' with ⟨c', hc'⟩
    let c : Fin (j + 1) → ℤ := Fin.snoc c' m
    refine ⟨c, ?_⟩
    set rem : E := x' - ∑ i : Fin j, (c' i : ℝ) • b' i
    have hrem_span : rem ∈ Submodule.span ℝ (Set.range bStar') := by
      rw [← span_range_eq_span_bStar b' bStar' hgs']
      exact Submodule.sub_mem _ hx'
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have horth_rem : inner ℝ (bStar (Fin.last j)) rem = 0 := by
      let K : Submodule ℝ E := {
        carrier := {y | inner ℝ (bStar (Fin.last j)) y = 0}
        add_mem' := fun {y₁ y₂} hy₁ hy₂ => by
          change inner ℝ (bStar (Fin.last j)) (y₁ + y₂) = 0
          rw [inner_add_right, hy₁, hy₂, add_zero]
        zero_mem' := inner_zero_right _
        smul_mem' := fun r {y} hy => by
          change inner ℝ (bStar (Fin.last j)) (r • y) = 0
          rw [real_inner_smul_right, hy, mul_zero]
      }
      have hle : Submodule.span ℝ (Set.range bStar') ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        show inner ℝ (bStar (Fin.last j)) (bStar' i) = 0
        rw [real_inner_comm]
        exact horth (Fin.castSucc_lt_last i)
      exact hle hrem_span
    have hsum_c :
        ∑ i : Fin (j + 1), (c i : ℝ) • b i =
          (∑ i : Fin j, (c' i : ℝ) • b' i) + (m : ℝ) • b (Fin.last j) := by
      rw [Fin.sum_univ_castSucc]
      simp [c, b']
    have hres_eq :
        (α • b (Fin.last j) + x₀) - ∑ i : Fin (j + 1), (c i : ℝ) • b i =
          (α - (m : ℝ)) • bStar (Fin.last j) + rem := by
      rw [hsum_c]
      simp only [rem, x']
      module
    have hpyth :
        ‖(α - (m : ℝ)) • bStar (Fin.last j) + rem‖ ^ 2 =
          (α - (m : ℝ)) ^ 2 * ‖bStar (Fin.last j)‖ ^ 2 + ‖rem‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, horth_rem, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_bStar :
        ∑ i : Fin (j + 1), ‖bStar i‖ ^ 2 =
          (∑ i : Fin j, ‖bStar' i‖ ^ 2) + ‖bStar (Fin.last j)‖ ^ 2 :=
      Fin.sum_univ_castSucc fun i => ‖bStar i‖ ^ 2
    rw [hres_eq, hpyth, hsum_bStar]
    have hlast_le :
        (α - (m : ℝ)) ^ 2 * ‖bStar (Fin.last j)‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖bStar (Fin.last j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    linarith

/-- **Weighted Nearest-Plane Rounding (`nearest_plane_weighted`):**
Let `q : Fin n → ℝ` be positive weights, `v : Fin n → ℝ`, `z : Fin j → (Fin n → ℤ)` integer
vectors with real casts `z_real i`, and `V : Submodule ℝ (Fin n → ℝ)` containing all `z_real i`
with `V ≤ span(insert v (range z_real))` (for instance `V = span(insert v (range z_real))`).
If `bStar : Fin j → (Fin n → ℝ)` are `wInner q`-orthogonal Gram–Schmidt vectors for
`b i = wProjOff q v (z_real i)`, then for every `θ ∈ V` there exists `z_sum : Fin n → ℤ`
such that `θ - z_sum ∈ V` and
`wNormSq q (wProjOff q v (θ - z_sum)) ≤ (1 / 4) * ∑ i, wNormSq q (bStar i)`. -/
theorem nearest_plane_weighted {n j : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V)
    (hV_le : V ≤ Submodule.span ℝ (insert v (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q v (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun m => (z i m : ℝ))) '' {i : Fin j | i < k}))
    {θ : Fin n → ℝ} (hθ : θ ∈ V) :
    ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q v (θ - fun k => (z_sum k : ℝ))) ≤
        (1 / 4 : ℝ) * ∑ i : Fin j, wNormSq q (bStar i) := by
  let zR : Fin j → (Fin n → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin j → (Fin n → ℝ) := fun i => wProjOff q v (zR i)
  let Φ := weightEquiv q hq
  let bE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (b i)
  let bStarE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (bStar i)
  have horthE : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStarE i) (bStarE k) = 0 := by
    intro i k hik
    rw [← wInner_eq_inner q hq]
    exact horth hik
  have hgsE : ∀ k : Fin j,
      bE k - bStarE k ∈ Submodule.span ℝ (bE '' {i : Fin j | i < k}) := by
    intro k
    have hmem := Submodule.mem_map_of_mem (f := Φ.toLinearMap) (hgs k)
    rw [Submodule.map_span] at hmem
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (b '' {i : Fin j | i < k}) = bE '' {i : Fin j | i < k} := by
      rw [← Set.image_comp]
      rfl
    rw [himg] at hmem
    simpa [bE, bStarE, map_sub] using hmem
  have hθ_proj_span : wProjOff q v θ ∈ Submodule.span ℝ (Set.range b) := by
    have hθ_span := hV_le hθ
    have hmap := Submodule.mem_map_of_mem (f := wProjOffLinear q v) hθ_span
    rw [Submodule.map_span] at hmap
    have hle : Submodule.span ℝ ((wProjOffLinear q v : (Fin n → ℝ) → (Fin n → ℝ)) ''
        insert v (Set.range zR)) ≤ Submodule.span ℝ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw | ⟨i, rfl⟩, rfl⟩
      · subst hw
        simp [wProjOff_self hq]
      · exact Submodule.subset_span ⟨i, rfl⟩
    exact hle hmap
  have hxE : Φ (wProjOff q v θ) ∈ Submodule.span ℝ (Set.range bE) := by
    have hmap := Submodule.mem_map_of_mem (f := Φ.toLinearMap) hθ_proj_span
    rw [Submodule.map_span] at hmap
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Set.range b =
        Set.range bE := by
      rw [← Set.range_comp]
      rfl
    rwa [himg] at hmap
  rcases babai_nearest_plane bE bStarE horthE hgsE hxE with ⟨c, hc⟩
  let z_sum : Fin n → ℤ := ∑ i : Fin j, c i • z i
  have hz_sum_cast : (fun k => (z_sum k : ℝ)) = ∑ i : Fin j, (c i : ℝ) • zR i := by
    ext k
    simp [z_sum, zR, Finset.sum_apply]
  have hz_sum_V : (fun k => (z_sum k : ℝ)) ∈ V := by
    rw [hz_sum_cast]
    exact Submodule.sum_mem V fun i _ => Submodule.smul_mem V (c i : ℝ) (hzV i)
  refine ⟨z_sum, Submodule.sub_mem V hθ hz_sum_V, ?_⟩
  have hproj_eq :
      wProjOff q v (θ - fun k => (z_sum k : ℝ)) =
        wProjOff q v θ - ∑ i : Fin j, (c i : ℝ) • b i := by
    rw [hz_sum_cast, ← wProjOffLinear_apply, map_sub, map_sum]
    simp [b]
  have hΦ_eq :
      Φ (wProjOff q v (θ - fun k => (z_sum k : ℝ))) =
        Φ (wProjOff q v θ) - ∑ i : Fin j, (c i : ℝ) • bE i := by
    rw [hproj_eq, map_sub, map_sum]
    simp [bE]
  rw [wNormSq_eq_norm_sq q hq, hΦ_eq]
  refine hc.trans ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (wNormSq_eq_norm_sq q hq (bStar i)).symm

/-- **Theorem G (T1) Contradiction with Nearest-Plane Rounding Discharged (`theorem_G_T1_of_gs`):**
Combines `nearest_plane_weighted` directly with `theorem_G_T1` on
`V = span(insert v_real (range z_real))` whenever `(1 / 4) * ∑ i, wNormSq q (bStar i) ≤ R_δ²`
(`0 ≤ R_δ`). -/
theorem theorem_G_T1_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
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
    {R_δ : ℝ} (hRδ0 : 0 ≤ R_δ)
    (htSum_le : (1 / 4 : ℝ) * ∑ i : Fin j, wNormSq q (bStar i) ≤ R_δ ^ 2)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    False := by
  have hvV : (fun k => (v k : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V := by
    intro i
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  refine theorem_G_T1 hv q hq hq2 V hvV S hRδ0 le_rfl hmargin hS ?_
  intro θ hθ
  rcases nearest_plane_weighted q hq (fun k => (v k : ℝ)) z V hzV hV.le bStar horth hgs hθ with
    ⟨z_sum, hz_mem, hnorm⟩
  exact ⟨z_sum, hz_mem, hnorm.trans htSum_le⟩

/-- **Theorem G (T1) with Nearest-Plane Rounding Discharged (`theorem_G_T1_tSum_gt_of_gs`):**
Combines `nearest_plane_weighted` directly with `theorem_G_T1_tSum_gt` on
`V = span(insert v_real (range z_real))`, yielding `4 * (δ - 1 / (n + 1))² < ∑ i, wNormSq q (bStar i)`
with no external rounding hypothesis. -/
theorem theorem_G_T1_tSum_gt_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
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
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < ∑ i : Fin j, wNormSq q (bStar i) := by
  have hvV : (fun k => (v k : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V := by
    intro i
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have htSum0 : 0 ≤ ∑ i : Fin j, wNormSq q (bStar i) :=
    Finset.sum_nonneg fun i _ => wNormSq_nonneg hq (bStar i)
  refine theorem_G_T1_tSum_gt hv q hq hq2 V hvV S htSum0 hgδ hmargin hS ?_
  intro θ hθ
  rcases nearest_plane_weighted q hq (fun k => (v k : ℝ)) z V hzV hV.le bStar horth hgs hθ with
    ⟨z_sum, hz_mem, hnorm⟩
  refine ⟨z_sum, hz_mem, ?_⟩
  linarith

end NearestPlane

end LonelyRunner.WeightedRounding
