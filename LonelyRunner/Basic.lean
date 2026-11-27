module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# The Lonely Runner Conjecture — Core Definitions and `distToInt` API

This file defines:
* `LonelyRunner.distToInt x`: the distance from `x : ℝ` to the nearest integer,
  `‖x‖ = min (Int.fract x) (1 - Int.fract x)`.
* `LonelyRunner.LonelyRunnerConjecture k`: the standard `k`-runner formulation
  (for `k` runners with pairwise distinct real speeds on a unit circle, every runner
  reaches distance at least `1 / k` from all other runners at some time `t > 0`).
* `LonelyRunner.LonelyRunnerGap n δ`, `LonelyRunnerPosReal n δ`, and `LonelyRunnerPosInt n δ`:
  the stationary-observer formulations with `n` moving runners.
* Basic equivalences, scaling invariance, sign-symmetry/deduplication, and trivial cases `k = 0, 1`.
-/

namespace LonelyRunner

/-- Distance from a real number `x` to the nearest integer, often written `‖x‖`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

section DistToInt

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  refine le_min (Int.fract_nonneg x) ?_
  linarith [Int.fract_lt_one x]

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

theorem distToInt_le_fract (x : ℝ) : distToInt x ≤ Int.fract x :=
  min_le_left _ _

theorem distToInt_le_one_sub_fract (x : ℝ) : distToInt x ≤ 1 - Int.fract x :=
  min_le_right _ _

theorem le_distToInt_iff_fract {d x : ℝ} :
    d ≤ distToInt x ↔ d ≤ Int.fract x ∧ Int.fract x ≤ 1 - d := by
  unfold distToInt
  rw [le_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem lt_distToInt_iff_fract {d x : ℝ} :
    d < distToInt x ↔ d < Int.fract x ∧ Int.fract x < 1 - d := by
  unfold distToInt
  rw [lt_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

@[simp]
theorem distToInt_intCast (m : ℤ) : distToInt (m : ℝ) = 0 := by
  unfold distToInt
  simp [Int.fract_intCast]

@[simp]
theorem distToInt_natCast (n : ℕ) : distToInt (n : ℝ) = 0 := by
  simpa using distToInt_intCast (n : ℤ)

@[simp]
theorem distToInt_zero : distToInt 0 = 0 := by
  simpa using distToInt_intCast 0

@[simp]
theorem distToInt_one : distToInt 1 = 0 := by
  simpa using distToInt_intCast 1

@[simp]
theorem distToInt_add_intCast (x : ℝ) (m : ℤ) : distToInt (x + m) = distToInt x := by
  unfold distToInt
  rw [Int.fract_add_intCast]

@[simp]
theorem distToInt_intCast_add (m : ℤ) (x : ℝ) : distToInt ((m : ℝ) + x) = distToInt x := by
  rw [add_comm, distToInt_add_intCast]

@[simp]
theorem distToInt_sub_intCast (x : ℝ) (m : ℤ) : distToInt (x - m) = distToInt x := by
  unfold distToInt
  rw [Int.fract_sub_intCast]

@[simp]
theorem distToInt_add_natCast (x : ℝ) (n : ℕ) : distToInt (x + n) = distToInt x := by
  simpa using distToInt_add_intCast x (n : ℤ)

@[simp]
theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  by_cases h : Int.fract x = 0
  · have hm : x = (⌊x⌋ : ℝ) := by
      have : x - (⌊x⌋ : ℝ) = 0 := h
      linarith
    have hneg : Int.fract (-x) = 0 := by
      rw [hm, ← Int.cast_neg, Int.fract_intCast]
    simp [h, hneg]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

theorem distToInt_abs_mul (v t : ℝ) : distToInt (|v| * t) = distToInt (v * t) := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv, neg_mul, distToInt_neg]

theorem distToInt_fract (x : ℝ) : distToInt (Int.fract x) = distToInt x := by
  unfold distToInt
  rw [Int.fract_fract]

theorem distToInt_fract_sub_fract (x y : ℝ) :
    distToInt (Int.fract x - Int.fract y) = distToInt (x - y) := by
  have h : Int.fract x - Int.fract y = (x - y) + ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [h, distToInt_add_intCast]

theorem distToInt_le_abs_sub_intCast (x : ℝ) (m : ℤ) : distToInt x ≤ |x - m| := by
  have h1 : x - m = Int.fract x + ((⌊x⌋ - m : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [h1]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  set k : ℤ := ⌊x⌋ - m
  rcases le_or_gt 0 k with hk | hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnn : 0 ≤ Int.fract x + (k : ℝ) := by linarith
    rw [abs_of_nonneg hnn]
    exact le_trans (distToInt_le_fract x) (by linarith)
  · have hk1 : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    have hnp : Int.fract x + (k : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnp]
    exact le_trans (distToInt_le_one_sub_fract x) (by linarith)

theorem exists_eq_abs_sub_intCast (x : ℝ) : ∃ m : ℤ, distToInt x = |x - m| := by
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    unfold distToInt
    rw [min_eq_left h]
    have hx : x - (⌊x⌋ : ℝ) = Int.fract x := rfl
    rw [hx, abs_of_nonneg hf0]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    unfold distToInt
    rw [min_eq_right (le_of_not_ge h)]
    have hx : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      simp only [Int.fract, Int.cast_add, Int.cast_one]
      ring
    rw [hx, abs_neg, abs_of_nonneg (by linarith)]

theorem distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_intCast x 0

theorem le_distToInt_iff_forall_int {d x : ℝ} :
    d ≤ distToInt x ↔ ∀ m : ℤ, d ≤ |x - m| := by
  constructor
  · intro hd m
    exact le_trans hd (distToInt_le_abs_sub_intCast x m)
  · intro h
    obtain ⟨m, hm⟩ := exists_eq_abs_sub_intCast x
    rw [hm]
    exact h m

theorem distToInt_lt_iff_exists_int {d x : ℝ} :
    distToInt x < d ↔ ∃ m : ℤ, |x - m| < d := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_eq_abs_sub_intCast x
    exact ⟨m, hm ▸ h⟩
  · rintro ⟨m, hm⟩
    exact lt_of_le_of_lt (distToInt_le_abs_sub_intCast x m) hm

theorem distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ m : ℤ, x = m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_eq_abs_sub_intCast x
    rw [h] at hm
    have h0 : x - m = 0 := abs_eq_zero.mp hm.symm
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    exact distToInt_intCast m

theorem distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  obtain ⟨m, hm⟩ := exists_eq_abs_sub_intCast x
  obtain ⟨n, hn⟩ := exists_eq_abs_sub_intCast y
  rw [hm, hn]
  have h1 : distToInt (x + y) ≤ |(x + y) - ((m + n : ℤ) : ℝ)| :=
    distToInt_le_abs_sub_intCast (x + y) (m + n)
  have h2 : (x + y) - ((m + n : ℤ) : ℝ) = (x - m) + (y - n) := by
    push_cast; ring
  rw [h2] at h1
  exact le_trans h1 (abs_add_le _ _)

theorem distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  simpa [sub_eq_add_neg, distToInt_neg] using distToInt_add_le x (-y)

theorem abs_distToInt_sub_le (x y : ℝ) : |distToInt x - distToInt y| ≤ distToInt (x - y) := by
  rw [abs_le]
  constructor
  · have h := distToInt_add_le x (y - x)
    have hxy : x + (y - x) = y := by ring
    rw [hxy, ← distToInt_neg (y - x), neg_sub] at h
    linarith
  · have h := distToInt_add_le y (x - y)
    have hxy : y + (x - y) = x := by ring
    rw [hxy] at h
    linarith

theorem abs_distToInt_sub_le_abs (x y : ℝ) : |distToInt x - distToInt y| ≤ |x - y| :=
  le_trans (abs_distToInt_sub_le x y) (distToInt_le_abs (x - y))

theorem distToInt_nsmul_le (n : ℕ) (x : ℝ) : distToInt ((n : ℝ) * x) ≤ (n : ℝ) * distToInt x := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact le_trans (distToInt_add_le _ _) (add_le_add ih le_rfl)

theorem distToInt_zsmul_le (m : ℤ) (x : ℝ) :
    distToInt ((m : ℝ) * x) ≤ |(m : ℝ)| * distToInt x := by
  rcases Int.natAbs_eq m with hm | hm
  · have hmR : (m : ℝ) = (m.natAbs : ℝ) := by
      calc (m : ℝ) = ((m.natAbs : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hm
        _ = (m.natAbs : ℝ) := Int.cast_natCast _
    rw [hmR, abs_of_nonneg (Nat.cast_nonneg _)]
    exact distToInt_nsmul_le m.natAbs x
  · have hmR : (m : ℝ) = -(m.natAbs : ℝ) := by
      calc (m : ℝ) = ((-(m.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hm
        _ = -(m.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
    rw [hmR, neg_mul, distToInt_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact distToInt_nsmul_le m.natAbs x

theorem distToInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    distToInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, distToInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (distToInt_add_le _ _) (add_le_add le_rfl ih)

theorem lipschitzWith_distToInt : LipschitzWith 1 distToInt := by
  intro x y
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_distToInt_sub_le_abs x y)

theorem continuous_distToInt : Continuous distToInt :=
  lipschitzWith_distToInt.continuous

theorem distToInt_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    distToInt x = min x (1 - x) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · unfold distToInt
    rw [Int.fract_eq_self.mpr ⟨h0, hlt⟩]

theorem le_distToInt_of_mem_Icc {d x : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + d ≤ x) (hhi : x ≤ (m : ℝ) + 1 - d) :
    d ≤ distToInt x := by
  rw [← distToInt_sub_intCast x m, le_distToInt_iff_forall_int]
  intro k
  by_cases hk : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have : d ≤ (x - m) - k := by linarith
    exact le_trans this (le_abs_self _)
  · have hk1 : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : d ≤ k - (x - m) := by linarith
    exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)

theorem lt_distToInt_of_mem_Ioo {d x : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + d < x) (hhi : x < (m : ℝ) + 1 - d) :
    d < distToInt x := by
  rw [← distToInt_sub_intCast x m]
  obtain ⟨k, hk⟩ := exists_eq_abs_sub_intCast (x - m)
  rw [hk]
  by_cases hk0 : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have hk1 : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlt : d < (k : ℝ) - (x - (m : ℝ)) := by linarith
    exact lt_of_lt_of_le hlt (by rw [abs_sub_comm]; exact le_abs_self _)

theorem distToInt_half : distToInt (1 / 2 : ℝ) = 1 / 2 := by
  rw [distToInt_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

theorem distToInt_int_div_ge {a : ℤ} {q : ℕ} (hq : 0 < q) (hdvd : ¬ ((q : ℤ) ∣ a)) :
    (1 : ℝ) / q ≤ distToInt ((a : ℝ) / q) := by
  rw [le_distToInt_iff_forall_int]
  intro m
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hne : a - (q : ℤ) * m ≠ 0 := by
    intro h
    apply hdvd
    exact ⟨m, by linarith⟩
  have hge1 : (1 : ℤ) ≤ |a - (q : ℤ) * m| := Int.one_le_abs hne
  have hge1R : (1 : ℝ) ≤ |(a : ℝ) - (q : ℝ) * (m : ℝ)| := by
    exact_mod_cast hge1
  have hEq : |(a : ℝ) / (q : ℝ) - (m : ℝ)| = |(a : ℝ) - (q : ℝ) * (m : ℝ)| / (q : ℝ) := by
    rw [show (a : ℝ) / (q : ℝ) - (m : ℝ) = ((a : ℝ) - (q : ℝ) * (m : ℝ)) / (q : ℝ) by field_simp,
      abs_div, abs_of_pos hqR]
  rw [hEq]
  exact div_le_div_of_nonneg_right hge1R (le_of_lt hqR)

end DistToInt

/-! ### Core Problem Formulations -/

/-- The **Lonely Runner Conjecture** for `k` runners (Wikipedia / Wills–Cusick–Goddyn formulation):
for any `k` runners starting together on a circular track of length `1` with pairwise distinct
real speeds `v : Fin k → ℝ`, every runner `i` reaches distance at least `1 / k` from all other
runners at some positive time `t > 0`. -/
def LonelyRunnerConjecture (k : ℕ) : Prop :=
  ∀ (v : Fin k → ℝ), Function.Injective v →
    ∀ i : Fin k, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin k, j ≠ i →
      (1 : ℝ) / k ≤ distToInt ((v i - v j) * t)

/-- Stationary-observer formulation with `n` moving runners having pairwise distinct nonzero real
speeds and target loneliness gap `δ`. -/
def LonelyRunnerGap (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (v : Fin n → ℝ), Function.Injective v → (∀ i, v i ≠ 0) →
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt (v i * t)

/-- Stationary-observer formulation with `n` moving runners having pairwise distinct **positive**
real speeds and target gap `δ`. -/
def LonelyRunnerPosReal (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (v : Fin n → ℝ), Function.Injective v → (∀ i, 0 < v i) →
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt (v i * t)

/-- Stationary-observer formulation with `n` moving runners having pairwise distinct **positive
integer** speeds and target gap `δ`. -/
def LonelyRunnerPosInt (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (v : Fin n → ℕ), Function.Injective v → (∀ i, 0 < v i) →
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt ((v i : ℝ) * t)

/-- Existence of *any* real time `t` gives a *positive* real time `t > 0` whenever `δ > 0`
and at least one speed is present (or trivially `t = 1` when `n = 0`). -/
theorem exists_pos_time_of_exists {n : ℕ} {δ : ℝ} {v : Fin n → ℝ}
    (hδ : 0 < δ) (ht : ∃ t : ℝ, ∀ i : Fin n, δ ≤ distToInt (v i * t)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt (v i * t) := by
  cases n with
  | zero => exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨t, h⟩ := ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · refine ⟨-t, neg_pos.mpr hlt, fun i => ?_⟩
      simpa [mul_neg, distToInt_neg] using h i
    · have h0 := h 0
      simp only [mul_zero, distToInt_zero] at h0
      linarith
    · exact ⟨t, hgt, h⟩

/-- Scaling invariance: multiplying all speeds by `c > 0` preserves loneliness. -/
theorem exists_lonely_scale {n : ℕ} {δ c : ℝ} {v : Fin n → ℝ} (hc : 0 < c)
    (h : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt ((c * v i) * t)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, δ ≤ distToInt (v i * t) := by
  obtain ⟨t, ht, hdist⟩ := h
  refine ⟨c * t, mul_pos hc ht, fun i => ?_⟩
  have heq : v i * (c * t) = c * v i * t := by ring
  rw [heq]
  exact hdist i

/-- Monotonicity in the gap `δ`. -/
theorem LonelyRunnerGap.mono {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₂ ≤ δ₁)
    (H : LonelyRunnerGap n δ₁) : LonelyRunnerGap n δ₂ := by
  intro v hv hnz
  obtain ⟨t, ht, hd⟩ := H v hv hnz
  exact ⟨t, ht, fun i => le_trans h (hd i)⟩

/-- Monotonicity of `LonelyRunnerPosReal` in `δ`. -/
theorem LonelyRunnerPosReal.mono {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₂ ≤ δ₁)
    (H : LonelyRunnerPosReal n δ₁) : LonelyRunnerPosReal n δ₂ := by
  intro v hv hpos
  obtain ⟨t, ht, hd⟩ := H v hv hpos
  exact ⟨t, ht, fun i => le_trans h (hd i)⟩

/-- Exact equivalence between the `(n + 1)`-runner conjecture and the stationary-observer
formulation with `n` moving runners and gap `1 / (n + 1)`. -/
theorem lonelyRunnerConjecture_succ_iff (n : ℕ) :
    LonelyRunnerConjecture (n + 1) ↔ LonelyRunnerGap n ((1 : ℝ) / (n + 1)) := by
  constructor
  · intro H v hv hnz
    let w : Fin (n + 1) → ℝ := Fin.cons 0 v
    have hw : Function.Injective w := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [w, Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab.symm (hnz j)
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [w, Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab (hnz i)
        | succ j =>
          simp only [w, Fin.cons_succ] at hab
          exact congrArg Fin.succ (hv hab)
    obtain ⟨t, ht, hd⟩ := H w hw 0
    refine ⟨t, ht, fun i => ?_⟩
    have hi := hd i.succ (Fin.succ_ne_zero i)
    simp only [w, Fin.cons_zero, Fin.cons_succ, zero_sub, neg_mul, distToInt_neg,
      Nat.cast_add, Nat.cast_one] at hi
    exact hi
  · intro H v hv i
    let w : Fin n → ℝ := fun j => v i - v (i.succAbove j)
    have hw : Function.Injective w := by
      intro a b hab
      have h1 : v (i.succAbove a) = v (i.succAbove b) := by linarith
      exact i.succAbove_right_injective (hv h1)
    have hnz : ∀ j, w j ≠ 0 := by
      intro j h0
      have : v i = v (i.succAbove j) := sub_eq_zero.mp h0
      exact (i.succAbove_ne j).symm (hv this)
    obtain ⟨t, ht, hd⟩ := H w hw hnz
    refine ⟨t, ht, fun j hji => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa [w, Nat.cast_add, Nat.cast_one] using hd k

/-- Sign-symmetry and deduplication reduction: if every set of `m ≤ n` distinct *positive* real
speeds admits a lonely time with gap `δ`, then every set of `n` distinct *nonzero* real speeds
does as well (handling opposite-speed pairs `v i = -v j` by collapsing `|v i|`). -/
theorem lonelyRunnerGap_of_posReal {n : ℕ} {δ : ℝ}
    (H : ∀ m ≤ n, LonelyRunnerPosReal m δ) :
    LonelyRunnerGap n δ := by
  classical
  intro v _ hnz
  let S : Finset ℝ := Finset.univ.image (fun i => |v i|)
  have hcard : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  let e := S.equivFin
  let w : Fin S.card → ℝ := fun k => (e.symm k).1
  have hw_inj : Function.Injective w := fun a b hab =>
    e.symm.injective (Subtype.ext hab)
  have hw_pos : ∀ k, 0 < w k := by
    intro k
    have hmem : (e.symm k).1 ∈ S := (e.symm k).2
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    dsimp only [w]
    rw [← hi]
    exact abs_pos.mpr (hnz i)
  obtain ⟨t, ht, hd⟩ := H S.card hcard w hw_inj hw_pos
  refine ⟨t, ht, fun i => ?_⟩
  have hmem : |v i| ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let k : Fin S.card := e ⟨|v i|, hmem⟩
  have hk : w k = |v i| := by
    simp only [w, k, Equiv.symm_apply_apply]
  have hdi := hd k
  rw [hk, distToInt_abs_mul] at hdi
  exact hdi

/-- Trivial base case `k = 0`. -/
theorem lonelyRunnerConjecture_zero : LonelyRunnerConjecture 0 :=
  fun _ _ i => Fin.elim0 i

/-- Trivial base case `k = 1`. -/
theorem lonelyRunnerConjecture_one : LonelyRunnerConjecture 1 := by
  intro v _ i
  exact ⟨1, one_pos, fun j hji => absurd (Subsingleton.elim j i) hji⟩

end LonelyRunner
