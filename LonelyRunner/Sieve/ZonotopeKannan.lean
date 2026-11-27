module

public import LonelyRunner.Sieve.ProductBoundQ
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option maxHeartbeats 8000000

/-!
# Kannan-2 decoder on a KZ basis (`ρ = 4/5`, freeze `s ≤ 3`)

Babai on a shortest-first KZ/LLL basis fails `ρ ≤ 4/5` at the C1
min-S neighbourhood because extra-slow is first. Kannan-2 keeps that
unimodular Lovász basis and subtracts extra integers on the first two
*basis* vectors (`3×3` plane search), then Babai the rest.

Empirically this has `ρ₃ ≤ 0.80` on C1 near min-S (true lattice
Kannan, not a GS-axis proxy). Freeze 3 + `ρ = 4/5` already has `4/3`
in `ProductBoundQ`. Uniform splice would move `log B` by **23 nats**
(`274.37 → 251.37` at `n = 12`). Large-`t` two-scale exceeds `ρ = 4/5`
(`t ≈ 0.77` has `ρ₃ ≈ 0.93`); the Helly theorem below is the
min-S neighbourhood `0 < t ≤ 3/20` (contains `t = 5/48`). The
unimodular two-scale LLL `W`-GS product beats `flagKRho 12`
(`twoScaleLLL_prod_gt_flagKRho_twelve`). This file does not recertify
`H₀`. Helly shift / `flagBRho` / Kannan-2 decoder live in
`ProductBound.lean`.
-/

namespace LonelyRunner

open scoped BigOperators
open Finset

/-- First KZ vector equals its Gram–Schmidt vector. -/
theorem basis_zero_eq_gs {n d : ℕ} (b : Fin d → Fin n → ℝ) {i : Fin d}
    (hi : i.val = 0) : b i = gramSchmidt b i := by
  rw [eq_sum_gramSchmidt b i]
  have h0 :
      (∑ j : Fin d, if j.1 < i.1 then gsCoeff b i j • gramSchmidt b j else 0) =
        0 :=
    Finset.sum_eq_zero fun j _ => by
      have : ¬ j.1 < i.1 := by omega
      simp [this]
  rw [h0, add_zero]

/-- Second basis vector in the GS plane: `b₁ = g₁ + μ g₀`. -/
theorem basis_one_eq_gs {n d : ℕ} (b : Fin d → Fin n → ℝ) {i : Fin d}
    (hi : i.val = 1) (hd : 0 < d) :
    b i =
      gramSchmidt b i +
        gsCoeff b i ⟨0, hd⟩ • gramSchmidt b ⟨0, hd⟩ := by
  rw [eq_sum_gramSchmidt b i]
  congr 1
  refine (Finset.sum_eq_single (⟨0, hd⟩ : Fin d) ?_ ?_).trans ?_
  · intro j _ hj
    have : ¬ j.1 < i.1 := by
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      omega
    simp [this]
  · intro hnot
    exact absurd (mem_univ _) hnot
  · simp [hi]

/-- Kannan-2 shift in GS coordinates: `δ0 b₀ + δ1 b₁ = (δ0 + δ1 μ) g₀ + δ1 g₁`. -/
theorem kannan2_shift_gs {n d : ℕ} (b : Fin d → Fin n → ℝ)
    (hd : 1 < d) (δ0 δ1 : ℤ) :
    (δ0 : ℝ) • b ⟨0, by omega⟩ + (δ1 : ℝ) • b ⟨1, hd⟩ =
      ((δ0 : ℝ) + (δ1 : ℝ) * gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) •
          gramSchmidt b ⟨0, by omega⟩ +
        (δ1 : ℝ) • gramSchmidt b ⟨1, hd⟩ := by
  have h0 := basis_zero_eq_gs (b := b) (i := ⟨0, by omega⟩) rfl
  have h1 := basis_one_eq_gs (b := b) (i := ⟨1, hd⟩) rfl (by omega)
  rw [h0, h1, smul_add, smul_smul, add_left_comm, add_smul]
  abel

/-- Shifted GS coordinates after subtracting `n0 b₀ + n1 b₁`. -/
def kannan2Theta {r : ℕ} (θ : Fin r → ℝ) (μ : ℝ) (n0 n1 : ℤ) : Fin r → ℝ :=
  fun j =>
    if j.val = 0 then θ j - (n0 : ℝ) - (n1 : ℝ) * μ
    else if j.val = 1 then θ j - (n1 : ℝ)
    else θ j

theorem kannan2Theta_zero {r : ℕ} (hr : 0 < r) (θ : Fin r → ℝ) (μ : ℝ) (n0 n1 : ℤ) :
    kannan2Theta θ μ n0 n1 ⟨0, hr⟩ =
      θ ⟨0, hr⟩ - (n0 : ℝ) - (n1 : ℝ) * μ := by
  simp [kannan2Theta]

theorem kannan2Theta_one {r : ℕ} (hr : 1 < r) (θ : Fin r → ℝ) (μ : ℝ) (n0 n1 : ℤ) :
    kannan2Theta θ μ n0 n1 ⟨1, hr⟩ = θ ⟨1, hr⟩ - (n1 : ℝ) := by
  simp [kannan2Theta]

theorem kannan2Theta_ge_two {r : ℕ} (θ : Fin r → ℝ) (μ : ℝ) (n0 n1 : ℤ)
    {j : Fin r} (hj : 2 ≤ j.val) :
    kannan2Theta θ μ n0 n1 j = θ j := by
  have hne0 : j.val ≠ 0 := by omega
  have hne1 : j.val ≠ 1 := by omega
  simp [kannan2Theta, hne0, hne1]

theorem kannan2Coord_neg_one : kannan2Coord ⟨0, by omega⟩ = -1 := by
  simp [kannan2Coord]

theorem kannan2Coord_zero_val : kannan2Coord ⟨1, by omega⟩ = 0 := by
  simp [kannan2Coord]

theorem kannan2Coord_one : kannan2Coord ⟨2, by omega⟩ = 1 := by
  simp [kannan2Coord]

theorem kannan2Coord_abs_le (i : Fin 3) : |kannan2Coord i| ≤ 1 := by
  fin_cases i <;> simp [kannan2Coord]

/-- Nearest integer with the same convention as Babai (`⌊x + 1/2⌋`). -/
noncomputable def roundZ (x : ℝ) : ℤ :=
  Int.floor (x + 1 / 2)

theorem abs_sub_roundZ (x : ℝ) : |x - (roundZ x : ℝ)| ≤ 1 / 2 := by
  have h1 : (roundZ x : ℝ) ≤ x + 1 / 2 := by
    unfold roundZ
    exact Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (roundZ x : ℝ) + 1 := by
    unfold roundZ
    exact Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- Size-reduce `b₁` against `b₀`. Preserves `g₀` and does not change later
Kannan-2 geometry (`|μ| ≤ 1/2`). -/
noncomputable def sizeReduce01 {n d : ℕ} (b : Fin d → Fin n → ℝ) (hd : 1 < d) :
    Fin d → Fin n → ℝ :=
  fun i =>
    if i.val = 1 then
      b i - (roundZ (gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) : ℝ) • b ⟨0, by omega⟩
    else b i

theorem sizeReduce01_zero {n d : ℕ} (b : Fin d → Fin n → ℝ) (hd : 1 < d) :
    sizeReduce01 b hd ⟨0, by omega⟩ = b ⟨0, by omega⟩ := by
  simp [sizeReduce01]

theorem sizeReduce01_one {n d : ℕ} (b : Fin d → Fin n → ℝ) (hd : 1 < d) :
    sizeReduce01 b hd ⟨1, hd⟩ =
      b ⟨1, hd⟩ -
        (roundZ (gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) : ℝ) • b ⟨0, by omega⟩ := by
  simp [sizeReduce01]

theorem sizeReduce01_gs_zero {n d : ℕ} (b : Fin d → Fin n → ℝ) (hd : 1 < d) :
    gramSchmidt (sizeReduce01 b hd) ⟨0, by omega⟩ =
      gramSchmidt b ⟨0, by omega⟩ := by
  have hval : ((⟨0, by omega⟩ : Fin d).val = 0) := rfl
  rw [← basis_zero_eq_gs (sizeReduce01 b hd) hval, ← basis_zero_eq_gs b hval]
  exact sizeReduce01_zero b hd

/-- After size-reduction, `|μ| ≤ 1/2`. -/
theorem sizeReduce01_mu_le {n d : ℕ} (b : Fin d → Fin n → ℝ) (hd : 1 < d)
    (hpos : 0 < normSq (gramSchmidt b ⟨0, by omega⟩)) :
    |gsCoeff (sizeReduce01 b hd) ⟨1, hd⟩ ⟨0, by omega⟩| ≤ 1 / 2 := by
  have hg0 := sizeReduce01_gs_zero b hd
  have hb0 : b ⟨0, by omega⟩ = gramSchmidt b ⟨0, by omega⟩ :=
    basis_zero_eq_gs b rfl
  have htne : normSq (gramSchmidt b ⟨0, by omega⟩) ≠ 0 := ne_of_gt hpos
  dsimp [gsCoeff]
  rw [hg0, sizeReduce01_one, dotVec_sub_left, dotVec_smul_left, hb0]
  change
    |(dotVec (b ⟨1, hd⟩) (gramSchmidt b ⟨0, by omega⟩) -
          (roundZ (gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) : ℝ) *
            normSq (gramSchmidt b ⟨0, by omega⟩)) /
        normSq (gramSchmidt b ⟨0, by omega⟩)| ≤
      1 / 2
  have hμ :
      (dotVec (b ⟨1, hd⟩) (gramSchmidt b ⟨0, by omega⟩) -
          (roundZ (gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) : ℝ) *
            normSq (gramSchmidt b ⟨0, by omega⟩)) /
        normSq (gramSchmidt b ⟨0, by omega⟩) =
      gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩ -
        (roundZ (gsCoeff b ⟨1, hd⟩ ⟨0, by omega⟩) : ℝ) := by
    dsimp [gsCoeff]
    field_simp [htne]
  rw [hμ]
  exact abs_sub_roundZ _

/-- Babai remainder minus the Kannan-2 plane shift, as a GS combination
`θ₀' g₀ + θ₁' g₁ + ∑_{j≥2} θⱼ gⱼ`. -/
theorem kannan2_residual_eq_gs {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (θ : Fin r → ℝ) (δ0 δ1 : ℤ) :
    (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩) -
        (((δ0 : ℝ) + (δ1 : ℝ) * gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩) •
          gramSchmidt b ⟨0, by omega⟩ +
        (δ1 : ℝ) • gramSchmidt b ⟨1, by omega⟩) =
      ∑ j : Fin r,
        kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩) δ0 δ1 j •
          gramSchmidt b ⟨j.1, by omega⟩ := by
  let μ : ℝ := gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hlt : i0 < i1 := by
    change (0 : ℕ) < 1
    exact Nat.zero_lt_one
  have hne : i0 ≠ i1 := ne_of_lt hlt
  let pair : Finset (Fin r) := {i0, i1}
  have hsub : pair ⊆ univ := subset_univ _
  have hunion : pair ∪ (univ \ pair) = univ := union_sdiff_of_subset hsub
  have hdisj : Disjoint pair (univ \ pair) := disjoint_sdiff
  have hsplit (f : Fin r → Fin n → ℝ) :
      univ.sum f = f i0 + f i1 + (univ \ pair).sum f := by
    conv_lhs => rw [← hunion]
    rw [sum_union hdisj, sum_pair hne]
  let fθ : Fin r → Fin n → ℝ := fun j =>
    θ j • gramSchmidt b ⟨j.1, by omega⟩
  let f' : Fin r → Fin n → ℝ := fun j =>
    kannan2Theta θ μ δ0 δ1 j • gramSchmidt b ⟨j.1, by omega⟩
  have hrest : (univ \ pair).sum fθ = (univ \ pair).sum f' :=
    sum_congr rfl fun x hx => by
      have hx' : x ∉ pair := (mem_sdiff.mp hx).2
      have hne01 : x ≠ i0 ∧ x ≠ i1 := by
        simpa [pair, mem_insert, mem_singleton] using hx'
      have hj : 2 ≤ x.val := by
        have hne0 : x.val ≠ 0 := fun h => hne01.1 (Fin.ext h)
        have hne1 : x.val ≠ 1 := fun h => hne01.2 (Fin.ext h)
        omega
      simp [fθ, f', kannan2Theta_ge_two θ μ δ0 δ1 hj]
  have hf'0 : f' i0 =
      (θ i0 - (δ0 : ℝ) - (δ1 : ℝ) * μ) • gramSchmidt b ⟨0, by omega⟩ := by
    simp [f', i0, kannan2Theta, μ]
  have hf'1 : f' i1 =
      (θ i1 - (δ1 : ℝ)) • gramSchmidt b ⟨1, by omega⟩ := by
    simp [f', i1, kannan2Theta]
  have hθ0 : fθ i0 = θ i0 • gramSchmidt b ⟨0, by omega⟩ := by simp [fθ, i0]
  have hθ1 : fθ i1 = θ i1 • gramSchmidt b ⟨1, by omega⟩ := by simp [fθ, i1]
  calc
    (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩) -
          (((δ0 : ℝ) + (δ1 : ℝ) * μ) • gramSchmidt b ⟨0, by omega⟩ +
            (δ1 : ℝ) • gramSchmidt b ⟨1, by omega⟩) =
        univ.sum fθ -
          (((δ0 : ℝ) + (δ1 : ℝ) * μ) • gramSchmidt b ⟨0, by omega⟩ +
            (δ1 : ℝ) • gramSchmidt b ⟨1, by omega⟩) := rfl
    _ = fθ i0 + fθ i1 + (univ \ pair).sum fθ -
          (((δ0 : ℝ) + (δ1 : ℝ) * μ) • gramSchmidt b ⟨0, by omega⟩ +
            (δ1 : ℝ) • gramSchmidt b ⟨1, by omega⟩) := by
      rw [hsplit fθ]
    _ = fθ i0 + fθ i1 + (univ \ pair).sum f' -
          (((δ0 : ℝ) + (δ1 : ℝ) * μ) • gramSchmidt b ⟨0, by omega⟩ +
            (δ1 : ℝ) • gramSchmidt b ⟨1, by omega⟩) := by
      rw [hrest]
    _ = f' i0 + f' i1 + (univ \ pair).sum f' := by
      rw [hθ0, hθ1, hf'0, hf'1, sub_eq_add_neg]
      simp [sub_smul, add_smul]
      abel
    _ = univ.sum f' := by
      rw [hsplit f']
    _ = ∑ j : Fin r,
          kannan2Theta θ μ δ0 δ1 j • gramSchmidt b ⟨j.1, by omega⟩ := rfl

/-- Residual after Kannan-2 is Babai GS remainder minus the 2D lattice shift
`δ0 b₀ + δ1 b₁ = (δ0 + δ1 μ) g₀ + δ1 g₁`. -/
theorem exists_kannan2_residual_gs {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ) (δ0 δ1 : ℤ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ),
      (∀ j : Fin r, |θ j| ≤ 1 / 2) ∧
        (∑ j : Fin r, (a j - (addKannan2 hr2 k δ0 δ1 j : ℝ)) •
            b ⟨j.1, by omega⟩) =
          ∑ j : Fin r,
            kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩) δ0 δ1 j •
              gramSchmidt b ⟨j.1, by omega⟩ := by
  obtain ⟨k, θ, hθ, hsum⟩ := exists_kannan2_residual b hr2 hr a δ0 δ1
  refine ⟨k, θ, hθ, ?_⟩
  have hd : 1 < d := by omega
  rw [hsum, kannan2_shift_gs b hd δ0 δ1, kannan2_residual_eq_gs b hr2 hr θ δ0 δ1]

/-- Parseval: Kannan-2 residual energy is `∑ (θⱼ')² tⱼ`. -/
theorem kannan2_normSq {n d r : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (hr2 : 2 ≤ r) (hr : r ≤ d)
    (θ : Fin r → ℝ) (δ0 δ1 : ℤ) :
    normSq
        (∑ j : Fin r,
          kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩) δ0 δ1 j •
            gramSchmidt b ⟨j.1, by omega⟩) =
      ∑ j : Fin r,
        (kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩) δ0 δ1 j) ^ 2 *
          normSq (gramSchmidt b ⟨j.1, by omega⟩) := by
  rw [normSq_sum_orthog]
  · refine sum_congr rfl fun j _ => ?_
    rw [normSq_smul]
  · intro i _ j _ hij
    have hij' : (⟨i.1, by omega⟩ : Fin d) ≠ ⟨j.1, by omega⟩ := by
      intro h
      exact hij (Fin.ext (by simpa using congrArg Fin.val h))
    rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb hij',
      mul_zero, mul_zero]

/-- Some pair in `{-1,0,1}²` minimizes a plane cost. -/
theorem exists_kannan2_min (Q : ℤ → ℤ → ℝ) :
    ∃ i j : Fin 3, ∀ i' j' : Fin 3,
      Q (kannan2Coord i) (kannan2Coord j) ≤
        Q (kannan2Coord i') (kannan2Coord j') := by
  obtain ⟨p, _, hp⟩ :=
    (univ : Finset (Fin 3 × Fin 3)).exists_min_image
      (fun p => Q (kannan2Coord p.1) (kannan2Coord p.2)) univ_nonempty
  exact ⟨p.1, p.2, fun i' j' => hp (i', j') (mem_univ _)⟩

/-- Kannan-2 decoder: some `3×3` plane shift minimizing an arbitrary cost
`Q(δ₀, δ₁)` of the residual. Euclidean CS of the leftover is *not*
`ρ ≤ 4/5`; the `4/5` splice uses D-norm Helly. Instantiating `Q` by
D-norm (rather than leftover energy) is the true Kannan-2 decoder. -/
theorem exists_kannan2_decode_of_cost {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ) (Q : ℤ → ℤ → ℝ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ) (i j : Fin 3),
      (∀ t : Fin r, |θ t| ≤ 1 / 2) ∧
        ((∑ t : Fin r,
            (a t - (addKannan2 hr2 k (kannan2Coord i) (kannan2Coord j) t : ℝ)) •
              b ⟨t.1, by omega⟩) =
          ∑ t : Fin r,
            kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩)
                (kannan2Coord i) (kannan2Coord j) t •
              gramSchmidt b ⟨t.1, by omega⟩) ∧
      (∀ i' j' : Fin 3,
          Q (kannan2Coord i) (kannan2Coord j) ≤
            Q (kannan2Coord i') (kannan2Coord j')) := by
  obtain ⟨i, j, hmin⟩ := exists_kannan2_min Q
  obtain ⟨k, θ, hθ, hsum⟩ :=
    exists_kannan2_residual_gs b hr2 hr a (kannan2Coord i) (kannan2Coord j)
  exact ⟨k, θ, i, j, hθ, hsum, hmin⟩

/-- Some Kannan-2 plane shift of a Babai residual, in GS coordinates. -/
theorem exists_kannan2_decode {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ) (i j : Fin 3),
      (∀ t : Fin r, |θ t| ≤ 1 / 2) ∧
        (∑ t : Fin r,
            (a t - (addKannan2 hr2 k (kannan2Coord i) (kannan2Coord j) t : ℝ)) •
              b ⟨t.1, by omega⟩) =
          ∑ t : Fin r,
            kannan2Theta θ (gsCoeff b ⟨1, by omega⟩ ⟨0, by omega⟩)
                (kannan2Coord i) (kannan2Coord j) t •
              gramSchmidt b ⟨t.1, by omega⟩ := by
  obtain ⟨k, θ, i, j, hθ, hsum, _⟩ :=
    exists_kannan2_decode_of_cost b hr2 hr a (fun _ _ => (0 : ℝ))
  exact ⟨k, θ, i, j, hθ, hsum⟩

/-- Mid-star energy of the first two equal-slow A-stars at the `n = 12`
C1 minimizer already beats `(17/36)²` at `ρ = 4/5`. The `17/36` is the
true-Kannan-2 worst D-norm on the `r = 3` Babai cube at this shape
(LLL first two + two mid stars). -/
theorem twoScale_kannan2_d36_sq_le_midEnergy_twelve :
    ((17 / 36 : ℚ) ^ 2) ≤
      (4 / 25 : ℚ) *
        (twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) := by
  dsimp [twoScaleMidLenQ, shapeQQ, c1TwelveT]
  norm_num

/-- Prefix `s = 4` Euclidean-inflated flag vs the same mid-star energy. -/
theorem twoScale_flagBRho_le_midEnergy_twelve_three :
    flagBRho 12 4 ≤
      twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9 := by
  dsimp [flagBRho, flagB, twoScaleMidLenQ, shapeQQ, c1TwelveT]
  norm_num

/-- `17/36 ≤ (4/5)(1/2) √(t₂+t₃)` at the n=12 C1 minimizer (Kannan-2 D-norm
vs mid-star energy). -/
theorem twoScale_seventeen36_le_rho80_half_sqrt_mid :
    (17 / 36 : ℝ) ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) := by
  have hE :
      (0 : ℝ) ≤
        ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) := by
    exact_mod_cast
      (show (0 : ℚ) ≤ twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9 by
        dsimp [twoScaleMidLenQ, shapeQQ, c1TwelveT]; norm_num)
  have hsq :
      ((17 / 36 : ℝ) ^ 2) ≤
        (4 / 25 : ℝ) *
          ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) := by
    dsimp [twoScaleMidLenQ, shapeQQ, c1TwelveT]
    push_cast
    norm_num
  have hnn : 0 ≤ (17 / 36 : ℝ) := by norm_num
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hL : Real.sqrt ((17 / 36 : ℝ) ^ 2) = 17 / 36 := by
    rw [Real.sqrt_sq hnn]
  have h425 : Real.sqrt (4 / 25 : ℝ) = (2 / 5 : ℝ) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    norm_num
  have hR :
      Real.sqrt
          ((4 / 25 : ℝ) *
            ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9)) =
        (2 / 5 : ℝ) *
          Real.sqrt ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 25), h425]
  have h25 : (4 / 5 : ℝ) * (1 / 2) = (2 / 5 : ℝ) := by norm_num
  rw [hL] at hsqrt
  rw [hR] at hsqrt
  rwa [h25]

/-- If the prefix energy is at least the two mid-star lengths, Kannan-2's
`17/36` D-norm is `≤ (4/5)(1/2)√E`. -/
theorem twoScale_seventeen36_le_rho80_half_sqrt {E : ℝ} (_hE : 0 ≤ E)
    (hle : ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) ≤ E) :
    (17 / 36 : ℝ) ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E := by
  have hmid := twoScale_seventeen36_le_rho80_half_sqrt_mid
  have hsqrt : Real.sqrt ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) ≤
      Real.sqrt E :=
    Real.sqrt_le_sqrt hle
  have hpos : 0 ≤ (4 / 5 : ℝ) * (1 / 2) := by norm_num
  nlinarith [Real.sqrt_nonneg E]

/-- θ₁-coefficient of the n=12 rank-2 mid-star residual. -/
def star2AQ (k : ℕ) : ℚ :=
  if k = 0 ∨ k = 11 then 0
  else if k = 1 then (9 / 10 : ℚ)
  else (-1 / 10 : ℚ)

def star2BQ (k : ℕ) : ℚ :=
  if k = 0 ∨ k = 11 ∨ k = 1 then 0
  else if k = 2 then (8 / 9 : ℚ)
  else (-1 / 9 : ℚ)

def twoScaleVQ (k : ℕ) : ℚ :=
  if k = 0 then 1
  else if k = 11 then c1TwelveE
  else c1TwelveT

noncomputable def star2A (i : Fin 12) : ℝ := (star2AQ i.val : ℝ)
noncomputable def star2B (i : Fin 12) : ℝ := (star2BQ i.val : ℝ)
noncomputable def twoScaleVTwelve (i : Fin 12) : ℝ := (twoScaleVQ i.val : ℝ)

noncomputable def star2Residual (θ1 θ2 : ℝ) (i : Fin 12) : ℝ :=
  star2A i * θ1 + star2B i * θ2

theorem twoScaleVTwelve_pos (i : Fin 12) : 0 < twoScaleVTwelve i := by
  dsimp [twoScaleVTwelve, twoScaleVQ, c1TwelveT, c1TwelveE]
  split_ifs <;> norm_num

/-- Pairwise covering for rank-2 mid-stars at `t = 5/48`, `ε = 5/566`.
M1-vs-M2 is tight (`17/36`). -/
theorem star2_pair_q (i j : Fin 12) :
    (|twoScaleVQ i.val * star2AQ j.val - twoScaleVQ j.val * star2AQ i.val| +
        |twoScaleVQ i.val * star2BQ j.val - twoScaleVQ j.val * star2BQ i.val|) / 2 ≤
      (17 / 36 : ℚ) * (twoScaleVQ i.val + twoScaleVQ j.val) := by
  set_option maxHeartbeats 4000000 in
    fin_cases i <;> fin_cases j <;>
      simp [twoScaleVQ, star2AQ, star2BQ, c1TwelveT, c1TwelveE] <;> norm_num

theorem star2_pair_le (i j : Fin 12) :
    (|twoScaleVTwelve i * star2A j - twoScaleVTwelve j * star2A i| +
        |twoScaleVTwelve i * star2B j - twoScaleVTwelve j * star2B i|) / 2 ≤
      (17 / 36 : ℝ) * (twoScaleVTwelve i + twoScaleVTwelve j) := by
  have hq := star2_pair_q i j
  have hcast : (|twoScaleVTwelve i * star2A j - twoScaleVTwelve j * star2A i| +
        |twoScaleVTwelve i * star2B j - twoScaleVTwelve j * star2B i|) / 2 =
      ((|twoScaleVQ i.val * star2AQ j.val - twoScaleVQ j.val * star2AQ i.val| +
          |twoScaleVQ i.val * star2BQ j.val - twoScaleVQ j.val * star2BQ i.val|) / 2 : ℚ) := by
    simp [star2A, star2B, twoScaleVTwelve, Rat.cast_abs]
  have hrhs : (17 / 36 : ℝ) * (twoScaleVTwelve i + twoScaleVTwelve j) =
      ((17 / 36 : ℚ) * (twoScaleVQ i.val + twoScaleVQ j.val) : ℚ) := by
    simp [twoScaleVTwelve]
  rw [hcast, hrhs]
  exact_mod_cast hq

theorem star2_pairwise (θ1 θ2 : ℝ)
    (h1 : |θ1| ≤ 1 / 2) (h2 : |θ2| ≤ 1 / 2) (i j : Fin 12) :
    |twoScaleVTwelve i * star2Residual θ1 θ2 j -
        twoScaleVTwelve j * star2Residual θ1 θ2 i| ≤
      (17 / 36 : ℝ) * (twoScaleVTwelve i + twoScaleVTwelve j) := by
  have hlin :
      twoScaleVTwelve i * star2Residual θ1 θ2 j -
          twoScaleVTwelve j * star2Residual θ1 θ2 i =
        (twoScaleVTwelve i * star2A j - twoScaleVTwelve j * star2A i) * θ1 +
          (twoScaleVTwelve i * star2B j - twoScaleVTwelve j * star2B i) * θ2 := by
    simp [star2Residual]
    ring
  set A := twoScaleVTwelve i * star2A j - twoScaleVTwelve j * star2A i
  set B := twoScaleVTwelve i * star2B j - twoScaleVTwelve j * star2B i
  have habs : |A * θ1 + B * θ2| ≤ (|A| + |B|) / 2 := by
    have htri : |A * θ1 + B * θ2| ≤ |A * θ1| + |B * θ2| := abs_add_le _ _
    have h1' : |A * θ1| ≤ |A| * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h2' : |B * θ2| ≤ |B| * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have : |A| * (1 / 2) + |B| * (1 / 2) = (|A| + |B|) / 2 := by ring
    linarith
  have hpair := star2_pair_le i j
  rw [hlin]
  exact le_trans habs hpair

/-- Rank-2 mid-star Babai box has D-norm `≤ 17/36` on the n=12 C1 two-scale
spike (tight at opposite-sign corners). Kannan-2 reduces the extra-slow
plane to this residual. -/
theorem twoScale_star2_d_le_seventeen36 (θ1 θ2 : ℝ)
    (h1 : |θ1| ≤ 1 / 2) (h2 : |θ2| ≤ 1 / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |star2Residual θ1 θ2 k + c * twoScaleVTwelve k| ≤ (17 / 36 : ℝ) := by
  refine exists_shift_of_pairwise (n := 12) (by omega) twoScaleVTwelve_pos
    (by norm_num : (0 : ℝ) ≤ 17 / 36) ?_
  intro i j
  exact star2_pairwise θ1 θ2 h1 h2 i j

/-- Gap at Euclidean prefix `s = 4` is `< 17/36`. -/
theorem gap_four_lt_seventeen36 :
    (4 : ℝ) / (((12 : ℝ) + 1) * (((12 : ℝ) + 1) - 4)) < (17 / 36 : ℝ) := by
  norm_num

/-- Packing + rank-2 D-norm ⇒ `flagBRho 12 4 <` mid-star energy. -/
theorem twoScale_flagBRho_four_lt_of_star2_d {E : ℝ}
    (hE : 0 ≤ E)
    (hle : ↑(twoScaleMidLenQ c1TwelveT 10 + twoScaleMidLenQ c1TwelveT 9) ≤ E) :
    (flagBRho 12 4 : ℝ) < E := by
  have hD0 : 0 ≤ (17 / 36 : ℝ) := by norm_num
  have hD := twoScale_seventeen36_le_rho80_half_sqrt hE hle
  exact flagBRho_lt_of_gap_lt_rho80 (n := 12) (s := 4) (by omega) (by omega)
    hE hD0 hD gap_four_lt_seventeen36

/-- Unscaled mid-star `j` (1-indexed) on the n=12 two-scale spike. -/
def starCoeffQ (j i : ℕ) : ℚ :=
  if j = 0 ∨ 11 ≤ j ∨ i = 0 ∨ i = 11 then 0
  else if i = j then
    ((11 - j : ℕ) : ℚ)⁻¹ * (((11 - j : ℕ) : ℚ) - 1)
  else if j < i ∧ i ≤ 10 then
    -((11 - j : ℕ) : ℚ)⁻¹
  else 0

def starPairAbsSumQ (r : ℕ) (i j : Fin 12) : ℚ :=
  ∑ k ∈ Icc 1 r,
    |twoScaleVQ i.val * starCoeffQ k j.val -
      twoScaleVQ j.val * starCoeffQ k i.val|

def twoScaleMidEnergyQ (r : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 r, twoScaleMidLenQ c1TwelveT (11 - k)

theorem icc_1_2 : Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
theorem icc_1_3 : Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
theorem icc_1_4 : Icc (1 : ℕ) 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
theorem icc_1_5 : Icc (1 : ℕ) 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
theorem icc_1_6 : Icc (1 : ℕ) 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
theorem icc_1_7 : Icc (1 : ℕ) 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
theorem icc_1_8 : Icc (1 : ℕ) 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
theorem icc_1_9 : Icc (1 : ℕ) 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide

def twoScaleMidEnergyQVal : Fin 8 → ℚ
  | ⟨0, _⟩ => 20608 / 13795
  | ⟨1, _⟩ => 30688 / 13795
  | ⟨2, _⟩ => 283936 / 96565
  | ⟨3, _⟩ => 351136 / 96565
  | ⟨4, _⟩ => 13408 / 3115
  | ⟨5, _⟩ => 476128 / 96565
  | ⟨6, _⟩ => 529888 / 96565
  | ⟨7, _⟩ => 570208 / 96565

theorem twoScaleMidEnergyQ_eq (r : Fin 8) :
    twoScaleMidEnergyQ (r.val + 2) = twoScaleMidEnergyQVal r := by
  fin_cases r <;>
    (simp [twoScaleMidEnergyQ, twoScaleMidEnergyQVal, twoScaleMidLenQ, shapeQQ,
      c1TwelveT, icc_1_2, icc_1_3, icc_1_4, icc_1_5, icc_1_6, icc_1_7, icc_1_8,
      icc_1_9];
     norm_num)

noncomputable def starRResidual (r : ℕ) (θ : ℕ → ℝ) (i : Fin 12) : ℝ :=
  ∑ k ∈ Icc 1 r, θ k * (starCoeffQ k i.val : ℝ)

theorem star2AQ_eq_coeff (i : Fin 12) : star2AQ i.val = starCoeffQ 1 i.val := by
  fin_cases i <;> simp [star2AQ, starCoeffQ] <;> norm_num

theorem star2BQ_eq_coeff (i : Fin 12) : star2BQ i.val = starCoeffQ 2 i.val := by
  fin_cases i <;> simp [star2BQ, starCoeffQ] <;> norm_num

theorem starRResidual_two (θ1 θ2 : ℝ) (i : Fin 12) :
    starRResidual 2 (fun k => if k = 1 then θ1 else if k = 2 then θ2 else 0) i =
      star2Residual θ1 θ2 i := by
  simp [starRResidual, star2Residual, star2A, star2B, icc_1_2, star2AQ_eq_coeff,
    star2BQ_eq_coeff]
  ring

theorem starCoeffQ_eq_twoScaleStarVec {j : ℕ}
    (hj : 0 < j) (hj10 : j ≤ 10) (i : Fin 12) :
    (starCoeffQ j i.val : ℝ) =
      twoScaleStarVec (n := 12) (by omega : 1 < 12) j i := by
  have : 1 ≤ j := Nat.succ_le_of_lt hj
  interval_cases j <;> fin_cases i <;>
    simp [starCoeffQ, twoScaleStarVec, spikeStarVec] <;> norm_num

theorem starRResidual_eq_twoScale {r : ℕ} (_hr : 0 < r) (hr10 : r ≤ 10)
    (θ : ℕ → ℝ) (i : Fin 12) :
    starRResidual r θ i =
      twoScaleStarResidual (n := 12) (by omega : 1 < 12) r θ i := by
  unfold starRResidual twoScaleStarResidual
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : 1 ≤ k ∧ k ≤ r := by simpa [mem_Icc] using hk
  have hj : 0 < k := Nat.succ_le_iff.mp hmem.1
  have hj10 : k ≤ 10 := le_trans hmem.2 hr10
  rw [starCoeffQ_eq_twoScaleStarVec hj hj10 i]

/-- Pairwise L1 covering squared: `D ≤ (4/5)(1/2)√E` on mid-star prefixes
of length `2..9` (GS prefixes `s = 4..11`) at the n=12 C1 minimizer. -/
theorem starR_pair_sq (r : Fin 8) (i j : Fin 12) :
    starPairAbsSumQ (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyQ (r.val + 2) *
        (twoScaleVQ i.val + twoScaleVQ j.val) ^ 2 := by
  rw [twoScaleMidEnergyQ_eq]
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [starPairAbsSumQ, starCoeffQ, twoScaleVQ, twoScaleMidEnergyQVal,
      icc_1_2, icc_1_3, icc_1_4, icc_1_5, icc_1_6, icc_1_7, icc_1_8, icc_1_9,
      c1TwelveT, c1TwelveE] <;> norm_num

theorem twoScaleMidEnergyQ_pos (r : Fin 8) :
    0 < twoScaleMidEnergyQ (r.val + 2) := by
  rw [twoScaleMidEnergyQ_eq]
  fin_cases r <;> (dsimp [twoScaleMidEnergyQVal]; norm_num)

theorem starR_l1_le_rho80 (r : Fin 8) (i j : Fin 12) :
    (starPairAbsSumQ (r.val + 2) i j : ℝ) / 2 ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
          (twoScaleVTwelve i + twoScaleVTwelve j) := by
  have hE : 0 ≤ (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    Rat.cast_nonneg.mpr (le_of_lt (twoScaleMidEnergyQ_pos r))
  have hV : 0 ≤ twoScaleVTwelve i + twoScaleVTwelve j :=
    add_nonneg (le_of_lt (twoScaleVTwelve_pos i)) (le_of_lt (twoScaleVTwelve_pos j))
  have hsq := starR_pair_sq r i j
  have hsqR :
      ((starPairAbsSumQ (r.val + 2) i j : ℝ) ^ 2) ≤
        (16 / 25 : ℝ) * (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
          (twoScaleVTwelve i + twoScaleVTwelve j) ^ 2 := by
    simpa [twoScaleVTwelve] using (Rat.cast_le (K := ℝ)).mpr hsq
  have hS0 : 0 ≤ (starPairAbsSumQ (r.val + 2) i j : ℝ) :=
    Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsqR
  have hL : Real.sqrt ((starPairAbsSumQ (r.val + 2) i j : ℝ) ^ 2) =
      (starPairAbsSumQ (r.val + 2) i j : ℝ) := Real.sqrt_sq hS0
  have h425 : Real.sqrt (16 / 25 : ℝ) = (4 / 5 : ℝ) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    norm_num
  have hR :
      Real.sqrt
          ((16 / 25 : ℝ) * (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
            (twoScaleVTwelve i + twoScaleVTwelve j) ^ 2) =
        (4 / 5 : ℝ) * Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
          (twoScaleVTwelve i + twoScaleVTwelve j) := by
    have hassoc :
        (16 / 25 : ℝ) * (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
            (twoScaleVTwelve i + twoScaleVTwelve j) ^ 2 =
          (16 / 25 : ℝ) *
            ((twoScaleMidEnergyQ (r.val + 2) : ℝ) *
              (twoScaleVTwelve i + twoScaleVTwelve j) ^ 2) := by
      ring
    have h1 := Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 / 25)
      ((twoScaleMidEnergyQ (r.val + 2) : ℝ) *
        (twoScaleVTwelve i + twoScaleVTwelve j) ^ 2)
    have h2 := Real.sqrt_mul hE ((twoScaleVTwelve i + twoScaleVTwelve j) ^ 2)
    rw [hassoc, h1, h425, h2, Real.sqrt_sq hV]
    ring
  nlinarith

theorem starR_pairwise (r : Fin 8) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) (i j : Fin 12) :
    |twoScaleVTwelve i * starRResidual (r.val + 2) θ j -
        twoScaleVTwelve j * starRResidual (r.val + 2) θ i| ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) *
          (twoScaleVTwelve i + twoScaleVTwelve j) := by
  have hlin :
      twoScaleVTwelve i * starRResidual (r.val + 2) θ j -
          twoScaleVTwelve j * starRResidual (r.val + 2) θ i =
        ∑ k ∈ Icc 1 (r.val + 2),
          θ k * ((twoScaleVQ i.val * starCoeffQ k j.val -
              twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ) := by
    simp [starRResidual, twoScaleVTwelve, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htri :
      |∑ k ∈ Icc 1 (r.val + 2),
          θ k * ((twoScaleVQ i.val * starCoeffQ k j.val -
              twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        ∑ k ∈ Icc 1 (r.val + 2),
          |θ k * ((twoScaleVQ i.val * starCoeffQ k j.val -
              twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ k ∈ Icc 1 (r.val + 2),
      |θ k * ((twoScaleVQ i.val * starCoeffQ k j.val -
          twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        (1 / 2) * |((twoScaleVQ i.val * starCoeffQ k j.val -
            twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| := by
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ k hk) (abs_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  have hhalf :
      ∑ k ∈ Icc 1 (r.val + 2),
          (1 / 2) * |((twoScaleVQ i.val * starCoeffQ k j.val -
              twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| =
        (starPairAbsSumQ (r.val + 2) i j : ℝ) / 2 := by
    dsimp [starPairAbsSumQ]
    have hmul :=
      Finset.mul_sum (Icc 1 (r.val + 2))
        (fun k =>
          |((twoScaleVQ i.val * starCoeffQ k j.val -
              twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)|)
        (1 / 2 : ℝ)
    simp [Rat.cast_sum, Rat.cast_abs] at hmul ⊢
    linarith [hmul]
  have habs : |∑ k ∈ Icc 1 (r.val + 2),
        θ k * ((twoScaleVQ i.val * starCoeffQ k j.val -
            twoScaleVQ j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
      (starPairAbsSumQ (r.val + 2) i j : ℝ) / 2 := by
    linarith
  rw [hlin]
  exact le_trans habs (starR_l1_le_rho80 r i j)

/-- Kannan-2 leftover on mid-star prefixes of length `2..9` has D-norm
`≤ (4/5)(1/2)√E`. -/
theorem twoScale_starR_d_le_rho80 (r : Fin 8) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 2) θ k + c * twoScaleVTwelve k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
  have hε : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine exists_shift_of_pairwise (n := 12) (by omega) twoScaleVTwelve_pos hε ?_
  intro i j
  exact starR_pairwise r θ hθ i j

/-- Kannan-2 extra-slow leftover is a multiple of `v` on equal mids, so it
does not change D-norm. -/
theorem twoScale_kannan2_leftover_d_le (r : Fin 8) (θ : ℕ → ℝ) (lam : ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 2) θ k + lam * twoScaleVTwelve k +
          c * twoScaleVTwelve k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
  obtain ⟨c, hc⟩ := twoScale_starR_d_le_rho80 r θ hθ
  exact (exists_shift_iff_add_smul_v (e := starRResidual (r.val + 2) θ)
      (v := twoScaleVTwelve) (ε := (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ)) (lam := lam)).mpr ⟨c, hc⟩

theorem twoScaleStarResidual_eq_starR {r : ℕ} (hr : 0 < r) (hr10 : r ≤ 10)
    (θ : ℕ → ℝ) (i : Fin 12) :
    twoScaleStarResidual (n := 12) (by omega : 1 < 12) r θ i =
      starRResidual r θ i :=
  (starRResidual_eq_twoScale hr hr10 θ i).symm

theorem gap_s_sq_lt_rho80_midEnergy (r : Fin 8) :
    ((r.val + 4 : ℚ) /
        (((12 : ℚ) + 1) * ((12 : ℚ) + 1 - (r.val + 4 : ℚ)))) ^ 2 <
      (4 / 25 : ℚ) * twoScaleMidEnergyQ (r.val + 2) := by
  rw [twoScaleMidEnergyQ_eq]
  fin_cases r <;> (dsimp [twoScaleMidEnergyQVal]; norm_num)

/-- Gap at GS prefix `s = rank+2` (`s = 4..11`) is below the `ρ = 4/5` cap
on the corresponding mid-star energy. -/
theorem gap_s_lt_rho80_midEnergy (r : Fin 8) :
    ((r.val + 4 : ℕ) : ℝ) /
        ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) - ((r.val + 4 : ℕ) : ℝ))) <
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    Rat.cast_nonneg.mpr (le_of_lt (twoScaleMidEnergyQ_pos r) : (0 : ℚ) ≤ _)
  have hsq := gap_s_sq_lt_rho80_midEnergy r
  have hsqR :
      (((r.val + 4 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) - ((r.val + 4 : ℕ) : ℝ)))) ^ 2 <
        (4 / 25 : ℝ) * (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hsq
    simpa [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_one, Nat.cast_add] using this
  have hcap :
      ((4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ)) ^ 2 =
        (4 / 25 : ℝ) * (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE]
    ring
  have hgap0 : 0 ≤
      ((r.val + 4 : ℕ) : ℝ) /
        ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) - ((r.val + 4 : ℕ) : ℝ))) := by
    have hd1 : (0 : ℝ) < ((12 : ℕ) : ℝ) + 1 := by norm_num
    have hd2 : (0 : ℝ) < (((12 : ℕ) : ℝ) + 1) - ((r.val + 4 : ℕ) : ℝ) := by
      have hlt : r.val + 4 < 12 + 1 := by omega
      have hcast : ((r.val + 4 : ℕ) : ℝ) < ((12 : ℕ) : ℝ) + 1 := by
        push_cast
        exact_mod_cast hlt
      exact sub_pos.mpr hcast
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
  nlinarith [Real.sqrt_nonneg (twoScaleMidEnergyQ (r.val + 2) : ℝ)]

/-- Packing: `flagBRho 12 s <` mid-star energy for every `ρ`-prefix. -/
theorem twoScale_flagBRho_lt_midEnergy (r : Fin 8) :
    (flagBRho 12 (r.val + 4) : ℝ) <
      (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr (twoScaleMidEnergyQ_pos r))
  have hD0 : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD : (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) := le_rfl
  have hs : 3 < r.val + 4 := by omega
  have hsn : r.val + 4 < 12 + 1 := by omega
  exact flagBRho_lt_of_gap_lt_rho80 hs hsn hE hD0 hD (gap_s_lt_rho80_midEnergy r)

/-- Kannan-2 leftover `star + λ v` has D-norm `≤ (4/5)(1/2)√E` and that
energy already beats `flagBRho 12 s` at every ρ-prefix. -/
theorem twoScale_leftover_beats_flagBRho (r : Fin 8) (θ : ℕ → ℝ) (lam : ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |starRResidual (r.val + 2) θ k + lam * twoScaleVTwelve k +
            c * twoScaleVTwelve k| ≤
          (4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ)) ∧
      (flagBRho 12 (r.val + 4) : ℝ) <
        (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
  ⟨twoScale_kannan2_leftover_d_le r θ lam hθ, twoScale_flagBRho_lt_midEnergy r⟩

/-- Helly + numeric gap packaged as the ProductBound Step 5 ρ-splice
on the n=12 two-scale mid-star leftover (no extra-slow `λ`). -/
theorem twoScale_helly_shift_beats_flagBRho (r : Fin 8) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |starRResidual (r.val + 2) θ k + c * twoScaleVTwelve k| ≤
          (4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ)) ∧
      (flagBRho 12 (r.val + 4) : ℝ) <
        (twoScaleMidEnergyQ (r.val + 2) : ℝ) := by
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr (twoScaleMidEnergyQ_pos r))
  have hs : 3 < r.val + 4 := by omega
  have hsn : r.val + 4 < 12 + 1 := by omega
  exact helly_shift_beats_flagBRho (n := 12) (s := r.val + 4)
    (by omega) hs hsn twoScaleVTwelve_pos hE (starR_pairwise r θ hθ)
    (gap_s_lt_rho80_midEnergy r)

/-- Integer change-of-basis from the standard projected generators
`π(sᵢ eᵢ)` (`i = 0..10`) to the LLL/KZ basis of the n=12 two-scale
spike. First two columns are the extra-slow plane; columns `2..10`
are the mid A-stars. `det = 1`, so this is a genuine lattice basis
(unlike the delayed-star flag). -/
def twoScaleLLLEntry (i j : Fin 11) : ℤ :=
  if j.val = 0 then
    if i.val = 0 then 10 else 1
  else if j.val = 1 then
    if i.val = 0 then -19 else -2
  else if i.val = 0 then 1
  else if i.val + 1 = j.val then 1
  else 0

def twoScaleLLLU : Matrix (Fin 11) (Fin 11) ℤ := twoScaleLLLEntry

/-- 10×10 minor after replacing LLL column 1 by `e₀` and deleting that
column together with row 0: first column all-ones, then `I₉` on the
leading 9 rows. -/
def twoScaleLLLMinor : Matrix (Fin 10) (Fin 10) ℤ := fun a b =>
  if b.val = 0 then 1
  else if a.val + 1 = b.val then 1
  else 0

theorem twoScaleLLLMinor_row9 (b : Fin 10) :
    twoScaleLLLMinor 9 b = if b.val = 0 then 1 else 0 := by
  simp [twoScaleLLLMinor]
  split_ifs <;> omega

theorem twoScaleLLLMinor_id :
    Matrix.submatrix twoScaleLLLMinor (9 : Fin 10).succAbove
        (0 : Fin 10).succAbove =
      (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [twoScaleLLLMinor, Fin.succAbove, Fin.succ, Matrix.submatrix]

theorem twoScaleLLLMinor_det : twoScaleLLLMinor.det = -1 := by
  rw [Matrix.det_succ_row twoScaleLLLMinor 9]
  have hsum :
      (∑ j : Fin 10,
          (-1 : ℤ) ^ ((9 : Fin 10).val + j.val) *
            twoScaleLLLMinor 9 j *
              (Matrix.submatrix twoScaleLLLMinor (9 : Fin 10).succAbove
                j.succAbove).det) =
        (-1 : ℤ) ^ ((9 : Fin 10).val + 0) *
          twoScaleLLLMinor 9 0 *
            (Matrix.submatrix twoScaleLLLMinor (9 : Fin 10).succAbove
              (0 : Fin 10).succAbove).det := by
    refine Finset.sum_eq_single (0 : Fin 10) ?_ ?_
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have : twoScaleLLLMinor 9 j = 0 := by
        simp [twoScaleLLLMinor_row9, hj0]
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum, twoScaleLLLMinor_id]
  simp [twoScaleLLLMinor_row9, Matrix.det_one]

theorem twoScaleLLLU_col1_add (i : Fin 11) :
    twoScaleLLLU i ⟨1, by omega⟩ + 2 * twoScaleLLLU i ⟨0, by omega⟩ =
      if i.val = 0 then 1 else 0 := by
  fin_cases i <;> simp [twoScaleLLLU, twoScaleLLLEntry]

theorem twoScaleLLLU_det : twoScaleLLLU.det = 1 := by
  let i0 : Fin 11 := ⟨0, by omega⟩
  let i1 : Fin 11 := ⟨1, by omega⟩
  have hi0 : i0.val = 0 := rfl
  have hi1 : i1.val = 1 := rfl
  have hne : i1 ≠ i0 := by decide
  have hdet :=
    Matrix.det_updateCol_add_smul_self (A := twoScaleLLLU) hne (2 : ℤ)
  let M : Matrix (Fin 11) (Fin 11) ℤ :=
    twoScaleLLLU.updateCol i1 fun k =>
      twoScaleLLLU k i1 + (2 : ℤ) • twoScaleLLLU k i0
  have hMdet : M.det = twoScaleLLLU.det := hdet
  have hMcol : ∀ k, M k i1 = if k.val = 0 then 1 else 0 := by
    intro k
    change twoScaleLLLU k i1 + 2 * twoScaleLLLU k i0 =
      if k.val = 0 then 1 else 0
    simpa [i0, i1] using twoScaleLLLU_col1_add k
  rw [← hMdet, Matrix.det_succ_column (n := 10) M i1]
  have honly :
      (∑ i : Fin 11,
          (-1 : ℤ) ^ (i.val + i1.val) * M i i1 *
            (M.submatrix i.succAbove i1.succAbove).det) =
        (-1 : ℤ) ^ (i0.val + i1.val) * M i0 i1 *
          (M.submatrix i0.succAbove i1.succAbove).det := by
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro i _ hne0
      have hi : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have : M i i1 = 0 := by simp [hMcol i, hi]
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [honly]
  have hM01 : M i0 i1 = 1 := by simp [hMcol, hi0]
  have hsign : ((-1 : ℤ) ^ (i0.val + i1.val)) = -1 := by
    simp [hi0, hi1]
  have hminor :
      M.submatrix i0.succAbove i1.succAbove = twoScaleLLLMinor := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [twoScaleLLLMinor, M, i0, i1, twoScaleLLLU, twoScaleLLLEntry,
        Fin.succAbove, Matrix.updateCol]
  rw [hM01, hsign, hminor, twoScaleLLLMinor_det]
  norm_num

theorem twoScaleLLLU_unimodular : |twoScaleLLLU.det| = 1 := by
  rw [twoScaleLLLU_det]
  norm_num

/-- Diagonal Allikvere weights on the n=12 two-scale spike. -/
def twoScaleQTwelve (i : ℕ) : ℚ :=
  if i = 0 then 2
  else if i = 11 then shapeQQ c1TwelveE
  else shapeQQ c1TwelveT

def wdotQF (x y : Fin 12 → ℚ) : ℚ :=
  ∑ i : Fin 12, x i * y i / twoScaleQTwelve i.val

def starVecQ (j : ℕ) (i : Fin 12) : ℚ :=
  starCoeffQ j i.val

def twoScaleNQTwelve : ℚ :=
  twoScaleNQ 12 c1TwelveT c1TwelveE

/-- Unscaled projected generator `π(e_k)` for `k = 0..10`. -/
def twoScalePiUn (k i : ℕ) : ℚ :=
  (if i = k then 1 else 0) -
    twoScaleVQ k / (twoScaleQTwelve k * twoScaleNQTwelve) * twoScaleVQ i

/-- Unscaled LLL basis: `B₀ U`. -/
def twoScaleLLLUnscaled (j : Fin 11) (i : Fin 12) : ℚ :=
  ∑ k : Fin 11, (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val

theorem twoScaleQTwelve_mid {i : ℕ} (h0 : i ≠ 0) (h11 : i ≠ 11) :
    twoScaleQTwelve i = shapeQQ c1TwelveT := by
  simp [twoScaleQTwelve, h0, h11]

theorem twoScaleLLLU_ge_two (j k : Fin 11) (hj : 2 ≤ j.val) :
    twoScaleLLLU k j =
      (if k.val = 0 then 1 else 0) +
        if k.val + 1 = j.val then 1 else 0 := by
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  simp [twoScaleLLLU, twoScaleLLLEntry, hj0, hj1]
  split_ifs <;> omega

/-- Columns `j ≥ 2` are `π(e₀) + π(e_{j-1})`. -/
theorem twoScaleLLLUnscaled_ge_two (j : Fin 11) (hj : 2 ≤ j.val) (i : Fin 12) :
    twoScaleLLLUnscaled j i =
      twoScalePiUn 0 i.val + twoScalePiUn (j.val - 1) i.val := by
  let i0 : Fin 11 := ⟨0, by omega⟩
  let i1 : Fin 11 := ⟨j.val - 1, by omega⟩
  have hi0 : i0.val = 0 := rfl
  have hi1 : i1.val = j.val - 1 := rfl
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    omega
  have hU0 : twoScaleLLLU i0 j = 1 := by
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    simp [twoScaleLLLU, twoScaleLLLEntry, i0, hj0, hj1]
  have hU1 : twoScaleLLLU i1 j = 1 := by
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have hne0 : i1.val ≠ 0 := by omega
    have hpeak : i1.val + 1 = j.val := by omega
    simp [twoScaleLLLU, twoScaleLLLEntry, hj0, hj1, hne0, hpeak]
  have hUrest : ∀ k : Fin 11, k ≠ i0 → k ≠ i1 → twoScaleLLLU k j = 0 := by
    intro k hk0 hk1
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have hkval0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have hpeak : k.val + 1 ≠ j.val := fun h => hk1 (Fin.ext (by omega))
    simp [twoScaleLLLU, twoScaleLLLEntry, hj0, hj1, hkval0, hpeak]
  unfold twoScaleLLLUnscaled
  have hpair :
      (∑ k : Fin 11, (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val) =
        (twoScaleLLLU i0 j : ℚ) * twoScalePiUn i0.val i.val +
          (twoScaleLLLU i1 j : ℚ) * twoScalePiUn i1.val i.val := by
    have hsub : ({i0, i1} : Finset (Fin 11)) ⊆ univ := subset_univ _
    have hrest : ∀ x ∈ (univ : Finset (Fin 11)),
        x ∉ ({i0, i1} : Finset (Fin 11)) →
          (twoScaleLLLU x j : ℚ) * twoScalePiUn x.val i.val = 0 := by
      intro x _ hx
      have hx' : x ≠ i0 ∧ x ≠ i1 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx
      simp [hUrest x hx'.1 hx'.2]
    have hpair' : ({i0, i1} : Finset (Fin 11)).sum
        (fun k => (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val) =
        (twoScaleLLLU i0 j : ℚ) * twoScalePiUn i0.val i.val +
          (twoScaleLLLU i1 j : ℚ) * twoScalePiUn i1.val i.val :=
      Finset.sum_pair hne
    calc
      (∑ k : Fin 11, (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val) =
          univ.sum (fun k => (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val) :=
        rfl
      _ = ({i0, i1} : Finset (Fin 11)).sum
            (fun k => (twoScaleLLLU k j : ℚ) * twoScalePiUn k.val i.val) :=
        (Finset.sum_subset hsub hrest).symm
      _ = (twoScaleLLLU i0 j : ℚ) * twoScalePiUn i0.val i.val +
            (twoScaleLLLU i1 j : ℚ) * twoScalePiUn i1.val i.val := hpair'
  rw [hpair, hU0, hU1, hi0, hi1]
  push_cast
  ring

theorem star_sum_mids_fin (j : Fin 10) :
    (∑ i : Fin 12, starCoeffQ (j.val + 1) i.val) = 0 := by
  fin_cases j <;>
    (repeat rw [Fin.sum_univ_succ]; dsimp [starCoeffQ]; norm_num)

theorem star_sum_mids (j : ℕ) (hj : 0 < j) (hj10 : j ≤ 10) :
    (∑ i : Fin 12, starCoeffQ j i.val) = 0 := by
  have hj' : j - 1 < 10 := by omega
  have hval : (⟨j - 1, hj'⟩ : Fin 10).val = j - 1 := rfl
  have hjeq : j = (⟨j - 1, hj'⟩ : Fin 10).val + 1 := by
    rw [hval]; omega
  rw [hjeq]
  exact star_sum_mids_fin ⟨j - 1, hj'⟩

/-- Mid-stars are `W`-orthogonal to the two-scale speed vector. -/
theorem star_wdot_v_fin (j : Fin 10) :
    wdotQF (starVecQ (j.val + 1)) (fun i => twoScaleVQ i.val) = 0 := by
  fin_cases j <;>
    (simp [wdotQF, starVecQ];
     repeat rw [Fin.sum_univ_succ];
     dsimp [starCoeffQ, twoScaleVQ, twoScaleQTwelve, shapeQQ, c1TwelveT,
       c1TwelveE];
     norm_num)

theorem star_wdot_v (j : ℕ) (hj : 0 < j) (hj10 : j ≤ 10) :
    wdotQF (starVecQ j) (fun i => twoScaleVQ i.val) = 0 := by
  have hj' : j - 1 < 10 := by omega
  have hval : (⟨j - 1, hj'⟩ : Fin 10).val = j - 1 := rfl
  have hjeq : j = (⟨j - 1, hj'⟩ : Fin 10).val + 1 := by
    rw [hval]; omega
  rw [hjeq]
  exact star_wdot_v_fin ⟨j - 1, hj'⟩

theorem wdotQF_comm (x y : Fin 12 → ℚ) : wdotQF x y = wdotQF y x := by
  unfold wdotQF
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem wdotQF_sub_smul (x y z : Fin 12 → ℚ) (c : ℚ) :
    wdotQF (fun i => x i - c * y i) z =
      wdotQF x z - c * wdotQF y z := by
  unfold wdotQF
  simp_rw [sub_mul, sub_div, mul_assoc, mul_div_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem wdotQF_add (x y z : Fin 12 → ℚ) :
    wdotQF (fun i => x i + y i) z = wdotQF x z + wdotQF y z := by
  unfold wdotQF
  simp_rw [add_mul, add_div]
  exact Finset.sum_add_distrib

theorem twoScaleNQTwelve_pos : 0 < twoScaleNQTwelve := by
  dsimp [twoScaleNQTwelve, twoScaleNQ, shapeQQ, c1TwelveT, c1TwelveE]
  norm_num

theorem twoScaleQTwelve_pos (i : ℕ) (hi : i ≤ 11) : 0 < twoScaleQTwelve i := by
  interval_cases i <;>
    (dsimp [twoScaleQTwelve, shapeQQ, c1TwelveT, c1TwelveE]; norm_num)

/-- `⟨π(e_k), star_j⟩_W = star_j(k) / q_k`. -/
theorem twoScalePiUn_wdot_star (k j : ℕ)
    (hj : 0 < j) (hj10 : j ≤ 10) (hk : k ≤ 11) :
    wdotQF (fun i => twoScalePiUn k i.val) (starVecQ j) =
      starCoeffQ j k / twoScaleQTwelve k := by
  have hN : twoScaleNQTwelve ≠ 0 := ne_of_gt twoScaleNQTwelve_pos
  have hq : twoScaleQTwelve k ≠ 0 := ne_of_gt (twoScaleQTwelve_pos k hk)
  let α : ℚ :=
    twoScaleVQ k / (twoScaleQTwelve k * twoScaleNQTwelve)
  have hpi : (fun i : Fin 12 => twoScalePiUn k i.val) =
      fun i => (if i.val = k then 1 else 0) - α * twoScaleVQ i.val := by
    funext i
    simp [twoScalePiUn, α]
  rw [hpi, wdotQF_sub_smul]
  rw [wdotQF_comm (fun i => twoScaleVQ i.val) (starVecQ j),
    star_wdot_v j hj hj10]
  have hlt : k < 12 := Nat.lt_succ_of_le hk
  have hcoord :
      wdotQF (fun i => if i.val = k then 1 else 0) (starVecQ j) =
        starCoeffQ j k / twoScaleQTwelve k := by
    unfold wdotQF starVecQ
    let ik : Fin 12 := ⟨k, hlt⟩
    have hkval : ik.val = k := rfl
    refine (Finset.sum_eq_single ik ?_ ?_).trans ?_
    · intro i _ hne
      have : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [this]
    · intro hnot
      exact absurd (mem_univ _) hnot
    · simp [hkval]
  rw [hcoord]
  ring

/-- Kannan-2 leftover pairing: LLL column `j ≥ 2` against mid-star `p`. -/
theorem twoScaleLLL_wdot_star (j : Fin 11) (p : ℕ)
    (hj : 2 ≤ j.val) (hp : 0 < p) (hp10 : p ≤ 10) :
    wdotQF (twoScaleLLLUnscaled j) (starVecQ p) =
      starCoeffQ p (j.val - 1) / twoScaleQTwelve (j.val - 1) := by
  have hjm : j.val - 1 ≤ 11 := by omega
  have hvec :
      twoScaleLLLUnscaled j =
        fun i => twoScalePiUn 0 i.val + twoScalePiUn (j.val - 1) i.val :=
    funext (twoScaleLLLUnscaled_ge_two j hj)
  rw [hvec, wdotQF_add, twoScalePiUn_wdot_star 0 p hp hp10 (by omega),
    twoScalePiUn_wdot_star (j.val - 1) p hp hp10 hjm]
  have hfast : starCoeffQ p 0 = 0 := by
    simp [starCoeffQ]
  simp [hfast]

/-- Matching star has coefficient `1`: `⟨b_j, S_{j-1}⟩_W = ⟨S_{j-1}, S_{j-1}⟩_W`. -/
theorem star_wdot_self_fin (j : Fin 9) :
    wdotQF (starVecQ (j.val + 1)) (starVecQ (j.val + 1)) =
      starCoeffQ (j.val + 1) (j.val + 1) /
        twoScaleQTwelve (j.val + 1) := by
  fin_cases j <;>
    (simp [wdotQF, starVecQ];
     repeat rw [Fin.sum_univ_succ];
     dsimp [starCoeffQ, twoScaleQTwelve, shapeQQ, c1TwelveT, c1TwelveE];
     norm_num)

theorem twoScaleLLL_wdot_matching_star (j : Fin 9) :
    wdotQF (twoScaleLLLUnscaled ⟨j.val + 2, by omega⟩) (starVecQ (j.val + 1)) =
      wdotQF (starVecQ (j.val + 1)) (starVecQ (j.val + 1)) := by
  let jj : Fin 11 := ⟨j.val + 2, by omega⟩
  have hval : jj.val = j.val + 2 := rfl
  have hj : 2 ≤ jj.val := by rw [hval]; omega
  have hp : 0 < j.val + 1 := Nat.succ_pos _
  have hp10 : j.val + 1 ≤ 10 := by omega
  change wdotQF (twoScaleLLLUnscaled jj) (starVecQ (j.val + 1)) =
    wdotQF (starVecQ (j.val + 1)) (starVecQ (j.val + 1))
  rw [twoScaleLLL_wdot_star jj (j.val + 1) hj hp hp10]
  have hidx : jj.val - 1 = j.val + 1 := by rw [hval]; omega
  rw [hidx, star_wdot_self_fin j]

/-- Later stars are orthogonal to LLL column `j ≥ 2`. -/
theorem twoScaleLLL_wdot_later_star (j : Fin 9) (p : ℕ)
    (hp : j.val + 1 < p) (hp10 : p ≤ 10) :
    wdotQF (twoScaleLLLUnscaled ⟨j.val + 2, by omega⟩) (starVecQ p) = 0 := by
  let jj : Fin 11 := ⟨j.val + 2, by omega⟩
  have hval : jj.val = j.val + 2 := rfl
  have hj : 2 ≤ jj.val := by rw [hval]; omega
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  change wdotQF (twoScaleLLLUnscaled jj) (starVecQ p) = 0
  rw [twoScaleLLL_wdot_star jj p hj hp0 hp10]
  have hidx : jj.val - 1 = j.val + 1 := by rw [hval]; omega
  have hz : starCoeffQ p (j.val + 1) = 0 := by
    have hA : ¬ (p = 0 ∨ 11 ≤ p ∨ j.val + 1 = 0 ∨ j.val + 1 = 11) := by
      omega
    have hB : j.val + 1 ≠ p := by omega
    have hC : ¬ (p < j.val + 1 ∧ j.val + 1 ≤ 10) := by omega
    dsimp [starCoeffQ]
    rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC]
  simp [hidx, hz]

theorem icc_1_0 : Icc (1 : ℕ) 0 = (∅ : Finset ℕ) := by decide
theorem icc_1_1 : Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := by decide

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Combinatorial inverse of the mid-star flag: stars plus the equal-mid
average recover `e_{j-1}` on every coordinate. -/
theorem star_triangular (j i : ℕ) (hj : 2 ≤ j) (hj10 : j ≤ 10) (hi : i ≤ 11) :
    (∑ p ∈ Icc 1 (j - 2),
        (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i) +
      starCoeffQ (j - 1) i +
      (if 1 ≤ i ∧ i ≤ 10 then (1 / 10 : ℚ) else 0) =
      if i = j - 1 then 1 else 0 := by
  interval_cases j <;> interval_cases i <;>
    (simp [starCoeffQ, icc_1_0, icc_1_1, icc_1_2, icc_1_3, icc_1_4, icc_1_5,
      icc_1_6, icc_1_7, icc_1_8];
     try norm_num)

def twoScaleAlphaQ (k : ℕ) : ℚ :=
  twoScaleVQ k / (twoScaleQTwelve k * twoScaleNQTwelve)

theorem twoScalePiUn_eq (k i : ℕ) :
    twoScalePiUn k i =
      (if i = k then (1 : ℚ) else 0) -
        twoScaleAlphaQ k * twoScaleVQ i := by
  simp [twoScalePiUn, twoScaleAlphaQ]

theorem twoScaleVQ_mid {k : ℕ} (h0 : k ≠ 0) (h11 : k ≠ 11) :
    twoScaleVQ k = c1TwelveT := by
  simp [twoScaleVQ, h0, h11]

theorem twoScaleAlphaQ_mid (k : ℕ) (h1 : 1 ≤ k) (h10 : k ≤ 10) :
    twoScaleAlphaQ k = twoScaleAlphaQ 1 := by
  have hk0 : k ≠ 0 := by omega
  have hk11 : k ≠ 11 := by omega
  have hone0 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  have hone11 : (1 : ℕ) ≠ 11 := by omega
  unfold twoScaleAlphaQ
  rw [twoScaleVQ_mid hk0 hk11, twoScaleVQ_mid hone0 hone11,
    twoScaleQTwelve_mid hk0 hk11, twoScaleQTwelve_mid hone0 hone11]

theorem twoScaleAlphaQ_mid_sum :
    (∑ k : Fin 10, twoScaleAlphaQ (k.val + 1)) = 10 * twoScaleAlphaQ 1 := by
  have hconst : ∀ k : Fin 10,
      twoScaleAlphaQ (k.val + 1) = twoScaleAlphaQ 1 := fun k =>
    twoScaleAlphaQ_mid (k.val + 1) (by omega) (by omega)
  rw [Finset.sum_congr rfl fun k _ => hconst k, Finset.sum_const]
  simp [nsmul_eq_mul]

theorem twoScaleLLLU_col0 (k : Fin 11) :
    twoScaleLLLU k ⟨0, by omega⟩ = if k.val = 0 then 10 else 1 := by
  simp [twoScaleLLLU, twoScaleLLLEntry]

theorem twoScaleLLLUnscaled_zero (i : Fin 12) :
    twoScaleLLLUnscaled ⟨0, by omega⟩ i =
      10 * twoScalePiUn 0 i.val +
        ∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val := by
  unfold twoScaleLLLUnscaled
  have hk : ∀ k : Fin 11,
      (twoScaleLLLU k ⟨0, by omega⟩ : ℚ) * twoScalePiUn k.val i.val =
        (if k.val = 0 then (10 : ℚ) else 1) * twoScalePiUn k.val i.val := by
    intro k
    rw [twoScaleLLLU_col0]
    simp
  simp_rw [hk]
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

theorem indicator_mids (i : Fin 12) :
    (∑ k : Fin 10, (if i.val = k.val + 1 then (1 : ℚ) else 0)) =
      if 1 ≤ i.val ∧ i.val ≤ 10 then 1 else 0 := by
  by_cases h : 1 ≤ i.val ∧ i.val ≤ 10
  · have hklt : i.val - 1 < 10 := by omega
    let k0 : Fin 10 := ⟨i.val - 1, hklt⟩
    have hkval : k0.val + 1 = i.val := by
      change i.val - 1 + 1 = i.val
      omega
    refine (Finset.sum_eq_single k0 ?_ ?_).trans ?_
    · intro k _ hkne
      have : i.val ≠ k.val + 1 := by
        intro heq
        exact hkne (Fin.ext (by omega))
      simp [this]
    · intro hnot
      exact absurd (mem_univ _) hnot
    · simp [hkval, h]
  · have : ∀ k : Fin 10, i.val ≠ k.val + 1 := by
      intro k
      have : k.val + 1 ≤ 10 := by omega
      omega
    simp [this, h]

theorem twoScalePiUn_mid_sum (i : Fin 12) :
    (∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val) =
      (if 1 ≤ i.val ∧ i.val ≤ 10 then (1 : ℚ) else 0) -
        (∑ k : Fin 10, twoScaleAlphaQ (k.val + 1)) * twoScaleVQ i.val := by
  simp_rw [twoScalePiUn_eq]
  rw [Finset.sum_sub_distrib, indicator_mids i, ← Finset.sum_mul]

/-- Unscaled LLL column `j ≥ 2` is `(1/10) b₀` plus earlier mid-stars
plus the matching star. W-GS of that column is exactly `star_{j-1}`. -/
theorem twoScaleLLL_eq_star_expand (j : Fin 11) (hj : 2 ≤ j.val)
    (i : Fin 12) :
    twoScaleLLLUnscaled j i =
      (1 / 10 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i +
        (∑ p ∈ Icc 1 (j.val - 2),
            (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i.val) +
        starCoeffQ (j.val - 1) i.val := by
  have hi11 : i.val ≤ 11 := Nat.lt_succ_iff.mp i.isLt
  have hαj : twoScaleAlphaQ (j.val - 1) = twoScaleAlphaQ 1 :=
    twoScaleAlphaQ_mid (j.val - 1) (by omega) (by omega)
  have hstar :
      (∑ p ∈ Icc 1 (j.val - 2),
          (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i.val) +
        starCoeffQ (j.val - 1) i.val =
        (if i.val = j.val - 1 then (1 : ℚ) else 0) -
          (if 1 ≤ i.val ∧ i.val ≤ 10 then (1 / 10 : ℚ) else 0) := by
    linarith [star_triangular j.val i.val hj (by omega) hi11]
  rw [twoScaleLLLUnscaled_ge_two j hj i, twoScaleLLLUnscaled_zero i]
  conv => rhs; rw [add_assoc, hstar]
  repeat rw [twoScalePiUn_eq]
  rw [twoScalePiUn_mid_sum, twoScaleAlphaQ_mid_sum, hαj]
  split_ifs <;> ring

theorem wdotQF_smul (c : ℚ) (x y : Fin 12 → ℚ) :
    wdotQF (fun i => c * x i) y = c * wdotQF x y := by
  unfold wdotQF
  simp_rw [mul_assoc, mul_div_assoc]
  rw [Finset.mul_sum]

theorem wdotQF_sum {m : ℕ} (f : Fin m → Fin 12 → ℚ) (y : Fin 12 → ℚ) :
    wdotQF (fun i => ∑ k : Fin m, f k i) y =
      ∑ k : Fin m, wdotQF (f k) y := by
  unfold wdotQF
  have h : ∀ i,
      (∑ k : Fin m, f k i) * y i / twoScaleQTwelve i.val =
        ∑ k : Fin m, f k i * y i / twoScaleQTwelve i.val := by
    intro i
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    simp [mul_assoc, ← div_eq_mul_inv]
  simp_rw [h]
  exact Finset.sum_comm

theorem star_sum_support_fin (j : Fin 10) :
    (∑ k : Fin 10, starCoeffQ (j.val + 1) (k.val + 1)) = 0 := by
  fin_cases j <;>
    (repeat rw [Fin.sum_univ_succ]; dsimp [starCoeffQ]; norm_num)

theorem star_sum_support (j : ℕ) (hj : 0 < j) (hj10 : j ≤ 10) :
    (∑ k : Fin 10, starCoeffQ j (k.val + 1)) = 0 := by
  have hj' : j - 1 < 10 := by omega
  have hval : (⟨j - 1, hj'⟩ : Fin 10).val = j - 1 := rfl
  have hjeq : j = (⟨j - 1, hj'⟩ : Fin 10).val + 1 := by
    rw [hval]; omega
  rw [hjeq]
  exact star_sum_support_fin ⟨j - 1, hj'⟩

/-- Extra-slow plane (LLL column 0) is `W`-orthogonal to every mid-star. -/
theorem twoScale_star_wdot_lll0 (p : ℕ) (hp : 0 < p) (hp10 : p ≤ 10) :
    wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩) (starVecQ p) = 0 := by
  have hvec :
      twoScaleLLLUnscaled ⟨0, by omega⟩ =
        fun i =>
          10 * twoScalePiUn 0 i.val +
            ∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val :=
    funext twoScaleLLLUnscaled_zero
  rw [hvec, wdotQF_add, wdotQF_smul, wdotQF_sum,
    twoScalePiUn_wdot_star 0 p hp hp10 (by omega)]
  have hfast : starCoeffQ p 0 = 0 := by simp [starCoeffQ]
  have hrest :
      (∑ k : Fin 10,
          wdotQF (fun i => twoScalePiUn (k.val + 1) i.val) (starVecQ p)) =
        ∑ k : Fin 10,
          starCoeffQ p (k.val + 1) / twoScaleQTwelve (k.val + 1) :=
    Finset.sum_congr rfl fun k _ =>
      twoScalePiUn_wdot_star (k.val + 1) p hp hp10 (by omega)
  rw [hrest]
  have hq : ∀ k : Fin 10,
      twoScaleQTwelve (k.val + 1) = twoScaleQTwelve 1 := fun k => by
    have h0 : (k.val + 1) ≠ 0 := Nat.succ_ne_zero _
    have h11 : (k.val + 1) ≠ 11 := by omega
    rw [twoScaleQTwelve_mid h0 h11, twoScaleQTwelve_mid (by omega) (by omega)]
  simp_rw [hq, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
    star_sum_support p hp hp10, hfast]
  ring

/-- Kannan-2 leftover on the genuine LLL basis, after killing the
extra-slow plane, is a mid-star combination. -/
theorem twoScaleLLL_tail_eq_stars (j : Fin 11) (hj : 2 ≤ j.val)
    (i : Fin 12) :
    twoScaleLLLUnscaled j i -
        (1 / 10 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i =
      (∑ p ∈ Icc 1 (j.val - 2),
          (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i.val) +
        starCoeffQ (j.val - 1) i.val := by
  have h := twoScaleLLL_eq_star_expand j hj i
  linarith

/-- W-GS remainder of LLL column `j+2` is exactly the matching mid-star. -/
theorem twoScale_gs_remainder_eq_star (j : Fin 9) (i : Fin 12) :
    twoScaleLLLUnscaled ⟨j.val + 2, by omega⟩ i -
        (1 / 10 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i -
        ∑ p ∈ Icc 1 j.val,
          (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i.val =
      starCoeffQ (j.val + 1) i.val := by
  let jj : Fin 11 := ⟨j.val + 2, by omega⟩
  have hval : jj.val = j.val + 2 := rfl
  have hj : 2 ≤ jj.val := by rw [hval]; omega
  have h := twoScaleLLL_tail_eq_stars jj hj i
  have hidx : jj.val - 2 = j.val := by rw [hval]; omega
  have hpk : jj.val - 1 = j.val + 1 := by rw [hval]; omega
  change
      twoScaleLLLUnscaled jj i -
          (1 / 10 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i -
          ∑ p ∈ Icc 1 j.val,
            (-1 : ℚ) / ((10 - p : ℕ) : ℚ) * starCoeffQ p i.val =
        starCoeffQ (j.val + 1) i.val
  rw [hidx, hpk] at h
  linarith

theorem twoScaleLLLU_col1_as_plane (k : Fin 11) :
    (twoScaleLLLU k ⟨1, by omega⟩ : ℚ) =
      (if k.val = 0 then (1 : ℚ) else 0) -
        2 * (twoScaleLLLU k ⟨0, by omega⟩ : ℚ) := by
  fin_cases k <;> (simp [twoScaleLLLU, twoScaleLLLEntry]; try norm_num)

/-- LLL column 1 is `π(e₀) − 2 b₀`, hence in the extra-slow plane. -/
theorem twoScaleLLLUnscaled_one (i : Fin 12) :
    twoScaleLLLUnscaled ⟨1, by omega⟩ i =
      twoScalePiUn 0 i.val -
        2 * twoScaleLLLUnscaled ⟨0, by omega⟩ i := by
  conv => lhs; unfold twoScaleLLLUnscaled
  have hk : ∀ k : Fin 11,
      (twoScaleLLLU k ⟨1, by omega⟩ : ℚ) * twoScalePiUn k.val i.val =
        ((if k.val = 0 then (1 : ℚ) else 0) -
          2 * twoScaleLLLU k ⟨0, by omega⟩) *
            twoScalePiUn k.val i.val := fun k => by
    rw [twoScaleLLLU_col1_as_plane]
  simp_rw [hk, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hδ :
      (∑ k : Fin 11,
          (if k.val = 0 then (1 : ℚ) else 0) * twoScalePiUn k.val i.val) =
        twoScalePiUn 0 i.val := by
    refine (Finset.sum_eq_single (0 : Fin 11) ?_ ?_).trans ?_
    · intro k _ hk
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · intro hnot
      exact absurd (mem_univ _) hnot
    · simp
  have h0 :
      (∑ k : Fin 11,
          2 * (twoScaleLLLU k ⟨0, by omega⟩ : ℚ) * twoScalePiUn k.val i.val) =
        2 * twoScaleLLLUnscaled ⟨0, by omega⟩ i := by
    unfold twoScaleLLLUnscaled
    simp [Finset.mul_sum, mul_assoc]
  rw [hδ, h0]

/-- Extra-slow plane (LLL column 1) is `W`-orthogonal to every mid-star. -/
theorem twoScale_star_wdot_lll1 (p : ℕ) (hp : 0 < p) (hp10 : p ≤ 10) :
    wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩) (starVecQ p) = 0 := by
  have hvec :
      twoScaleLLLUnscaled ⟨1, by omega⟩ =
        fun i =>
          twoScalePiUn 0 i.val -
            2 * twoScaleLLLUnscaled ⟨0, by omega⟩ i :=
    funext twoScaleLLLUnscaled_one
  rw [hvec, wdotQF_sub_smul, twoScalePiUn_wdot_star 0 p hp hp10 (by omega),
    twoScale_star_wdot_lll0 p hp hp10]
  have hfast : starCoeffQ p 0 = 0 := by simp [starCoeffQ]
  simp [hfast]

/-! ### W-GS lengths of the unimodular two-scale LLL basis vs `flagKRho` -/

theorem wdotQF_add_right (x y z : Fin 12 → ℚ) :
    wdotQF x (fun i => y i + z i) = wdotQF x y + wdotQF x z := by
  rw [wdotQF_comm, wdotQF_add, wdotQF_comm x y, wdotQF_comm x z]

theorem wdotQF_smul_right (c : ℚ) (x y : Fin 12 → ℚ) :
    wdotQF x (fun i => c * y i) = c * wdotQF x y := by
  rw [wdotQF_comm, wdotQF_smul, wdotQF_comm]

theorem wdotQF_self_add (x y : Fin 12 → ℚ) :
    wdotQF (fun i => x i + y i) (fun i => x i + y i) =
      wdotQF x x + 2 * wdotQF x y + wdotQF y y := by
  rw [wdotQF_add, wdotQF_add_right, wdotQF_add_right, wdotQF_comm y x]
  ring

theorem wdotQF_sub_smul_right (x y z : Fin 12 → ℚ) (c : ℚ) :
    wdotQF x (fun i => y i - c * z i) = wdotQF x y - c * wdotQF x z := by
  rw [wdotQF_comm, wdotQF_sub_smul, wdotQF_comm x y, wdotQF_comm z x]

theorem wdotQF_indicator (k : ℕ) (hk : k < 12) (y : Fin 12 → ℚ) :
    wdotQF (fun i => if i.val = k then (1 : ℚ) else 0) y =
      y ⟨k, hk⟩ / twoScaleQTwelve k := by
  unfold wdotQF
  refine (Finset.sum_eq_single (⟨k, hk⟩ : Fin 12) ?_ ?_).trans ?_
  · intro i _ hne
    have : i.val ≠ k := fun h => hne (Fin.ext h)
    simp [this]
  · intro hnot
    exact absurd (mem_univ _) hnot
  · simp

theorem wdotQF_indicator_indicator (a b : ℕ) (ha : a < 12) (_hb : b < 12) :
    wdotQF (fun i => if i.val = a then (1 : ℚ) else 0)
        (fun i => if i.val = b then (1 : ℚ) else 0) =
      (if a = b then (1 : ℚ) else 0) / twoScaleQTwelve a :=
  wdotQF_indicator a ha _

theorem wdotQF_indicator_v (k : ℕ) (hk : k < 12) :
    wdotQF (fun i => if i.val = k then (1 : ℚ) else 0)
        (fun i => twoScaleVQ i.val) =
      twoScaleVQ k / twoScaleQTwelve k :=
  wdotQF_indicator k hk _

theorem twoScaleQTwelve_zero : twoScaleQTwelve 0 = 2 := by simp [twoScaleQTwelve]

theorem twoScaleVQ_zero : twoScaleVQ 0 = 1 := by simp [twoScaleVQ]

theorem twoScale_wdot_v :
    wdotQF (fun i => twoScaleVQ i.val) (fun i => twoScaleVQ i.val) =
      twoScaleNQTwelve := by
  simp [wdotQF, twoScaleNQTwelve, twoScaleNQ]
  repeat rw [Fin.sum_univ_succ]
  dsimp [twoScaleVQ, twoScaleQTwelve, shapeQQ, c1TwelveT, c1TwelveE]
  norm_num

/-- Gram of unscaled projected generators:
`⟨π_a, π_b⟩_W = δ_{ab}/q_a − v_a v_b / (q_a q_b N)`. -/
theorem twoScalePiUn_wdot (a b : ℕ) (ha : a ≤ 11) (hb : b ≤ 11) :
    wdotQF (fun i => twoScalePiUn a i.val) (fun i => twoScalePiUn b i.val) =
      (if a = b then (1 : ℚ) else 0) / twoScaleQTwelve a -
        twoScaleVQ a * twoScaleVQ b /
          (twoScaleQTwelve a * twoScaleQTwelve b * twoScaleNQTwelve) := by
  have hN : twoScaleNQTwelve ≠ 0 := ne_of_gt twoScaleNQTwelve_pos
  have hqa : twoScaleQTwelve a ≠ 0 := ne_of_gt (twoScaleQTwelve_pos a ha)
  have hqb : twoScaleQTwelve b ≠ 0 := ne_of_gt (twoScaleQTwelve_pos b hb)
  have hlt_a : a < 12 := Nat.lt_succ_of_le ha
  have hlt_b : b < 12 := Nat.lt_succ_of_le hb
  have hpi_a :
      (fun i : Fin 12 => twoScalePiUn a i.val) =
        fun i => (if i.val = a then (1 : ℚ) else 0) -
          twoScaleAlphaQ a * twoScaleVQ i.val := by
    funext i
    exact twoScalePiUn_eq a i.val
  have hpi_b :
      (fun i : Fin 12 => twoScalePiUn b i.val) =
        fun i => (if i.val = b then (1 : ℚ) else 0) -
          twoScaleAlphaQ b * twoScaleVQ i.val := by
    funext i
    exact twoScalePiUn_eq b i.val
  rw [hpi_a, hpi_b, wdotQF_sub_smul, wdotQF_sub_smul_right, wdotQF_sub_smul_right]
  have hea_eb := wdotQF_indicator_indicator a b hlt_a hlt_b
  have hea_v := wdotQF_indicator_v a hlt_a
  have heb_v := wdotQF_indicator_v b hlt_b
  have hv_eb :
      wdotQF (fun i => twoScaleVQ i.val)
          (fun i => if i.val = b then (1 : ℚ) else 0) =
        twoScaleVQ b / twoScaleQTwelve b := by
    rw [wdotQF_comm, heb_v]
  have hvv := twoScale_wdot_v
  rw [hea_eb, hea_v, hv_eb, hvv]
  unfold twoScaleAlphaQ
  field_simp [hN, hqa, hqb]
  ring

theorem twoScalePiUn_wdot_00 :
    wdotQF (fun i => twoScalePiUn 0 i.val) (fun i => twoScalePiUn 0 i.val) =
      (1 : ℚ) / 2 - 1 / (4 * twoScaleNQTwelve) := by
  have h := twoScalePiUn_wdot 0 0 (by omega) (by omega)
  rw [h]
  simp only [ite_true]
  rw [twoScaleQTwelve_zero, twoScaleVQ_zero]
  ring

theorem twoScalePiUn_wdot_0_mid (k : Fin 10) :
    wdotQF (fun i => twoScalePiUn 0 i.val)
        (fun i => twoScalePiUn (k.val + 1) i.val) =
      -c1TwelveT / (2 * shapeQQ c1TwelveT * twoScaleNQTwelve) := by
  have h := twoScalePiUn_wdot 0 (k.val + 1) (by omega) (by omega)
  have hne : (0 : ℕ) ≠ k.val + 1 := by omega
  have hq := twoScaleQTwelve_mid (show k.val + 1 ≠ 0 by omega)
      (show k.val + 1 ≠ 11 by omega)
  have hv := twoScaleVQ_mid (show k.val + 1 ≠ 0 by omega)
      (show k.val + 1 ≠ 11 by omega)
  simp [h, hne, twoScaleQTwelve_zero, twoScaleVQ_zero, hq, hv]
  ring

theorem twoScalePiUn_wdot_mid_mid (k ℓ : Fin 10) :
    wdotQF (fun i => twoScalePiUn (k.val + 1) i.val)
        (fun i => twoScalePiUn (ℓ.val + 1) i.val) =
      (if k = ℓ then (1 : ℚ) else 0) / shapeQQ c1TwelveT -
        c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) := by
  have h := twoScalePiUn_wdot (k.val + 1) (ℓ.val + 1) (by omega) (by omega)
  have hqk := twoScaleQTwelve_mid (show k.val + 1 ≠ 0 by omega)
      (show k.val + 1 ≠ 11 by omega)
  have hqℓ := twoScaleQTwelve_mid (show ℓ.val + 1 ≠ 0 by omega)
      (show ℓ.val + 1 ≠ 11 by omega)
  have hvk := twoScaleVQ_mid (show k.val + 1 ≠ 0 by omega)
      (show k.val + 1 ≠ 11 by omega)
  have hvℓ := twoScaleVQ_mid (show ℓ.val + 1 ≠ 0 by omega)
      (show ℓ.val + 1 ≠ 11 by omega)
  have heq : (k.val + 1 = ℓ.val + 1) ↔ k = ℓ := by
    constructor
    · intro hkl; exact Fin.ext (by omega)
    · intro hkl; rw [hkl]
  rw [h, hqk, hqℓ, hvk, hvℓ]
  simp [heq, Fin.ext_iff]
  ring

/-- Closed form for `‖b₀‖_W²` on the extra-slow LLL plane. -/
theorem twoScaleLLL_t0_formula :
    wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
        (twoScaleLLLUnscaled ⟨0, by omega⟩) =
      50 - 25 / twoScaleNQTwelve
        - 100 * c1TwelveT / (shapeQQ c1TwelveT * twoScaleNQTwelve)
        + 10 / shapeQQ c1TwelveT
        - 100 * c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) := by
  have hvec := funext twoScaleLLLUnscaled_zero
  rw [hvec]
  set π0 : Fin 12 → ℚ := fun i => twoScalePiUn 0 i.val
  set x : Fin 12 → ℚ := fun i => (10 : ℚ) * π0 i
  set y : Fin 12 → ℚ := fun i => ∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val
  have hxy :
      (fun i : Fin 12 =>
          10 * twoScalePiUn 0 i.val + ∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val) =
        fun i => x i + y i := rfl
  rw [hxy, wdotQF_self_add]
  have hxself : wdotQF x x = 100 * wdotQF π0 π0 := by
    dsimp [x]
    rw [wdotQF_smul, wdotQF_smul_right]
    ring
  have hxy' : wdotQF x y = 10 * wdotQF π0 y := by
    dsimp [x]
    rw [wdotQF_smul]
  have hy_sum :
      wdotQF π0 y =
        ∑ k : Fin 10,
          wdotQF π0 (fun i => twoScalePiUn (k.val + 1) i.val) := by
    dsimp [y, π0]
    have h := wdotQF_sum (fun k : Fin 10 => fun i => twoScalePiUn (k.val + 1) i.val) π0
    rw [wdotQF_comm, h]
    refine Finset.sum_congr rfl fun k _ => wdotQF_comm _ _
  have h0mid :
      (∑ k : Fin 10,
          wdotQF π0 (fun i => twoScalePiUn (k.val + 1) i.val)) =
        -10 * c1TwelveT / (2 * shapeQQ c1TwelveT * twoScaleNQTwelve) := by
    have ht : ∀ k : Fin 10,
        wdotQF π0 (fun i => twoScalePiUn (k.val + 1) i.val) =
          -c1TwelveT / (2 * shapeQQ c1TwelveT * twoScaleNQTwelve) := fun k => by
      dsimp [π0]
      exact twoScalePiUn_wdot_0_mid k
    rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_const]
    simp [nsmul_eq_mul]
    ring
  have hπ00 := twoScalePiUn_wdot_00
  have hgram :
      wdotQF y y =
        10 / shapeQQ c1TwelveT
          - 100 * c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) := by
    dsimp [y]
    have hsum :=
      wdotQF_sum (fun k : Fin 10 => fun i => twoScalePiUn (k.val + 1) i.val)
        (fun i => ∑ ℓ : Fin 10, twoScalePiUn (ℓ.val + 1) i.val)
    rw [hsum]
    have hinner : ∀ k : Fin 10,
        wdotQF (fun i => twoScalePiUn (k.val + 1) i.val)
            (fun i => ∑ ℓ : Fin 10, twoScalePiUn (ℓ.val + 1) i.val) =
          ∑ ℓ : Fin 10,
            wdotQF (fun i => twoScalePiUn (k.val + 1) i.val)
                (fun i => twoScalePiUn (ℓ.val + 1) i.val) := fun k => by
      have h :=
        wdotQF_sum (fun ℓ : Fin 10 => fun i => twoScalePiUn (ℓ.val + 1) i.val)
          (fun i => twoScalePiUn (k.val + 1) i.val)
      rw [wdotQF_comm, h]
      refine Finset.sum_congr rfl fun ℓ _ => wdotQF_comm _ _
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    have hterm : ∀ k ℓ : Fin 10,
        wdotQF (fun i => twoScalePiUn (k.val + 1) i.val)
            (fun i => twoScalePiUn (ℓ.val + 1) i.val) =
          (if k = ℓ then (1 : ℚ) else 0) / shapeQQ c1TwelveT -
            c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) :=
      fun k ℓ => twoScalePiUn_wdot_mid_mid k ℓ
    rw [Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun ℓ _ => hterm k ℓ]
    have hdiag : ∀ k : Fin 10,
        (∑ ℓ : Fin 10,
            ((if k = ℓ then (1 : ℚ) else 0) / shapeQQ c1TwelveT -
              c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve))) =
          1 / shapeQQ c1TwelveT
            - 10 * c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) := by
      intro k
      rw [Finset.sum_sub_distrib]
      have hd :
          (∑ ℓ : Fin 10, (if k = ℓ then (1 : ℚ) else 0) / shapeQQ c1TwelveT) =
            1 / shapeQQ c1TwelveT := by
        refine (Finset.sum_eq_single k ?_ ?_).trans ?_
        · intro ℓ _ hne
          have : ¬ k = ℓ := mt Eq.symm hne
          simp [this]
        · intro hnot; exact absurd (mem_univ _) hnot
        · simp
      have hc :
          (∑ ℓ : Fin 10,
              c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve)) =
            10 * c1TwelveT ^ 2 / (shapeQQ c1TwelveT ^ 2 * twoScaleNQTwelve) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hd, hc]
    rw [Finset.sum_congr rfl fun k _ => hdiag k, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const]
    simp [nsmul_eq_mul]
    ring
  have hN : twoScaleNQTwelve ≠ 0 := ne_of_gt twoScaleNQTwelve_pos
  have hqt : shapeQQ c1TwelveT ≠ 0 := by
    dsimp [shapeQQ, c1TwelveT]; norm_num
  rw [hxself, hxy', hy_sum, h0mid, hπ00, hgram]
  field_simp [hN, hqt]
  ring

theorem twoScaleLLL_t0 :
    wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
        (twoScaleLLLUnscaled ⟨0, by omega⟩) =
      (21089140 / 1062542619 : ℚ) := by
  rw [twoScaleLLL_t0_formula]
  dsimp [twoScaleNQTwelve, twoScaleNQ, shapeQQ, c1TwelveT, c1TwelveE]
  norm_num

theorem twoScale_pi0_wdot_b0 :
    wdotQF (fun i => twoScalePiUn 0 i.val)
        (twoScaleLLLUnscaled ⟨0, by omega⟩) =
      5 - 5 / (2 * twoScaleNQTwelve)
        - 5 * c1TwelveT / (shapeQQ c1TwelveT * twoScaleNQTwelve) := by
  have hvec := funext twoScaleLLLUnscaled_zero
  rw [hvec, wdotQF_add_right, wdotQF_smul_right]
  have h00 := twoScalePiUn_wdot_00
  have hsum :=
    wdotQF_sum (fun k : Fin 10 => fun i => twoScalePiUn (k.val + 1) i.val)
      (fun i => twoScalePiUn 0 i.val)
  have hsum' :
      wdotQF (fun i => twoScalePiUn 0 i.val)
          (fun i => ∑ k : Fin 10, twoScalePiUn (k.val + 1) i.val) =
        ∑ k : Fin 10,
          wdotQF (fun i => twoScalePiUn 0 i.val)
              (fun i => twoScalePiUn (k.val + 1) i.val) := by
    rw [wdotQF_comm, hsum]
    refine Finset.sum_congr rfl fun k _ => wdotQF_comm _ _
  rw [hsum']
  have ht : ∀ k : Fin 10,
      wdotQF (fun i => twoScalePiUn 0 i.val)
          (fun i => twoScalePiUn (k.val + 1) i.val) =
        -c1TwelveT / (2 * shapeQQ c1TwelveT * twoScaleNQTwelve) :=
    twoScalePiUn_wdot_0_mid
  rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_const, h00]
  simp [nsmul_eq_mul]
  have hN : twoScaleNQTwelve ≠ 0 := ne_of_gt twoScaleNQTwelve_pos
  have hqt : shapeQQ c1TwelveT ≠ 0 := by
    dsimp [shapeQQ, c1TwelveT]; norm_num
  field_simp [hN, hqt]
  ring

def twoScaleLLLMu10 : ℚ :=
  wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
      (twoScaleLLLUnscaled ⟨0, by omega⟩) /
    wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
        (twoScaleLLLUnscaled ⟨0, by omega⟩)

def twoScaleLLLGS1 : Fin 12 → ℚ :=
  fun i =>
    twoScaleLLLUnscaled ⟨1, by omega⟩ i -
      twoScaleLLLMu10 * twoScaleLLLUnscaled ⟨0, by omega⟩ i

theorem twoScale_b1_wdot_b0 :
    wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
        (twoScaleLLLUnscaled ⟨0, by omega⟩) =
      wdotQF (fun i => twoScalePiUn 0 i.val)
          (twoScaleLLLUnscaled ⟨0, by omega⟩) -
        2 * wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) := by
  have hvec := funext twoScaleLLLUnscaled_one
  rw [hvec, wdotQF_sub_smul]

theorem twoScale_b1_wdot_b1 :
    wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
        (twoScaleLLLUnscaled ⟨1, by omega⟩) =
      wdotQF (fun i => twoScalePiUn 0 i.val) (fun i => twoScalePiUn 0 i.val) -
        4 * wdotQF (fun i => twoScalePiUn 0 i.val)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) +
        4 * wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) := by
  have hvec := funext twoScaleLLLUnscaled_one
  rw [hvec]
  have hneg :
      (fun i : Fin 12 =>
          twoScalePiUn 0 i.val - 2 * twoScaleLLLUnscaled ⟨0, by omega⟩ i) =
        fun i =>
          twoScalePiUn 0 i.val +
            (-2 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i := by
    funext i; ring
  rw [hneg, wdotQF_self_add]
  have h1 :
      wdotQF (fun i => twoScalePiUn 0 i.val)
          (fun i => (-2 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i) =
        -2 * wdotQF (fun i => twoScalePiUn 0 i.val)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) :=
    wdotQF_smul_right _ _ _
  have h2 :
      wdotQF (fun i => (-2 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i)
          (fun i => (-2 : ℚ) * twoScaleLLLUnscaled ⟨0, by omega⟩ i) =
        4 * wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) := by
    rw [wdotQF_smul, wdotQF_smul_right]
    ring
  rw [h1, h2]
  ring

theorem twoScaleLLL_t0_ne : wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
    (twoScaleLLLUnscaled ⟨0, by omega⟩) ≠ 0 := by
  rw [twoScaleLLL_t0]
  norm_num

theorem twoScaleLLLGS1_len :
    wdotQF twoScaleLLLGS1 twoScaleLLLGS1 =
      wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
          (twoScaleLLLUnscaled ⟨1, by omega⟩) -
        wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
            (twoScaleLLLUnscaled ⟨0, by omega⟩) ^ 2 /
          wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
              (twoScaleLLLUnscaled ⟨0, by omega⟩) := by
  unfold twoScaleLLLGS1 twoScaleLLLMu10
  rw [wdotQF_sub_smul, wdotQF_sub_smul_right, wdotQF_sub_smul_right]
  have hc : wdotQF (twoScaleLLLUnscaled ⟨0, by omega⟩)
      (twoScaleLLLUnscaled ⟨1, by omega⟩) =
      wdotQF (twoScaleLLLUnscaled ⟨1, by omega⟩)
          (twoScaleLLLUnscaled ⟨0, by omega⟩) :=
    wdotQF_comm _ _
  rw [hc]
  have ht0 := twoScaleLLL_t0_ne
  field_simp [ht0]
  ring

theorem twoScaleLLL_t1 :
    wdotQF twoScaleLLLGS1 twoScaleLLLGS1 = (28800 / 1054457 : ℚ) := by
  rw [twoScaleLLLGS1_len, twoScale_b1_wdot_b1, twoScale_b1_wdot_b0,
    twoScale_pi0_wdot_b0, twoScalePiUn_wdot_00, twoScaleLLL_t0]
  dsimp [twoScaleNQTwelve, twoScaleNQ, shapeQQ, c1TwelveT, c1TwelveE]
  norm_num

theorem starCoeffQ_before {j i : ℕ} (hi : i < j) : starCoeffQ j i = 0 := by
  by_cases h0 : j = 0 ∨ 11 ≤ j ∨ i = 0 ∨ i = 11
  · simp [starCoeffQ, h0]
  · have hne : i ≠ j := by omega
    have htail : ¬ (j < i ∧ i ≤ 10) := by omega
    simp [starCoeffQ, h0, hne, htail]

theorem starCoeffQ_tail {j i : ℕ} (hj : 0 < j) (hji : j < i) (hi : i ≤ 10) :
    starCoeffQ j i = -((11 - j : ℕ) : ℚ)⁻¹ := by
  have hnot : ¬ (j = 0 ∨ 11 ≤ j ∨ i = 0 ∨ i = 11) := by omega
  have hne : i ≠ j := by omega
  simp [starCoeffQ, hnot, hne, hji, hi]

theorem wdotQF_star_mids (a b : ℕ) :
    wdotQF (starVecQ a) (starVecQ b) =
      ∑ k : Fin 10,
        starCoeffQ a (k.val + 1) * starCoeffQ b (k.val + 1) /
          twoScaleQTwelve (k.val + 1) := by
  unfold wdotQF starVecQ
  rw [Fin.sum_univ_succ]
  simp [starCoeffQ]
  rw [Fin.sum_univ_castSucc]
  simp [starCoeffQ, Fin.last, Fin.succ_castSucc]

theorem star_wdot_star_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb10 : b ≤ 10) :
    wdotQF (starVecQ a) (starVecQ b) = 0 := by
  have hq : ∀ k : Fin 10,
      twoScaleQTwelve (k.val + 1) = shapeQQ c1TwelveT := fun k =>
    twoScaleQTwelve_mid (by omega) (by omega)
  rw [wdotQF_star_mids]
  simp_rw [hq]
  have hqt : shapeQQ c1TwelveT ≠ 0 := by
    dsimp [shapeQQ, c1TwelveT]; norm_num
  have hprod : ∀ k : Fin 10,
      starCoeffQ a (k.val + 1) * starCoeffQ b (k.val + 1) =
        -((11 - a : ℕ) : ℚ)⁻¹ * starCoeffQ b (k.val + 1) := by
    intro k
    by_cases hge : b ≤ k.val + 1
    · have htail : a < k.val + 1 := by omega
      have h10 : k.val + 1 ≤ 10 := by omega
      rw [starCoeffQ_tail ha htail h10]
    · have hlt : k.val + 1 < b := by omega
      rw [starCoeffQ_before hlt, mul_zero, mul_zero]
  simp_rw [hprod, mul_div_assoc]
  rw [← Finset.mul_sum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsup := star_sum_support b (by omega) hb10
  simp [hsup]

theorem star_wdot_star {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha10 : a ≤ 10) (hb10 : b ≤ 10) (hne : a ≠ b) :
    wdotQF (starVecQ a) (starVecQ b) = 0 := by
  rcases lt_trichotomy a b with h | h | h
  · exact star_wdot_star_lt ha h hb10
  · exact absurd h hne
  · rw [wdotQF_comm]
    exact star_wdot_star_lt hb h ha10

/-- Reduced W-GS lengths of the unimodular two-scale LLL basis. -/
def twoScaleLLLLenTwelveVal : Fin 11 → ℚ :=
  ![21089140 / 1062542619, 28800 / 1054457, 10368 / 13795, 2048 / 2759,
    2016 / 2759, 13824 / 19313, 1920 / 2759, 9216 / 13795, 1728 / 2759,
    1536 / 2759, 1152 / 2759]

def twoScaleLLLGS (j : Fin 11) : Fin 12 → ℚ :=
  if j.val = 0 then twoScaleLLLUnscaled ⟨0, by omega⟩
  else if j.val = 1 then twoScaleLLLGS1
  else starVecQ (j.val - 1)

def twoScaleLLLLenTwelve (j : Fin 11) : ℚ :=
  twoScaleLLLLenTwelveVal j

theorem twoScaleLLLGS_zero :
    twoScaleLLLGS ⟨0, by omega⟩ = twoScaleLLLUnscaled ⟨0, by omega⟩ := by
  simp [twoScaleLLLGS]

theorem twoScaleLLLGS_one :
    twoScaleLLLGS ⟨1, by omega⟩ = twoScaleLLLGS1 := by
  simp [twoScaleLLLGS]

theorem twoScaleLLLGS_ge_two (j : Fin 9) :
    twoScaleLLLGS ⟨j.val + 2, by omega⟩ = starVecQ (j.val + 1) := by
  have h0 : (⟨j.val + 2, by omega⟩ : Fin 11).val ≠ 0 := by
    change j.val + 2 ≠ 0; omega
  have h1 : (⟨j.val + 2, by omega⟩ : Fin 11).val ≠ 1 := by
    change j.val + 2 ≠ 1; omega
  simp [twoScaleLLLGS, h0, h1]

theorem twoScaleLLL_wgs_zero :
    wdotQF (twoScaleLLLGS ⟨0, by omega⟩) (twoScaleLLLGS ⟨0, by omega⟩) =
      twoScaleLLLLenTwelve ⟨0, by omega⟩ := by
  rw [twoScaleLLLGS_zero, twoScaleLLL_t0]
  simp [twoScaleLLLLenTwelve, twoScaleLLLLenTwelveVal]

theorem twoScaleLLL_wgs_one :
    wdotQF (twoScaleLLLGS ⟨1, by omega⟩) (twoScaleLLLGS ⟨1, by omega⟩) =
      twoScaleLLLLenTwelve ⟨1, by omega⟩ := by
  rw [twoScaleLLLGS_one, twoScaleLLL_t1]
  simp [twoScaleLLLLenTwelve, twoScaleLLLLenTwelveVal]

theorem star_wdot_self_eq_midLen (j : Fin 9) :
    wdotQF (starVecQ (j.val + 1)) (starVecQ (j.val + 1)) =
      twoScaleMidLenQ c1TwelveT (10 - j.val) := by
  rw [star_wdot_self_fin]
  fin_cases j <;>
    (dsimp [starCoeffQ, twoScaleQTwelve, twoScaleMidLenQ, shapeQQ, c1TwelveT];
     norm_num)

theorem twoScaleLLL_wgs_ge_two (j : Fin 9) :
    wdotQF (twoScaleLLLGS ⟨j.val + 2, by omega⟩)
        (twoScaleLLLGS ⟨j.val + 2, by omega⟩) =
      twoScaleLLLLenTwelve ⟨j.val + 2, by omega⟩ := by
  rw [twoScaleLLLGS_ge_two, star_wdot_self_eq_midLen]
  fin_cases j <;>
    (dsimp [twoScaleLLLLenTwelve, twoScaleLLLLenTwelveVal, twoScaleMidLenQ,
      shapeQQ, c1TwelveT];
     norm_num)

theorem twoScaleLLL_wgs (j : Fin 11) :
    wdotQF (twoScaleLLLGS j) (twoScaleLLLGS j) = twoScaleLLLLenTwelve j := by
  fin_cases j
  · exact twoScaleLLL_wgs_zero
  · exact twoScaleLLL_wgs_one
  · exact twoScaleLLL_wgs_ge_two ⟨0, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨1, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨2, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨3, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨4, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨5, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨6, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨7, by omega⟩
  · exact twoScaleLLL_wgs_ge_two ⟨8, by omega⟩

theorem twoScaleLLLLenTwelve_pos (j : Fin 11) :
    0 < twoScaleLLLLenTwelve j := by
  fin_cases j <;> (dsimp [twoScaleLLLLenTwelve, twoScaleLLLLenTwelveVal]; norm_num)

theorem twoScaleLLLLenTwelve_lovasz10 (j : Fin 10) :
    (3 / 4 : ℚ) * twoScaleLLLLenTwelve j.castSucc ≤
      twoScaleLLLLenTwelve j.succ := by
  fin_cases j <;>
    (dsimp [twoScaleLLLLenTwelve, twoScaleLLLLenTwelveVal]; norm_num)

theorem twoScaleLLLLenTwelve_lovasz (j : Fin 11) (hj : j.val + 1 < 11) :
    (3 / 4 : ℚ) * twoScaleLLLLenTwelve j ≤
      twoScaleLLLLenTwelve ⟨j.val + 1, hj⟩ := by
  let j10 : Fin 10 := ⟨j.val, by omega⟩
  have hcast : j10.castSucc = j := Fin.ext rfl
  have hsucc : j10.succ = ⟨j.val + 1, hj⟩ := Fin.ext rfl
  have h := twoScaleLLLLenTwelve_lovasz10 j10
  rw [hcast, hsucc] at h
  exact h

def twoScaleLLLPrefTwelve (r : ℕ) : ℚ :=
  ∑ j : Fin 11, if j.val ≤ r then twoScaleLLLLenTwelveVal j else 0

theorem twoScaleLLLPrefTwelve_unroll (r : ℕ) :
    twoScaleLLLPrefTwelve r =
      (if 0 ≤ r then twoScaleLLLLenTwelveVal ⟨0, by decide⟩ else 0) +
      (if 1 ≤ r then twoScaleLLLLenTwelveVal ⟨1, by decide⟩ else 0) +
      (if 2 ≤ r then twoScaleLLLLenTwelveVal ⟨2, by decide⟩ else 0) +
      (if 3 ≤ r then twoScaleLLLLenTwelveVal ⟨3, by decide⟩ else 0) +
      (if 4 ≤ r then twoScaleLLLLenTwelveVal ⟨4, by decide⟩ else 0) +
      (if 5 ≤ r then twoScaleLLLLenTwelveVal ⟨5, by decide⟩ else 0) +
      (if 6 ≤ r then twoScaleLLLLenTwelveVal ⟨6, by decide⟩ else 0) +
      (if 7 ≤ r then twoScaleLLLLenTwelveVal ⟨7, by decide⟩ else 0) +
      (if 8 ≤ r then twoScaleLLLLenTwelveVal ⟨8, by decide⟩ else 0) +
      (if 9 ≤ r then twoScaleLLLLenTwelveVal ⟨9, by decide⟩ else 0) +
      (if 10 ≤ r then twoScaleLLLLenTwelveVal ⟨10, by decide⟩ else 0) := by
  unfold twoScaleLLLPrefTwelve
  repeat rw [Fin.sum_univ_succ]
  simp
  ring

theorem twoScaleLLLPref_gt_flagBRho_twelve (r : Fin 11) :
    flagBRho 12 (r.val + 1) < twoScaleLLLPrefTwelve r.val := by
  rw [twoScaleLLLPrefTwelve_unroll]
  fin_cases r <;>
    (dsimp [twoScaleLLLLenTwelveVal, flagBRho, flagB]; norm_num)

theorem flagBRho6_le_flagBRho (n s : ℕ) :
    flagBRho6 n s ≤ flagBRho n s := by
  by_cases h6 : s ≤ 6
  · rw [flagBRho6_le_six h6]
    unfold flagBRho
    split_ifs with h3
    · rfl
    · have : (0 : ℚ) ≤ flagB n s := sq_nonneg _
      nlinarith
  · have hs3 : 3 < s := by omega
    have hs6 : 6 < s := Nat.not_le.mp h6
    have hle := flagBRho6_le_flagB_mul_rho80 (n := n) (s := s) hs6
    rw [flagBRho_gt_three hs3]
    exact hle

theorem twoScaleLLLPref_gt_flagBRho6_twelve (r : Fin 11) :
    flagBRho6 12 (r.val + 1) < twoScaleLLLPrefTwelve r.val :=
  lt_of_le_of_lt (flagBRho6_le_flagBRho 12 (r.val + 1))
    (twoScaleLLLPref_gt_flagBRho_twelve r)

theorem prefSum_twoScaleLLLLenTwelve (r : Fin 11) :
    prefSum (fun j : Fin 11 => (twoScaleLLLLenTwelve j : ℝ)) r.val =
      (twoScaleLLLPrefTwelve r.val : ℝ) := by
  dsimp [prefSum, twoScaleLLLPrefTwelve, twoScaleLLLLenTwelve]
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp
  · simp

/-- Mid-star energy of Kannan-2 leftover ranks `2..9` is at most the
unimodular LLL prefix of length `s = rank+2` (includes extra-slow `t₀,t₁`). -/
theorem twoScaleMidEnergy_le_lllPref (r : Fin 8) :
    twoScaleMidEnergyQ (r.val + 2) ≤ twoScaleLLLPrefTwelve (r.val + 3) := by
  rw [twoScaleMidEnergyQ_eq, twoScaleLLLPrefTwelve_unroll]
  fin_cases r <;>
    (dsimp [twoScaleMidEnergyQVal, twoScaleLLLLenTwelveVal]; norm_num)

/-- Kannan-2 leftover `star + λ v` has D-norm `≤ (4/5)(1/2)√E` against
the unimodular LLL prefix energy (the quantity Step 5 packs vs `flagBRho`). -/
theorem twoScale_kannan2_d_le_lllPref (r : Fin 8) (θ : ℕ → ℝ) (lam : ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 2) θ k + lam * twoScaleVTwelve k +
          c * twoScaleVTwelve k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleLLLPrefTwelve (r.val + 3) : ℝ) := by
  obtain ⟨c, hc⟩ := twoScale_kannan2_leftover_d_le r θ lam hθ
  refine ⟨c, fun k => le_trans (hc k) ?_⟩
  have hle := twoScaleMidEnergy_le_lllPref r
  have h0 : (0 : ℝ) ≤ (twoScaleMidEnergyQ (r.val + 2) : ℝ) :=
    Rat.cast_nonneg.mpr (le_of_lt (twoScaleMidEnergyQ_pos r))
  have hsqrt :
      Real.sqrt (twoScaleMidEnergyQ (r.val + 2) : ℝ) ≤
        Real.sqrt (twoScaleLLLPrefTwelve (r.val + 3) : ℝ) :=
    Real.sqrt_le_sqrt (Rat.cast_le.mpr hle)
  have hpos : 0 ≤ (4 / 5 : ℝ) * (1 / 2) := by norm_num
  exact mul_le_mul_of_nonneg_left hsqrt hpos

/-- Step 5 ρ-splice on the two-scale LLL prefix: Helly leftover vs
`√(LLL pref)` and that prefix already beats `flagBRho`. -/
theorem twoScale_kannan2_lllPref_beats_flagBRho (r : Fin 8) (θ : ℕ → ℝ)
    (lam : ℝ) (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |starRResidual (r.val + 2) θ k + lam * twoScaleVTwelve k +
            c * twoScaleVTwelve k| ≤
          (4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleLLLPrefTwelve (r.val + 3) : ℝ)) ∧
      (flagBRho 12 (r.val + 4) : ℝ) <
        (twoScaleLLLPrefTwelve (r.val + 3) : ℝ) :=
  ⟨twoScale_kannan2_d_le_lllPref r θ lam hθ,
    by
      have h := twoScaleLLLPref_gt_flagBRho_twelve ⟨r.val + 3, by omega⟩
      simpa using h⟩

/-- W-GS product of the unimodular two-scale LLL basis beats `flagKRho 12`.
Unlike the delayed-star flag this is a genuine lattice covolume. Does not
recertify `H₀`. -/
theorem twoScaleLLL_prod_gt_flagKRho_twelve :
    (flagKRho 12 : ℝ) < ∏ j : Fin 11, (twoScaleLLLLenTwelve j : ℝ) := by
  refine flagKRho_lt_of_prefix_twelve ?_ ?_ ?_
  · intro j
    exact Rat.cast_pos.mpr (twoScaleLLLLenTwelve_pos j)
  · intro j hj
    have h := twoScaleLLLLenTwelve_lovasz j hj
    have hR : (((3 : ℚ) / 4 * twoScaleLLLLenTwelve j : ℚ) : ℝ) ≤
        ((twoScaleLLLLenTwelve ⟨j.val + 1, hj⟩ : ℚ) : ℝ) := Rat.cast_le.mpr h
    simpa using hR
  · intro r
    rw [prefSum_flagCRho_twelve, prefSum_twoScaleLLLLenTwelve]
    exact Rat.cast_lt.mpr (twoScaleLLLPref_gt_flagBRho_twelve r)

/-- Unimodular two-scale LLL W-GS product also beats the freeze-6 flag. -/
theorem twoScaleLLL_prod_gt_flagKRho6_twelve :
    (flagKRho6 12 : ℝ) < ∏ j : Fin 11, (twoScaleLLLLenTwelve j : ℝ) := by
  refine flagKRho6_lt_of_prefix_twelve ?_ ?_ ?_
  · intro j
    exact Rat.cast_pos.mpr (twoScaleLLLLenTwelve_pos j)
  · intro j hj
    have h := twoScaleLLLLenTwelve_lovasz j hj
    have hR : (((3 : ℚ) / 4 * twoScaleLLLLenTwelve j : ℚ) : ℝ) ≤
        ((twoScaleLLLLenTwelve ⟨j.val + 1, hj⟩ : ℚ) : ℝ) := Rat.cast_le.mpr h
    simpa using hR
  · intro r
    rw [prefSum_flagCRho6_twelve, prefSum_twoScaleLLLLenTwelve]
    exact Rat.cast_lt.mpr (twoScaleLLLPref_gt_flagBRho6_twelve r)

/-! ### Two-scale family Helly (`0 < t ≤ 3/20`)

Kannan-2 leftover on equal mids is `starRResidual + λ v`. Pairwise
covering is independent of the extra-slow coordinate except through
`v`, and `q(t) = 1+2t-t²` is increasing on `[0,1]`, so the mid-mid
pair is hardest at `t = 3/20`. Fast-mid is hardest as `t → 0` and is
controlled by the `t = 0` bound `q ≤ (1+t)²`. Extra-slow vs anything
uses `ε ≤ t`. Uniform C1 at large `t` is false for `ρ = 4/5`; this
is the neighbourhood of the H₀ minimizer `t = 5/48`. -/

def twoScaleVQOf (t ε : ℚ) (k : ℕ) : ℚ :=
  if k = 0 then 1 else if k = 11 then ε else t

def starDeltaAbsSumQ (r : ℕ) (i j : Fin 12) : ℚ :=
  ∑ k ∈ Icc 1 r, |starCoeffQ k j.val - starCoeffQ k i.val|

def starAbsSumQ (r : ℕ) (i : Fin 12) : ℚ :=
  ∑ k ∈ Icc 1 r, |starCoeffQ k i.val|

def starPairAbsSumOf (t ε : ℚ) (r : ℕ) (i j : Fin 12) : ℚ :=
  ∑ k ∈ Icc 1 r,
    |twoScaleVQOf t ε i.val * starCoeffQ k j.val -
      twoScaleVQOf t ε j.val * starCoeffQ k i.val|

def twoScaleMidEnergy0 (r : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 r, (1 - ((11 - k : ℕ) : ℚ)⁻¹)

def twoScaleMidEnergyOf (t : ℚ) (r : ℕ) : ℚ :=
  twoScaleMidEnergy0 r / shapeQQ t

def twoScaleMidEnergy0Val : Fin 8 → ℚ
  | ⟨0, _⟩ => 161 / 90
  | ⟨1, _⟩ => 959 / 360
  | ⟨2, _⟩ => 8873 / 2520
  | ⟨3, _⟩ => 10973 / 2520
  | ⟨4, _⟩ => 12989 / 2520
  | ⟨5, _⟩ => 14879 / 2520
  | ⟨6, _⟩ => 16559 / 2520
  | ⟨7, _⟩ => 17819 / 2520

theorem twoScaleMidEnergy0_eq (r : Fin 8) :
    twoScaleMidEnergy0 (r.val + 2) = twoScaleMidEnergy0Val r := by
  fin_cases r <;>
    (simp [twoScaleMidEnergy0, twoScaleMidEnergy0Val,
      icc_1_2, icc_1_3, icc_1_4, icc_1_5, icc_1_6, icc_1_7, icc_1_8, icc_1_9];
     norm_num)

theorem shapeQQ_zero : shapeQQ 0 = 1 := by simp [shapeQQ]

theorem shapeQQ_three_twentieths : shapeQQ (3 / 20) = 511 / 400 := by
  simp [shapeQQ]; norm_num

theorem shapeQQ_mono_zero_one {a b : ℚ} (_ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : shapeQQ a ≤ shapeQQ b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsum : 0 ≤ (2 : ℚ) - a - b := by linarith
  simp only [shapeQQ]
  nlinarith

theorem shapeQQ_pos_le_three_twentieths {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ 3 / 20) : 0 < shapeQQ t := by
  have hmono :=
    shapeQQ_mono_zero_one (by simp : (0 : ℚ) ≤ 0) ht0 (by linarith)
  have h0 : (0 : ℚ) < shapeQQ 0 := by simp [shapeQQ]
  exact lt_of_lt_of_le h0 hmono

theorem shapeQQ_le_three_twentieths {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ 3 / 20) : shapeQQ t ≤ shapeQQ (3 / 20) :=
  shapeQQ_mono_zero_one ht0 ht (by norm_num)

theorem shapeQQ_le_one_add_sq (t : ℚ) : shapeQQ t ≤ (1 + t) ^ 2 := by
  simp only [shapeQQ]
  nlinarith [sq_nonneg t]

theorem twoScaleVQOf_zero (t ε : ℚ) : twoScaleVQOf t ε 0 = 1 := by
  simp [twoScaleVQOf]

theorem twoScaleVQOf_last (t ε : ℚ) : twoScaleVQOf t ε 11 = ε := by
  simp [twoScaleVQOf]

theorem twoScaleVQOf_mid (t ε : ℚ) {k : ℕ} (h0 : k ≠ 0) (h11 : k ≠ 11) :
    twoScaleVQOf t ε k = t := by
  simp [twoScaleVQOf, h0, h11]

theorem starCoeffQ_boundary {j i : ℕ} (h : i = 0 ∨ i = 11) :
    starCoeffQ j i = 0 := by
  cases h <;> simp [starCoeffQ, *]

/-- Unscaled L1 covering of every coordinate pair vs `q(3/20)` mid
energy. Hardest at adjacent mids `(1,2)` rank 2 (`ratio = 0.995`). -/
theorem starDelta_qmax_sq (r : Fin 8) (i j : Fin 12) :
    shapeQQ (3 / 20) * starDeltaAbsSumQ (r.val + 2) i j ^ 2 ≤
      (64 / 25) * twoScaleMidEnergy0 (r.val + 2) := by
  rw [twoScaleMidEnergy0_eq]
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [starDeltaAbsSumQ, starCoeffQ, twoScaleMidEnergy0Val, shapeQQ,
      icc_1_2, icc_1_3, icc_1_4, icc_1_5, icc_1_6, icc_1_7, icc_1_8, icc_1_9] <;>
    norm_num

/-- Fast-mid covering at `t = 0`: `Σ |S_k(i)|` vs unscaled mid energy. -/
theorem starAbsSumQ_sq_le (r : Fin 8) (i : Fin 12) :
    starAbsSumQ (r.val + 2) i ^ 2 ≤
      (16 / 25) * twoScaleMidEnergy0 (r.val + 2) := by
  rw [twoScaleMidEnergy0_eq]
  fin_cases r <;> fin_cases i <;>
    simp [starAbsSumQ, starCoeffQ, twoScaleMidEnergy0Val,
      icc_1_2, icc_1_3, icc_1_4, icc_1_5, icc_1_6, icc_1_7, icc_1_8, icc_1_9] <;>
    norm_num

theorem starPairAbsSumOf_mids {t ε : ℚ} (ht : 0 ≤ t) {r : ℕ}
    {i j : Fin 12} (hi0 : i.val ≠ 0) (hi11 : i.val ≠ 11)
    (hj0 : j.val ≠ 0) (hj11 : j.val ≠ 11) :
    starPairAbsSumOf t ε r i j = t * starDeltaAbsSumQ r i j := by
  simp only [starPairAbsSumOf, starDeltaAbsSumQ,
    twoScaleVQOf_mid t ε hi0 hi11, twoScaleVQOf_mid t ε hj0 hj11]
  have hmul : ∀ k,
      |t * starCoeffQ k j.val - t * starCoeffQ k i.val| =
        t * |starCoeffQ k j.val - starCoeffQ k i.val| := fun k => by
    have hlin : t * starCoeffQ k j.val - t * starCoeffQ k i.val =
        t * (starCoeffQ k j.val - starCoeffQ k i.val) := by ring
    rw [hlin, abs_mul, abs_of_nonneg ht]
  simp_rw [hmul]
  exact (Finset.mul_sum (Icc 1 r)
    (fun k => |starCoeffQ k j.val - starCoeffQ k i.val|) t).symm

theorem starPairAbsSumOf_fast {t ε : ℚ} {r : ℕ} {i j : Fin 12}
    (hi : i.val = 0) :
    starPairAbsSumOf t ε r i j = starAbsSumQ r j := by
  simp only [starPairAbsSumOf, starAbsSumQ]
  have hvi : twoScaleVQOf t ε i.val = 1 := by simp [twoScaleVQOf, hi]
  have hs0 : ∀ k, starCoeffQ k i.val = 0 := fun k =>
    starCoeffQ_boundary (Or.inl hi)
  simp [hvi, hs0]

theorem starPairAbsSumOf_fast_right {t ε : ℚ} {r : ℕ} {i j : Fin 12}
    (hj : j.val = 0) :
    starPairAbsSumOf t ε r i j = starAbsSumQ r i := by
  simp only [starPairAbsSumOf, starAbsSumQ]
  have hvj : twoScaleVQOf t ε j.val = 1 := by simp [twoScaleVQOf, hj]
  have hs0 : ∀ k, starCoeffQ k j.val = 0 := fun k =>
    starCoeffQ_boundary (Or.inl hj)
  simp [hvj, hs0]

theorem starPairAbsSumOf_slow {t ε : ℚ} (hε : 0 ≤ ε) {r : ℕ}
    {i j : Fin 12} (hi : i.val = 11) :
    starPairAbsSumOf t ε r i j = ε * starAbsSumQ r j := by
  simp only [starPairAbsSumOf, starAbsSumQ]
  have hvi : twoScaleVQOf t ε i.val = ε := by simp [twoScaleVQOf, hi]
  have hs0 : ∀ k, starCoeffQ k i.val = 0 := fun k =>
    starCoeffQ_boundary (Or.inr hi)
  simp_rw [hvi, hs0, mul_zero, sub_zero, abs_mul, abs_of_nonneg hε]
  exact (Finset.mul_sum (Icc 1 r) (fun k => |starCoeffQ k j.val|) ε).symm

theorem starPairAbsSumOf_slow_right {t ε : ℚ} (hε : 0 ≤ ε) {r : ℕ}
    {i j : Fin 12} (hj : j.val = 11) :
    starPairAbsSumOf t ε r i j = ε * starAbsSumQ r i := by
  simp only [starPairAbsSumOf, starAbsSumQ]
  have hvj : twoScaleVQOf t ε j.val = ε := by simp [twoScaleVQOf, hj]
  have hs0 : ∀ k, starCoeffQ k j.val = 0 := fun k =>
    starCoeffQ_boundary (Or.inr hj)
  simp_rw [hvj, hs0, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hε]
  exact (Finset.mul_sum (Icc 1 r) (fun k => |starCoeffQ k i.val|) ε).symm

theorem twoScaleMidEnergyOf_eq (t : ℚ) (r : ℕ) :
    twoScaleMidEnergyOf t r = twoScaleMidEnergy0 r / shapeQQ t :=
  rfl

theorem twoScaleMidEnergy0_nonneg (r : Fin 8) :
    0 ≤ twoScaleMidEnergy0 (r.val + 2) := by
  rw [twoScaleMidEnergy0_eq]
  fin_cases r <;> (dsimp [twoScaleMidEnergy0Val]; norm_num)

theorem twoScaleMidEnergy0_pos (r : Fin 8) :
    0 < twoScaleMidEnergy0 (r.val + 2) := by
  rw [twoScaleMidEnergy0_eq]
  fin_cases r <;> (dsimp [twoScaleMidEnergy0Val]; norm_num)

theorem twoScaleMidEnergyOf_pos {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 20)
    (r : Fin 8) : 0 < twoScaleMidEnergyOf t (r.val + 2) :=
  div_pos (twoScaleMidEnergy0_pos r) (shapeQQ_pos_le_three_twentieths ht0 ht)

theorem starAbsSumQ_boundary {r : ℕ} {i : Fin 12} (h : i.val = 0 ∨ i.val = 11) :
    starAbsSumQ r i = 0 :=
  Finset.sum_eq_zero fun _ _ => by
    simp [starCoeffQ_boundary h]

/-- Mid-mid: `q(t) ≤ q(3/20)` reduces to `starDelta_qmax_sq`. -/
theorem twoScale_family_pair_sq_mids {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (r : Fin 8) {i j : Fin 12}
    (hi0 : i.val ≠ 0) (hi11 : i.val ≠ 11)
    (hj0 : j.val ≠ 0) (hj11 : j.val ≠ 11) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hqle := shapeQQ_le_three_twentieths ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg r
  rw [starPairAbsSumOf_mids ht00 hi0 hi11 hj0 hj11,
    twoScaleVQOf_mid t ε hi0 hi11, twoScaleVQOf_mid t ε hj0 hj11]
  have hΔ := starDelta_qmax_sq r i j
  have hΔq : shapeQQ t * starDeltaAbsSumQ (r.val + 2) i j ^ 2 ≤
      (64 / 25) * twoScaleMidEnergy0 (r.val + 2) :=
    le_trans
      (mul_le_mul_of_nonneg_right hqle (sq_nonneg _))
      hΔ
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hL : (t * starDeltaAbsSumQ (r.val + 2) i j) ^ 2 =
      t ^ 2 * starDeltaAbsSumQ (r.val + 2) i j ^ 2 := by ring
  have hmul :
      t ^ 2 * starDeltaAbsSumQ (r.val + 2) i j ^ 2 * shapeQQ t ≤
        (64 / 25) * twoScaleMidEnergy0 (r.val + 2) * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hΔq ht2
    linarith
  rw [hL, twoScaleMidEnergyOf]
  have hR :
      (16 / 25 : ℚ) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ t) * (t + t) ^ 2 =
        ((64 / 25) * twoScaleMidEnergy0 (r.val + 2) * t ^ 2) / shapeQQ t := by
    field_simp [ne_of_gt hq0]
    ring
  rw [hR]
  exact (le_div_iff₀ hq0).mpr (by linarith [hmul])

/-- Fast vs anything: leftover vanishes on the fast coordinate, and the
`t = 0` bound `Σ|S|² ≤ (16/25) E₀` plus `q(t) ≤ (1+t)²` covers mids. -/
theorem twoScale_family_pair_sq_fast {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (r : Fin 8) {i j : Fin 12} (hi : i.val = 0) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg r
  rw [starPairAbsSumOf_fast hi]
  have hvi : twoScaleVQOf t ε i.val = 1 := by simp [twoScaleVQOf, hi]
  rw [hvi]
  by_cases hjbd : j.val = 0 ∨ j.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 2) hjbd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos ht00 ht r))) (sq_nonneg _)
  · push Not at hjbd
    have hvj : twoScaleVQOf t ε j.val = t :=
      twoScaleVQOf_mid t ε hjbd.1 hjbd.2
    rw [hvj]
    have hAj := starAbsSumQ_sq_le r j
    have hq1 : shapeQQ t ≤ (1 + t) ^ 2 := shapeQQ_le_one_add_sq t
    have hmul :
        starAbsSumQ (r.val + 2) j ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2 :=
      mul_le_mul hAj hq1 (le_of_lt hq0)
        (mul_nonneg (by norm_num) hE0)
    rw [twoScaleMidEnergyOf]
    have hdiv :
        starAbsSumQ (r.val + 2) j ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hmul])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ t) *
            (1 + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_family_pair_sq_fast_right {t ε : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 3 / 20) (r : Fin 8) {i j : Fin 12} (hj : j.val = 0) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg r
  rw [starPairAbsSumOf_fast_right hj]
  have hvj : twoScaleVQOf t ε j.val = 1 := by simp [twoScaleVQOf, hj]
  rw [hvj]
  by_cases hibd : i.val = 0 ∨ i.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 2) hibd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos ht00 ht r))) (sq_nonneg _)
  · push Not at hibd
    have hvi : twoScaleVQOf t ε i.val = t :=
      twoScaleVQOf_mid t ε hibd.1 hibd.2
    rw [hvi]
    have hAi := starAbsSumQ_sq_le r i
    have hq1 : shapeQQ t ≤ (1 + t) ^ 2 := shapeQQ_le_one_add_sq t
    have hmul :
        starAbsSumQ (r.val + 2) i ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2 :=
      mul_le_mul hAi hq1 (le_of_lt hq0)
        (mul_nonneg (by norm_num) hE0)
    rw [twoScaleMidEnergyOf]
    have hdiv :
        starAbsSumQ (r.val + 2) i ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hmul])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (1 + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ t) *
            (1 + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

/-- Extra-slow vs anything: `ε ≤ t` gives `ε² q(t) ≤ (ε+t)²`. -/
theorem twoScale_family_pair_sq_slow {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8) {i j : Fin 12} (hi : i.val = 11) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hε00 : (0 : ℚ) ≤ ε := le_of_lt hε0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hqle := shapeQQ_le_three_twentieths ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg r
  rw [starPairAbsSumOf_slow hε00 hi]
  have hvi : twoScaleVQOf t ε i.val = ε := by simp [twoScaleVQOf, hi]
  rw [hvi]
  by_cases hjbd : j.val = 0 ∨ j.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 2) hjbd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos ht00 ht r))) (sq_nonneg _)
  · push Not at hjbd
    have hvj : twoScaleVQOf t ε j.val = t :=
      twoScaleVQOf_mid t ε hjbd.1 hjbd.2
    rw [hvj]
    have hAj := starAbsSumQ_sq_le r j
    have hq2 : shapeQQ t ≤ 2 :=
      le_trans hqle (by rw [shapeQQ_three_twentieths]; norm_num)
    have h2ε : 2 * ε ≤ ε + t := by linarith
    have h4 : (2 * ε) ^ 2 ≤ (ε + t) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) h2ε 2
    have hqε : ε ^ 2 * shapeQQ t ≤ (ε + t) ^ 2 := by
      have hεq : ε ^ 2 * shapeQQ t ≤ ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      have h24 : ε ^ 2 * 2 ≤ (2 * ε) ^ 2 := by ring_nf; nlinarith [sq_nonneg ε]
      nlinarith
    have hL :
        (ε * starAbsSumQ (r.val + 2) j) ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2 := by
      have h1 :
          (ε * starAbsSumQ (r.val + 2) j) ^ 2 * shapeQQ t =
            starAbsSumQ (r.val + 2) j ^ 2 * (ε ^ 2 * shapeQQ t) := by ring
      rw [h1]
      have h2 :
          starAbsSumQ (r.val + 2) j ^ 2 * (ε ^ 2 * shapeQQ t) ≤
            starAbsSumQ (r.val + 2) j ^ 2 * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_left hqε (sq_nonneg _)
      have h3 :
          starAbsSumQ (r.val + 2) j ^ 2 * (ε + t) ^ 2 ≤
            (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_right hAj (sq_nonneg _)
      linarith
    rw [twoScaleMidEnergyOf]
    have hdiv :
        (ε * starAbsSumQ (r.val + 2) j) ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hL])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ t) *
            (ε + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_family_pair_sq_slow_right {t ε : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 3 / 20) (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8)
    {i j : Fin 12} (hj : j.val = 11) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hε00 : (0 : ℚ) ≤ ε := le_of_lt hε0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hqle := shapeQQ_le_three_twentieths ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg r
  rw [starPairAbsSumOf_slow_right hε00 hj]
  have hvj : twoScaleVQOf t ε j.val = ε := by simp [twoScaleVQOf, hj]
  rw [hvj]
  by_cases hibd : i.val = 0 ∨ i.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 2) hibd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos ht00 ht r))) (sq_nonneg _)
  · push Not at hibd
    have hvi : twoScaleVQOf t ε i.val = t :=
      twoScaleVQOf_mid t ε hibd.1 hibd.2
    rw [hvi]
    have hAi := starAbsSumQ_sq_le r i
    have hq2 : shapeQQ t ≤ 2 :=
      le_trans hqle (by rw [shapeQQ_three_twentieths]; norm_num)
    have h2ε : 2 * ε ≤ ε + t := by linarith
    have h4 : (2 * ε) ^ 2 ≤ (ε + t) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) h2ε 2
    have hqε : ε ^ 2 * shapeQQ t ≤ (ε + t) ^ 2 := by
      have hεq : ε ^ 2 * shapeQQ t ≤ ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      have h24 : ε ^ 2 * 2 ≤ (2 * ε) ^ 2 := by ring_nf; nlinarith [sq_nonneg ε]
      nlinarith
    have hL :
        (ε * starAbsSumQ (r.val + 2) i) ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2 := by
      have h1 :
          (ε * starAbsSumQ (r.val + 2) i) ^ 2 * shapeQQ t =
            starAbsSumQ (r.val + 2) i ^ 2 * (ε ^ 2 * shapeQQ t) := by ring
      rw [h1]
      have h2 :
          starAbsSumQ (r.val + 2) i ^ 2 * (ε ^ 2 * shapeQQ t) ≤
            starAbsSumQ (r.val + 2) i ^ 2 * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_left hqε (sq_nonneg _)
      have h3 :
          starAbsSumQ (r.val + 2) i ^ 2 * (ε + t) ^ 2 ≤
            (16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_right hAi (sq_nonneg _)
      linarith
    rw [twoScaleMidEnergyOf]
    have hdiv :
        (ε * starAbsSumQ (r.val + 2) i) ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hL])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 2) * (ε + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ t) *
            (ε + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

/-- Pairwise L1 covering on the two-scale family `0 < t ≤ 3/20`,
`0 < ε ≤ t`. This is the Kannan-2 Helly hypothesis at `ρ = 4/5`. -/
theorem twoScale_family_pair_sq {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8) (i j : Fin 12) :
    starPairAbsSumOf t ε (r.val + 2) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 2) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  by_cases hi0 : i.val = 0
  · exact twoScale_family_pair_sq_fast ht0 ht r hi0
  · by_cases hj0 : j.val = 0
    · exact twoScale_family_pair_sq_fast_right ht0 ht r hj0
    · by_cases hi11 : i.val = 11
      · exact twoScale_family_pair_sq_slow ht0 ht hε0 hεt r hi11
      · by_cases hj11 : j.val = 11
        · exact twoScale_family_pair_sq_slow_right ht0 ht hε0 hεt r hj11
        · exact twoScale_family_pair_sq_mids ht0 ht r hi0 hi11 hj0 hj11

noncomputable def twoScaleVOf (t ε : ℚ) (i : Fin 12) : ℝ :=
  (twoScaleVQOf t ε i.val : ℝ)

theorem twoScaleVOf_pos {t ε : ℚ} (ht0 : 0 < t) (hε0 : 0 < ε)
    (i : Fin 12) : 0 < twoScaleVOf t ε i := by
  dsimp [twoScaleVOf, twoScaleVQOf]
  split_ifs
  · exact_mod_cast (by norm_num : (0 : ℚ) < 1)
  · exact_mod_cast hε0
  · exact_mod_cast ht0

theorem twoScale_family_l1_le_rho80 {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8) (i j : Fin 12) :
    (starPairAbsSumOf t ε (r.val + 2) i j : ℝ) / 2 ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
  have hE : 0 ≤ (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
    Rat.cast_nonneg.mpr (le_of_lt (twoScaleMidEnergyOf_pos (le_of_lt ht0) ht r))
  have hV : 0 ≤ twoScaleVOf t ε i + twoScaleVOf t ε j :=
    add_nonneg (le_of_lt (twoScaleVOf_pos ht0 hε0 i))
      (le_of_lt (twoScaleVOf_pos ht0 hε0 j))
  have hsq := twoScale_family_pair_sq ht0 ht hε0 hεt r i j
  have hsqR :
      ((starPairAbsSumOf t ε (r.val + 2) i j : ℝ) ^ 2) ≤
        (16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2 := by
    simpa [twoScaleVOf] using (Rat.cast_le (K := ℝ)).mpr hsq
  have hS0 : 0 ≤ (starPairAbsSumOf t ε (r.val + 2) i j : ℝ) :=
    Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsqR
  have hL : Real.sqrt ((starPairAbsSumOf t ε (r.val + 2) i j : ℝ) ^ 2) =
      (starPairAbsSumOf t ε (r.val + 2) i j : ℝ) := Real.sqrt_sq hS0
  have h425 : Real.sqrt (16 / 25 : ℝ) = (4 / 5 : ℝ) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    norm_num
  have hR :
      Real.sqrt
          ((16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
            (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2) =
        (4 / 5 : ℝ) * Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
    have hassoc :
        (16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
            (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2 =
          (16 / 25 : ℝ) *
            ((twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
              (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2) := by
      ring
    have h1 := Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 / 25)
      ((twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
        (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2)
    have h2 := Real.sqrt_mul hE ((twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2)
    rw [hassoc, h1, h425, h2, Real.sqrt_sq hV]
    ring
  nlinarith

theorem twoScale_family_pairwise {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 3 / 20)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) (i j : Fin 12) :
    |twoScaleVOf t ε i * starRResidual (r.val + 2) θ j -
        twoScaleVOf t ε j * starRResidual (r.val + 2) θ i| ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
  have hlin :
      twoScaleVOf t ε i * starRResidual (r.val + 2) θ j -
          twoScaleVOf t ε j * starRResidual (r.val + 2) θ i =
        ∑ k ∈ Icc 1 (r.val + 2),
          θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ) := by
    simp [starRResidual, twoScaleVOf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htri :
      |∑ k ∈ Icc 1 (r.val + 2),
          θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        ∑ k ∈ Icc 1 (r.val + 2),
          |θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ k ∈ Icc 1 (r.val + 2),
      |θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
          twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        (1 / 2) * |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
            twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| := by
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ k hk) (abs_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  have hhalf :
      ∑ k ∈ Icc 1 (r.val + 2),
          (1 / 2) * |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| =
        (starPairAbsSumOf t ε (r.val + 2) i j : ℝ) / 2 := by
    dsimp [starPairAbsSumOf]
    have hmul :=
      Finset.mul_sum (Icc 1 (r.val + 2))
        (fun k =>
          |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)|)
        (1 / 2 : ℝ)
    simp [Rat.cast_sum, Rat.cast_abs] at hmul ⊢
    linarith [hmul]
  have habs : |∑ k ∈ Icc 1 (r.val + 2),
        θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
            twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
      (starPairAbsSumOf t ε (r.val + 2) i j : ℝ) / 2 := by
    linarith
  rw [hlin]
  exact le_trans habs (twoScale_family_l1_le_rho80 ht0 ht hε0 hεt r i j)

/-- Kannan-2 leftover on mid-star prefixes of the two-scale family
`0 < t ≤ 3/20`, `0 < ε ≤ t` has D-norm `≤ (4/5)(1/2)√E`. -/
theorem twoScale_family_starR_d_le_rho80 {t ε : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 3 / 20) (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8)
    (θ : ℕ → ℝ) (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 2) θ k + c * twoScaleVOf t ε k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
  have hεcap : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine exists_shift_of_pairwise (n := 12) (by omega)
    (twoScaleVOf_pos ht0 hε0) hεcap ?_
  intro i j
  exact twoScale_family_pairwise ht0 ht hε0 hεt r θ hθ i j

theorem twoScale_family_kannan2_leftover_d_le {t ε : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 3 / 20) (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 8)
    (θ : ℕ → ℝ) (lam : ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 2) θ k + lam * twoScaleVOf t ε k +
          c * twoScaleVOf t ε k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
  obtain ⟨c, hc⟩ :=
    twoScale_family_starR_d_le_rho80 ht0 ht hε0 hεt r θ hθ
  exact (exists_shift_iff_add_smul_v (e := starRResidual (r.val + 2) θ)
      (v := twoScaleVOf t ε)
      (ε := (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ))
      (lam := lam)).mpr ⟨c, hc⟩

/-- Gap vs the smallest family energy `E₀ / q(3/20)`. -/
theorem gap_s_sq_lt_rho80_family (r : Fin 8) :
    ((r.val + 4 : ℚ) /
        (((12 : ℚ) + 1) * ((12 : ℚ) + 1 - (r.val + 4 : ℚ)))) ^ 2 <
      (4 / 25 : ℚ) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ (3 / 20)) := by
  rw [twoScaleMidEnergy0_eq, shapeQQ_three_twentieths]
  fin_cases r <;> (dsimp [twoScaleMidEnergy0Val]; norm_num)

theorem twoScale_family_flagBRho_lt_midEnergy {t : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 3 / 20) (r : Fin 8) :
    (flagBRho 12 (r.val + 4) : ℝ) <
      (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_three_twentieths ht00 ht
  have hqle := shapeQQ_le_three_twentieths ht00 ht
  have hEmin :
      (twoScaleMidEnergy0 (r.val + 2) / shapeQQ (3 / 20) : ℝ) ≤
        (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
    simp only [twoScaleMidEnergyOf]
    exact_mod_cast (div_le_div_of_nonneg_left (twoScaleMidEnergy0_nonneg r)
      hq0 hqle)
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr (twoScaleMidEnergyOf_pos ht00 ht r))
  have hD0 : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsq := gap_s_sq_lt_rho80_family r
  have hsqR :
      (((r.val + 4 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 4 : ℕ) : ℝ)))) ^ 2 <
        (4 / 25 : ℝ) * (twoScaleMidEnergy0 (r.val + 2) / shapeQQ (3 / 20) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hsq
    simpa [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_one, Nat.cast_add] using this
  have hgap :
      ((r.val + 4 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 4 : ℕ) : ℝ))) <
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
    have hcap :
        ((4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ)) ^ 2 =
          (4 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE]
      ring
    have hgap0 : 0 ≤
        ((r.val + 4 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 4 : ℕ) : ℝ))) := by
      have hd1 : (0 : ℝ) < ((12 : ℕ) : ℝ) + 1 := by norm_num
      have hd2 : (0 : ℝ) < (((12 : ℕ) : ℝ) + 1) - ((r.val + 4 : ℕ) : ℝ) := by
        have hlt : r.val + 4 < 12 + 1 := by omega
        have hcast : ((r.val + 4 : ℕ) : ℝ) < ((12 : ℕ) : ℝ) + 1 := by
          push_cast
          exact_mod_cast hlt
        exact sub_pos.mpr hcast
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
    have hEmin' : (4 / 25 : ℝ) *
        (twoScaleMidEnergy0 (r.val + 2) / shapeQQ (3 / 20) : ℝ) ≤
        (4 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hEmin (by norm_num)
    nlinarith [Real.sqrt_nonneg (twoScaleMidEnergyOf t (r.val + 2) : ℝ)]
  have hs : 3 < r.val + 4 := by omega
  have hsn : r.val + 4 < 12 + 1 := by omega
  exact flagBRho_lt_of_gap_lt_rho80 hs hsn hE hD0 le_rfl hgap

/-- Step 5 ρ-splice on the two-scale family `0 < t ≤ 3/20`. -/
theorem twoScale_family_helly_shift_beats_flagBRho {t ε : ℚ}
    (ht0 : 0 < t) (ht : t ≤ 3 / 20) (hε0 : 0 < ε) (hεt : ε ≤ t)
    (r : Fin 8) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 2), |θ k| ≤ (1 : ℝ) / 2) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |starRResidual (r.val + 2) θ k + c * twoScaleVOf t ε k| ≤
          (4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyOf t (r.val + 2) : ℝ)) ∧
      (flagBRho 12 (r.val + 4) : ℝ) <
        (twoScaleMidEnergyOf t (r.val + 2) : ℝ) := by
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyOf t (r.val + 2) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr (twoScaleMidEnergyOf_pos (le_of_lt ht0) ht r))
  have hs : 3 < r.val + 4 := by omega
  have hsn : r.val + 4 < 12 + 1 := by omega
  refine ⟨twoScale_family_starR_d_le_rho80 ht0 ht hε0 hεt r θ hθ, ?_⟩
  exact twoScale_family_flagBRho_lt_midEnergy ht0 ht r

/-! ### Freeze-6 family Helly on `0 < t ≤ 1`, ranks `s ≥ 7`

Mid-mid L1 covering vs `q(1) = 2` holds for five or more mid-stars
(`s ≥ 7`). Combined with freeze 6 this is the uniform two-scale
Kannan-2 splice (`flagBRho6`). -/

theorem shapeQQ_pos_le_one {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    0 < shapeQQ t := by
  have hmono := shapeQQ_mono_zero_one (by simp : (0 : ℚ) ≤ 0) ht0 ht
  have h0 : (0 : ℚ) < shapeQQ 0 := by simp [shapeQQ]
  exact lt_of_lt_of_le h0 hmono

theorem shapeQQ_le_one {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    shapeQQ t ≤ 2 := by
  have := shapeQQ_mono_zero_one ht0 ht (by simp)
  simpa [shapeQQ_one] using this

theorem twoScaleMidEnergyOf_pos_one {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (r : Fin 8) : 0 < twoScaleMidEnergyOf t (r.val + 2) :=
  div_pos (twoScaleMidEnergy0_pos r) (shapeQQ_pos_le_one ht0 ht)

/-- High-rank index: `r.val + 5` mid-stars, Euclidean prefix `s = r.val + 7`. -/
def familyHigh (r : Fin 5) : Fin 8 :=
  ⟨r.val + 3, by omega⟩

theorem familyHigh_stars (r : Fin 5) :
    (familyHigh r).val + 2 = r.val + 5 := by
  simp [familyHigh]

theorem starDelta_qone_sq (r : Fin 5) (i j : Fin 12) :
    (2 : ℚ) * starDeltaAbsSumQ (r.val + 5) i j ^ 2 ≤
      (64 / 25) * twoScaleMidEnergy0 (r.val + 5) := by
  have hr : r.val + 3 < 8 := by omega
  have hE : twoScaleMidEnergy0 (r.val + 5) =
      twoScaleMidEnergy0Val ⟨r.val + 3, hr⟩ := by
    simpa using twoScaleMidEnergy0_eq ⟨r.val + 3, hr⟩
  rw [hE]
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [starDeltaAbsSumQ, starCoeffQ, twoScaleMidEnergy0Val,
      icc_1_5, icc_1_6, icc_1_7, icc_1_8, icc_1_9] <;>
    norm_num

theorem twoScale_high_pair_sq_mids {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (r : Fin 5) {i j : Fin 12}
    (hi0 : i.val ≠ 0) (hi11 : i.val ≠ 11)
    (hj0 : j.val ≠ 0) (hj11 : j.val ≠ 11) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hqle := shapeQQ_le_one ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg (familyHigh r)
  have hstars : (familyHigh r).val + 2 = r.val + 5 := familyHigh_stars r
  rw [starPairAbsSumOf_mids ht00 hi0 hi11 hj0 hj11,
    twoScaleVQOf_mid t ε hi0 hi11, twoScaleVQOf_mid t ε hj0 hj11]
  have hΔ := starDelta_qone_sq r i j
  have hΔq : shapeQQ t * starDeltaAbsSumQ (r.val + 5) i j ^ 2 ≤
      (64 / 25) * twoScaleMidEnergy0 (r.val + 5) :=
    le_trans (mul_le_mul_of_nonneg_right hqle (sq_nonneg _)) hΔ
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hL : (t * starDeltaAbsSumQ (r.val + 5) i j) ^ 2 =
      t ^ 2 * starDeltaAbsSumQ (r.val + 5) i j ^ 2 := by ring
  have hmul :
      t ^ 2 * starDeltaAbsSumQ (r.val + 5) i j ^ 2 * shapeQQ t ≤
        (64 / 25) * twoScaleMidEnergy0 (r.val + 5) * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hΔq ht2
    linarith
  rw [hL, twoScaleMidEnergyOf, ← hstars]
  have hR :
      (16 / 25 : ℚ) * (twoScaleMidEnergy0 (r.val + 5) / shapeQQ t) * (t + t) ^ 2 =
        ((64 / 25) * twoScaleMidEnergy0 (r.val + 5) * t ^ 2) / shapeQQ t := by
    field_simp [ne_of_gt hq0]
    ring
  rw [hstars, hR]
  exact (le_div_iff₀ hq0).mpr (by linarith [hmul])

theorem twoScale_high_pair_sq_fast {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (r : Fin 5) {i j : Fin 12} (hi : i.val = 0) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg (familyHigh r)
  have hstars : (familyHigh r).val + 2 = r.val + 5 := familyHigh_stars r
  rw [starPairAbsSumOf_fast hi]
  have hvi : twoScaleVQOf t ε i.val = 1 := by simp [twoScaleVQOf, hi]
  rw [hvi]
  by_cases hjbd : j.val = 0 ∨ j.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 5) hjbd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos_one ht00 ht (familyHigh r))))
      (sq_nonneg _)
  · push Not at hjbd
    have hvj : twoScaleVQOf t ε j.val = t :=
      twoScaleVQOf_mid t ε hjbd.1 hjbd.2
    rw [hvj]
    have hAj := starAbsSumQ_sq_le (familyHigh r) j
    rw [hstars] at hAj
    have hq1 : shapeQQ t ≤ (1 + t) ^ 2 := shapeQQ_le_one_add_sq t
    have hmul :
        starAbsSumQ (r.val + 5) j ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2 := by
      have hE0' : 0 ≤ twoScaleMidEnergy0 (r.val + 5) := by
        rw [← hstars]; exact hE0
      exact mul_le_mul hAj hq1 (le_of_lt hq0)
        (mul_nonneg (by norm_num) hE0')
    rw [twoScaleMidEnergyOf]
    have hdiv :
        starAbsSumQ (r.val + 5) j ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hmul])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 5) / shapeQQ t) *
            (1 + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_high_pair_sq_fast_right {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (r : Fin 5) {i j : Fin 12} (hj : j.val = 0) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg (familyHigh r)
  have hstars : (familyHigh r).val + 2 = r.val + 5 := familyHigh_stars r
  rw [starPairAbsSumOf_fast_right hj]
  have hvj : twoScaleVQOf t ε j.val = 1 := by simp [twoScaleVQOf, hj]
  rw [hvj]
  by_cases hibd : i.val = 0 ∨ i.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 5) hibd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos_one ht00 ht (familyHigh r))))
      (sq_nonneg _)
  · push Not at hibd
    have hvi : twoScaleVQOf t ε i.val = t :=
      twoScaleVQOf_mid t ε hibd.1 hibd.2
    rw [hvi]
    have hAi := starAbsSumQ_sq_le (familyHigh r) i
    rw [hstars] at hAi
    have hq1 : shapeQQ t ≤ (1 + t) ^ 2 := shapeQQ_le_one_add_sq t
    have hmul :
        starAbsSumQ (r.val + 5) i ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2 := by
      have hE0' : 0 ≤ twoScaleMidEnergy0 (r.val + 5) := by
        rw [← hstars]; exact hE0
      exact mul_le_mul hAi hq1 (le_of_lt hq0)
        (mul_nonneg (by norm_num) hE0')
    rw [twoScaleMidEnergyOf]
    have hdiv :
        starAbsSumQ (r.val + 5) i ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hmul])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (1 + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 5) / shapeQQ t) *
            (1 + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_high_pair_sq_slow {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5) {i j : Fin 12}
    (hi : i.val = 11) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hε00 : (0 : ℚ) ≤ ε := le_of_lt hε0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hq2 := shapeQQ_le_one ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg (familyHigh r)
  have hstars : (familyHigh r).val + 2 = r.val + 5 := familyHigh_stars r
  rw [starPairAbsSumOf_slow hε00 hi]
  have hvi : twoScaleVQOf t ε i.val = ε := by simp [twoScaleVQOf, hi]
  rw [hvi]
  by_cases hjbd : j.val = 0 ∨ j.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 5) hjbd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos_one ht00 ht (familyHigh r))))
      (sq_nonneg _)
  · push Not at hjbd
    have hvj : twoScaleVQOf t ε j.val = t :=
      twoScaleVQOf_mid t ε hjbd.1 hjbd.2
    rw [hvj]
    have hAj := starAbsSumQ_sq_le (familyHigh r) j
    rw [hstars] at hAj
    have h2ε : 2 * ε ≤ ε + t := by linarith
    have hqε : ε ^ 2 * shapeQQ t ≤ (ε + t) ^ 2 := by
      have hεq : ε ^ 2 * shapeQQ t ≤ ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      have h24 : ε ^ 2 * 2 ≤ (2 * ε) ^ 2 := by ring_nf; nlinarith [sq_nonneg ε]
      have h4 : (2 * ε) ^ 2 ≤ (ε + t) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) h2ε 2
      nlinarith
    have hL :
        (ε * starAbsSumQ (r.val + 5) j) ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2 := by
      have h1 :
          (ε * starAbsSumQ (r.val + 5) j) ^ 2 * shapeQQ t =
            starAbsSumQ (r.val + 5) j ^ 2 * (ε ^ 2 * shapeQQ t) := by ring
      rw [h1]
      have h2 :
          starAbsSumQ (r.val + 5) j ^ 2 * (ε ^ 2 * shapeQQ t) ≤
            starAbsSumQ (r.val + 5) j ^ 2 * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_left hqε (sq_nonneg _)
      have h3 :
          starAbsSumQ (r.val + 5) j ^ 2 * (ε + t) ^ 2 ≤
            (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_right hAj (sq_nonneg _)
      linarith
    rw [twoScaleMidEnergyOf]
    have hdiv :
        (ε * starAbsSumQ (r.val + 5) j) ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hL])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 5) / shapeQQ t) *
            (ε + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_high_pair_sq_slow_right {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5) {i j : Fin 12}
    (hj : j.val = 11) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hε00 : (0 : ℚ) ≤ ε := le_of_lt hε0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hq2 := shapeQQ_le_one ht00 ht
  have hE0 := twoScaleMidEnergy0_nonneg (familyHigh r)
  have hstars : (familyHigh r).val + 2 = r.val + 5 := familyHigh_stars r
  rw [starPairAbsSumOf_slow_right hε00 hj]
  have hvj : twoScaleVQOf t ε j.val = ε := by simp [twoScaleVQOf, hj]
  rw [hvj]
  by_cases hibd : i.val = 0 ∨ i.val = 11
  · have hs := starAbsSumQ_boundary (r := r.val + 5) hibd
    simp [hs]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (twoScaleMidEnergyOf_pos_one ht00 ht (familyHigh r))))
      (sq_nonneg _)
  · push Not at hibd
    have hvi : twoScaleVQOf t ε i.val = t :=
      twoScaleVQOf_mid t ε hibd.1 hibd.2
    rw [hvi]
    have hAi := starAbsSumQ_sq_le (familyHigh r) i
    rw [hstars] at hAi
    have h2ε : 2 * ε ≤ ε + t := by linarith
    have hqε : ε ^ 2 * shapeQQ t ≤ (ε + t) ^ 2 := by
      have hεq : ε ^ 2 * shapeQQ t ≤ ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      have h24 : ε ^ 2 * 2 ≤ (2 * ε) ^ 2 := by ring_nf; nlinarith [sq_nonneg ε]
      have h4 : (2 * ε) ^ 2 ≤ (ε + t) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) h2ε 2
      nlinarith
    have hL :
        (ε * starAbsSumQ (r.val + 5) i) ^ 2 * shapeQQ t ≤
          (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2 := by
      have h1 :
          (ε * starAbsSumQ (r.val + 5) i) ^ 2 * shapeQQ t =
            starAbsSumQ (r.val + 5) i ^ 2 * (ε ^ 2 * shapeQQ t) := by ring
      rw [h1]
      have h2 :
          starAbsSumQ (r.val + 5) i ^ 2 * (ε ^ 2 * shapeQQ t) ≤
            starAbsSumQ (r.val + 5) i ^ 2 * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_left hqε (sq_nonneg _)
      have h3 :
          starAbsSumQ (r.val + 5) i ^ 2 * (ε + t) ^ 2 ≤
            (16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2 :=
        mul_le_mul_of_nonneg_right hAi (sq_nonneg _)
      linarith
    rw [twoScaleMidEnergyOf]
    have hdiv :
        (ε * starAbsSumQ (r.val + 5) i) ^ 2 ≤
          ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2) /
            shapeQQ t :=
      (le_div_iff₀ hq0).mpr (by linarith [hL])
    have hR :
        ((16 / 25) * twoScaleMidEnergy0 (r.val + 5) * (ε + t) ^ 2) /
            shapeQQ t =
          (16 / 25) * (twoScaleMidEnergy0 (r.val + 5) / shapeQQ t) *
            (ε + t) ^ 2 := by
      field_simp [ne_of_gt hq0]
    rw [hR] at hdiv
    simpa [add_comm] using hdiv

theorem twoScale_high_pair_sq {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5) (i j : Fin 12) :
    starPairAbsSumOf t ε (r.val + 5) i j ^ 2 ≤
      (16 / 25 : ℚ) * twoScaleMidEnergyOf t (r.val + 5) *
        (twoScaleVQOf t ε i.val + twoScaleVQOf t ε j.val) ^ 2 := by
  by_cases hi0 : i.val = 0
  · exact twoScale_high_pair_sq_fast ht0 ht r hi0
  · by_cases hj0 : j.val = 0
    · exact twoScale_high_pair_sq_fast_right ht0 ht r hj0
    · by_cases hi11 : i.val = 11
      · exact twoScale_high_pair_sq_slow ht0 ht hε0 hεt r hi11
      · by_cases hj11 : j.val = 11
        · exact twoScale_high_pair_sq_slow_right ht0 ht hε0 hεt r hj11
        · exact twoScale_high_pair_sq_mids ht0 ht r hi0 hi11 hj0 hj11

theorem twoScale_high_l1_le_rho80 {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5) (i j : Fin 12) :
    (starPairAbsSumOf t ε (r.val + 5) i j : ℝ) / 2 ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
  have hE : 0 ≤ (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
    Rat.cast_nonneg.mpr (le_of_lt
      (twoScaleMidEnergyOf_pos_one (le_of_lt ht0) ht (familyHigh r)))
  have hV : 0 ≤ twoScaleVOf t ε i + twoScaleVOf t ε j :=
    add_nonneg (le_of_lt (twoScaleVOf_pos ht0 hε0 i))
      (le_of_lt (twoScaleVOf_pos ht0 hε0 j))
  have hsq := twoScale_high_pair_sq ht0 ht hε0 hεt r i j
  have hsqR :
      ((starPairAbsSumOf t ε (r.val + 5) i j : ℝ) ^ 2) ≤
        (16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2 := by
    simpa [twoScaleVOf] using (Rat.cast_le (K := ℝ)).mpr hsq
  have hS0 : 0 ≤ (starPairAbsSumOf t ε (r.val + 5) i j : ℝ) :=
    Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsqR
  have hL : Real.sqrt ((starPairAbsSumOf t ε (r.val + 5) i j : ℝ) ^ 2) =
      (starPairAbsSumOf t ε (r.val + 5) i j : ℝ) := Real.sqrt_sq hS0
  have h425 : Real.sqrt (16 / 25 : ℝ) = (4 / 5 : ℝ) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    norm_num
  have hR :
      Real.sqrt
          ((16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
            (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2) =
        (4 / 5 : ℝ) * Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
    have hassoc :
        (16 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
            (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2 =
          (16 / 25 : ℝ) *
            ((twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
              (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2) := by
      ring
    have h1 := Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 / 25)
      ((twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
        (twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2)
    have h2 := Real.sqrt_mul hE ((twoScaleVOf t ε i + twoScaleVOf t ε j) ^ 2)
    rw [hassoc, h1, h425, h2, Real.sqrt_sq hV]
    ring
  nlinarith

theorem twoScale_high_pairwise {t ε : ℚ} (ht0 : 0 < t) (ht : t ≤ 1)
    (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 5), |θ k| ≤ (1 : ℝ) / 2) (i j : Fin 12) :
    |twoScaleVOf t ε i * starRResidual (r.val + 5) θ j -
        twoScaleVOf t ε j * starRResidual (r.val + 5) θ i| ≤
      (4 / 5 : ℝ) * (1 / 2) *
        Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
  have hlin :
      twoScaleVOf t ε i * starRResidual (r.val + 5) θ j -
          twoScaleVOf t ε j * starRResidual (r.val + 5) θ i =
        ∑ k ∈ Icc 1 (r.val + 5),
          θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ) := by
    simp [starRResidual, twoScaleVOf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htri :
      |∑ k ∈ Icc 1 (r.val + 5),
          θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        ∑ k ∈ Icc 1 (r.val + 5),
          |θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ k ∈ Icc 1 (r.val + 5),
      |θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
          twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
        (1 / 2) * |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
            twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| := by
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ k hk) (abs_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  have hhalf :
      ∑ k ∈ Icc 1 (r.val + 5),
          (1 / 2) * |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| =
        (starPairAbsSumOf t ε (r.val + 5) i j : ℝ) / 2 := by
    dsimp [starPairAbsSumOf]
    have hmul :=
      Finset.mul_sum (Icc 1 (r.val + 5))
        (fun k =>
          |((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
              twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)|)
        (1 / 2 : ℝ)
    simp [Rat.cast_sum, Rat.cast_abs] at hmul ⊢
    linarith [hmul]
  have habs : |∑ k ∈ Icc 1 (r.val + 5),
        θ k * ((twoScaleVQOf t ε i.val * starCoeffQ k j.val -
            twoScaleVQOf t ε j.val * starCoeffQ k i.val : ℚ) : ℝ)| ≤
      (starPairAbsSumOf t ε (r.val + 5) i j : ℝ) / 2 := by
    linarith
  rw [hlin]
  exact le_trans habs (twoScale_high_l1_le_rho80 ht0 ht hε0 hεt r i j)

theorem twoScale_high_starR_d_le_rho80 {t ε : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 1) (hε0 : 0 < ε) (hεt : ε ≤ t) (r : Fin 5)
    (θ : ℕ → ℝ) (hθ : ∀ k ∈ Icc 1 (r.val + 5), |θ k| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ k : Fin 12,
      |starRResidual (r.val + 5) θ k + c * twoScaleVOf t ε k| ≤
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
  have hεcap : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine exists_shift_of_pairwise (n := 12) (by omega)
    (twoScaleVOf_pos ht0 hε0) hεcap ?_
  intro i j
  exact twoScale_high_pairwise ht0 ht hε0 hεt r θ hθ i j

theorem gap_s_sq_lt_rho80_high (r : Fin 5) :
    ((r.val + 7 : ℚ) /
        (((12 : ℚ) + 1) * ((12 : ℚ) + 1 - (r.val + 7 : ℚ)))) ^ 2 <
      (4 / 25 : ℚ) * (twoScaleMidEnergy0 (r.val + 5) / 2) := by
  have hr : r.val + 3 < 8 := by omega
  have hE : twoScaleMidEnergy0 (r.val + 5) =
      twoScaleMidEnergy0Val ⟨r.val + 3, hr⟩ := by
    simpa using twoScaleMidEnergy0_eq ⟨r.val + 3, hr⟩
  rw [hE]
  fin_cases r <;> (dsimp [twoScaleMidEnergy0Val]; norm_num)

theorem twoScale_high_flagBRho6_lt_midEnergy {t : ℚ} (ht0 : 0 < t)
    (ht : t ≤ 1) (r : Fin 5) :
    (flagBRho6 12 (r.val + 7) : ℝ) <
      (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
  have ht00 : (0 : ℚ) ≤ t := le_of_lt ht0
  have hq0 : 0 < shapeQQ t := shapeQQ_pos_le_one ht00 ht
  have hqle := shapeQQ_le_one ht00 ht
  have hEmin :
      (twoScaleMidEnergy0 (r.val + 5) / 2 : ℝ) ≤
        (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
    simp only [twoScaleMidEnergyOf]
    have h2 : (2 : ℚ) = shapeQQ 1 := shapeQQ_one.symm
    have : twoScaleMidEnergy0 (r.val + 5) / (2 : ℚ) ≤
        twoScaleMidEnergy0 (r.val + 5) / shapeQQ t :=
      div_le_div_of_nonneg_left (twoScaleMidEnergy0_nonneg (familyHigh r))
        hq0 (by simpa [h2] using hqle)
    exact_mod_cast this
  have hE : (0 : ℝ) ≤ (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr (twoScaleMidEnergyOf_pos_one ht00 ht (familyHigh r)))
  have hD0 : 0 ≤ (4 / 5 : ℝ) * (1 / 2) *
      Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsq := gap_s_sq_lt_rho80_high r
  have hsqR :
      (((r.val + 7 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 7 : ℕ) : ℝ)))) ^ 2 <
        (4 / 25 : ℝ) * (twoScaleMidEnergy0 (r.val + 5) / 2 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hsq
    simpa [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_one, Nat.cast_add] using this
  have hgap :
      ((r.val + 7 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 7 : ℕ) : ℝ))) <
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
    have hcap :
        ((4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ)) ^ 2 =
          (4 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE]
      ring
    have hgap0 : 0 ≤
        ((r.val + 7 : ℕ) : ℝ) /
          ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
            ((r.val + 7 : ℕ) : ℝ))) := by
      have hd1 : (0 : ℝ) < ((12 : ℕ) : ℝ) + 1 := by norm_num
      have hd2 : (0 : ℝ) < (((12 : ℕ) : ℝ) + 1) - ((r.val + 7 : ℕ) : ℝ) := by
        have hlt : r.val + 7 < 12 + 1 := by omega
        have hcast : ((r.val + 7 : ℕ) : ℝ) < ((12 : ℕ) : ℝ) + 1 := by
          push_cast
          exact_mod_cast hlt
        exact sub_pos.mpr hcast
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
    have hEmin' : (4 / 25 : ℝ) *
        (twoScaleMidEnergy0 (r.val + 5) / 2 : ℝ) ≤
        (4 / 25 : ℝ) * (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
      mul_le_mul_of_nonneg_left hEmin (by norm_num)
    nlinarith [Real.sqrt_nonneg (twoScaleMidEnergyOf t (r.val + 5) : ℝ)]
  have hs : 6 < r.val + 7 := by omega
  have hsn : r.val + 7 < 12 + 1 := by omega
  exact flagBRho6_lt_of_gap_lt_rho80 hs hsn hE hD0 le_rfl hgap

/-- Step 5 freeze-6 ρ-splice on the two-scale family `0 < t ≤ 1`,
ranks `s ≥ 7`. -/
theorem twoScale_high_helly_shift_beats_flagBRho6 {t ε : ℚ}
    (ht0 : 0 < t) (ht : t ≤ 1) (hε0 : 0 < ε) (hεt : ε ≤ t)
    (r : Fin 5) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 (r.val + 5), |θ k| ≤ (1 : ℝ) / 2) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |starRResidual (r.val + 5) θ k + c * twoScaleVOf t ε k| ≤
          (4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ)) ∧
      (flagBRho6 12 (r.val + 7) : ℝ) <
        (twoScaleMidEnergyOf t (r.val + 5) : ℝ) := by
  refine ⟨twoScale_high_starR_d_le_rho80 ht0 ht hε0 hεt r θ hθ, ?_⟩
  exact twoScale_high_flagBRho6_lt_midEnergy ht0 ht r

end LonelyRunner
