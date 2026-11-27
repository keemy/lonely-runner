module

public import LonelyRunner.Sieve.ZonotopeKannan
public import LonelyRunner.Sieve.DualCap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 4000000

@[expose] public section

/-!
# Size-reduced Kannan covering and coordinate obstruction

Babai leftovers of a freeze-6 prefix can fail Helly at `ρ = 4/5`. Empirically
the 18-point search Kannan-2 on the **first two** KZ vectors *or* the **last
two** of the prefix, after size reduction (`|μ| ≤ 1/2`), restores Helly.
Energy analysis of the Babai leftover cannot: remaining holes are Helly-false
for that residual. This file lands the decoder, size reduction against an
arbitrary earlier column, a 1D step lemma, and the DualCap 2-sparse kernel
obstruction.

Euclidean `weighted_flag_bound` is untouched. This module does not recertify
`H₀`.
-/

namespace LonelyRunner

open scoped BigOperators
open Finset

/-- Integer shift on two basis indices. -/
def addKannanPair {r : ℕ} (k : Fin r → ℤ) (p q : Fin r) (δp δq : ℤ) :
    Fin r → ℤ :=
  fun j => k j + (if j = p then δp else 0) + (if j = q then δq else 0)

/-- Kannan on an arbitrary index pair: Babai residual minus `δp b_p + δq b_q`. -/
theorem exists_kannan_pair_residual {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr : r ≤ d) (a : Fin r → ℝ) (p q : Fin r) (δp δq : ℤ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ),
      (∀ j : Fin r, |θ j| ≤ 1 / 2) ∧
        (∑ j : Fin r, (a j - (addKannanPair k p q δp δq j : ℝ)) •
            b ⟨j.1, by omega⟩) =
          (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩) -
            ((δp : ℝ) • b ⟨p.1, by omega⟩ +
              (δq : ℝ) • b ⟨q.1, by omega⟩) := by
  let δ : Fin r → ℤ := fun j =>
    (if j = p then δp else 0) + (if j = q then δq else 0)
  obtain ⟨k, θ, hθ, hsum⟩ := babai_sub_int_span b hr a δ
  refine ⟨k, θ, hθ, ?_⟩
  have hadd : ∀ j, addKannanPair k p q δp δq j = k j + δ j := by
    intro j
    simp [addKannanPair, δ]
    abel
  have hsum' :
      ∑ j : Fin r, (a j - (addKannanPair k p q δp δq j : ℝ)) •
          b ⟨j.1, by omega⟩ =
        ∑ j : Fin r, (a j - ((k j + δ j : ℤ) : ℝ)) •
          b ⟨j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hadd]
  have hδsum :
      ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ =
        (δp : ℝ) • b ⟨p.1, by omega⟩ + (δq : ℝ) • b ⟨q.1, by omega⟩ := by
    by_cases hpq : p = q
    · subst hpq
      have hδp : δ p = δp + δq := by simp [δ]
      have hrest : ∀ x ∈ (univ : Finset (Fin r)), x ≠ p →
          (δ x : ℝ) • b ⟨x.1, by omega⟩ = 0 := by
        intro x _ hx
        have : δ x = 0 := by simp [δ, hx]
        simp [this]
      have hsub : ({p} : Finset (Fin r)) ⊆ univ := subset_univ _
      have hsum_p :=
        (sum_subset hsub fun x hx hx' =>
          hrest x hx (by simpa [mem_singleton] using hx')).symm
      simpa [hδp, sum_singleton, add_smul] using hsum_p
    · have hδp : δ p = δp := by simp [δ, hpq]
      have hδq : δ q = δq := by simp [δ, Ne.symm hpq]
      have hrest : ∀ x ∈ (univ : Finset (Fin r)),
          x ∉ ({p, q} : Finset (Fin r)) →
            (δ x : ℝ) • b ⟨x.1, by omega⟩ = 0 := by
        intro x _ hx
        have hx' : x ≠ p ∧ x ≠ q := by
          simpa [mem_insert, mem_singleton] using hx
        have : δ x = 0 := by simp [δ, hx'.1, hx'.2]
        simp [this]
      have hpair : ({p, q} : Finset (Fin r)).sum
          (fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩) =
          (δ p : ℝ) • b ⟨p.1, by omega⟩ +
            (δ q : ℝ) • b ⟨q.1, by omega⟩ :=
        sum_pair hpq
      have hsub : ({p, q} : Finset (Fin r)) ⊆ univ := subset_univ _
      have hsum_pair :
          (univ : Finset (Fin r)).sum
            (fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩) =
          ({p, q} : Finset (Fin r)).sum
            (fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩) :=
        (sum_subset hsub hrest).symm
      calc
        ∑ j : Fin r, (δ j : ℝ) • b ⟨j.1, by omega⟩ =
            (univ : Finset (Fin r)).sum
              (fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩) := rfl
        _ = ({p, q} : Finset (Fin r)).sum
              (fun j => (δ j : ℝ) • b ⟨j.1, by omega⟩) := hsum_pair
        _ = (δ p : ℝ) • b ⟨p.1, by omega⟩ +
              (δ q : ℝ) • b ⟨q.1, by omega⟩ := hpair
        _ = (δp : ℝ) • b ⟨p.1, by omega⟩ +
              (δq : ℝ) • b ⟨q.1, by omega⟩ := by
            rw [hδp, hδq]
  rw [hsum', hsum, hδsum]

/-- Kannan decoder on a chosen index pair, minimizing an arbitrary cost. -/
theorem exists_kannan_pair_decode_of_cost {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr : r ≤ d) (a : Fin r → ℝ) (p q : Fin r) (Q : ℤ → ℤ → ℝ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ) (i j : Fin 3),
      (∀ t : Fin r, |θ t| ≤ 1 / 2) ∧
        ((∑ t : Fin r,
            (a t - (addKannanPair k p q (kannan2Coord i) (kannan2Coord j) t : ℝ)) •
              b ⟨t.1, by omega⟩) =
          (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
            ((kannan2Coord i : ℝ) • b ⟨p.1, by omega⟩ +
              (kannan2Coord j : ℝ) • b ⟨q.1, by omega⟩)) ∧
      (∀ i' j' : Fin 3,
          Q (kannan2Coord i) (kannan2Coord j) ≤
            Q (kannan2Coord i') (kannan2Coord j')) := by
  obtain ⟨i, j, hmin⟩ := exists_kannan2_min Q
  obtain ⟨k, θ, hθ, hsum⟩ :=
    exists_kannan_pair_residual b hr a p q (kannan2Coord i) (kannan2Coord j)
  exact ⟨k, θ, i, j, hθ, hsum, hmin⟩

/-- First-two or last-two Kannan: the cheaper of the two 9-point searches. -/
theorem exists_kannan_first_or_last_of_cost {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr2 : 2 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ) (Q : ℤ → ℤ → ℝ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ) (p q : Fin r) (i j : Fin 3),
      (p = ⟨0, by omega⟩ ∧ q = ⟨1, by omega⟩ ∨
        p = ⟨r - 2, by omega⟩ ∧ q = ⟨r - 1, by omega⟩) ∧
      (∀ t : Fin r, |θ t| ≤ 1 / 2) ∧
        ((∑ t : Fin r,
            (a t - (addKannanPair k p q (kannan2Coord i) (kannan2Coord j) t : ℝ)) •
              b ⟨t.1, by omega⟩) =
          (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
            ((kannan2Coord i : ℝ) • b ⟨p.1, by omega⟩ +
              (kannan2Coord j : ℝ) • b ⟨q.1, by omega⟩)) ∧
      (∀ i' j' : Fin 3,
          Q (kannan2Coord i) (kannan2Coord j) ≤
            Q (kannan2Coord i') (kannan2Coord j')) := by
  obtain ⟨k0, θ0, i0, j0, hθ0, hsum0, hmin0⟩ :=
    exists_kannan_pair_decode_of_cost b hr a
      (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ Q
  obtain ⟨k1, θ1, i1, j1, hθ1, hsum1, hmin1⟩ :=
    exists_kannan_pair_decode_of_cost b hr a
      (⟨r - 2, by omega⟩ : Fin r) ⟨r - 1, by omega⟩ Q
  by_cases hle :
      Q (kannan2Coord i0) (kannan2Coord j0) ≤
        Q (kannan2Coord i1) (kannan2Coord j1)
  · exact ⟨k0, θ0, ⟨0, by omega⟩, ⟨1, by omega⟩, i0, j0,
      Or.inl ⟨rfl, rfl⟩, hθ0, hsum0, hmin0⟩
  · exact ⟨k1, θ1, ⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩, i1, j1,
      Or.inr ⟨rfl, rfl⟩, hθ1, hsum1, hmin1⟩

/-- Cheaper of first-two vs last-two, each with its own cost. The chosen
value is `≤` every one of the 18 plane evaluations. Needs `4 ≤ r` so the
planes are disjoint (`r-2 ≠ 0`). -/
theorem exists_kannan_first_or_last_of_two_costs {n d r : ℕ}
    (b : Fin d → Fin n → ℝ) (hr4 : 4 ≤ r) (hr : r ≤ d) (a : Fin r → ℝ)
    (Q01 Qlast : ℤ → ℤ → ℝ) :
    ∃ (k : Fin r → ℤ) (θ : Fin r → ℝ) (p q : Fin r) (i j : Fin 3),
      (p = ⟨0, by omega⟩ ∧ q = ⟨1, by omega⟩ ∨
        p = ⟨r - 2, by omega⟩ ∧ q = ⟨r - 1, by omega⟩) ∧
      (∀ t : Fin r, |θ t| ≤ 1 / 2) ∧
        ((∑ t : Fin r,
            (a t - (addKannanPair k p q (kannan2Coord i) (kannan2Coord j) t : ℝ)) •
              b ⟨t.1, by omega⟩) =
          (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
            ((kannan2Coord i : ℝ) • b ⟨p.1, by omega⟩ +
              (kannan2Coord j : ℝ) • b ⟨q.1, by omega⟩)) ∧
      (∀ i' j' : Fin 3,
          (if p = ⟨0, by omega⟩ then Q01 else Qlast)
              (kannan2Coord i) (kannan2Coord j) ≤
            Q01 (kannan2Coord i') (kannan2Coord j')) ∧
      (∀ i' j' : Fin 3,
          (if p = ⟨0, by omega⟩ then Q01 else Qlast)
              (kannan2Coord i) (kannan2Coord j) ≤
            Qlast (kannan2Coord i') (kannan2Coord j')) := by
  obtain ⟨k0, θ0, i0, j0, hθ0, hsum0, hmin0⟩ :=
    exists_kannan_pair_decode_of_cost b hr a
      (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ Q01
  obtain ⟨k1, θ1, i1, j1, hθ1, hsum1, hmin1⟩ :=
    exists_kannan_pair_decode_of_cost b hr a
      (⟨r - 2, by omega⟩ : Fin r) ⟨r - 1, by omega⟩ Qlast
  by_cases hle :
      Q01 (kannan2Coord i0) (kannan2Coord j0) ≤
        Qlast (kannan2Coord i1) (kannan2Coord j1)
  · refine ⟨k0, θ0, ⟨0, by omega⟩, ⟨1, by omega⟩, i0, j0,
      Or.inl ⟨rfl, rfl⟩, hθ0, hsum0, ?_, ?_⟩
    · intro i' j'
      simpa using hmin0 i' j'
    · intro i' j'
      have hQ0 :
          Q01 (kannan2Coord i0) (kannan2Coord j0) ≤
            Qlast (kannan2Coord i1) (kannan2Coord j1) := hle
      have : Q01 (kannan2Coord i0) (kannan2Coord j0) ≤
          Qlast (kannan2Coord i') (kannan2Coord j') :=
        le_trans hQ0 (hmin1 i' j')
      simpa using this
  · have hle' :
        Qlast (kannan2Coord i1) (kannan2Coord j1) ≤
          Q01 (kannan2Coord i0) (kannan2Coord j0) :=
      le_of_not_ge hle
    refine ⟨k1, θ1, ⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩, i1, j1,
      Or.inr ⟨rfl, rfl⟩, hθ1, hsum1, ?_, ?_⟩
    · intro i' j'
      have : Qlast (kannan2Coord i1) (kannan2Coord j1) ≤
          Q01 (kannan2Coord i') (kannan2Coord j') :=
        le_trans hle' (hmin0 i' j')
      have hp :
          ¬ (⟨r - 2, by omega⟩ : Fin r) = ⟨0, by omega⟩ := by
        intro h
        have : r - 2 = 0 := congrArg Fin.val h
        omega
      simpa [hp] using this
    · intro i' j'
      have hp :
          ¬ (⟨r - 2, by omega⟩ : Fin r) = ⟨0, by omega⟩ := by
        intro h
        have : r - 2 = 0 := congrArg Fin.val h
        omega
      simpa [hp] using hmin1 i' j'

/-- Size-reduce column `i` against column `j`. -/
noncomputable def sizeReduceAgainst {n d : ℕ} (b : Fin d → Fin n → ℝ)
    (i j : Fin d) : Fin d → Fin n → ℝ :=
  fun k =>
    if k = i then b i - (roundZ (gsCoeff b i j) : ℝ) • b j
    else b k

theorem sizeReduceAgainst_off {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {i j k : Fin d} (hki : k ≠ i) :
    sizeReduceAgainst b i j k = b k := by
  simp [sizeReduceAgainst, hki]

theorem sizeReduceAgainst_i {n d : ℕ} (b : Fin d → Fin n → ℝ) (i j : Fin d) :
    sizeReduceAgainst b i j i =
      b i - (roundZ (gsCoeff b i j) : ℝ) • b j := by
  simp [sizeReduceAgainst, ↓reduceIte]

/-- Gram–Schmidt at `j` depends only on columns `0, …, j`. -/
theorem gramSchmidt_eq_of_agree_upto {n d : ℕ} {b b' : Fin d → Fin n → ℝ}
    {j : Fin d} (h : ∀ k : Fin d, k.1 ≤ j.1 → b' k = b k) :
    gramSchmidt b' j = gramSchmidt b j := by
  have hstrong : ∀ m : ℕ, ∀ i : Fin d, i.1 ≤ m → i.1 ≤ j.1 →
      gramSchmidt b' i = gramSchmidt b i := by
    intro m
    induction m with
    | zero =>
      intro i hi0 hij
      have hi : i.val = 0 := by omega
      have hb' : b' i = b i := h i (by omega)
      rw [← basis_zero_eq_gs b' hi, ← basis_zero_eq_gs b hi, hb']
    | succ m ih =>
      intro i hi hij
      by_cases hile : i.1 ≤ m
      · exact ih i hile hij
      · have : i.1 = m + 1 := by omega
        rw [gramSchmidt_eq, gramSchmidt_eq, h i hij]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hki
        · have hk_le : k.1 ≤ m := by omega
          have hk_j : k.1 ≤ j.1 := by omega
          have hg := ih k hk_le hk_j
          have hcoeff : gsCoeff b' i k = gsCoeff b i k := by
            dsimp [gsCoeff]
            rw [hg, h i hij]
          rw [hcoeff, hg]
        · rfl
  exact hstrong j.1 j le_rfl le_rfl

theorem sizeReduceAgainst_gs_prev {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {i j : Fin d} (hj : j.1 < i.1) :
    gramSchmidt (sizeReduceAgainst b i j) j = gramSchmidt b j := by
  refine gramSchmidt_eq_of_agree_upto (b := b)
    (b' := sizeReduceAgainst b i j) (j := j) ?_
  intro k hk
  have hki : k ≠ i := fun h => by
    have : k.val = i.val := congrArg Fin.val h
    omega
  exact sizeReduceAgainst_off b hki

theorem basis_dot_own_gs {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (j : Fin d) :
    dotVec (b j) (gramSchmidt b j) = normSq (gramSchmidt b j) := by
  have hde := eq_sum_gramSchmidt b j
  rw [hde, dotVec_add_left, dotVec_sum_left]
  have hrest :
      ∑ k : Fin d,
          dotVec (if k.1 < j.1 then gsCoeff b j k • gramSchmidt b k else 0)
            (gramSchmidt b j) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hkj
    · have hne : k ≠ j := fun h => by
        have : k.val = j.val := congrArg Fin.val h
        omega
      rw [dotVec_smul_left, gramSchmidt_orthog hb hne, mul_zero]
    · exact dotVec_zero_left _
  rw [hrest, add_zero]
  rfl

/-- After reducing `b_i` against `b_j` (`j < i`), `|μ_{ij}| ≤ 1/2`. -/
theorem sizeReduceAgainst_mu_le {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hj : j.1 < i.1) :
    |gsCoeff (sizeReduceAgainst b i j) i j| ≤ 1 / 2 := by
  have hpos : 0 < normSq (gramSchmidt b j) := gramSchmidt_normSq_pos hb j
  have hg := sizeReduceAgainst_gs_prev b hj
  have htne : normSq (gramSchmidt b j) ≠ 0 := ne_of_gt hpos
  have hbj := basis_dot_own_gs hb j
  dsimp [gsCoeff]
  rw [hg, sizeReduceAgainst_i, dotVec_sub_left, dotVec_smul_left]
  have hμ :
      (dotVec (b i) (gramSchmidt b j) -
          (roundZ (gsCoeff b i j) : ℝ) *
            dotVec (b j) (gramSchmidt b j)) /
        normSq (gramSchmidt b j) =
      gsCoeff b i j - (roundZ (gsCoeff b i j) : ℝ) := by
    dsimp [gsCoeff]
    rw [hbj]
    field_simp [htne]
  rw [hμ]
  exact abs_sub_roundZ _

/-- 1D Kannan step into `[-cap, cap]` when `|u|` is comparable to `|A|`. -/
theorem step_into_cap {A u cap : ℝ} (hcap : 0 ≤ cap)
    (hlo : |A| - cap ≤ |u|) (hhi : |u| ≤ |A| + cap) :
    ∃ δ : ℤ, |δ| ≤ 1 ∧ |A - (δ : ℝ) * u| ≤ cap := by
  by_cases hA : |A| ≤ cap
  · refine ⟨0, by simp, ?_⟩
    simpa using hA
  · have hAgt : cap < |A| := lt_of_not_ge hA
    let δ : ℤ := if 0 ≤ A * u then 1 else -1
    have hδabs : |δ| ≤ 1 := by
      by_cases hsgn : 0 ≤ A * u <;> simp [δ, hsgn]
    have hδu : (δ : ℝ) * u = (if 0 ≤ A then (1 : ℝ) else -1) * |u| := by
      rcases le_total 0 A with hA0 | hA0 <;> rcases le_total 0 u with hu0 | hu0
      · have hpos : 0 ≤ A * u := mul_nonneg hA0 hu0
        simp [δ, hpos, hA0, abs_of_nonneg hu0]
      · have hneg : A * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 hu0
        have hite : ¬ 0 ≤ A * u := by
          intro h
          have : A * u = 0 := le_antisymm hneg h
          have hAne : A ≠ 0 := fun h0 => by
            rw [h0, abs_zero] at hAgt
            linarith
          have hu0' : u = 0 := by
            have := mul_eq_zero.mp this
            rcases this with hA' | hu'
            · exact (hAne hA').elim
            · exact hu'
          rw [hu0', abs_zero] at hlo
          linarith
        simp [δ, hite, hA0, abs_of_nonpos hu0]
      · have hneg : A * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA0 hu0
        have hite : ¬ 0 ≤ A * u := by
          intro h
          have : A * u = 0 := le_antisymm hneg h
          have hAne : A ≠ 0 := fun h0 => by
            rw [h0, abs_zero] at hAgt
            linarith
          have hu0' : u = 0 := by
            rcases mul_eq_zero.mp this with hA' | hu'
            · exact (hAne hA').elim
            · exact hu'
          rw [hu0', abs_zero] at hlo
          linarith
        have hAneg : ¬ 0 ≤ A := not_le.mpr (lt_of_le_of_ne hA0 (fun h0 => by
          rw [h0, abs_zero] at hAgt; linarith))
        simp [δ, hite, hAneg, abs_of_nonneg hu0]
      · have hpos : 0 ≤ A * u := mul_nonneg_of_nonpos_of_nonpos hA0 hu0
        have hAneg : ¬ 0 ≤ A := not_le.mpr (lt_of_le_of_ne hA0 (fun h0 => by
          rw [h0, abs_zero] at hAgt; linarith))
        simp [δ, hpos, hAneg, abs_of_nonpos hu0]
    refine ⟨δ, hδabs, ?_⟩
    have hstep : A - (δ : ℝ) * u =
        (if 0 ≤ A then (1 : ℝ) else -1) * (|A| - |u|) := by
      rw [hδu]
      rcases le_total 0 A with hA0 | hA0
      · simp [hA0, abs_of_nonneg hA0]
      · have hAneg : ¬ 0 ≤ A := not_le.mpr (lt_of_le_of_ne hA0 (fun h0 => by
          rw [h0, abs_zero] at hAgt; linarith))
        simp [hAneg, abs_of_nonpos hA0]
        ring
    have habs : |A - (δ : ℝ) * u| = |(|A| - |u|)| := by
      rw [hstep, abs_mul]
      have : |(if 0 ≤ A then (1 : ℝ) else -1)| = 1 := by
        by_cases hA0 : 0 ≤ A <;> simp [hA0]
      rw [this, one_mul]
    rw [habs]
    exact abs_sub_le_iff.mpr ⟨by linarith [hlo], by linarith [hhi]⟩

/-- 2D identity: the pair form is at most Euclidean mass on those two coords. -/
theorem wedge_sq_le_two_coord (a b x y : ℝ) :
    (a * y - b * x) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (a * x + b * y)]

theorem two_coord_le_normSq {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    x i ^ 2 + x j ^ 2 ≤ normSq x := by
  unfold normSq dotVec
  have hnn : ∀ k : Fin n, 0 ≤ x k * x k := fun k => mul_self_nonneg _
  have hsub :
      ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k ≤
        ∑ k ∈ (univ : Finset (Fin n)), x k * x k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hnn k
  have hpair :
      ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k = x i * x i + x j * x j :=
    sum_pair hij
  calc x i ^ 2 + x j ^ 2
      = x i * x i + x j * x j := by ring
    _ = ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k := hpair.symm
    _ ≤ ∑ k ∈ (univ : Finset (Fin n)), x k * x k := hsub

theorem abs_wedge_le_norm_mul {n : ℕ} (e vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    |vS i * e j - vS j * e i| ≤
      Real.sqrt (normSq e) * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
  have hnn_e : 0 ≤ normSq e := normSq_nonneg e
  have hnn_b : 0 ≤ vS i ^ 2 + vS j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : e i ^ 2 + e j ^ 2 ≤ normSq e := two_coord_le_normSq e hij
  have hcs := wedge_sq_le_two_coord (vS i) (vS j) (e i) (e j)
  have : |vS i * e j - vS j * e i| ^ 2 ≤
      (Real.sqrt (normSq e) * Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hnn_e, Real.sq_sqrt hnn_b]
    calc (vS i * e j - vS j * e i) ^ 2
        ≤ (vS i ^ 2 + vS j ^ 2) * (e i ^ 2 + e j ^ 2) := hcs
      _ ≤ (vS i ^ 2 + vS j ^ 2) * normSq e :=
            mul_le_mul_of_nonneg_left h2 hnn_b
      _ = normSq e * (vS i ^ 2 + vS j ^ 2) := mul_comm _ _
  have hrhs : 0 ≤ Real.sqrt (normSq e) * Real.sqrt (vS i ^ 2 + vS j ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hrhs).mp this

/-- Geometric lower bound on a Lovász chain: `t_k ≥ (3/4)^k t₀`. -/
theorem kz_t_geom {d : ℕ} (hd : 0 < d) (t : Fin d → ℝ)
    (hL : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (k : Fin d) :
    (3 / 4 : ℝ) ^ k.1 * t ⟨0, hd⟩ ≤ t k := by
  have hnat : ∀ n : ℕ, (hn : n < d) →
      (3 / 4 : ℝ) ^ n * t ⟨0, hd⟩ ≤ t ⟨n, hn⟩ := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm : m < d := Nat.lt_of_succ_lt hn
      have ihm := ih hm
      have hLk := hL ⟨m, hm⟩ hn
      have hnn : 0 ≤ (3 / 4 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left ihm hnn
      have : (3 / 4 : ℝ) ^ (m + 1) * t ⟨0, hd⟩ ≤
          (3 / 4 : ℝ) * t ⟨m, hm⟩ := by
        simpa [pow_succ, mul_assoc, mul_left_comm] using hmul
      exact le_trans this hLk
  simpa using hnat k.1 k.isLt

/-- Distinct positive speeds have no 2-support integer relation. -/
theorem no_two_sparse_integer_kernel {n : ℕ} {v : Fin n → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    {i j : Fin n} (hij : i ≠ j) {a b : ℤ}
    (hrel : a * (v i : ℤ) + b * (v j : ℤ) = 0)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    3 ≤ a * a + b * b := by
  let h : Fin n → ℤ := fun k => if k = i then a else if k = j then b else 0
  have hdot : ∑ k, h k * (v k : ℤ) = 0 := by
    have hf : ∀ k ∈ univ, k ∉ ({i, j} : Finset (Fin n)) →
        h k * (v k : ℤ) = 0 := by
      intro k _ hk
      have hki : k ≠ i := fun h => by subst h; exact hk (mem_insert_self _ _)
      have hkj : k ≠ j := fun h => by
        subst h; exact hk (mem_insert_of_mem (mem_singleton_self _))
      simp [h, hki, hkj]
    have hsum := (sum_subset (subset_univ ({i, j} : Finset (Fin n))) hf).symm
    rw [hsum, sum_pair hij]
    simp [h, Ne.symm hij, hrel]
  have hne' : ∃ k, h k ≠ 0 := by
    rcases hne with ha | hb
    · exact ⟨i, by simp [h, ha]⟩
    · exact ⟨j, by simp [h, Ne.symm hij, hb]⟩
  have hge := integer_relation_sq_ge_three hinj hpos hdot hne'
  have hf : ∀ k ∈ univ, k ∉ ({i, j} : Finset (Fin n)) →
      h k * h k = 0 := by
    intro k _ hk
    have hki : k ≠ i := fun h => by subst h; exact hk (mem_insert_self _ _)
    have hkj : k ≠ j := fun h => by
      subst h; exact hk (mem_insert_of_mem (mem_singleton_self _))
    simp [h, hki, hkj]
  have hsum := (sum_subset (subset_univ ({i, j} : Finset (Fin n))) hf).symm
  have : ∑ k, h k * h k = a * a + b * b := by
    rw [hsum, sum_pair hij]
    simp [h, Ne.symm hij]
  rwa [this] at hge

/-- Size reduction is unimodular, so it preserves linear independence. -/
theorem sizeReduceAgainst_li {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hne : i ≠ j) :
    LinearIndependent ℝ (sizeReduceAgainst b i j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let m : ℝ := (roundZ (gsCoeff b i j) : ℝ)
  have hsplit :
      ∑ l : Fin d, c l • sizeReduceAgainst b i j l =
        (∑ l : Fin d, c l • b l) - (c i * m) • b j := by
    have hterm : ∀ l, c l • sizeReduceAgainst b i j l =
        c l • b l - (if l = i then (c i * m) • b j else 0) := by
      intro l
      by_cases hli : l = i
      · rw [hli, sizeReduceAgainst_i, smul_sub]
        have : c i • (m • b j) = (c i * m) • b j := by
          rw [smul_smul]
        rw [this]
        simp
      · rw [sizeReduceAgainst_off b hli]
        simp [hli]
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib]
    have : ∑ l : Fin d, (if l = i then (c i * m) • b j else 0) =
        (c i * m) • b j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hne'; simp [hne']
      · intro hnu; exact absurd (mem_univ i) hnu
    rw [this]
  have hrew :
      (∑ l : Fin d, c l • b l) - (c i * m) • b j =
        ∑ l : Fin d, (c l - (if l = j then c i * m else 0)) • b l := by
    have hr :
        ∑ l : Fin d, (if l = j then c i * m else 0) • b l =
          (c i * m) • b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hne'; simp [hne']
      · intro hnu; exact absurd (mem_univ j) hnu
    have hpt : ∀ l,
        (c l - (if l = j then c i * m else 0)) • b l =
          c l • b l - (if l = j then c i * m else 0) • b l := by
      intro l
      rw [sub_smul]
    rw [Finset.sum_congr rfl fun l _ => hpt l, Finset.sum_sub_distrib, hr]
  have hcomb :
      ∑ l : Fin d, (c l - (if l = j then c i * m else 0)) • b l = 0 := by
    rw [← hrew, ← hsplit, hc]
  intro l
  have hcoeff := Fintype.linearIndependent_iff.mp hb _ hcomb
  by_cases hlj : l = j
  · have hi := hcoeff i
    have hiz : c i = 0 := by
      simp [hne] at hi
      exact hi
    have hj := hcoeff j
    simp [hiz] at hj
    rw [hlj]
    exact hj
  · simpa [hlj] using hcoeff l

/-- Size-reduce the Kannan planes: column `1` against `0`, then last
against last-but-one. -/
noncomputable def sizeReducePlanes {n d : ℕ} (b : Fin d → Fin n → ℝ)
    (r : ℕ) (hr4 : 4 ≤ r) (hr : r ≤ d) : Fin d → Fin n → ℝ :=
  sizeReduceAgainst
    (sizeReduceAgainst b ⟨1, by omega⟩ ⟨0, by omega⟩)
    ⟨r - 1, by omega⟩ ⟨r - 2, by omega⟩

theorem sizeReducePlanes_mu_first {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    |gsCoeff (sizeReducePlanes b r hr4 hr) ⟨1, by omega⟩ ⟨0, by omega⟩| ≤
      1 / 2 := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2 : r - 2 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr
  have h01 :
      gsCoeff (sizeReducePlanes b r hr4 hr) ⟨1, hd1⟩ ⟨0, by omega⟩ =
        gsCoeff (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩)
          ⟨1, hd1⟩ ⟨0, by omega⟩ := by
    unfold sizeReducePlanes gsCoeff
    have hgs :
        gramSchmidt
            (sizeReduceAgainst (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩)
              ⟨r - 1, hr1⟩ ⟨r - 2, hr2⟩)
            ⟨0, by omega⟩ =
          gramSchmidt (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩)
            ⟨0, by omega⟩ := by
      refine gramSchmidt_eq_of_agree_upto ?_
      intro t ht
      have hne : t ≠ ⟨r - 1, hr1⟩ := fun h => by
        have ht0 : t.val = 0 := Nat.eq_zero_of_le_zero ht
        have hrt : t.val = r - 1 := congrArg Fin.val h
        omega
      exact sizeReduceAgainst_off _ hne
    rw [hgs]
    have h1 :
        sizeReduceAgainst (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩)
          ⟨r - 1, hr1⟩ ⟨r - 2, hr2⟩ ⟨1, hd1⟩ =
          sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩ ⟨1, hd1⟩ :=
      sizeReduceAgainst_off _ (fun h => by
        have : (1 : ℕ) = r - 1 := congrArg Fin.val h
        omega)
    rw [h1]
  rw [h01]
  exact sizeReduceAgainst_mu_le hb Nat.zero_lt_one

theorem sizeReducePlanes_mu_last {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    |gsCoeff (sizeReducePlanes b r hr4 hr)
        ⟨r - 1, by omega⟩ ⟨r - 2, by omega⟩| ≤ 1 / 2 := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2lt : r - 2 < r - 1 := Nat.sub_succ_lt_self r 1 (by omega)
  have hli : LinearIndependent ℝ
      (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, by omega⟩) :=
    sizeReduceAgainst_li hb (fun h => by
      have : (1 : ℕ) = 0 := congrArg Fin.val h
      omega)
  unfold sizeReducePlanes
  exact sizeReduceAgainst_mu_le hli hr2lt

/-- Geometric sum `∑_{k < n} (3/4)^k = 4 (1 − (3/4)^n)`. -/
theorem geom_three_four_sum (n : ℕ) :
    ∑ k ∈ range n, ((3 / 4 : ℝ) ^ k) =
      4 * (1 - (3 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) ^ n * (3 / 4) := pow_succ _ _
    rw [this]
    ring

/-- Lovász chain: prefix energy is at least the geometric series in `t₀`. -/
theorem prefSum_ge_geom {d : ℕ} (hd : 0 < d) (t : Fin d → ℝ)
    (hL : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hnn : ∀ j : Fin d, 0 ≤ t j) (r : Fin d) :
    4 * (1 - (3 / 4 : ℝ) ^ (r.1 + 1)) * t ⟨0, hd⟩ ≤ prefSum t r.1 := by
  have hnat : ∀ n : ℕ, (hn : n < d) →
      4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) * t ⟨0, hd⟩ ≤ prefSum t n := by
    intro n hn
    induction n with
    | zero =>
      have hE0 : prefSum t 0 = t ⟨0, hd⟩ := by
        unfold prefSum
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro j _ hj
          have : ¬ j.1 ≤ 0 := fun h => hj (Fin.ext (Nat.le_zero.mp h))
          simp [this]
        · intro hnu; exact absurd (mem_univ _) hnu
      have : (4 : ℝ) * (1 - (3 / 4 : ℝ) ^ (0 + 1)) = 1 := by norm_num
      rw [hE0, this, one_mul]
    | succ n ih =>
      have hn' : n < d := Nat.lt_of_succ_lt hn
      have hps := prefSum_succ t hn
      have ht := kz_t_geom hd t hL ⟨n + 1, hn⟩
      have hih := ih hn'
      have hpow : (3 / 4 : ℝ) ^ (n + 1 + 1) =
          (3 / 4 : ℝ) ^ (n + 1) * (3 / 4) := pow_succ _ _
      have hnn0 : 0 ≤ t ⟨0, hd⟩ := hnn ⟨0, hd⟩
      have hid :
          4 * (1 - (3 / 4 : ℝ) ^ (n + 1 + 1)) * t ⟨0, hd⟩ =
            4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) * t ⟨0, hd⟩ +
              (3 / 4 : ℝ) ^ (n + 1) * t ⟨0, hd⟩ := by
        rw [hpow]; ring
      have hge : (3 / 4 : ℝ) ^ (n + 1) * t ⟨0, hd⟩ ≤
          t ⟨n + 1, hn⟩ := by
        simpa using ht
      rw [hps, hid]
      nlinarith [hih, hge, hnn ⟨n + 1, hn⟩]
  simpa using hnat r.1 r.isLt

/-- For freeze-6 prefixes `s ≥ 7`, Lovász forces `t₀ ≤ (9/25) E`. -/
theorem kz_t0_le_nine_twentyfive {d : ℕ} (hd : 0 < d) (t : Fin d → ℝ)
    (hL : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hnn : ∀ j : Fin d, 0 ≤ t j) {r : Fin d} (hs : 6 < r.1 + 1) :
    t ⟨0, hd⟩ ≤ (9 / 25 : ℝ) * prefSum t r.1 := by
  have hge := prefSum_ge_geom hd t hL hnn r
  have hs7 : 7 ≤ r.1 + 1 := Nat.succ_le_of_lt hs
  have hpow : (3 / 4 : ℝ) ^ (r.1 + 1) ≤ (3 / 4 : ℝ) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs7
  have h37 : (3 / 4 : ℝ) ^ 7 = 2187 / 16384 := by norm_num
  have hfrac : (4 : ℝ) * (1 - (3 / 4 : ℝ) ^ 7) = 14197 / 4096 := by
    rw [h37]; norm_num
  have hpos : 0 < 4 * (1 - (3 / 4 : ℝ) ^ (r.1 + 1)) := by
    have : (3 / 4 : ℝ) ^ (r.1 + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    nlinarith
  have ht0 : 0 ≤ t ⟨0, hd⟩ := hnn ⟨0, hd⟩
  have hE : 0 ≤ prefSum t r.1 := by
    unfold prefSum
    exact Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hnn j
      · exact le_rfl
  have hge' : 4 * (1 - (3 / 4 : ℝ) ^ 7) * t ⟨0, hd⟩ ≤ prefSum t r.1 := by
    have hmono : 4 * (1 - (3 / 4 : ℝ) ^ 7) ≤
        4 * (1 - (3 / 4 : ℝ) ^ (r.1 + 1)) := by
      nlinarith [hpow]
    nlinarith [hge, hmono, ht0]
  have hcmp : (9 / 25 : ℝ) * (4 * (1 - (3 / 4 : ℝ) ^ 7)) ≥ 1 := by
    rw [hfrac]; norm_num
  nlinarith [hge', hE, ht0, hcmp]

/-- Kannan residual of a GS leftover. -/
theorem kannan_residual_eq {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr : r ≤ d) (θ : Fin r → ℝ) (p q : Fin r) (δp δq : ℤ) :
    (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
        ((δp : ℝ) • b ⟨p.1, by omega⟩ + (δq : ℝ) • b ⟨q.1, by omega⟩) =
      (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
        ((δp : ℝ) • b ⟨p.1, by omega⟩ + (δq : ℝ) • b ⟨q.1, by omega⟩) :=
  rfl

/-- Pair-form of a Kannan residual is the leftover pair-form minus the
integer combination of basis pair-forms. -/
theorem wedge_sub_kannan {n d r : ℕ} (b : Fin d → Fin n → ℝ)
    (hr : r ≤ d) (θ : Fin r → ℝ) (vS : Fin n → ℝ)
    (p q : Fin r) (δp δq : ℤ) (x y : Fin n) :
    vS x *
          ((∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
              ((δp : ℝ) • b ⟨p.1, by omega⟩ +
                (δq : ℝ) • b ⟨q.1, by omega⟩)) y -
        vS y *
          ((∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) -
              ((δp : ℝ) • b ⟨p.1, by omega⟩ +
                (δq : ℝ) • b ⟨q.1, by omega⟩)) x =
      (vS x * (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) y -
          vS y * (∑ t : Fin r, θ t • gramSchmidt b ⟨t.1, by omega⟩) x) -
        (δp : ℝ) *
          (vS x * b ⟨p.1, by omega⟩ y - vS y * b ⟨p.1, by omega⟩ x) -
        (δq : ℝ) *
          (vS x * b ⟨q.1, by omega⟩ y - vS y * b ⟨q.1, by omega⟩ x) := by
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cap used by freeze-6 Helly: `(4/5)(1/2) √E`. -/
noncomputable def rho80Cap (E : ℝ) : ℝ :=
  (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E

theorem rho80Cap_nonneg {E : ℝ} (_hE : 0 ≤ E) : 0 ≤ rho80Cap E :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a < b :=
  lt_of_pow_lt_pow_left₀ (2 : ℕ) hb h

/-- Shortest KZ vector cannot overshoot a Helly-failing pair: `|wedge(b₀)| ≤
|A| + cap` whenever `|A| > cap` and `t₀ ≤ (9/25) E`. -/
theorem step_hhi_of_t0 {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hd : 0 < d)
    (vS eS : Fin n → ℝ) {x y : Fin n} (hne : x ≠ y)
    {E A : ℝ} (hE : 0 ≤ E)
    (ht0 : normSq (gramSchmidt b ⟨0, hd⟩) ≤ (9 / 25 : ℝ) * E)
    (_hA : A = vS x * eS y - vS y * eS x)
    (hAgt : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) < |A|) :
    |vS x * b ⟨0, hd⟩ y - vS y * b ⟨0, hd⟩ x| ≤
      |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
  have hg0 : b ⟨0, hd⟩ = gramSchmidt b ⟨0, hd⟩ :=
    basis_zero_eq_gs b rfl
  have hwedge := abs_wedge_le_norm_mul (e := b ⟨0, hd⟩) (vS := vS) hne
  have htnn : 0 ≤ normSq (gramSchmidt b ⟨0, hd⟩) := normSq_nonneg _
  have hsqrt : Real.sqrt (normSq (b ⟨0, hd⟩)) ≤ (3 / 5 : ℝ) * Real.sqrt E := by
    rw [hg0]
    have h := Real.sqrt_le_sqrt ht0
    have hrhs : Real.sqrt ((9 / 25 : ℝ) * E) = (3 / 5 : ℝ) * Real.sqrt E := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 25) E]
      have hsq : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
        have : ((3 / 5 : ℝ) ^ 2) = (9 / 25 : ℝ) := by norm_num
        rw [← this, Real.sqrt_sq (by norm_num)]
      rw [hsq]
    exact le_trans h (le_of_eq hrhs)
  have hnnβ : 0 ≤ Real.sqrt (vS x ^ 2 + vS y ^ 2) := Real.sqrt_nonneg _
  have hcap : 0 ≤ rho80Cap E := rho80Cap_nonneg hE
  have : Real.sqrt (normSq (b ⟨0, hd⟩)) *
      Real.sqrt (vS x ^ 2 + vS y ^ 2) ≤
        (3 / 5 : ℝ) * Real.sqrt E * Real.sqrt (vS x ^ 2 + vS y ^ 2) :=
    mul_le_mul_of_nonneg_right hsqrt hnnβ
  have h35 : (3 / 5 : ℝ) * Real.sqrt E ≤
      rho80Cap E + rho80Cap E := by
    unfold rho80Cap
    have hs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
    nlinarith [hs]
  have htwo : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
      rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) ≤
        |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
    nlinarith [abs_nonneg A, hAgt, hnnβ, hcap]
  calc |vS x * b ⟨0, hd⟩ y - vS y * b ⟨0, hd⟩ x|
      ≤ Real.sqrt (normSq (b ⟨0, hd⟩)) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) := hwedge
    _ ≤ (3 / 5 : ℝ) * Real.sqrt E *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) := this
    _ ≤ (rho80Cap E + rho80Cap E) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) :=
          mul_le_mul_of_nonneg_right h35 hnnβ
    _ = rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
          rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by ring
    _ ≤ |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := htwo

theorem sizeReducePlanes_zero {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    sizeReducePlanes b r hr4 hr ⟨0, Nat.zero_lt_of_lt
      (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ =
      b ⟨0, Nat.zero_lt_of_lt
        (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt
    (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2 : r - 2 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr
  unfold sizeReducePlanes
  have hne : (⟨0, hd0⟩ : Fin d) ≠ ⟨r - 1, hr1⟩ := fun h => by
    have : (0 : ℕ) = r - 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne]
  have hne1 : (⟨0, hd0⟩ : Fin d) ≠ ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
      (le_trans hr4 hr)⟩ := fun h => by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne1]

theorem sizeReducePlanes_one {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    sizeReducePlanes b r hr4 hr ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
        (le_trans hr4 hr)⟩ =
      b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)⟩ -
        (roundZ (gsCoeff b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
            (le_trans hr4 hr)⟩ ⟨0, Nat.zero_lt_of_lt
          (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩) : ℝ) •
          b ⟨0, Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2 : r - 2 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr
  unfold sizeReducePlanes
  have hne : (⟨1, hd1⟩ : Fin d) ≠ ⟨r - 1, hr1⟩ := fun h => by
    have : (1 : ℕ) = r - 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne, sizeReduceAgainst_i]

/-- Size-reduced `b₁` is `g₁ + (μ₀₁ − round μ₀₁) g₀`. -/
theorem sizeReducePlanes_one_eq_gs {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    sizeReducePlanes b r hr4 hr ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
        (le_trans hr4 hr)⟩ =
      gramSchmidt b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
          (le_trans hr4 hr)⟩ +
        (gsCoeff b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
              (le_trans hr4 hr)⟩
            ⟨0, Nat.zero_lt_of_lt
              (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ -
          (roundZ (gsCoeff b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
                (le_trans hr4 hr)⟩
              ⟨0, Nat.zero_lt_of_lt
                (Nat.lt_of_lt_of_le (by omega : 0 < 4)
                  (le_trans hr4 hr))⟩) : ℝ)) •
          gramSchmidt b ⟨0, Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  rw [sizeReducePlanes_one]
  have hb0 : b ⟨0, hd0⟩ = gramSchmidt b ⟨0, hd0⟩ :=
    basis_zero_eq_gs b rfl
  have hb1 := eq_sum_gramSchmidt b ⟨1, hd1⟩
  have hsum :
      (∑ j : Fin d,
          if j.1 < (⟨1, hd1⟩ : Fin d).1 then
            gsCoeff b ⟨1, hd1⟩ j • gramSchmidt b j else 0) =
        gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩ • gramSchmidt b ⟨0, hd0⟩ := by
    rw [Finset.sum_eq_single (⟨0, hd0⟩ : Fin d)]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := by
        intro h
        exact hj (Fin.ext h)
      have : ¬ j.1 < 1 := by omega
      simp [this]
    · intro hnu
      exact absurd (mem_univ _) hnu
  rw [hb1, hsum, hb0, add_sub_assoc, ← sub_smul]

/-- Parseval for the size-reduced second KZ vector. -/
theorem sizeReducePlanes_one_normSq {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    normSq (sizeReducePlanes b r hr4 hr ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
        (le_trans hr4 hr)⟩) =
      normSq (gramSchmidt b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
          (le_trans hr4 hr)⟩) +
        (gsCoeff b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
              (le_trans hr4 hr)⟩
            ⟨0, Nat.zero_lt_of_lt
              (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ -
          (roundZ (gsCoeff b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
                (le_trans hr4 hr)⟩
              ⟨0, Nat.zero_lt_of_lt
                (Nat.lt_of_lt_of_le (by omega : 0 < 4)
                  (le_trans hr4 hr))⟩) : ℝ)) ^ 2 *
          normSq (gramSchmidt b ⟨0, Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩) := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  rw [sizeReducePlanes_one_eq_gs]
  have horth :=
    gramSchmidt_orthog hb
      (show (⟨1, hd1⟩ : Fin d) ≠ ⟨0, hd0⟩ from fun h => by
        have : (1 : ℕ) = 0 := congrArg Fin.val h
        omega)
  have hc :
      dotVec (gramSchmidt b ⟨1, hd1⟩)
          ((gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩ -
              (roundZ (gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩) : ℝ)) •
            gramSchmidt b ⟨0, hd0⟩) = 0 := by
    rw [dotVec_smul_right, horth, mul_zero]
  rw [normSq_add, hc, mul_zero, add_zero, normSq_smul]

/-- Size reduction gives `‖bSR₁‖² ≤ t₁ + t₀/4`. -/
theorem sizeReducePlanes_one_normSq_le {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    normSq (sizeReducePlanes b r hr4 hr ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
        (le_trans hr4 hr)⟩) ≤
      normSq (gramSchmidt b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
          (le_trans hr4 hr)⟩) +
        (1 / 4 : ℝ) *
          normSq (gramSchmidt b ⟨0, Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩) := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  rw [sizeReducePlanes_one_normSq hb hr4 hr]
  have hμ :=
    abs_le.mp
      (abs_sub_roundZ
        (gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩))
  have ht0 :
      0 ≤ normSq (gramSchmidt b ⟨0, hd0⟩) :=
    normSq_nonneg _
  have hsq :
      (gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩ -
          (roundZ (gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩) : ℝ)) ^ 2 ≤
        (1 / 4 : ℝ) := by
    nlinarith [hμ.1, hμ.2]
  nlinarith [hsq, ht0]

/-- Prefix energy dominates `t₀` plus a geometric series in `t₁`. -/
theorem prefSum_ge_t0_geom_t1 {d : ℕ} (hd1 : 1 < d) (t : Fin d → ℝ)
    (hL : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hnn : ∀ j : Fin d, 0 ≤ t j) {r : Fin d} (hr1 : 1 ≤ r.1) :
    t ⟨0, Nat.zero_lt_of_lt hd1⟩ +
        4 * (1 - (3 / 4 : ℝ) ^ r.1) * t ⟨1, hd1⟩ ≤
      prefSum t r.1 := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  have _hnn0 := hnn ⟨0, hd0⟩
  have hnat : ∀ n : ℕ, (hn : n < d) → (h1 : 1 ≤ n) →
      t ⟨0, hd0⟩ + 4 * (1 - (3 / 4 : ℝ) ^ n) * t ⟨1, hd1⟩ ≤
        prefSum t n := by
    intro n hn h1
    induction n with
    | zero =>
      omega
    | succ n ih =>
      have hps := prefSum_succ t hn
      by_cases hn0 : n = 0
      · subst hn0
        have hE1 : prefSum t 1 = t ⟨0, hd0⟩ + t ⟨1, hd1⟩ := by
          have h0 : (0 : ℕ) + 1 < d := hn
          have hps0 := prefSum_succ t h0
          have hE0 : prefSum t 0 = t ⟨0, hd0⟩ := by
            unfold prefSum
            rw [Finset.sum_eq_single ⟨0, hd0⟩]
            · simp
            · intro j _ hj
              have : ¬ j.1 ≤ 0 := fun h => hj (Fin.ext (Nat.le_zero.mp h))
              simp [this]
            · intro hnu; exact absurd (mem_univ _) hnu
          simpa [hE0] using hps0
        have hgeom : (4 : ℝ) * (1 - (3 / 4 : ℝ) ^ 1) = 1 := by norm_num
        rw [hE1, hgeom, one_mul]
      · have hn' : n < d := Nat.lt_of_succ_lt hn
        have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hih := ih hn' h1n
        have ht := kz_t_geom hd0 t hL ⟨n + 1, hn⟩
        have hfrom1 : (3 / 4 : ℝ) ^ n * t ⟨1, hd1⟩ ≤
            t ⟨n + 1, hn⟩ := by
          have hstep : ∀ m : ℕ, (hm : m + 1 < d) →
              (3 / 4 : ℝ) ^ m * t ⟨1, hd1⟩ ≤ t ⟨m + 1, hm⟩ := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih' =>
              have hm' : m + 1 < d := Nat.lt_of_succ_lt hm
              have ihm := ih' hm'
              have hLk := hL ⟨m + 1, hm'⟩ hm
              have hnn34 : 0 ≤ (3 / 4 : ℝ) := by norm_num
              have hmul := mul_le_mul_of_nonneg_left ihm hnn34
              have : (3 / 4 : ℝ) ^ (m + 1) * t ⟨1, hd1⟩ ≤
                  (3 / 4 : ℝ) * t ⟨m + 1, hm'⟩ := by
                simpa [pow_succ, mul_assoc, mul_left_comm] using hmul
              exact le_trans this hLk
          simpa using hstep n hn
        have hpow : (3 / 4 : ℝ) ^ (n + 1) =
            (3 / 4 : ℝ) ^ n * (3 / 4) := pow_succ _ _
        have hid :
            4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) * t ⟨1, hd1⟩ =
              4 * (1 - (3 / 4 : ℝ) ^ n) * t ⟨1, hd1⟩ +
                (3 / 4 : ℝ) ^ n * t ⟨1, hd1⟩ := by
          rw [hpow]; ring
        rw [hps, hid]
        nlinarith [hih, hfrom1, hnn ⟨n + 1, hn⟩, hnn ⟨1, hd1⟩,
          hnn ⟨0, hd0⟩]
  simpa using hnat r.1 r.isLt hr1

/-- Freeze-6 Lovász: `‖bSR₁‖² ≤ (9/25) E`. -/
theorem kz_sr1_normSq_le_nine_twentyfive {n d : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d)
    (t : Fin d → ℝ)
    (ht : ∀ j : Fin d, t j = normSq (gramSchmidt b j))
    (hL : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hnn : ∀ j : Fin d, 0 ≤ t j)
    {s : Fin d} (hs : 6 < s.1 + 1) :
    normSq (sizeReducePlanes b r hr4 hr ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
        (le_trans hr4 hr)⟩) ≤
      (9 / 25 : ℝ) * prefSum t s.1 := by
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  have hr1 : 1 ≤ s.1 := by omega
  have hle := sizeReducePlanes_one_normSq_le hb hr4 hr
  have hge := prefSum_ge_t0_geom_t1 hd1 t hL hnn hr1
  have hs6 : 6 ≤ s.1 := by omega
  have hpow : (3 / 4 : ℝ) ^ s.1 ≤ (3 / 4 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs6
  have hc6 : (4 : ℝ) * (1 - (3 / 4 : ℝ) ^ 6) = 3367 / 1024 := by
    norm_num
  have hge' :
      t ⟨0, hd0⟩ + (3367 / 1024 : ℝ) * t ⟨1, hd1⟩ ≤ prefSum t s.1 := by
    have hmono :
        4 * (1 - (3 / 4 : ℝ) ^ 6) ≤ 4 * (1 - (3 / 4 : ℝ) ^ s.1) := by
      nlinarith [hpow]
    nlinarith [hge, hmono, hnn ⟨1, hd1⟩]
  have ht0eq : t ⟨0, hd0⟩ = normSq (gramSchmidt b ⟨0, hd0⟩) := ht ⟨0, hd0⟩
  have ht1eq : t ⟨1, hd1⟩ = normSq (gramSchmidt b ⟨1, hd1⟩) := ht ⟨1, hd1⟩
  have hcmp :
      normSq (gramSchmidt b ⟨1, hd1⟩) +
          (1 / 4 : ℝ) * normSq (gramSchmidt b ⟨0, hd0⟩) ≤
        (9 / 25 : ℝ) *
          (t ⟨0, hd0⟩ + (3367 / 1024 : ℝ) * t ⟨1, hd1⟩) := by
    rw [← ht0eq, ← ht1eq]
    nlinarith [hnn ⟨0, hd0⟩, hnn ⟨1, hd1⟩]
  have hE : 0 ≤ prefSum t s.1 := by
    unfold prefSum
    exact Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hnn j
      · exact le_rfl
  have hnine : 0 ≤ (9 / 25 : ℝ) := by norm_num
  have hgeE := mul_le_mul_of_nonneg_left hge' hnine
  nlinarith [hle, hcmp, hgeE, hE]

/-- First-two size-reduced plane in the original basis. -/
theorem sizeReducePlanes_first_smul {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) (δ0 δ1 : ℝ) :
    δ0 • sizeReducePlanes b r hr4 hr ⟨0, by
          exact Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ +
        δ1 • sizeReducePlanes b r hr4 hr ⟨1, by
          exact Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)⟩ =
      (δ0 - δ1 * (roundZ (gsCoeff b ⟨1, by
            exact Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)⟩
          ⟨0, by
            exact Nat.zero_lt_of_lt
              (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩) : ℝ)) •
        b ⟨0, by
          exact Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩ +
      δ1 • b ⟨1, by
        exact Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)⟩ := by
  rw [sizeReducePlanes_zero, sizeReducePlanes_one]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sizeReducePlanes_penult {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    sizeReducePlanes b r hr4 hr ⟨r - 2, by
        have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr⟩ =
      b ⟨r - 2, by
        have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr⟩ := by
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2 : r - 2 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr
  unfold sizeReducePlanes
  have hne : (⟨r - 2, hr2⟩ : Fin d) ≠ ⟨r - 1, hr1⟩ := fun h => by
    have : r - 2 = r - 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne]
  have hne1 : (⟨r - 2, hr2⟩ : Fin d) ≠ ⟨1, hd1⟩ := fun h => by
    have : r - 2 = 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne1]

theorem sizeReducePlanes_last {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) :
    sizeReducePlanes b r hr4 hr ⟨r - 1, by
        have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩ =
      b ⟨r - 1, by
          have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩ -
        (roundZ (gsCoeff
            (sizeReduceAgainst b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
                (le_trans hr4 hr)⟩ ⟨0, Nat.zero_lt_of_lt
              (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩)
            ⟨r - 1, by
              have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
              exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩
            ⟨r - 2, by
              have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
              exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2))
                hr⟩) : ℝ) •
          b ⟨r - 2, by
            have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
            exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr⟩ := by
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
  have hd1 : 1 < d := Nat.lt_of_lt_of_le (by omega : 1 < 4) (le_trans hr4 hr)
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd1
  have hr1 : r - 1 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr
  have hr2 : r - 2 < d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr
  unfold sizeReducePlanes
  rw [sizeReduceAgainst_i]
  have hne : (⟨r - 1, hr1⟩ : Fin d) ≠ ⟨1, hd1⟩ := fun h => by
    have : r - 1 = 1 := congrArg Fin.val h
    omega
  have hne2 : (⟨r - 2, hr2⟩ : Fin d) ≠ ⟨1, hd1⟩ := fun h => by
    have : r - 2 = 1 := congrArg Fin.val h
    omega
  rw [sizeReduceAgainst_off _ hne, sizeReduceAgainst_off _ hne2]

theorem sizeReducePlanes_last_smul {n d : ℕ} (b : Fin d → Fin n → ℝ)
    {r : ℕ} (hr4 : 4 ≤ r) (hr : r ≤ d) (δp δq : ℝ) :
    δp • sizeReducePlanes b r hr4 hr ⟨r - 2, by
          have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr⟩ +
        δq • sizeReducePlanes b r hr4 hr ⟨r - 1, by
          have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩ =
      (δp - δq * (roundZ (gsCoeff
          (sizeReduceAgainst b ⟨1, Nat.lt_of_lt_of_le (by omega : 1 < 4)
              (le_trans hr4 hr)⟩ ⟨0, Nat.zero_lt_of_lt
            (Nat.lt_of_lt_of_le (by omega : 0 < 4) (le_trans hr4 hr))⟩)
          ⟨r - 1, by
            have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
            exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩
          ⟨r - 2, by
            have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
            exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2))
              hr⟩) : ℝ)) •
        b ⟨r - 2, by
          have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 (by omega : 0 < 2)) hr⟩ +
      δq • b ⟨r - 1, by
        have hr0 : 0 < r := Nat.zero_lt_of_lt hr4
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hr0 Nat.one_pos) hr⟩ := by
  rw [sizeReducePlanes_penult, sizeReducePlanes_last]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Four distinct coordinates sit inside Euclidean mass. -/
theorem four_coord_sq_le_normSq {n : ℕ} (x : Fin n → ℝ)
    {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    x i ^ 2 + x j ^ 2 + x k ^ 2 + x l ^ 2 ≤ normSq x := by
  unfold normSq dotVec
  have hnn : ∀ t : Fin n, 0 ≤ x t * x t := fun t => mul_self_nonneg _
  have hij' : ({i, j} : Finset (Fin n)).sum (fun t => x t * x t) =
      x i * x i + x j * x j := sum_pair hij
  have hkl' : ({k, l} : Finset (Fin n)).sum (fun t => x t * x t) =
      x k * x k + x l * x l := sum_pair hkl
  have hdisj : Disjoint ({i, j} : Finset (Fin n)) ({k, l} : Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> contradiction
  have hU :
      (({i, j} : Finset (Fin n)) ∪ {k, l}).sum (fun t => x t * x t) =
        ({i, j} : Finset (Fin n)).sum (fun t => x t * x t) +
          ({k, l} : Finset (Fin n)).sum (fun t => x t * x t) :=
    sum_union hdisj
  have hsub : (({i, j} : Finset (Fin n)) ∪ {k, l}) ⊆ univ := subset_univ _
  have hle :=
    sum_le_sum_of_subset_of_nonneg (s := ({i, j} : Finset (Fin n)) ∪ {k, l})
      (t := univ) (f := fun t => x t * x t) hsub fun t _ _ => hnn t
  calc x i ^ 2 + x j ^ 2 + x k ^ 2 + x l ^ 2
      = x i * x i + x j * x j + x k * x k + x l * x l := by ring
    _ = ({i, j} : Finset (Fin n)).sum (fun t => x t * x t) +
          ({k, l} : Finset (Fin n)).sum (fun t => x t * x t) := by
        rw [hij', hkl']
        ring
    _ = (({i, j} : Finset (Fin n)) ∪ {k, l}).sum (fun t => x t * x t) :=
          hU.symm
    _ ≤ ∑ t ∈ univ, x t * x t := hle

/-- Two disjoint concentrated pairs cannot both exceed `(4/25) E` at
Babai energy `S ≤ E/4`. -/
theorem not_two_disjoint_concentrated {n : ℕ} (x : Fin n → ℝ)
    {i j k l : Fin n} {E : ℝ}
    (_hij : i ≠ j) (_hkl : k ≠ l)
    (hS : x i ^ 2 + x j ^ 2 + x k ^ 2 + x l ^ 2 ≤ (1 / 4 : ℝ) * E)
    (h1 : (4 / 25 : ℝ) * E < x i ^ 2 + x j ^ 2)
    (h2 : (4 / 25 : ℝ) * E < x k ^ 2 + x l ^ 2)
    (_hE : 0 ≤ E) : False := by
  nlinarith [hS, h1, h2]

/-- A 4-disjoint pair opposite a concentrated cluster has two-coordinate
mass strictly below `(9/100) E` when `S ≤ E/4`. -/
theorem disjoint_pair_twoC_lt {n : ℕ} (x : Fin n → ℝ)
    {i j k l : Fin n} {E : ℝ}
    (_hij : i ≠ j) (_hkl : k ≠ l)
    (_hik : i ≠ k) (_hil : i ≠ l) (_hjk : j ≠ k) (_hjl : j ≠ l)
    (hS : x i ^ 2 + x j ^ 2 + x k ^ 2 + x l ^ 2 ≤ (1 / 4 : ℝ) * E)
    (hconc : (4 / 25 : ℝ) * E < x k ^ 2 + x l ^ 2)
    (_hE : 0 ≤ E) :
    x i ^ 2 + x j ^ 2 < (9 / 100 : ℝ) * E := by
  nlinarith [hS, hconc]

/-- A 4-disjoint Babai pair with mass `< 9/100 E` stays Helly-OK after a
Kannan shift whose pair-form is at most `(1/10) √E` times the pair
beta. -/
theorem unscaled_wedge_le_rho80_of_shift_slack {n : ℕ}
    (e b0 b1 vS : Fin n → ℝ) {i j : Fin n} {E δp δq : ℝ}
    (hE : 0 ≤ E)
    (hmass : e i ^ 2 + e j ^ 2 < (9 / 100 : ℝ) * E)
    (hsh :
      |δp * (vS i * b0 j - vS j * b0 i) +
          δq * (vS i * b1 j - vS j * b1 i)| ≤
        (1 / 10 : ℝ) * Real.sqrt E *
          Real.sqrt (vS i ^ 2 + vS j ^ 2)) :
    |vS i * (e j - δp * b0 j - δq * b1 j) -
        vS j * (e i - δp * b0 i - δq * b1 i)| ≤
      rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
  have hnnβ : 0 ≤ Real.sqrt (vS i ^ 2 + vS j ^ 2) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ e i ^ 2 + e j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsqrt :
      Real.sqrt (e i ^ 2 + e j ^ 2) ≤
        (3 / 10 : ℝ) * Real.sqrt E := by
    have hsq :
        ((3 / 10 : ℝ) * Real.sqrt E) ^ 2 = (9 / 100 : ℝ) * E := by
      nlinarith [Real.sq_sqrt hE]
    have : e i ^ 2 + e j ^ 2 ≤ ((3 / 10 : ℝ) * Real.sqrt E) ^ 2 := by
      rw [hsq]; exact le_of_lt hmass
    have hnn : 0 ≤ (3 / 10 : ℝ) * Real.sqrt E :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq hnn] at this
  have hAt :
      |vS i * e j - vS j * e i| ≤
        (3 / 10 : ℝ) * Real.sqrt E *
          Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
    have hcs := wedge_sq_le_two_coord (vS i) (vS j) (e i) (e j)
    have : |vS i * e j - vS j * e i| ^ 2 ≤
        (Real.sqrt (e i ^ 2 + e j ^ 2) *
          Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hnn2,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simpa [mul_comm] using hcs
    have hle :=
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hnnβ)).mp this
    nlinarith [hle, hsqrt, hnnβ]
  have hlin :
      vS i * (e j - δp * b0 j - δq * b1 j) -
          vS j * (e i - δp * b0 i - δq * b1 i) =
        (vS i * e j - vS j * e i) -
          (δp * (vS i * b0 j - vS j * b0 i) +
            δq * (vS i * b1 j - vS j * b1 i)) := by
    ring
  have htri :
      |vS i * (e j - δp * b0 j - δq * b1 j) -
          vS j * (e i - δp * b0 i - δq * b1 i)| ≤
        |vS i * e j - vS j * e i| +
          |δp * (vS i * b0 j - vS j * b0 i) +
            δq * (vS i * b1 j - vS j * b1 i)| := by
    rw [hlin, sub_eq_add_neg]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
  have hD : rho80Cap E = (2 / 5 : ℝ) * Real.sqrt E := by
    unfold rho80Cap; ring
  have hsum :
      |vS i * e j - vS j * e i| +
          |δp * (vS i * b0 j - vS j * b0 i) +
            δq * (vS i * b1 j - vS j * b1 i)| ≤
        rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
    rw [hD]
    linarith [hAt, hsh]
  exact le_trans htri hsum

/-- Spread pair: two-coordinate mass `≤ (4/25) E` implies the vs-wedge
fits `ρ = 4/5`. -/
theorem vs_wedge_le_rho80_of_spread {n : ℕ}
    (e vS : Fin n → ℝ) {i j : Fin n} {E : ℝ}
    (_hE : 0 ≤ E)
    (h2 : e i ^ 2 + e j ^ 2 ≤ (4 / 25 : ℝ) * E) :
    |vS i * e j - vS j * e i| ≤
      rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
  have hnn2 : 0 ≤ e i ^ 2 + e j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnnβ : 0 ≤ Real.sqrt (vS i ^ 2 + vS j ^ 2) := Real.sqrt_nonneg _
  have hcs := wedge_sq_le_two_coord (vS i) (vS j) (e i) (e j)
  have hsqrt :
      Real.sqrt (e i ^ 2 + e j ^ 2) ≤ rho80Cap E := by
    have hle := Real.sqrt_le_sqrt h2
    have hsq : Real.sqrt ((4 / 25 : ℝ) * E) = rho80Cap E := by
      unfold rho80Cap
      have h4 : Real.sqrt (4 / 25 : ℝ) = (2 / 5 : ℝ) := by
        refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
          (by norm_num)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 25) E, h4]
      ring
    rwa [hsq] at hle
  have hle :
      |vS i * e j - vS j * e i| ≤
        Real.sqrt (e i ^ 2 + e j ^ 2) *
          Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
    have : |vS i * e j - vS j * e i| ^ 2 ≤
        (Real.sqrt (e i ^ 2 + e j ^ 2) *
          Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hnn2,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simpa [mul_comm] using hcs
    exact (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hnnβ)).mp this
  exact le_trans hle (mul_le_mul_of_nonneg_right hsqrt hnnβ)

/-- α-big concentrated pair: the 2D identity puts the vs-wedge under
the ρ-cap. -/
theorem vs_wedge_le_rho80_of_alpha_big {n : ℕ}
    (e vS : Fin n → ℝ) {i j : Fin n} {E : ℝ}
    (hE : 0 ≤ E)
    (hα : (vS i * e i + vS j * e j) ^ 2 ≥
      (vS i ^ 2 + vS j ^ 2) *
        (e i ^ 2 + e j ^ 2 - (4 / 25 : ℝ) * E)) :
    |vS i * e j - vS j * e i| ≤
      rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
  have htwopl : 0 ≤ vS i ^ 2 + vS j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcross :
      (vS i * e j - vS j * e i) ^ 2 +
          (vS i * e i + vS j * e j) ^ 2 =
        (vS i ^ 2 + vS j ^ 2) * (e i ^ 2 + e j ^ 2) := by
    ring
  have hnnβ : 0 ≤ Real.sqrt (vS i ^ 2 + vS j ^ 2) := Real.sqrt_nonneg _
  have hwgt :
      (vS i * e j - vS j * e i) ^ 2 ≤
        (vS i ^ 2 + vS j ^ 2) * ((4 / 25 : ℝ) * E) := by
    nlinarith [hcross, hα, htwopl]
  have hsq :
      (rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 =
        (vS i ^ 2 + vS j ^ 2) * ((4 / 25 : ℝ) * E) := by
    unfold rho80Cap
    have hs1 := Real.sq_sqrt htwopl
    have hs2 := Real.sq_sqrt hE
    nlinarith [hs1, hs2, htwopl]
  have : |vS i * e j - vS j * e i| ^ 2 ≤
      (rho80Cap E * Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 := by
    rw [sq_abs, hsq]; exact hwgt
  exact (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (rho80Cap_nonneg hE) hnnβ)).mp this

/-- Converse of `vs_wedge_le_rho80_of_alpha_big`: a concentrated
`¬α-big` pair has vs-wedge strictly above the ρ-cap. -/
theorem wedge_sq_gt_rho80_of_not_alpha_big
    {α wedge twopl twoC E : ℝ}
    (hcross : wedge ^ 2 + α ^ 2 = twopl * twoC)
    (hαlt : α ^ 2 < twopl * (twoC - (4 / 25 : ℝ) * E))
    (_h2gt : (4 / 25 : ℝ) * E < twoC)
    (_htwopl : 0 ≤ twopl) :
    twopl * ((4 / 25 : ℝ) * E) < wedge ^ 2 := by
  nlinarith [hcross, hαlt, _h2gt, _htwopl]

theorem abs_wedge_gt_rho80_of_not_alpha_big
    {α wedge twopl twoC E : ℝ}
    (hcross : wedge ^ 2 + α ^ 2 = twopl * twoC)
    (hαlt : α ^ 2 < twopl * (twoC - (4 / 25 : ℝ) * E))
    (h2gt : (4 / 25 : ℝ) * E < twoC)
    (hE : 0 ≤ E) (htwopl : 0 ≤ twopl) :
    rho80Cap E * Real.sqrt twopl < |wedge| := by
  have hwgt :=
    wedge_sq_gt_rho80_of_not_alpha_big hcross hαlt h2gt htwopl
  have hposβ : 0 ≤ rho80Cap E * Real.sqrt twopl :=
    mul_nonneg (rho80Cap_nonneg hE) (Real.sqrt_nonneg _)
  have hsq :
      (rho80Cap E * Real.sqrt twopl) ^ 2 < |wedge| ^ 2 := by
    unfold rho80Cap
    have hs1 := Real.sq_sqrt htwopl
    have hs2 := Real.sq_sqrt hE
    rw [sq_abs]
    nlinarith [hwgt, hs1, hs2, hposβ, rho80Cap_nonneg hE]
  exact lt_of_sq_lt_sq_nonneg (abs_nonneg wedge) hsq

/-- `kannan2Coord` hits `{-1,0,1}`. -/
theorem kannan2Coord_mem (i : Fin 3) :
    kannan2Coord i = -1 ∨ kannan2Coord i = 0 ∨ kannan2Coord i = 1 := by
  fin_cases i <;> simp [kannan2Coord]

theorem exists_kannan2Coord_of_abs_le {δ : ℤ} (h : |δ| ≤ 1) :
    ∃ i : Fin 3, kannan2Coord i = δ := by
  have h' : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have := abs_le.mp h
    omega
  rcases h' with h' | h' | h'
  · exact ⟨⟨0, by omega⟩, by simp [kannan2Coord, h']⟩
  · exact ⟨⟨1, by omega⟩, by simp [kannan2Coord, h']⟩
  · exact ⟨⟨2, by omega⟩, by simp [kannan2Coord, h']⟩

/-- A 1D Kannan step covers a Helly-failing pair when the basis wedge is
comparable to `A`. -/
theorem plane_step_covers_pair {A u cap : ℝ} (hcap : 0 ≤ cap)
    (hlo : |A| - cap ≤ |u|) (hhi : |u| ≤ |A| + cap) :
    ∃ δ : ℤ, |δ| ≤ 1 ∧ |A - (δ : ℝ) * u| ≤ cap :=
  step_into_cap hcap hlo hhi

/-- Euclidean `hhi` for any vector whose mass is at most `(9/25) E`. -/
theorem step_hhi_of_normSq_le {n : ℕ} (b vS : Fin n → ℝ) {x y : Fin n}
    (hne : x ≠ y) {E A : ℝ} (hE : 0 ≤ E)
    (ht : normSq b ≤ (9 / 25 : ℝ) * E)
    (hAgt : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) < |A|) :
    |vS x * b y - vS y * b x| ≤
      |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
  have hwedge := abs_wedge_le_norm_mul (e := b) (vS := vS) hne
  have hsqrt : Real.sqrt (normSq b) ≤ (3 / 5 : ℝ) * Real.sqrt E := by
    have h := Real.sqrt_le_sqrt ht
    have hrhs : Real.sqrt ((9 / 25 : ℝ) * E) = (3 / 5 : ℝ) * Real.sqrt E := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 25) E]
      have hsq : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
        have : ((3 / 5 : ℝ) ^ 2) = (9 / 25 : ℝ) := by norm_num
        rw [← this, Real.sqrt_sq (by norm_num)]
      rw [hsq]
    exact le_trans h (le_of_eq hrhs)
  have hnnβ : 0 ≤ Real.sqrt (vS x ^ 2 + vS y ^ 2) := Real.sqrt_nonneg _
  have hcap : 0 ≤ rho80Cap E := rho80Cap_nonneg hE
  have this := mul_le_mul_of_nonneg_right hsqrt hnnβ
  have h35 : (3 / 5 : ℝ) * Real.sqrt E ≤ rho80Cap E + rho80Cap E := by
    unfold rho80Cap
    have hs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
    nlinarith [hs]
  have htwo : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
      rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) ≤
        |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
    nlinarith [abs_nonneg A, hAgt, hnnβ, hcap]
  calc |vS x * b y - vS y * b x|
      ≤ Real.sqrt (normSq b) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) := hwedge
    _ ≤ (3 / 5 : ℝ) * Real.sqrt E *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) := this
    _ ≤ (rho80Cap E + rho80Cap E) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) :=
          mul_le_mul_of_nonneg_right h35 hnnβ
    _ = rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
          rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by ring
    _ ≤ |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := htwo

/-- Mass `≤ (4/7) E` is still inside the Euclidean `hhi` window
`√(4/7) ≤ 4/5 = 2 ρ (1/2)`. -/
theorem step_hhi_of_t_le_four_seven {n : ℕ} (b vS : Fin n → ℝ) {x y : Fin n}
    (hne : x ≠ y) {E A : ℝ} (hE : 0 ≤ E)
    (ht : normSq b ≤ (4 / 7 : ℝ) * E)
    (hAgt : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) < |A|) :
    |vS x * b y - vS y * b x| ≤
      |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
  have hwedge := abs_wedge_le_norm_mul (e := b) (vS := vS) hne
  have hsqrt : Real.sqrt (normSq b) ≤ (4 / 5 : ℝ) * Real.sqrt E := by
    have h := Real.sqrt_le_sqrt ht
    have hrhs : Real.sqrt ((4 / 7 : ℝ) * E) ≤ (4 / 5 : ℝ) * Real.sqrt E := by
      have hnnE : 0 ≤ E := hE
      have hcmp : Real.sqrt (4 / 7 : ℝ) ≤ 4 / 5 := by
        have hsq : (Real.sqrt (4 / 7 : ℝ)) ^ 2 ≤ ((4 / 5 : ℝ) ^ 2) := by
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp hsq
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 7) E]
      exact mul_le_mul_of_nonneg_right hcmp (Real.sqrt_nonneg _)
    exact le_trans h hrhs
  have hnnβ : 0 ≤ Real.sqrt (vS x ^ 2 + vS y ^ 2) := Real.sqrt_nonneg _
  have hcap : 0 ≤ rho80Cap E := rho80Cap_nonneg hE
  have h35 : (4 / 5 : ℝ) * Real.sqrt E ≤ rho80Cap E + rho80Cap E := by
    unfold rho80Cap
    have hs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
    nlinarith [hs]
  have htwo : rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
      rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) ≤
        |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by
    nlinarith [abs_nonneg A, hAgt, hnnβ, hcap]
  calc |vS x * b y - vS y * b x|
      ≤ Real.sqrt (normSq b) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) := hwedge
    _ ≤ (4 / 5 : ℝ) * Real.sqrt E *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrt hnnβ
    _ ≤ (rho80Cap E + rho80Cap E) *
          Real.sqrt (vS x ^ 2 + vS y ^ 2) :=
          mul_le_mul_of_nonneg_right h35 hnnβ
    _ = rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) +
          rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := by ring
    _ ≤ |A| + rho80Cap E * Real.sqrt (vS x ^ 2 + vS y ^ 2) := htwo

/-- A 2-support sum over `Fin (r + 1)` collapses to the two nonzero terms. -/
theorem sum_two_support {r : ℕ} (f : Fin (r + 1) → ℝ)
    {p q : Fin (r + 1)} (hpq : p ≠ q)
    (hrest : ∀ l : Fin (r + 1), l ≠ p → l ≠ q → f l = 0) :
    ∑ l : Fin (r + 1), f l = f p + f q := by
  have hpair :
      ({p, q} : Finset (Fin (r + 1))).sum f = f p + f q :=
    sum_pair hpq
  have hrest0 :
      ∀ l ∈ univ,
        l ∉ ({p, q} : Finset (Fin (r + 1))) → f l = 0 := by
    intro l _ hl
    have hl' : l ≠ p ∧ l ≠ q := by
      simpa [mem_insert, mem_singleton] using hl
    exact hrest l hl'.1 hl'.2
  have hsub :=
    (sum_subset (subset_univ ({p, q} : Finset (Fin (r + 1)))) hrest0).symm
  simpa [hpair] using hsub

/-- Diagonal 9-point covering of a linear form. -/
theorem step2_diag_into_cap {A u0 u1 cap : ℝ} (_hcap : 0 ≤ cap)
    (h : |A - u0 - u1| ≤ cap ∨ |A - u0 + u1| ≤ cap ∨
      |A + u0 - u1| ≤ cap ∨ |A + u0 + u1| ≤ cap) :
    ∃ i j : Fin 3,
      |A - (kannan2Coord i : ℝ) * u0 - (kannan2Coord j : ℝ) * u1| ≤ cap := by
  rcases h with h | h | h | h
  · refine ⟨⟨2, by omega⟩, ⟨2, by omega⟩, ?_⟩
    simpa [kannan2Coord] using h
  · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ?_⟩
    simpa [kannan2Coord] using h
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
    simpa [kannan2Coord] using h
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
    simpa [kannan2Coord] using h

/-- 9-point covering of a single linear form if either generator (or
the origin) already meets the 1D step hypotheses. -/
theorem step2_into_cap {A u0 u1 cap : ℝ} (hcap : 0 ≤ cap)
    (h : |A| ≤ cap ∨
      (|A| - cap ≤ |u0| ∧ |u0| ≤ |A| + cap) ∨
      (|A| - cap ≤ |u1| ∧ |u1| ≤ |A| + cap)) :
    ∃ i j : Fin 3,
      |A - (kannan2Coord i : ℝ) * u0 - (kannan2Coord j : ℝ) * u1| ≤ cap := by
  rcases h with hA | hu0 | hu1
  · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp [kannan2Coord, hA]
  · obtain ⟨δ, hδ, hcov⟩ := step_into_cap hcap hu0.1 hu0.2
    obtain ⟨i, hi⟩ := exists_kannan2Coord_of_abs_le hδ
    refine ⟨i, ⟨1, by omega⟩, ?_⟩
    have hgoal :
        |A - (kannan2Coord i : ℝ) * u0 -
          (kannan2Coord (⟨1, by omega⟩ : Fin 3) : ℝ) * u1| =
          |A - (δ : ℝ) * u0| := by
      rw [hi]
      simp [kannan2Coord]
    rw [hgoal]
    exact hcov
  · obtain ⟨δ, hδ, hcov⟩ := step_into_cap hcap hu1.1 hu1.2
    obtain ⟨j, hj⟩ := exists_kannan2Coord_of_abs_le hδ
    refine ⟨⟨1, by omega⟩, j, ?_⟩
    have hgoal :
        |A - (kannan2Coord (⟨1, by omega⟩ : Fin 3) : ℝ) * u0 -
          (kannan2Coord j : ℝ) * u1| =
          |A - (δ : ℝ) * u1| := by
      rw [hj]
      simp [kannan2Coord]
    rw [hgoal]
    exact hcov

/-- If both axis generators are too small for a 1D step but their absolute
sum still meets `hlo`, a diagonal of `{-1,1}²` covers the linear form.
Needs `|A| ≤ 3 cap` (true for Babai leftovers: `|A| ≤ ½√E β` and
`cap = (2/5)√E β`). -/
theorem diag_covers_of_lo_fail {A u0 u1 cap : ℝ}
    (hcap : 0 ≤ cap)
    (hA3 : abs A ≤ 3 * cap)
    (hn0 : abs u0 < abs A - cap)
    (hn1 : abs u1 < abs A - cap)
    (hsum : abs A - cap ≤ abs u0 + abs u1) :
    abs (A - u0 - u1) ≤ cap ∨ abs (A - u0 + u1) ≤ cap ∨
      abs (A + u0 - u1) ≤ cap ∨ abs (A + u0 + u1) ≤ cap := by
  have hAn : 0 ≤ abs A - cap :=
    le_trans (abs_nonneg u0) (le_of_lt hn0)
  have hAgt : cap < abs A := by linarith [hAn, hcap]
  have hUhi : abs u0 + abs u1 ≤ abs A + cap := by
    have h2 : 2 * (abs A - cap) ≤ abs A + cap := by linarith [hA3, hcap]
    have hlt : abs u0 + abs u1 < 2 * (abs A - cap) := by
      have := add_lt_add hn0 hn1
      nlinarith
    exact le_trans (le_of_lt hlt) h2
  let U : ℝ := abs u0 + abs u1
  have hUnn : 0 ≤ U := add_nonneg (abs_nonneg u0) (abs_nonneg u1)
  have hUabs : abs U = U := abs_of_nonneg hUnn
  have hloU : abs A - cap ≤ abs U := by
    rw [hUabs]; exact hsum
  have hhiU : abs U ≤ abs A + cap := by
    rw [hUabs]; exact hUhi
  obtain ⟨δ, hδ, hcov⟩ :=
    step_into_cap hcap hloU hhiU
  have hδne : δ ≠ 0 := by
    intro h0
    rw [h0] at hcov
    simp at hcov
    linarith [hAgt, hcov]
  have hδ1 : δ = -1 ∨ δ = 1 := by
    have := abs_le.mp hδ
    omega
  have hs0 : abs u0 = u0 ∨ abs u0 = -u0 := by
    by_cases h : 0 ≤ u0
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_neg (lt_of_not_ge h))
  have hs1 : abs u1 = u1 ∨ abs u1 = -u1 := by
    by_cases h : 0 ≤ u1
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_neg (lt_of_not_ge h))
  rcases hδ1 with hδ1 | hδ1
  · rw [hδ1] at hcov
    have hAU : abs (A + U) ≤ cap := by
      simpa [U, sub_eq_add_neg] using hcov
    rcases hs0 with hs0 | hs0 <;> rcases hs1 with hs1 | hs1
    · right; right; right
      have heq : A + U = A + u0 + u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · right; right; left
      have heq : A + U = A + u0 - u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · right; left
      have heq : A + U = A - u0 + u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · left
      have heq : A + U = A - u0 - u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
  · rw [hδ1] at hcov
    have hAU : abs (A - U) ≤ cap := by
      simpa [U] using hcov
    rcases hs0 with hs0 | hs0 <;> rcases hs1 with hs1 | hs1
    · left
      have heq : A - U = A - u0 - u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · right; left
      have heq : A - U = A - u0 + u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · right; right; left
      have heq : A - U = A + u0 - u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU
    · right; right; right
      have heq : A - U = A + u0 + u1 := by
        dsimp [U]; rw [hs0, hs1]; ring
      rwa [heq] at hAU

/-- Euclidean residual inside the Helly cap implies every pair-form is
inside the unscaled cap. -/
theorem wedge_le_of_norm_le_cap {n : ℕ} (e vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) {cap : ℝ} (_hcap : 0 ≤ cap)
    (hn : Real.sqrt (normSq e) ≤ cap) :
    |vS i * e j - vS j * e i| ≤
      cap * Real.sqrt (vS i ^ 2 + vS j ^ 2) := by
  have hcs := abs_wedge_le_norm_mul (e := e) (vS := vS) hij
  have hβ : 0 ≤ Real.sqrt (vS i ^ 2 + vS j ^ 2) := Real.sqrt_nonneg _
  nlinarith [hcs, hn, hβ, _hcap]

end LonelyRunner
