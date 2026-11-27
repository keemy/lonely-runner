module

public import LonelyRunner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Universal Lower Bounds for All `n` (Elementary Pre-Run & Interval Covering)

This file establishes universal lower bounds on the loneliness gap for **all** `n` and arbitrary
real speeds, using a purely elementary finite open-interval covering argument (no measure theory):

1. `exists_not_mem_open_intervals`: a finite list of open intervals `(aᵢ, bᵢ)` with
   `∑ (bᵢ - aᵢ) < w - u` cannot cover the closed interval `[u, w]`.
2. `lonelyRunnerGap_of_quadratic`: master pre-run bound — for every `n ≥ 2` and `0 < δ ≤ 1/2`
   satisfying `2 (n - 1) δ (1 - δ) ≤ 1 - 2δ`, `LonelyRunnerGap n δ` holds.
3. Corollaries:
   * `lonelyRunnerGap_wills`: Wills's classical `1 / (2n)` bound for all `n ≥ 1`.
   * `lonelyRunnerGap_improved`: strict improvement `2 / (4n - 1) > 1 / (2n)` for all `n ≥ 2`.
   * `lonelyRunnerGap_exact_prerun`: optimal quadratic pre-run bound
     `1 / (n + √(n² - 2n + 2))` for all `n ≥ 2`.
-/

namespace LonelyRunner

/-- Total length of a list of real intervals represented as endpoint pairs `(a, b)`. -/
def sumLen (L : List (ℝ × ℝ)) : ℝ :=
  (L.map (fun p => p.2 - p.1)).sum

theorem sumLen_nil : sumLen [] = 0 := rfl

theorem sumLen_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    sumLen (p :: L) = (p.2 - p.1) + sumLen L := by
  simp [sumLen]

theorem sumLen_append (L₁ L₂ : List (ℝ × ℝ)) :
    sumLen (L₁ ++ L₂) = sumLen L₁ + sumLen L₂ := by
  simp [sumLen, List.map_append, List.sum_append]

theorem sumLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, p.1 ≤ p.2) :
    0 ≤ sumLen L := by
  induction L with
  | nil => simp [sumLen]
  | cons p L ih =>
    rw [sumLen_cons]
    have hp : 0 ≤ p.2 - p.1 := sub_nonneg.mpr (h p (List.mem_cons_self))
    have hL : 0 ≤ sumLen L := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    linarith

/-- **Elementary Open-Interval Covering Lemma:**
if a finite list of open intervals `(aᵢ, bᵢ)` has total length strictly less than `w - u`,
there exists a point `x ∈ [u, w]` outside every interval in the list. -/
theorem exists_not_mem_open_intervals :
    ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p.1 ≤ p.2) →
      ∀ {u w : ℝ}, u ≤ w → sumLen L < w - u →
        ∃ x : ℝ, u ≤ x ∧ x ≤ w ∧ ∀ p ∈ L, ¬(p.1 < x ∧ x < p.2) := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    intro hle u w huw hsum
    by_cases hcov : ∃ p ∈ L, p.1 < u ∧ u < p.2
    · obtain ⟨p, hpL, hpu, hup⟩ := hcov
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
      let L' : List (ℝ × ℝ) := L₁ ++ L₂
      have hlen' : L'.length < k := by
        rw [← hlen]
        simp only [L', List.length_append, List.length_cons]
        omega
      have hle' : ∀ q ∈ L', q.1 ≤ q.2 := by
        intro q hq
        apply hle
        simp only [L', List.mem_append] at hq
        rcases hq with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_cons_of_mem p hq)
      have hsum_eq : sumLen (L₁ ++ p :: L₂) = sumLen L' + (p.2 - p.1) := by
        simp only [L', sumLen_append, sumLen_cons]
        ring
      have hnn' : 0 ≤ sumLen L' := sumLen_nonneg hle'
      have hp2w : p.2 ≤ w := by linarith
      have hsum' : sumLen L' < w - p.2 := by linarith
      obtain ⟨x, hpx, hxw, hxL'⟩ := ih L'.length hlen' L' rfl hle' hp2w hsum'
      refine ⟨x, le_of_lt (lt_of_lt_of_le hup hpx), hxw, fun q hq => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hxL' q (List.mem_append_left _ hq)
      · rintro ⟨_, hlt⟩
        linarith
      · exact hxL' q (List.mem_append_right _ hq)
    · push Not at hcov
      exact ⟨u, le_rfl, huw, fun p hp ⟨h1, h2⟩ => (not_lt.mpr (hcov p hp h1)) h2⟩

/-- Explicit finite list of open intervals covering `{s ∈ [δ, 1 - δ] : distToInt (u * s) < δ}`
for a single runner with rescaled speed `u > 1` and small right-endpoint slack `r > 0`. -/
noncomputable def singleRunnerBadIntervals (u δ r : ℝ) : List (ℝ × ℝ) :=
  let M : ℕ := Nat.ceil (u * (1 - δ) + δ) - 1
  (List.range (M - 1)).map (fun j =>
    ((((j + 1 : ℕ) : ℝ) - δ) / u, (((j + 1 : ℕ) : ℝ) + δ) / u))
  ++ [(((M : ℝ) - δ) / u, min (((M : ℝ) + δ) / u) (1 - δ + r))]

private theorem singleRunnerBadIntervals_spec {u δ r : ℝ}
    (hu : 1 < u) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hr : 0 < r) :
    let M : ℕ := Nat.ceil (u * (1 - δ) + δ) - 1
    let L := singleRunnerBadIntervals u δ r
    1 ≤ M ∧
    (∀ p ∈ L, p.1 ≤ p.2) ∧
    (∀ s : ℝ, δ ≤ s → s ≤ 1 - δ → distToInt (u * s) < δ →
      ∃ p ∈ L, p.1 < s ∧ s < p.2) ∧
    sumLen L ≤ (2 * δ * (M : ℝ) * (1 - δ)) / ((M : ℝ) + δ) + r := by
  intro M L
  have hu0 : 0 < u := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hgt1 : (1 : ℝ) < u * (1 - δ) + δ := by nlinarith
  have hceil_ge2 : 2 ≤ Nat.ceil (u * (1 - δ) + δ) := by
    have hlt1 : 1 < Nat.ceil (u * (1 - δ) + δ) := by
      rw [Nat.lt_ceil]
      simpa using hgt1
    omega
  have hM1 : 1 ≤ M := by omega
  have hM_succ : M + 1 = Nat.ceil (u * (1 - δ) + δ) := by omega
  have hM_lt : (M : ℝ) < u * (1 - δ) + δ := by
    have hlt : M < Nat.ceil (u * (1 - δ) + δ) := by omega
    exact Nat.lt_ceil.mp hlt
  have hM_ge : u * (1 - δ) + δ ≤ (M : ℝ) + 1 := by
    have hle : u * (1 - δ) + δ ≤ (Nat.ceil (u * (1 - δ) + δ) : ℝ) := Nat.le_ceil _
    rw [← hM_succ] at hle
    push_cast at hle
    exact hle
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  refine ⟨hM1, ?_, ?_, ?_⟩
  · -- Every interval `(a, b)` in `L` satisfies `a ≤ b`
    intro p hp
    simp only [L, singleRunnerBadIntervals, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hp
    rcases hp with ⟨j, _, rfl⟩ | rfl
    · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hu0)
    · refine le_min (div_le_div_of_nonneg_right (by linarith) (le_of_lt hu0)) ?_
      have hdiv : ((M : ℝ) - δ) / u < 1 - δ := (div_lt_iff₀ hu0).mpr (by linarith)
      linarith
  · -- Covering property on `[δ, 1 - δ]`
    intro s hs_lo hs_hi hbad
    rw [distToInt_lt_iff_exists_int] at hbad
    obtain ⟨k, hk⟩ := hbad
    rw [abs_lt] at hk
    have hk_lo : (k : ℝ) - δ < u * s := by linarith
    have hk_hi : u * s < (k : ℝ) + δ := by linarith
    have hk_ge1 : (1 : ℤ) ≤ k := by
      by_contra hle0
      have hk0 : k ≤ 0 := by omega
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have : u * s < δ := by linarith
      have : δ < u * s := by nlinarith
      linarith
    have hk_leM : k ≤ (M : ℤ) := by
      have h1 : (k : ℝ) < u * (1 - δ) + δ := by nlinarith
      have h2 : (k : ℝ) < (M : ℝ) + 1 := lt_of_lt_of_le h1 hM_ge
      have h3 : k < (M : ℤ) + 1 := by exact_mod_cast h2
      omega
    rcases eq_or_lt_of_le hk_leM with rfl | hltM
    · refine ⟨(((M : ℝ) - δ) / u, min (((M : ℝ) + δ) / u) (1 - δ + r)), ?_, ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact (div_lt_iff₀ hu0).mpr (by push_cast at hk_lo; linarith)
      · exact lt_min ((lt_div_iff₀ hu0).mpr (by push_cast at hk_hi; linarith)) (by linarith)
    · let j : ℕ := (k - 1).toNat
      have hj_lt : j < M - 1 := by omega
      have hj_eq : ((j + 1 : ℕ) : ℝ) = (k : ℝ) := by
        have : ((j + 1 : ℕ) : ℤ) = k := by omega
        exact_mod_cast this
      refine ⟨((((j + 1 : ℕ) : ℝ) - δ) / u, (((j + 1 : ℕ) : ℝ) + δ) / u), ?_, ?_, ?_⟩
      · simp only [L, singleRunnerBadIntervals, List.mem_append, List.mem_map, List.mem_range]
        left
        exact ⟨j, hj_lt, rfl⟩
      · rw [hj_eq]
        exact (div_lt_iff₀ hu0).mpr (by linarith)
      · rw [hj_eq]
        exact (lt_div_iff₀ hu0).mpr (by linarith)
  · -- Length upper bound: `sumLen L ≤ 2δM(1-δ)/(M+δ) + r`
    have hsum_range :
        sumLen ((List.range (M - 1)).map (fun j =>
          ((((j + 1 : ℕ) : ℝ) - δ) / u, (((j + 1 : ℕ) : ℝ) + δ) / u)))
        = ((M - 1 : ℕ) : ℝ) * (2 * δ / u) := by
      unfold sumLen
      rw [List.map_map]
      have hconst : ((fun p : ℝ × ℝ => p.2 - p.1) ∘ fun j : ℕ =>
          ((((j + 1 : ℕ) : ℝ) - δ) / u, (((j + 1 : ℕ) : ℝ) + δ) / u)) =
          fun _ => 2 * δ / u := by
        funext j
        dsimp only [Function.comp_apply]
        ring
      rw [hconst, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
    have hsum_L : sumLen L = ((M : ℝ) - 1) * (2 * δ / u) +
        (min (((M : ℝ) + δ) / u) (1 - δ + r) - ((M : ℝ) - δ) / u) := by
      simp only [L, singleRunnerBadIntervals, sumLen_append, sumLen_cons, sumLen_nil, add_zero]
      rw [hsum_range]
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hM1
      rw [hcast]
    rw [hsum_L]
    have hmin_le : min (((M : ℝ) + δ) / u) (1 - δ + r) ≤ min (((M : ℝ) + δ) / u) (1 - δ) + r := by
      rcases le_total (((M : ℝ) + δ) / u) (1 - δ) with hle | hle
      · rw [min_eq_left hle]
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right hle]
        exact le_trans (min_le_right _ _) le_rfl
    have hMδ_pos : 0 < (M : ℝ) + δ := by linarith
    have hcore : ((M : ℝ) - 1) * (2 * δ / u) +
        (min (((M : ℝ) + δ) / u) (1 - δ) - ((M : ℝ) - δ) / u)
        ≤ (2 * δ * (M : ℝ) * (1 - δ)) / ((M : ℝ) + δ) := by
      rcases le_total (((M : ℝ) + δ) / u) (1 - δ) with hle | hle
      · rw [min_eq_left hle]
        have hu_ge : (M : ℝ) + δ ≤ (1 - δ) * u := (div_le_iff₀ hu0).mp hle
        have hsimpl : ((M : ℝ) - 1) * (2 * δ / u) + (((M : ℝ) + δ) / u - ((M : ℝ) - δ) / u) =
            2 * δ * (M : ℝ) / u := by ring
        rw [hsimpl, div_le_div_iff₀ hu0 hMδ_pos]
        have h2δM : 0 ≤ 2 * δ * (M : ℝ) := by positivity
        nlinarith
      · rw [min_eq_right hle]
        have hu_le : (1 - δ) * u ≤ (M : ℝ) + δ := (le_div_iff₀ hu0).mp hle
        have hcoeff_pos : 0 < (M : ℝ) * (1 - 2 * δ) + δ := by nlinarith
        have hsimpl : ((M : ℝ) - 1) * (2 * δ / u) + ((1 - δ) - ((M : ℝ) - δ) / u) =
            (1 - δ) - ((M : ℝ) * (1 - 2 * δ) + δ) / u := by ring
        rw [hsimpl]
        have htarget : (2 * δ * (M : ℝ) * (1 - δ)) / ((M : ℝ) + δ) =
            (1 - δ) - ((M : ℝ) * (1 - 2 * δ) + δ) * (1 - δ) / ((M : ℝ) + δ) := by
          field_simp; ring
        rw [htarget]
        have hdiv_le : ((M : ℝ) * (1 - 2 * δ) + δ) * (1 - δ) / ((M : ℝ) + δ) ≤
            ((M : ℝ) * (1 - 2 * δ) + δ) / u := by
          rw [div_le_div_iff₀ hMδ_pos hu0]
          nlinarith
        linarith
    linarith

/-- **Master Pre-Run Quadratic Bound (Positive Real Speeds):**
for any `m ≤ n` with `n ≥ 2` and any `δ ∈ (0, 1/2]` satisfying
`2 (n - 1) δ (1 - δ) ≤ 1 - 2 δ`, every set of `m` distinct positive real speeds has a lonely time
with gap `δ`. -/
theorem lonelyRunnerPosReal_of_quadratic {n m : ℕ} (_hn : 2 ≤ n) (hmn : m ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hquad : 2 * ((n : ℝ) - 1) * δ * (1 - δ) ≤ 1 - 2 * δ) :
    LonelyRunnerPosReal m δ := by
  classical
  intro v hv_inj hv_pos
  match m with
  | 0 => exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
  | 1 =>
    refine ⟨1 / (2 * v 0), by positivity [hv_pos 0], fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hmul : v 0 * (1 / (2 * v 0)) = 1 / 2 := by
      have h0 : v 0 ≠ 0 := ne_of_gt (hv_pos 0)
      field_simp
    rw [hmul, distToInt_half]
    exact hδhalf
  | k + 2 =>
    have hne_univ : (Finset.univ : Finset (Fin (k + 2))).Nonempty := Finset.univ_nonempty
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ v hne_univ
    have hv0_pos : 0 < v i₀ := hv_pos i₀
    let u : Fin (k + 2) → ℝ := fun i => v i / v i₀
    have hu_gt1 : ∀ i : Fin (k + 2), i ≠ i₀ → 1 < u i := by
      intro i hi
      have hle : v i₀ ≤ v i := hi₀_min i (Finset.mem_univ i)
      have hne : v i₀ ≠ v i := fun h => hi (hv_inj h).symm
      exact (one_lt_div hv0_pos).mpr (lt_of_le_of_ne hle hne)
    let others : Finset (Fin (k + 2)) := Finset.univ.erase i₀
    have hcard_others : others.card = k + 1 := by
      simp [others]
    have hne_others : others.Nonempty := Finset.card_pos.mp (by omega)
    let M : Fin (k + 2) → ℕ := fun i => Nat.ceil (u i * (1 - δ) + δ) - 1
    let gap : Fin (k + 2) → ℝ := fun i =>
      2 * δ * (1 - δ) - (2 * δ * (M i : ℝ) * (1 - δ)) / ((M i : ℝ) + δ)
    have hgap_pos : ∀ i ∈ others, 0 < gap i := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hspec := singleRunnerBadIntervals_spec (hu_gt1 i hne) hδ0 hδhalf one_pos
      have hM1 : 1 ≤ M i := hspec.1
      have hMδ_pos : 0 < (M i : ℝ) + δ := by
        have : (0 : ℝ) < (M i : ℝ) := Nat.cast_pos.mpr hM1
        linarith
      have h1δ : 0 < 1 - δ := by linarith
      have h2δ1δ : 0 < 2 * δ * (1 - δ) := by positivity
      dsimp only [gap]
      rw [sub_pos, div_lt_iff₀ hMδ_pos]
      nlinarith
    let G : ℝ := ∑ i ∈ others, gap i
    have hG_pos : 0 < G := Finset.sum_pos hgap_pos hne_others
    let r : ℝ := G / (2 * ((k + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by positivity
    let L : List (ℝ × ℝ) :=
      others.toList.flatMap (fun i => singleRunnerBadIntervals (u i) δ r)
    have hL_le : ∀ p ∈ L, p.1 ≤ p.2 := by
      intro p hp
      simp only [L, List.mem_flatMap, Finset.mem_toList] at hp
      obtain ⟨i, hi, hpi⟩ := hp
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      exact (singleRunnerBadIntervals_spec (hu_gt1 i hne) hδ0 hδhalf hr_pos).2.1 p hpi
    have hsumLen_flatMap : ∀ (l : List (Fin (k + 2))),
        sumLen (l.flatMap (fun i => singleRunnerBadIntervals (u i) δ r)) =
        (l.map (fun i => sumLen (singleRunnerBadIntervals (u i) δ r))).sum := by
      intro l
      induction l with
      | nil => simp [sumLen]
      | cons a t iht => simp [sumLen_append, iht]
    have hsumL_eq : sumLen L = ∑ i ∈ others, sumLen (singleRunnerBadIntervals (u i) δ r) := by
      dsimp only [L]
      rw [hsumLen_flatMap]
      rw [Finset.sum_eq_multiset_sum]
      simp [← Finset.coe_toList]
    have hsumL_le : sumLen L ≤ ∑ i ∈ others, (2 * δ * (1 - δ) - gap i + r) := by
      rw [hsumL_eq]
      refine Finset.sum_le_sum fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hbd := (singleRunnerBadIntervals_spec (hu_gt1 i hne) hδ0 hδhalf hr_pos).2.2.2
      dsimp only [gap]
      linarith
    have hsum_eval : ∑ i ∈ others, (2 * δ * (1 - δ) - gap i + r) =
        ((k + 1 : ℕ) : ℝ) * (2 * δ * (1 - δ)) - G + ((k + 1 : ℕ) : ℝ) * r := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        hcard_others, nsmul_eq_mul, nsmul_eq_mul]
    have hkr_lt : ((k + 1 : ℕ) : ℝ) * r < G := by
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      dsimp only [r]
      have : ((k + 1 : ℕ) : ℝ) * (G / (2 * ((k + 1 : ℕ) : ℝ))) = G / 2 := by field_simp
      rw [this]
      linarith
    have hk1_le_n1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 2 ≤ n := hmn
      have hR : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at hR ⊢
      linarith
    have h2δ1δ_nn : 0 ≤ 2 * δ * (1 - δ) := by nlinarith
    have hsumL_lt : sumLen L < (1 - δ) - δ := by
      calc sumLen L ≤ ((k + 1 : ℕ) : ℝ) * (2 * δ * (1 - δ)) - G + ((k + 1 : ℕ) : ℝ) * r := by
            rw [← hsum_eval]; exact hsumL_le
        _ < ((k + 1 : ℕ) : ℝ) * (2 * δ * (1 - δ)) := by linarith
        _ ≤ ((n : ℝ) - 1) * (2 * δ * (1 - δ)) :=
            mul_le_mul_of_nonneg_right hk1_le_n1 h2δ1δ_nn
        _ = 2 * ((n : ℝ) - 1) * δ * (1 - δ) := by ring
        _ ≤ 1 - 2 * δ := hquad
        _ = (1 - δ) - δ := by ring
    obtain ⟨s, hs_lo, hs_hi, hs_out⟩ :=
      exists_not_mem_open_intervals L hL_le (by linarith) hsumL_lt
    refine ⟨s / v i₀, div_pos (by linarith) hv0_pos, fun i => ?_⟩
    by_cases hi : i = i₀
    · rw [hi]
      have hmul : v i₀ * (s / v i₀) = s := mul_div_cancel₀ s (ne_of_gt hv0_pos)
      rw [hmul]
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have hmul : v i * (s / v i₀) = u i * s := by
        dsimp only [u]; ring
      rw [hmul]
      by_contra hlt
      push Not at hlt
      have hmem_others : i ∈ others := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hcov := (singleRunnerBadIntervals_spec (hu_gt1 i hi) hδ0 hδhalf hr_pos).2.2.1
        s hs_lo hs_hi hlt
      obtain ⟨p, hp, hps1, hps2⟩ := hcov
      have hpL : p ∈ L := by
        simp only [L, List.mem_flatMap, Finset.mem_toList]
        exact ⟨i, hmem_others, hp⟩
      exact hs_out p hpL ⟨hps1, hps2⟩

/-- **Master Pre-Run Quadratic Bound (Arbitrary Nonzero Real Speeds):**
for every `n ≥ 2` and `δ ∈ (0, 1/2]` with `2 (n - 1) δ (1 - δ) ≤ 1 - 2 δ`,
`LonelyRunnerGap n δ` holds. -/
theorem lonelyRunnerGap_of_quadratic {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hquad : 2 * ((n : ℝ) - 1) * δ * (1 - δ) ≤ 1 - 2 * δ) :
    LonelyRunnerGap n δ :=
  lonelyRunnerGap_of_posReal fun _ hmn =>
    lonelyRunnerPosReal_of_quadratic hn hmn hδ0 hδhalf hquad

/-- **Wills's Universal Bound (`1 / (2n)`):**
for every `n ≥ 1` moving runners with distinct nonzero real speeds, there is a time `t > 0`
at which every runner has distance at least `1 / (2n)` from `0`. -/
theorem lonelyRunnerGap_wills {n : ℕ} (hn : 1 ≤ n) :
    LonelyRunnerGap n ((1 : ℝ) / (2 * n)) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · apply lonelyRunnerGap_of_posReal
    intro m hm
    match m with
    | 0 => intro _ _ _; exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
    | 1 =>
      intro v _ hv_pos
      refine ⟨1 / (2 * v 0), by positivity [hv_pos 0], fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hmul : v 0 * (1 / (2 * v 0)) = 1 / 2 := by
        have h0 : v 0 ≠ 0 := ne_of_gt (hv_pos 0)
        field_simp
      rw [hmul, distToInt_half]
      norm_num
  · have hn2 : 2 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    apply lonelyRunnerGap_of_quadratic hn2 (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
      have hdiff : (1 - 2 * ((1 : ℝ) / (2 * (n : ℝ)))) -
          2 * ((n : ℝ) - 1) * ((1 : ℝ) / (2 * (n : ℝ))) * (1 - (1 : ℝ) / (2 * (n : ℝ))) =
          ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
        field_simp
        ring
      have hpos : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith

/-- **Strict Improvement over Wills's Bound (`2 / (4n - 1)`):**
for every `n ≥ 2` moving runners, `LonelyRunnerGap n (2 / (4n - 1))` holds
(strictly stronger than `1 / (2n)` for every `n ≥ 2`). -/
theorem lonelyRunnerGap_improved {n : ℕ} (hn : 2 ≤ n) :
    LonelyRunnerGap n ((2 : ℝ) / (4 * n - 1)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 4 * (n : ℝ) - 1 := by linarith
  apply lonelyRunnerGap_of_quadratic hn (by positivity)
  · rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  · have hdiff : (1 - 2 * ((2 : ℝ) / (4 * (n : ℝ) - 1))) -
        2 * ((n : ℝ) - 1) * ((2 : ℝ) / (4 * (n : ℝ) - 1)) * (1 - (2 : ℝ) / (4 * (n : ℝ) - 1)) =
        (4 * (n : ℝ) - 7) / (4 * (n : ℝ) - 1) ^ 2 := by
      field_simp
      ring
    have hpos : 0 ≤ (4 * (n : ℝ) - 7) / (4 * (n : ℝ) - 1) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Optimal Pre-Run Quadratic Bound (`1 / (n + √(n² - 2n + 2))`):**
the exact root of `2 (n - 1) δ (1 - δ) = 1 - 2δ` holds for every `n ≥ 2`. -/
theorem lonelyRunnerGap_exact_prerun {n : ℕ} (hn : 2 ≤ n) :
    LonelyRunnerGap n ((1 : ℝ) / ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2))) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set S : ℝ := Real.sqrt ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2)
  have hrad_nn : 0 ≤ (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 := by nlinarith
  have hS_sq : S ^ 2 = (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 := Real.sq_sqrt hrad_nn
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hden_pos : 0 < (n : ℝ) + S := by linarith
  apply lonelyRunnerGap_of_quadratic hn (by positivity)
  · rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  · have hiden : 2 * ((n : ℝ) - 1) * ((1 : ℝ) / ((n : ℝ) + S)) *
        (1 - (1 : ℝ) / ((n : ℝ) + S)) = 1 - 2 * ((1 : ℝ) / ((n : ℝ) + S)) := by
      field_simp
      nlinarith [hS_sq]
    exact le_of_eq hiden

end LonelyRunner
