module

public import LonelyRunner.Basic
public import LonelyRunner.Reductions
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# Proved Small Cases of the Lonely Runner Conjecture (`k = 2, 3, 4, 5`)

This file proves the **full real-speed** Lonely Runner Conjecture for `k ≤ 5` runners:
* `lonelyRunnerConjecture_two` (`k = 2`, gap `1/2`): direct explicit witness.
* `lonelyRunnerConjecture_three` (`k = 3`, gap `1/3`): direct 2-case interval proof for all real speeds.
* `lonelyRunnerConjecture_four` (`k = 4`, gap `1/4`): direct 6-case interval/witness proof for all real speeds.
* `lonelyRunnerPosInt_four` (`k = 5`, integer speeds, gap `1/5`): elementary mod-5 partition and
  triangle-inequality proof.
* `lonelyRunnerConjecture_five` (`k = 5`, all real speeds, gap `1/5`): obtained by lifting
  `lonelyRunnerPosInt_four` via the Bohman–Holzman–Kleitman real-to-integer reduction
  (`lonelyRunnerConjecture_of_posInt`).
* `lonelyRunnerConjecture_le_five`: unified theorem `∀ k ≤ 5, LonelyRunnerConjecture k`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Case `k = 2` (`n = 1` moving runner, gap `1/2`) -/

theorem lonelyRunnerPosReal_zero : LonelyRunnerPosReal 0 ((1 : ℝ) / ((0 : ℕ) + 1)) :=
  fun _ _ _ => ⟨1, one_pos, fun i => Fin.elim0 i⟩

theorem lonelyRunnerPosReal_one : LonelyRunnerPosReal 1 ((1 : ℝ) / ((1 : ℕ) + 1)) := by
  intro v _ hv_pos
  refine ⟨1 / (2 * v 0), by positivity [hv_pos 0], fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : v 0 * (1 / (2 * v 0)) = 1 / 2 := by
    have h0 : v 0 ≠ 0 := ne_of_gt (hv_pos 0)
    field_simp
  rw [hmul, distToInt_half]
  norm_num

/-- **Lonely Runner Conjecture for `k = 2` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_two : LonelyRunnerConjecture 2 := by
  rw [lonelyRunnerConjecture_succ_iff 1]
  apply lonelyRunnerGap_of_posReal
  intro m hm
  match m with
  | 0 => exact lonelyRunnerPosReal_zero.mono (by norm_num)
  | 1 => exact lonelyRunnerPosReal_one

/-! ### Case `k = 3` (`n = 2` moving runners, gap `1/3`) -/

private theorem two_pos_reals_third {u : ℝ} (hu : 1 < u) :
    ∃ s : ℝ, 0 < s ∧ (1 : ℝ) / 3 ≤ distToInt s ∧ (1 : ℝ) / 3 ≤ distToInt (u * s) := by
  by_cases h2 : u ≤ 2
  · refine ⟨1 / 3, by norm_num, ?_, ?_⟩
    · exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
    · exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  · push Not at h2
    have hlen : 2 * ((1 : ℝ) / 3) ≤ u * (2 / 3) - u * (1 / 3) := by linarith
    obtain ⟨y, hy_lo, hy_hi, hy_dist⟩ :=
      exists_distToInt_ge_of_length (by norm_num) (by norm_num) hlen
    have hu0 : 0 < u := by linarith
    refine ⟨y / u, div_pos (by linarith) hu0, ?_, ?_⟩
    · have hs_lo : (1 : ℝ) / 3 ≤ y / u := (le_div_iff₀ hu0).mpr (by linarith)
      have hs_hi : y / u ≤ 2 / 3 := (div_le_iff₀ hu0).mpr (by linarith)
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · rw [mul_div_cancel₀ y (ne_of_gt hu0)]
      exact hy_dist

theorem lonelyRunnerPosReal_two : LonelyRunnerPosReal 2 ((1 : ℝ) / ((2 : ℕ) + 1)) := by
  intro v hv_inj hv_pos
  have hne : v 0 ≠ v 1 := fun h => by
    have : (0 : Fin 2) = 1 := hv_inj h
    exact absurd this (by decide)
  have hpair : ∀ {a b : ℝ}, 0 < a → a < b →
      ∃ t : ℝ, 0 < t ∧ (1 : ℝ) / 3 ≤ distToInt (a * t) ∧ (1 : ℝ) / 3 ≤ distToInt (b * t) := by
    intro a b ha hab
    have hu : 1 < b / a := (one_lt_div ha).mpr hab
    obtain ⟨s, hs0, hs1, hs2⟩ := two_pos_reals_third hu
    refine ⟨s / a, div_pos hs0 ha, ?_, ?_⟩
    · rwa [mul_div_cancel₀ s (ne_of_gt ha)]
    · have hmul : b * (s / a) = (b / a) * s := by ring
      rwa [hmul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht, h0, h1⟩ := hpair (hv_pos 0) hlt
    refine ⟨t, ht, fun i => ?_⟩
    fin_cases i
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt (v 0 * t); norm_num; exact h0
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt (v 1 * t); norm_num; exact h1
  · obtain ⟨t, ht, h1, h0⟩ := hpair (hv_pos 1) hgt
    refine ⟨t, ht, fun i => ?_⟩
    fin_cases i
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt (v 0 * t); norm_num; exact h0
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt (v 1 * t); norm_num; exact h1

/-- **Lonely Runner Conjecture for `k = 3` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_three : LonelyRunnerConjecture 3 := by
  rw [lonelyRunnerConjecture_succ_iff 2]
  apply lonelyRunnerGap_of_posReal
  intro m hm
  match m with
  | 0 => exact lonelyRunnerPosReal_zero.mono (by norm_num)
  | 1 => exact lonelyRunnerPosReal_one.mono (by norm_num)
  | 2 => exact lonelyRunnerPosReal_two

/-! ### Case `k = 4` (`n = 3` moving runners, gap `1/4`) -/

/-- Any closed interval `[A, B]` of length at least `1` contains a subinterval of length `1/4`
inside some good window `[m + 1/4, m + 3/4]`. -/
private theorem exists_quarter_subinterval {A B : ℝ} (hAB : 1 ≤ B - A) :
    ∃ c d : ℝ, A ≤ c ∧ d ≤ B ∧ (1 : ℝ) / 4 ≤ d - c ∧
      ∀ y : ℝ, c ≤ y → y ≤ d → (1 : ℝ) / 4 ≤ distToInt y := by
  let m : ℤ := ⌊A + 1 / 4⌋
  have hm_lo : (m : ℝ) ≤ A + 1 / 4 := Int.floor_le (A + 1 / 4)
  have hm_hi : A + 1 / 4 < (m : ℝ) + 1 := Int.lt_floor_add_one (A + 1 / 4)
  by_cases h : A ≤ (m : ℝ) + 1 / 2
  · refine ⟨max A ((m : ℝ) + 1 / 4), (m : ℝ) + 3 / 4, le_max_left _ _, by linarith, ?_, ?_⟩
    · have : max A ((m : ℝ) + 1 / 4) ≤ (m : ℝ) + 1 / 2 := max_le h (by linarith)
      linarith
    · intro y hy1 hy2
      have h1 : (m : ℝ) + 1 / 4 ≤ y := le_trans (le_max_right _ _) hy1
      exact le_distToInt_of_mem_Icc m h1 (by linarith)
  · refine ⟨(m : ℝ) + 5 / 4, (m : ℝ) + 3 / 2, by linarith, by linarith, by norm_num, ?_⟩
    intro y hy1 hy2
    exact le_distToInt_of_mem_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith)

/-- Core 6-case elementary real-speed proof of `k = 4` (`1 < u₂ < u₃`, gap `1/4`). -/
private theorem three_pos_reals_quarter {u₂ u₃ : ℝ} (hu₂ : 1 < u₂) (hu₂₃ : u₂ < u₃) :
    ∃ s : ℝ, 0 < s ∧ (1 : ℝ) / 4 ≤ distToInt s ∧
      (1 : ℝ) / 4 ≤ distToInt (u₂ * s) ∧ (1 : ℝ) / 4 ≤ distToInt (u₃ * s) := by
  have hu₂_pos : 0 < u₂ := by linarith
  have hu₃_pos : 0 < u₃ := by linarith
  -- Case 1: `u₃ ≤ 3` → witness `s = 1 / 4`
  by_cases hC1 : u₃ ≤ 3
  · refine ⟨1 / 4, by norm_num, ?_, ?_, ?_⟩
    · exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
    · exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  push Not at hC1
  -- Case 2: `2 * u₂ ≤ u₃` → safe subinterval of `[1/4, 3/4]` for `u₂` of length `≥ 1/(4*u₂)`
  by_cases hC2 : 2 * u₂ ≤ u₃
  · have hsafe : ∃ a b : ℝ, (1 : ℝ) / 4 ≤ a ∧ b ≤ 3 / 4 ∧ 1 / (4 * u₂) ≤ b - a ∧
        ∀ s : ℝ, a ≤ s → s ≤ b → (1 : ℝ) / 4 ≤ distToInt (u₂ * s) := by
      by_cases hlt2 : u₂ < 2
      · refine ⟨1 / 4, 3 / (4 * u₂), le_rfl, ?_, ?_, ?_⟩
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        · have hsub : 3 / (4 * u₂) - 1 / 4 = (3 - u₂) / (4 * u₂) := by field_simp
          rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · intro s hs1 hs2
          have h1 : (1 : ℝ) / 4 ≤ u₂ * s := by nlinarith
          have h2 : u₂ * s ≤ 3 / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * u₂)).mp hs2
            linarith
          exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
      · push Not at hlt2
        have hlen : 1 ≤ u₂ * (3 / 4) - u₂ * (1 / 4) := by linarith
        obtain ⟨c, d, hc, hd, hcd, hgood⟩ := exists_quarter_subinterval hlen
        refine ⟨c / u₂, d / u₂, (le_div_iff₀ hu₂_pos).mpr (by linarith),
          (div_le_iff₀ hu₂_pos).mpr (by linarith), ?_, ?_⟩
        · rw [← sub_div, div_le_div_iff₀ (by positivity) hu₂_pos]
          nlinarith
        · intro s hs1 hs2
          have hc_le : c ≤ u₂ * s := by
            have := (div_le_iff₀ hu₂_pos).mp hs1
            linarith
          have hd_ge : u₂ * s ≤ d := by
            have := (le_div_iff₀ hu₂_pos).mp hs2
            linarith
          exact hgood (u₂ * s) hc_le hd_ge
    obtain ⟨a, b, ha, hb, hba, hgood2⟩ := hsafe
    have hlen3 : 2 * ((1 : ℝ) / 4) ≤ u₃ * b - u₃ * a := by
      have hmul : u₃ * (1 / (4 * u₂)) ≤ u₃ * (b - a) :=
        mul_le_mul_of_nonneg_left hba (le_of_lt hu₃_pos)
      have hge : (1 : ℝ) / 2 ≤ u₃ * (1 / (4 * u₂)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    obtain ⟨y, hy1, hy2, hydist⟩ :=
      exists_distToInt_ge_of_length (by norm_num) (by norm_num) hlen3
    let s : ℝ := y / u₃
    have hsa : a ≤ s := (le_div_iff₀ hu₃_pos).mpr (by linarith)
    have hsb : s ≤ b := (div_le_iff₀ hu₃_pos).mpr (by linarith)
    refine ⟨s, by linarith, ?_, hgood2 s hsa hsb, ?_⟩
    · exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · rw [show u₃ * s = y from mul_div_cancel₀ y (ne_of_gt hu₃_pos)]
      exact hydist
  push Not at hC2
  -- Case 3: `7 / 3 ≤ u₂` → full good window `[m + 1/4, m + 3/4] ⊆ [u₂/4, 3*u₂/4]`
  by_cases hC3 : (7 : ℝ) / 3 ≤ u₂
  · have hfull : ∃ m : ℤ, u₂ / 4 ≤ (m : ℝ) + 1 / 4 ∧ (m : ℝ) + 3 / 4 ≤ 3 * u₂ / 4 := by
      by_cases hlt3 : u₂ < 3
      · refine ⟨1, by push_cast; linarith, by push_cast; linarith⟩
      · push Not at hlt3
        let m : ℤ := ⌈u₂ / 4 - 1 / 4⌉
        have hm1 : u₂ / 4 - 1 / 4 ≤ (m : ℝ) := Int.le_ceil _
        have hm2 : (m : ℝ) < (u₂ / 4 - 1 / 4) + 1 := Int.ceil_lt_add_one _
        exact ⟨m, by linarith, by linarith⟩
    obtain ⟨m, hm1, hm2⟩ := hfull
    let a : ℝ := ((m : ℝ) + 1 / 4) / u₂
    let b : ℝ := ((m : ℝ) + 3 / 4) / u₂
    have hlen3 : 2 * ((1 : ℝ) / 4) ≤ u₃ * b - u₃ * a := by
      have hsub : u₃ * b - u₃ * a = u₃ / (2 * u₂) := by
        dsimp only [a, b]; field_simp; ring
      rw [hsub, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨y, hy1, hy2, hydist⟩ :=
      exists_distToInt_ge_of_length (by norm_num) (by norm_num) hlen3
    let s : ℝ := y / u₃
    have hsa : a ≤ s := (le_div_iff₀ hu₃_pos).mpr (by linarith)
    have hsb : s ≤ b := (div_le_iff₀ hu₃_pos).mpr (by linarith)
    have ha_lo : (1 : ℝ) / 4 ≤ a := by
      dsimp only [a]; rw [le_div_iff₀ hu₂_pos]; linarith
    have hb_hi : b ≤ 3 / 4 := by
      dsimp only [b]; rw [div_le_iff₀ hu₂_pos]; linarith
    refine ⟨s, by linarith, ?_, ?_, ?_⟩
    · exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have h2lo : (m : ℝ) + 1 / 4 ≤ u₂ * s := by
        have := (div_le_iff₀ hu₂_pos).mp hsa
        linarith
      have h2hi : u₂ * s ≤ (m : ℝ) + 3 / 4 := by
        have := (le_div_iff₀ hu₂_pos).mp hsb
        linarith
      exact le_distToInt_of_mem_Icc m h2lo (by linarith)
    · rw [show u₃ * s = y from mul_div_cancel₀ y (ne_of_gt hu₃_pos)]
      exact hydist
  push Not at hC3
  -- Case 4: `5 * u₂ ≤ 3 * u₃` → witness `s = 5 / (4 * u₃)`
  by_cases hC4 : 5 * u₂ ≤ 3 * u₃
  · let s : ℝ := 5 / (4 * u₃)
    refine ⟨s, by positivity, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) / 4 ≤ s := by
        dsimp only [s]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h2 : s ≤ 3 / 4 := by
        dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have h1 : (1 : ℝ) / 4 ≤ u₂ * s := by
        have hEq : u₂ * s = (5 * u₂) / (4 * u₃) := by dsimp only [s]; ring
        rw [hEq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h2 : u₂ * s ≤ 3 / 4 := by
        have hEq : u₂ * s = (5 * u₂) / (4 * u₃) := by dsimp only [s]; ring
        rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have h3 : u₃ * s = 5 / 4 := by dsimp only [s]; field_simp
      rw [h3]
      exact le_distToInt_of_mem_Icc 1 (by norm_num) (by norm_num)
  push Not at hC4
  -- Case 5: `u₃ ≤ 11 / 3` → witness `s = 3 / 4`
  by_cases hC5 : u₃ ≤ 11 / 3
  · refine ⟨3 / 4, by norm_num, ?_, ?_, ?_⟩
    · exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
    · exact le_distToInt_of_mem_Icc 1 (by push_cast; linarith) (by push_cast; linarith)
    · exact le_distToInt_of_mem_Icc 2 (by push_cast; linarith) (by push_cast; linarith)
  push Not at hC5
  -- Case 6: `11 / 3 < u₃ < 2 * u₂ < 14 / 3` and `3 * u₃ < 5 * u₂` → witness `s = 9 / (4 * u₃)`
  let s : ℝ := 9 / (4 * u₃)
  refine ⟨s, by positivity, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) / 4 ≤ s := by
      dsimp only [s]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : s ≤ 3 / 4 := by
      dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  · have h1 : (5 : ℝ) / 4 ≤ u₂ * s := by
      have hEq : u₂ * s = (9 * u₂) / (4 * u₃) := by dsimp only [s]; ring
      rw [hEq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : u₂ * s ≤ 7 / 4 := by
      have hEq : u₂ * s = (9 * u₂) / (4 * u₃) := by dsimp only [s]; ring
      rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_distToInt_of_mem_Icc 1 (by push_cast; linarith) (by push_cast; linarith)
  · have h3 : u₃ * s = 9 / 4 := by dsimp only [s]; field_simp
    rw [h3]
    exact le_distToInt_of_mem_Icc 2 (by norm_num) (by norm_num)

theorem lonelyRunnerPosReal_three : LonelyRunnerPosReal 3 ((1 : ℝ) / ((3 : ℕ) + 1)) := by
  intro v hv_inj hv_pos
  have htriple : ∀ {a b c : ℝ}, 0 < a → a < b → b < c →
      ∃ t : ℝ, 0 < t ∧ (1 : ℝ) / 4 ≤ distToInt (a * t) ∧
        (1 : ℝ) / 4 ≤ distToInt (b * t) ∧ (1 : ℝ) / 4 ≤ distToInt (c * t) := by
    intro a b c ha hab hbc
    have hu2 : 1 < b / a := (one_lt_div ha).mpr hab
    have hu23 : b / a < c / a := div_lt_div_of_pos_right hbc ha
    obtain ⟨s, hs0, h1, h2, h3⟩ := three_pos_reals_quarter hu2 hu23
    refine ⟨s / a, div_pos hs0 ha, ?_, ?_, ?_⟩
    · rwa [mul_div_cancel₀ s (ne_of_gt ha)]
    · rw [show b * (s / a) = (b / a) * s by ring]; exact h2
    · rw [show c * (s / a) = (c / a) * s by ring]; exact h3
  have hne01 : v 0 ≠ v 1 := fun h => absurd (hv_inj h) (by decide)
  have hne02 : v 0 ≠ v 2 := fun h => absurd (hv_inj h) (by decide)
  have hne12 : v 1 ≠ v 2 := fun h => absurd (hv_inj h) (by decide)
  have hfinish : ∀ {t : ℝ}, 0 < t →
      (1 : ℝ) / 4 ≤ distToInt (v 0 * t) →
      (1 : ℝ) / 4 ≤ distToInt (v 1 * t) →
      (1 : ℝ) / 4 ≤ distToInt (v 2 * t) →
      ∃ t' : ℝ, 0 < t' ∧ ∀ i : Fin 3, (1 : ℝ) / ((3 : ℕ) + 1) ≤ distToInt (v i * t') := by
    intro t ht h0 h1 h2
    refine ⟨t, ht, fun i => ?_⟩
    fin_cases i
    · change (1 : ℝ) / ((3 : ℕ) + 1) ≤ distToInt (v 0 * t); norm_num; exact h0
    · change (1 : ℝ) / ((3 : ℕ) + 1) ≤ distToInt (v 1 * t); norm_num; exact h1
    · change (1 : ℝ) / ((3 : ℕ) + 1) ≤ distToInt (v 2 * t); norm_num; exact h2
  rcases lt_or_gt_of_ne hne01 with h01 | h10
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · obtain ⟨t, ht, h0, h1, h2⟩ := htriple (hv_pos 0) h01 h12
      exact hfinish ht h0 h1 h2
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · obtain ⟨t, ht, h0, h2, h1⟩ := htriple (hv_pos 0) h02 h21
        exact hfinish ht h0 h1 h2
      · obtain ⟨t, ht, h2, h0, h1⟩ := htriple (hv_pos 2) h20 h01
        exact hfinish ht h0 h1 h2
  · rcases lt_or_gt_of_ne hne02 with h02 | h20
    · obtain ⟨t, ht, h1, h0, h2⟩ := htriple (hv_pos 1) h10 h02
      exact hfinish ht h0 h1 h2
    · rcases lt_or_gt_of_ne hne12 with h12 | h21
      · obtain ⟨t, ht, h1, h2, h0⟩ := htriple (hv_pos 1) h12 h20
        exact hfinish ht h0 h1 h2
      · obtain ⟨t, ht, h2, h1, h0⟩ := htriple (hv_pos 2) h21 h10
        exact hfinish ht h0 h1 h2

/-- **Lonely Runner Conjecture for `k = 4` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_four : LonelyRunnerConjecture 4 := by
  rw [lonelyRunnerConjecture_succ_iff 3]
  apply lonelyRunnerGap_of_posReal
  intro m hm
  match m with
  | 0 => exact lonelyRunnerPosReal_zero.mono (by norm_num)
  | 1 => exact lonelyRunnerPosReal_one.mono (by norm_num)
  | 2 => exact lonelyRunnerPosReal_two.mono (by norm_num)
  | 3 => exact lonelyRunnerPosReal_three

/-! ### Case `k = 5` (`n = 4` moving runners, gap `1/5`) -/

section FiveRunners

/-- Helper: reduce a product `(a * b) % 5` by replacing `a` with `(a % 5 : ℕ)`. -/
private theorem int_nat_mul_emod5 (a : ℕ) (z : ℤ) :
    ((a : ℤ) * z) % 5 = (((a % 5 : ℕ) : ℤ) * z) % 5 := by
  have ha : (a : ℤ) % 5 = ((a % 5 : ℕ) : ℤ) := by omega
  calc ((a : ℤ) * z) % 5 = ((a : ℤ) % 5 * (z % 5)) % 5 := Int.mul_emod _ _ _
    _ = (((a % 5 : ℕ) : ℤ) * (z % 5)) % 5 := by rw [ha]
    _ = (((a % 5 : ℕ) : ℤ) % 5 * (z % 5)) % 5 := by
        have : ((a % 5 : ℕ) : ℤ) % 5 = ((a % 5 : ℕ) : ℤ) := by omega
        rw [this]
    _ = (((a % 5 : ℕ) : ℤ) * z) % 5 := (Int.mul_emod _ _ _).symm

/-- Characterization of bad shifts `r ∈ Fin 5` for a speed `b`:
if `distToInt (b * (t₀ + r / 5)) < 1 / 5`, then `(b * r + ⌊5 b t₀⌋) % 5 ∈ {0, 4}`. -/
private theorem mod5_bad_residue {b : ℕ} {t₀ : ℝ} {r : Fin 5}
    (hbad : distToInt ((b : ℝ) * (t₀ + (r.1 : ℝ) / 5)) < 1 / 5) :
    ((b : ℤ) * (r.1 : ℤ) + ⌊5 * (b : ℝ) * t₀⌋) % 5 = 0 ∨
    ((b : ℤ) * (r.1 : ℤ) + ⌊5 * (b : ℝ) * t₀⌋) % 5 = 4 := by
  set q : ℤ := ⌊5 * (b : ℝ) * t₀⌋
  set f : ℝ := Int.fract (5 * (b : ℝ) * t₀)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have h5bt : 5 * (b : ℝ) * t₀ = (q : ℝ) + f := by
    dsimp only [q, f, Int.fract]
    ring
  set n : ℤ := (b : ℤ) * (r.1 : ℤ) + q
  set s : ℤ := n % 5
  have hs0 : 0 ≤ s := Int.emod_nonneg n (by norm_num)
  have hs5 : s < 5 := Int.emod_lt_of_pos n (by norm_num)
  have hdivmod : n = 5 * (n / 5) + s := (Int.mul_ediv_add_emod n 5).symm
  have hval : (b : ℝ) * (t₀ + (r.1 : ℝ) / 5) = ((n / 5 : ℤ) : ℝ) + ((s : ℝ) + f) / 5 := by
    have h1 : (b : ℝ) * (t₀ + (r.1 : ℝ) / 5) = ((n : ℝ) + f) / 5 := by
      have hnR : (n : ℝ) = (b : ℝ) * (r.1 : ℝ) + (q : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hnR]
      linarith [h5bt]
    rw [h1]
    have hdmR : (n : ℝ) = 5 * ((n / 5 : ℤ) : ℝ) + (s : ℝ) := by exact_mod_cast hdivmod
    rw [hdmR]
    ring
  rw [hval, distToInt_intCast_add] at hbad
  by_contra hnot
  push Not at hnot
  have hs1 : (1 : ℤ) ≤ s := by omega
  have hs3 : s ≤ 3 := by omega
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs3R : (s : ℝ) ≤ 3 := by exact_mod_cast hs3
  have hge : (1 : ℝ) / 5 ≤ distToInt (((s : ℝ) + f) / 5) :=
    le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  linarith

/-- The set of shifts `r ∈ Fin 5` making speed `b` bad at `t₀ + r / 5`. -/
private noncomputable def badMod5 (b : ℕ) (t₀ : ℝ) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun r : Fin 5 => distToInt ((b : ℝ) * (t₀ + (r.1 : ℝ) / 5)) < 1 / 5)

/-- Any speed `b` not divisible by `5` eliminates at most `2` shifts in `Fin 5`. -/
private theorem card_badMod5_le_two {b : ℕ} (hb : ¬ 5 ∣ b) (t₀ : ℝ) :
    (badMod5 b t₀).card ≤ 2 := by
  classical
  set q : ℤ := ⌊5 * (b : ℝ) * t₀⌋
  let S0 : Finset (Fin 5) := Finset.univ.filter (fun r : Fin 5 => ((b : ℤ) * (r.1 : ℤ) + q) % 5 = 0)
  let S4 : Finset (Fin 5) := Finset.univ.filter (fun r : Fin 5 => ((b : ℤ) * (r.1 : ℤ) + q) % 5 = 4)
  have hsub : badMod5 b t₀ ⊆ S0 ∪ S4 := by
    intro r hr
    simp only [badMod5, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_union, S0, S4, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mod5_bad_residue hr
  have hinj : ∀ r₁ r₂ : Fin 5,
      ((b : ℤ) * (r₁.1 : ℤ) + q) % 5 = ((b : ℤ) * (r₂.1 : ℤ) + q) % 5 → r₁ = r₂ := by
    intro r₁ r₂ hmod
    have hbm : b % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hb
    have h1 : ((b : ℤ) * (r₁.1 : ℤ) + q) % 5 = (((b % 5 : ℕ) : ℤ) * (r₁.1 : ℤ) + q) % 5 := by
      rw [Int.add_emod, int_nat_mul_emod5, ← Int.add_emod]
    have h2 : ((b : ℤ) * (r₂.1 : ℤ) + q) % 5 = (((b % 5 : ℕ) : ℤ) * (r₂.1 : ℤ) + q) % 5 := by
      rw [Int.add_emod, int_nat_mul_emod5, ← Int.add_emod]
    rw [h1, h2] at hmod
    have hcases : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at hmod <;> exact Fin.ext (by omega)
  have hcard0 : S0.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hinj r₁ r₂ (h₁.trans h₂.symm)
  have hcard4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
    simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hinj r₁ r₂ (h₁.trans h₂.symm)
  calc (badMod5 b t₀).card ≤ (S0 ∪ S4).card := Finset.card_le_card hsub
    _ ≤ S0.card + S4.card := Finset.card_union_le S0 S4
    _ ≤ 1 + 1 := add_le_add hcard0 hcard4
    _ = 2 := rfl

/-- If `s ∤ a` (with `s > 0`), there exists `m : ℤ` such that `distToInt (a * (m / s)) ≥ 1 / 5`
(in fact `≥ 1 / 3`). -/
private theorem exists_int_mul_div_ge_fifth {a s : ℕ} (hs : 0 < s) (hndvd : ¬ s ∣ a) :
    ∃ m : ℤ, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * ((m : ℝ) / (s : ℝ))) := by
  let g : ℕ := Nat.gcd a s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hs
  let a' : ℕ := a / g
  let s' : ℕ := s / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a s)).symm
  have hs_eq : s = g * s' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
  have hs'_ge2 : 2 ≤ s' := by
    by_contra hlt
    have hs'1 : s' = 1 := by
      have : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right a s)) hg_pos
      omega
    apply hndvd
    rw [hs_eq, hs'1, mul_one]
    exact Nat.gcd_dvd_left a s
  have hcop : Nat.gcd a' s' = 1 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hbez : (1 : ℤ) = (a' : ℤ) * Nat.gcdA a' s' + (s' : ℤ) * Nat.gcdB a' s' := by
    have h := Nat.gcd_eq_gcd_ab a' s'
    rw [hcop] at h
    exact_mod_cast h
  let h : ℕ := s' / 2
  let m : ℤ := Nat.gcdA a' s' * (h : ℤ)
  refine ⟨m, ?_⟩
  have hEq : (a : ℝ) * ((m : ℝ) / (s : ℝ)) =
      ((h : ℝ) / (s' : ℝ)) - ((Nat.gcdB a' s' * (h : ℤ) : ℤ) : ℝ) := by
    have haR : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
    have hsR : (s : ℝ) = (g : ℝ) * (s' : ℝ) := by exact_mod_cast hs_eq
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hs'R : (s' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbezR : (a' : ℝ) * (Nat.gcdA a' s' : ℝ) = 1 - (s' : ℝ) * (Nat.gcdB a' s' : ℝ) := by
      have : (1 : ℝ) = (a' : ℝ) * (Nat.gcdA a' s' : ℝ) + (s' : ℝ) * (Nat.gcdB a' s' : ℝ) := by
        exact_mod_cast hbez
      linarith
    rw [haR, hsR]
    dsimp only [m]
    push_cast
    field_simp
    nlinarith [hbezR]
  rw [hEq, distToInt_sub_intCast]
  have hs'R_pos : (0 : ℝ) < (s' : ℝ) := by positivity
  have hlo : (1 : ℝ) / 5 ≤ (h : ℝ) / (s' : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hs'R_pos]
    have hnat : s' ≤ 5 * h := by dsimp only [h]; omega
    have hR : (s' : ℝ) ≤ 5 * (h : ℝ) := by exact_mod_cast hnat
    linarith
  have hhi : (h : ℝ) / (s' : ℝ) ≤ 4 / 5 := by
    rw [div_le_div_iff₀ hs'R_pos (by norm_num)]
    have hnat : 5 * h ≤ 4 * s' := by dsimp only [h]; omega
    have hR : 5 * (h : ℝ) ≤ 4 * (s' : ℝ) := by exact_mod_cast hnat
    linarith
  exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)

/-- Given `x` with `5 ∤ x` and `p : ℤ`, for each target residue `c ∈ {0..4}`, there exists
`r : Fin 5` solving `(x * r + p) % 5 = c`. -/
private theorem exists_fin5_mul_add_emod {x : ℕ} (hx : ¬ 5 ∣ x) (p : ℤ) (c : ℤ)
    (hc0 : 0 ≤ c) (hc5 : c < 5) :
    ∃ r : Fin 5, ((x : ℤ) * (r.1 : ℤ) + p) % 5 = c := by
  have hxne : x % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hx
  have hxm : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  let target : ℤ := (c - p) % 5
  have ht0 : 0 ≤ target := Int.emod_nonneg _ (by norm_num)
  have ht5 : target < 5 := Int.emod_lt_of_pos _ (by norm_num)
  let inv : ℤ := if x % 5 = 1 then 1 else if x % 5 = 2 then 3 else if x % 5 = 3 then 2 else 4
  let rval : ℕ := ((inv * target) % 5).toNat
  have hr_lt : rval < 5 := by
    have h1 : 0 ≤ (inv * target) % 5 := Int.emod_nonneg _ (by norm_num)
    have h2 : (inv * target) % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  refine ⟨⟨rval, hr_lt⟩, ?_⟩
  have hrv : (rval : ℤ) = (inv * target) % 5 := by
    have h1 : 0 ≤ (inv * target) % 5 := Int.emod_nonneg _ (by norm_num)
    omega
  rw [hrv]
  have hxi : ((x : ℤ) * inv) % 5 = 1 := by
    rw [int_nat_mul_emod5]
    dsimp only [inv]
    rcases hxm with h | h | h | h <;> rw [h] <;> norm_num
  have h1 : ((x : ℤ) * ((inv * target) % 5) + p) % 5 =
      ((((x : ℤ) * inv) % 5) * target + p) % 5 := by
    have hmul : ((x : ℤ) * ((inv * target) % 5)) % 5 =
        (((x : ℤ) * inv) % 5 * target) % 5 := by
      calc ((x : ℤ) * ((inv * target) % 5)) % 5
          = ((x : ℤ) * (inv * target)) % 5 := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = (((x : ℤ) * inv) * target) % 5 := by rw [mul_assoc]
        _ = (((x : ℤ) * inv) % 5 * target) % 5 := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [Int.add_emod, hmul, ← Int.add_emod]
  rw [h1, hxi, one_mul]
  dsimp only [target]
  omega

/-- If `x ≤ y`, `x % 5 = y % 5`, `y - x ≤ a`, and `t₀ = 1 / (5a)`, then any `r : Fin 5`
with `(x * r + ⌊x / a⌋) % 5 ∈ {1, 2}` is good for BOTH `x` and `y`. -/
private theorem good_pair_congr_mod5 {a x y : ℕ} (ha : 0 < a) (hxy : x ≤ y)
    (hmod : x % 5 = y % 5) (hdiff : y - x ≤ a) {r : Fin 5}
    (hr : ((x : ℤ) * (r.1 : ℤ) + ⌊(x : ℝ) / (a : ℝ)⌋) % 5 = 1 ∨
          ((x : ℤ) * (r.1 : ℤ) + ⌊(x : ℝ) / (a : ℝ)⌋) % 5 = 2) :
    let t₀ : ℝ := 1 / (5 * (a : ℝ))
    (1 : ℝ) / 5 ≤ distToInt ((x : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
    (1 : ℝ) / 5 ≤ distToInt ((y : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
  intro t₀
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have h5x : 5 * (x : ℝ) * t₀ = (x : ℝ) / (a : ℝ) := by dsimp only [t₀]; field_simp
  have h5y : 5 * (y : ℝ) * t₀ = (y : ℝ) / (a : ℝ) := by dsimp only [t₀]; field_simp
  set p : ℤ := ⌊(x : ℝ) / (a : ℝ)⌋
  set q : ℤ := ⌊(y : ℝ) / (a : ℝ)⌋
  have hq_bounds : q = p ∨ q = p + 1 := by
    have hp_le : (p : ℝ) ≤ (x : ℝ) / (a : ℝ) := Int.floor_le _
    have hp_lt : (x : ℝ) / (a : ℝ) < (p : ℝ) + 1 := Int.lt_floor_add_one _
    have hxyR : (x : ℝ) / (a : ℝ) ≤ (y : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (le_of_lt haR)
    have hdiffR : (y : ℝ) / (a : ℝ) ≤ (x : ℝ) / (a : ℝ) + 1 := by
      have h1 : (y : ℝ) ≤ (x : ℝ) + (a : ℝ) := by
        have : y ≤ x + a := by omega
        exact_mod_cast this
      rw [div_le_iff₀ haR]
      have h2 : ((x : ℝ) / (a : ℝ) + 1) * (a : ℝ) = (x : ℝ) + (a : ℝ) := by field_simp
      linarith
    have hq_ge : p ≤ q := Int.le_floor.mpr (le_trans hp_le hxyR)
    have hq_lt : q < p + 2 := by
      have h1 : (q : ℝ) ≤ (y : ℝ) / (a : ℝ) := Int.floor_le _
      have h2 : (q : ℝ) < (p : ℝ) + 2 := by linarith
      exact_mod_cast h2
    omega
  constructor
  · by_contra hbad
    push Not at hbad
    have hres := mod5_bad_residue hbad
    rw [h5x] at hres
    omega
  · by_contra hbad
    push Not at hbad
    have hres := mod5_bad_residue hbad
    rw [h5y] at hres
    have hyx : ((y : ℤ) * (r.1 : ℤ)) % 5 = ((x : ℤ) * (r.1 : ℤ)) % 5 := by
      rw [int_nat_mul_emod5 y, int_nat_mul_emod5 x, hmod]
    have hmod_y : ((y : ℤ) * (r.1 : ℤ) + q) % 5 = ((x : ℤ) * (r.1 : ℤ) + q) % 5 := by
      rw [Int.add_emod, hyx, ← Int.add_emod]
    rw [hmod_y] at hres
    rcases hq_bounds with hqp | hqp
    · rw [hqp] at hres; omega
    · rw [hqp] at hres; omega

/-- Triangle-inequality step for two surviving shifts `r₁, r₂` with `x * (r₂ - r₁) ≡ 1 (mod 5)`
against a third speed `z` in the other `{±}` pair (`z ≡ ±2x (mod 5)`). -/
private theorem triangle_other_pair_mod5 {x z : ℕ} (hx : ¬ 5 ∣ x) (hz : ¬ 5 ∣ z)
    (hne1 : z % 5 ≠ x % 5) (hne2 : (z + x) % 5 ≠ 0)
    {r₁ r₂ : Fin 5} (hstep : ((x : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 = 1) (t₀ : ℝ) :
    (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * (t₀ + (r₁.1 : ℝ) / 5)) ∨
    (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * (t₀ + (r₂.1 : ℝ) / 5)) := by
  have hxne : x % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hx
  have hzne : z % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hz
  have hz_step : ((z : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 = 2 ∨
      ((z : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 = 3 := by
    have hx_cases : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hz_cases : z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
    have hr_cases : ((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5 = 0 ∨ ((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5 = 1 ∨
        ((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5 = 2 ∨ ((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5 = 3 ∨
        ((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5 = 4 := by omega
    have hx_eq : ((x : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 =
        (((x % 5 : ℕ) : ℤ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5)) % 5 := by
      rw [int_nat_mul_emod5, Int.mul_emod,
        show ((x % 5 : ℕ) : ℤ) % 5 = ((x % 5 : ℕ) : ℤ) by omega]
    have hz_eq : ((z : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 =
        (((z % 5 : ℕ) : ℤ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ)) % 5)) % 5 := by
      rw [int_nat_mul_emod5, Int.mul_emod,
        show ((z % 5 : ℕ) : ℤ) % 5 = ((z % 5 : ℕ) : ℤ) by omega]
    rw [hx_eq] at hstep
    rw [hz_eq]
    rcases hx_cases with hx1 | hx2 | hx3 | hx4 <;>
    rcases hz_cases with hz1 | hz2 | hz3 | hz4 <;>
    rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 <;>
    simp_all <;> omega
  have hdiff_dist : distToInt ((z : ℝ) * (t₀ + (r₂.1 : ℝ) / 5) - (z : ℝ) * (t₀ + (r₁.1 : ℝ) / 5)) = 2 / 5 := by
    set m : ℤ := (z : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))
    have hsub : (z : ℝ) * (t₀ + (r₂.1 : ℝ) / 5) - (z : ℝ) * (t₀ + (r₁.1 : ℝ) / 5) =
        ((m / 5 : ℤ) : ℝ) + ((m % 5 : ℤ) : ℝ) / 5 := by
      have hm_eq : (m : ℝ) = 5 * ((m / 5 : ℤ) : ℝ) + ((m % 5 : ℤ) : ℝ) := by
        have := (Int.mul_ediv_add_emod m 5).symm
        exact_mod_cast this
      have hmR : (m : ℝ) = (z : ℝ) * ((r₂.1 : ℝ) - (r₁.1 : ℝ)) := by
        dsimp only [m]; push_cast; ring
      linarith
    rw [hsub, distToInt_intCast_add]
    rcases hz_step with hm2 | hm3
    · rw [hm2]; rw [distToInt_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
    · rw [hm3]; rw [distToInt_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  have htri := distToInt_sub_le ((z : ℝ) * (t₀ + (r₂.1 : ℝ) / 5)) ((z : ℝ) * (t₀ + (r₁.1 : ℝ) / 5))
  rw [hdiff_dist] at htri
  by_contra hboth
  push Not at hboth
  linarith

/-- Core case `|A| = 1, |B| = 3` for `k = 5`: one speed `a` divisible by `5`, and three distinct
positive speeds `b₁, b₂, b₃` not divisible by `5`. -/
private theorem five_runners_one_div5 {a b₁ b₂ b₃ : ℕ}
    (ha0 : 0 < a) (ha5 : 5 ∣ a)
    (hb10 : 0 < b₁) (hb20 : 0 < b₂) (hb30 : 0 < b₃)
    (hb1 : ¬ 5 ∣ b₁) (hb2 : ¬ 5 ∣ b₂) (hb3 : ¬ 5 ∣ b₃)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    ∃ t : ℝ, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * t) ∧
      (1 : ℝ) / 5 ≤ distToInt ((b₁ : ℝ) * t) ∧
      (1 : ℝ) / 5 ≤ distToInt ((b₂ : ℝ) * t) ∧
      (1 : ℝ) / 5 ≤ distToInt ((b₃ : ℝ) * t) := by
  classical
  -- Helper: if `x` and `y` collapse into the same bad set at `t₀` (and `a` is good at `t₀`), win!
  have hcollapse : ∀ {x y z : ℕ} {t₀ : ℝ},
      ¬ 5 ∣ x → ¬ 5 ∣ z →
      (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * t₀) →
      (∀ r : Fin 5, distToInt ((y : ℝ) * (t₀ + (r.1 : ℝ) / 5)) =
                    distToInt ((x : ℝ) * (t₀ + (r.1 : ℝ) / 5))) →
      ∃ r : Fin 5,
        (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((x : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((y : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
    intro x y z t₀ hx hz ha_good hxy_eq
    have hcard : (badMod5 x t₀ ∪ badMod5 z t₀).card < (Finset.univ : Finset (Fin 5)).card := by
      calc (badMod5 x t₀ ∪ badMod5 z t₀).card
          ≤ (badMod5 x t₀).card + (badMod5 z t₀).card := Finset.card_union_le _ _
        _ ≤ 2 + 2 := add_le_add (card_badMod5_le_two hx t₀) (card_badMod5_le_two hz t₀)
        _ < 5 := by norm_num
    obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_union, badMod5, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hr_not
    obtain ⟨k, hk⟩ := ha5
    have ha_shift : (a : ℝ) * (t₀ + (r.1 : ℝ) / 5) = (a : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
      have : (a : ℝ) = 5 * (k : ℝ) := by exact_mod_cast hk
      rw [this]; push_cast; ring
    refine ⟨r, ?_, hr_not.1, by rw [hxy_eq r]; exact hr_not.1, hr_not.2⟩
    rw [ha_shift, distToInt_add_natCast]
    exact ha_good
  -- Helper: try collapsing any pair `(x, y)` via difference `y - x` or sum `x + y`
  have hpair_diff : ∀ {x y z : ℕ},
      ¬ 5 ∣ x → ¬ 5 ∣ z → x < y → x % 5 = y % 5 → ¬ (y - x) ∣ a →
      ∃ t : ℝ, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((x : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((y : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * t) := by
    intro x y z hx hz hxy hmod hndvd
    obtain ⟨m, hm⟩ := exists_int_mul_div_ge_fifth (s := y - x) (by omega) hndvd
    let t₀ : ℝ := (m : ℝ) / ((y - x : ℕ) : ℝ)
    have heq : ∀ r : Fin 5, distToInt ((y : ℝ) * (t₀ + (r.1 : ℝ) / 5)) =
        distToInt ((x : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
      intro r
      have hdvd5 : 5 ∣ (y - x) := by omega
      obtain ⟨q, hq⟩ := hdvd5
      have hdiff_eq : (y : ℝ) * (t₀ + (r.1 : ℝ) / 5) =
          (x : ℝ) * (t₀ + (r.1 : ℝ) / 5) + ((m + ((q * r.1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hyx : (y : ℝ) - (x : ℝ) = ((y - x : ℕ) : ℝ) := by
          have : (y - x) + x = y := by omega
          have hR : ((y - x : ℕ) : ℝ) + (x : ℝ) = (y : ℝ) := by exact_mod_cast this
          linarith
        have hyx_pos : ((y - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqR : ((y - x : ℕ) : ℝ) = 5 * (q : ℝ) := by exact_mod_cast hq
        have h1 : (y : ℝ) * (t₀ + (r.1 : ℝ) / 5) - (x : ℝ) * (t₀ + (r.1 : ℝ) / 5) =
            ((y - x : ℕ) : ℝ) * (t₀ + (r.1 : ℝ) / 5) := by
          rw [← sub_mul, hyx]
        have h2 : ((y - x : ℕ) : ℝ) * (t₀ + (r.1 : ℝ) / 5) = (m : ℝ) + (q : ℝ) * (r.1 : ℝ) := by
          dsimp only [t₀]
          rw [mul_add, mul_div_cancel₀ _ hyx_pos, hqR]
          ring
        have hcast : ((m + ((q * r.1 : ℕ) : ℤ) : ℤ) : ℝ) = (m : ℝ) + (q : ℝ) * (r.1 : ℝ) := by
          push_cast; ring
        linarith
      rw [hdiff_eq, distToInt_add_intCast]
    obtain ⟨r, h1, h2, h3, h4⟩ := hcollapse hx hz hm heq
    exact ⟨t₀ + (r.1 : ℝ) / 5, h1, h2, h3, h4⟩
  have hpair_sum : ∀ {x y z : ℕ},
      ¬ 5 ∣ x → ¬ 5 ∣ z → (x + y) % 5 = 0 → ¬ (x + y) ∣ a → 0 < x + y →
      ∃ t : ℝ, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((x : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((y : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * t) := by
    intro x y z hx hz hmod hndvd hpos
    obtain ⟨m, hm⟩ := exists_int_mul_div_ge_fifth (s := x + y) hpos hndvd
    let t₀ : ℝ := (m : ℝ) / ((x + y : ℕ) : ℝ)
    have heq : ∀ r : Fin 5, distToInt ((y : ℝ) * (t₀ + (r.1 : ℝ) / 5)) =
        distToInt ((x : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
      intro r
      have hdvd5 : 5 ∣ (x + y) := Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨q, hq⟩ := hdvd5
      have hsum_eq : (y : ℝ) * (t₀ + (r.1 : ℝ) / 5) =
          -((x : ℝ) * (t₀ + (r.1 : ℝ) / 5)) + ((m + ((q * r.1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hxy_ne : ((x + y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        have hqR : ((x + y : ℕ) : ℝ) = 5 * (q : ℝ) := by exact_mod_cast hq
        have hadd : (x : ℝ) + (y : ℝ) = ((x + y : ℕ) : ℝ) := by push_cast; rfl
        have h1 : (x : ℝ) * (t₀ + (r.1 : ℝ) / 5) + (y : ℝ) * (t₀ + (r.1 : ℝ) / 5) =
            ((x + y : ℕ) : ℝ) * (t₀ + (r.1 : ℝ) / 5) := by
          rw [← add_mul, hadd]
        have h2 : ((x + y : ℕ) : ℝ) * (t₀ + (r.1 : ℝ) / 5) = (m : ℝ) + (q : ℝ) * (r.1 : ℝ) := by
          dsimp only [t₀]
          rw [mul_add, mul_div_cancel₀ _ hxy_ne, hqR]
          ring
        have hcast : ((m + ((q * r.1 : ℕ) : ℤ) : ℤ) : ℝ) = (m : ℝ) + (q : ℝ) * (r.1 : ℝ) := by
          push_cast; ring
        linarith
      rw [hsum_eq, distToInt_add_intCast, distToInt_neg]
    obtain ⟨r, h1, h2, h3, h4⟩ := hcollapse hx hz hm heq
    exact ⟨t₀ + (r.1 : ℝ) / 5, h1, h2, h3, h4⟩
  -- WLOG solve for ordered triple `x < y < z` (all `5 ∤ ·`)
  suffices hord : ∀ {x y z : ℕ},
      0 < x → x < y → y < z → ¬ 5 ∣ x → ¬ 5 ∣ y → ¬ 5 ∣ z →
      ∃ t : ℝ, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((x : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((y : ℝ) * t) ∧
        (1 : ℝ) / 5 ≤ distToInt ((z : ℝ) * t) by
    rcases lt_or_gt_of_ne h12 with h12' | h21'
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact hord hb10 h12' h23' hb1 hb2 hb3
      · rcases lt_or_gt_of_ne h13 with h13' | h31'
        · obtain ⟨t, ha, h1, h3, h2⟩ := hord hb10 h13' h32' hb1 hb3 hb2
          exact ⟨t, ha, h1, h2, h3⟩
        · obtain ⟨t, ha, h3, h1, h2⟩ := hord hb30 h31' h12' hb3 hb1 hb2
          exact ⟨t, ha, h1, h2, h3⟩
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · obtain ⟨t, ha, h2, h1, h3⟩ := hord hb20 h21' h13' hb2 hb1 hb3
        exact ⟨t, ha, h1, h2, h3⟩
      · rcases lt_or_gt_of_ne h23 with h23' | h32'
        · obtain ⟨t, ha, h2, h3, h1⟩ := hord hb20 h23' h31' hb2 hb3 hb1
          exact ⟨t, ha, h1, h2, h3⟩
        · obtain ⟨t, ha, h3, h2, h1⟩ := hord hb30 h32' h21' hb3 hb2 hb1
          exact ⟨t, ha, h1, h2, h3⟩
  intro x y z hx0 hxy hyz hx5 hy5 hz5
  -- First try collapsing any matching pair `(u, v)` whose difference or sum does not divide `a`
  by_cases hxy_eq : x % 5 = y % 5 ∧ ¬ (y - x) ∣ a
  · exact hpair_diff hx5 hz5 hxy hxy_eq.1 hxy_eq.2
  by_cases hxz_eq : x % 5 = z % 5 ∧ ¬ (z - x) ∣ a
  · obtain ⟨t, ha, h1, h3, h2⟩ := hpair_diff hx5 hy5 (lt_trans hxy hyz) hxz_eq.1 hxz_eq.2
    exact ⟨t, ha, h1, h2, h3⟩
  by_cases hyz_eq : y % 5 = z % 5 ∧ ¬ (z - y) ∣ a
  · obtain ⟨t, ha, h2, h3, h1⟩ := hpair_diff hy5 hx5 hyz hyz_eq.1 hyz_eq.2
    exact ⟨t, ha, h1, h2, h3⟩
  by_cases hxy_sum : (x + y) % 5 = 0 ∧ ¬ (x + y) ∣ a
  · exact hpair_sum hx5 hz5 hxy_sum.1 hxy_sum.2 (by omega)
  by_cases hxz_sum : (x + z) % 5 = 0 ∧ ¬ (x + z) ∣ a
  · obtain ⟨t, ha, h1, h3, h2⟩ := hpair_sum hx5 hy5 hxz_sum.1 hxz_sum.2 (by omega)
    exact ⟨t, ha, h1, h2, h3⟩
  by_cases hyz_sum : (y + z) % 5 = 0 ∧ ¬ (y + z) ∣ a
  · obtain ⟨t, ha, h2, h3, h1⟩ := hpair_sum hy5 hx5 hyz_sum.1 hyz_sum.2 (by omega)
    exact ⟨t, ha, h1, h2, h3⟩
  -- Now EVERY matching pair divides `a`, hence is `≤ a`! Use `t₀ = 1 / (5a)`.
  let t₀ : ℝ := 1 / (5 * (a : ℝ))
  have ha_good : ∀ r : Fin 5, (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
    intro r
    obtain ⟨k, hk⟩ := ha5
    have hEq : (a : ℝ) * (t₀ + (r.1 : ℝ) / 5) = (1 : ℝ) / 5 + ((k * r.1 : ℕ) : ℝ) := by
      have haR : (a : ℝ) = 5 * (k : ℝ) := by exact_mod_cast hk
      have haNe : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0)
      dsimp only [t₀]
      rw [mul_add, mul_one_div, show (a : ℝ) / (5 * (a : ℝ)) = 1 / 5 by field_simp, haR]
      push_cast; ring
    rw [hEq, distToInt_add_natCast]
    exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
  have hfl_zero : ∀ {q : ℕ}, q < a → ⌊5 * (q : ℝ) * t₀⌋ = 0 := by
    intro q hqa
    have h5q : 5 * (q : ℝ) * t₀ = (q : ℝ) / (a : ℝ) := by
      dsimp only [t₀]; have : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0); field_simp
    rw [h5q]
    refine Int.floor_eq_iff.mpr ⟨by simp; positivity, ?_⟩
    simp only [Int.cast_zero, zero_add]
    exact (div_lt_one (Nat.cast_pos.mpr ha0)).mpr (Nat.cast_lt.mpr hqa)
  have hsum_mod5_zero : ∀ {u v : ℕ} (r : Fin 5), (u + v) % 5 = 0 →
      ((u : ℤ) * (r.1 : ℤ) + (v : ℤ) * (r.1 : ℤ)) % 5 = 0 := by
    intro u v r hsum
    have h1 : (u : ℤ) * (r.1 : ℤ) + (v : ℤ) * (r.1 : ℤ) = ((u + v : ℕ) : ℤ) * (r.1 : ℤ) := by
      push_cast; ring
    rw [h1, int_nat_mul_emod5, hsum]
    simp
  -- Helper: if `u, v, w < a` and all three lie in the same `{±c}` pair, `t₀ = 1/(5a)` works
  have hsmall_all : ∀ {u v w : ℕ}, u < a → v < a → w < a →
      ¬ 5 ∣ u → (v % 5 = u % 5 ∨ (v + u) % 5 = 0) → (w % 5 = u % 5 ∨ (w + u) % 5 = 0) →
      ∃ r : Fin 5,
        (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((u : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((v : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((w : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
    intro u v w hua hva hwa hu5 hvu hwu
    obtain ⟨r, hr⟩ := exists_fin5_mul_add_emod hu5 0 2 (by norm_num) (by norm_num)
    rw [add_zero] at hr
    have hchk : ∀ {q : ℕ}, q < a → (q % 5 = u % 5 ∨ (q + u) % 5 = 0) →
        (1 : ℝ) / 5 ≤ distToInt ((q : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
      intro q hqa hqu
      by_contra hbad
      push Not at hbad
      have hres := mod5_bad_residue hbad
      rw [hfl_zero hqa, add_zero] at hres
      rcases hqu with heq | hsum
      · have hmod_q : ((q : ℤ) * (r.1 : ℤ)) % 5 = ((u : ℤ) * (r.1 : ℤ)) % 5 := by
          rw [int_nat_mul_emod5 q, int_nat_mul_emod5 u, heq]
        omega
      · have hsumZ := hsum_mod5_zero r hsum
        omega
    exact ⟨r, ha_good r, hchk hua (Or.inl rfl), hchk hva hvu, hchk hwa hwu⟩
  -- Helper: two congruent `u < v` (`u % 5 = v % 5`, `v - u ≤ a`) and third `w` in the other pair
  have htwo_eq_one_other : ∀ {u v w : ℕ},
      u < v → u % 5 = v % 5 → v - u ≤ a →
      ¬ 5 ∣ u → ¬ 5 ∣ w → w % 5 ≠ u % 5 → (w + u) % 5 ≠ 0 →
      ∃ r : Fin 5,
        (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((u : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((v : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((w : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
    intro u v w huv hmod hdiff hu5 hw5 hw1 hw2
    set p : ℤ := ⌊(u : ℝ) / (a : ℝ)⌋
    obtain ⟨r₁, hr₁⟩ := exists_fin5_mul_add_emod hu5 p 1 (by norm_num) (by norm_num)
    obtain ⟨r₂, hr₂⟩ := exists_fin5_mul_add_emod hu5 p 2 (by norm_num) (by norm_num)
    have hstep : ((u : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 = 1 := by
      have : (u : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ)) =
          ((u : ℤ) * (r₂.1 : ℤ) + p) - ((u : ℤ) * (r₁.1 : ℤ) + p) := by ring
      rw [this]
      omega
    have hg1 := good_pair_congr_mod5 ha0 (le_of_lt huv) hmod hdiff (Or.inl hr₁)
    have hg2 := good_pair_congr_mod5 ha0 (le_of_lt huv) hmod hdiff (Or.inr hr₂)
    rcases triangle_other_pair_mod5 hu5 hw5 hw1 hw2 hstep t₀ with hgood1 | hgood2
    · exact ⟨r₁, ha_good r₁, hg1.1, hg1.2, hgood1⟩
    · exact ⟨r₂, ha_good r₂, hg2.1, hg2.2, hgood2⟩
  -- Helper: two opposite `u, v` (`(u + v) % 5 = 0`, `u + v ≤ a`) and third `w` in the other pair
  have htwo_opp_one_other : ∀ {u v w : ℕ},
      0 < u → 0 < v → (u + v) % 5 = 0 → u + v ≤ a →
      ¬ 5 ∣ u → ¬ 5 ∣ w → w % 5 ≠ u % 5 → (w + u) % 5 ≠ 0 →
      ∃ r : Fin 5,
        (1 : ℝ) / 5 ≤ distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((u : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((v : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((w : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
    intro u v w hu0 hv0 hsum huv_le hu5 hw5 hw1 hw2
    obtain ⟨r₁, hr₁⟩ := exists_fin5_mul_add_emod hu5 0 2 (by norm_num) (by norm_num)
    obtain ⟨r₂, hr₂⟩ := exists_fin5_mul_add_emod hu5 0 3 (by norm_num) (by norm_num)
    rw [add_zero] at hr₁ hr₂
    have hstep : ((u : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) % 5 = 1 := by
      have : (u : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ)) =
          (u : ℤ) * (r₂.1 : ℤ) - (u : ℤ) * (r₁.1 : ℤ) := by ring
      rw [this]; omega
    have hchk : ∀ {r : Fin 5},
        (((u : ℤ) * (r.1 : ℤ)) % 5 = 2 ∨ ((u : ℤ) * (r.1 : ℤ)) % 5 = 3) →
        (1 : ℝ) / 5 ≤ distToInt ((u : ℝ) * (t₀ + (r.1 : ℝ) / 5)) ∧
        (1 : ℝ) / 5 ≤ distToInt ((v : ℝ) * (t₀ + (r.1 : ℝ) / 5)) := by
      intro r hr
      have hua : u < a := by omega
      have hva : v < a := by omega
      constructor
      · by_contra hbad
        push Not at hbad
        have hres := mod5_bad_residue hbad
        rw [hfl_zero hua, add_zero] at hres
        omega
      · by_contra hbad
        push Not at hbad
        have hres := mod5_bad_residue hbad
        rw [hfl_zero hva, add_zero] at hres
        have hsumZ := hsum_mod5_zero r hsum
        omega
    have hg1 := hchk (Or.inl hr₁)
    have hg2 := hchk (Or.inr hr₂)
    rcases triangle_other_pair_mod5 hu5 hw5 hw1 hw2 hstep t₀ with hgood1 | hgood2
    · exact ⟨r₁, ha_good r₁, hg1.1, hg1.2, hgood1⟩
    · exact ⟨r₂, ha_good r₂, hg2.1, hg2.2, hgood2⟩
  -- Extract divisibility → `≤ a` for every matching pair
  have hle_xy_eq : x % 5 = y % 5 → y - x ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hxy_eq ⟨h, hn⟩)
  have hle_xz_eq : x % 5 = z % 5 → z - x ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hxz_eq ⟨h, hn⟩)
  have hle_yz_eq : y % 5 = z % 5 → z - y ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hyz_eq ⟨h, hn⟩)
  have hle_xy_sum : (x + y) % 5 = 0 → x + y ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hxy_sum ⟨h, hn⟩)
  have hle_xz_sum : (x + z) % 5 = 0 → x + z ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hxz_sum ⟨h, hn⟩)
  have hle_yz_sum : (y + z) % 5 = 0 → y + z ≤ a := fun h =>
    Nat.le_of_dvd ha0 (by by_contra hn; exact hyz_sum ⟨h, hn⟩)
  -- Case A: `x % 5 = y % 5 ∧ y % 5 = z % 5`
  by_cases hA : x % 5 = y % 5 ∧ y % 5 = z % 5
  · have hxz_m : x % 5 = z % 5 := hA.1.trans hA.2
    have hzx_le : z - x ≤ a := hle_xz_eq hxz_m
    have hyx_le : y - x ≤ a := by omega
    set p : ℤ := ⌊(x : ℝ) / (a : ℝ)⌋
    obtain ⟨r, hr⟩ := exists_fin5_mul_add_emod hx5 p 1 (by norm_num) (by norm_num)
    have hg_xy := good_pair_congr_mod5 ha0 (le_of_lt hxy) hA.1 hyx_le (Or.inl hr)
    have hg_xz := good_pair_congr_mod5 ha0 (le_of_lt (lt_trans hxy hyz)) hxz_m hzx_le (Or.inl hr)
    exact ⟨t₀ + (r.1 : ℝ) / 5, ha_good r, hg_xy.1, hg_xy.2, hg_xz.2⟩
  -- Case B: `x % 5 = y % 5`
  by_cases hB : x % 5 = y % 5
  · have hzx_ne : z % 5 ≠ x % 5 := fun h => hA ⟨hB, hB.symm.trans h.symm⟩
    by_cases hB_opp : (z + x) % 5 = 0
    · have hxz_s : (x + z) % 5 = 0 := by omega
      have hyz_s : (y + z) % 5 = 0 := by omega
      have h1 : x + z ≤ a := hle_xz_sum hxz_s
      have h2 : y + z ≤ a := hle_yz_sum hyz_s
      obtain ⟨r, ha_g, hx_g, hy_g, hz_g⟩ :=
        hsmall_all (u := x) (v := y) (w := z) (by omega) (by omega) (by omega) hx5
          (Or.inl hB.symm) (Or.inr hB_opp)
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
    · obtain ⟨r, ha_g, hx_g, hy_g, hz_g⟩ :=
        htwo_eq_one_other hxy hB (hle_xy_eq hB) hx5 hz5 hzx_ne hB_opp
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
  -- Case C: `x % 5 = z % 5`
  by_cases hC : x % 5 = z % 5
  · have hyx_ne : y % 5 ≠ x % 5 := fun h => hB h.symm
    by_cases hC_opp : (y + x) % 5 = 0
    · have hxy_s : (x + y) % 5 = 0 := by omega
      have hyz_s : (y + z) % 5 = 0 := by omega
      have h1 : x + y ≤ a := hle_xy_sum hxy_s
      have h2 : y + z ≤ a := hle_yz_sum hyz_s
      obtain ⟨r, ha_g, hx_g, hy_g, hz_g⟩ :=
        hsmall_all (u := x) (v := y) (w := z) (by omega) (by omega) (by omega) hx5
          (Or.inr hC_opp) (Or.inl hC.symm)
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
    · obtain ⟨r, ha_g, hx_g, hz_g, hy_g⟩ :=
        htwo_eq_one_other (lt_trans hxy hyz) hC (hle_xz_eq hC) hx5 hy5 hyx_ne hC_opp
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
  -- Case D: `y % 5 = z % 5`
  by_cases hD : y % 5 = z % 5
  · by_cases hD_opp : (x + y) % 5 = 0
    · have hxz_s : (x + z) % 5 = 0 := by omega
      have h1 : x + y ≤ a := hle_xy_sum hD_opp
      have h2 : x + z ≤ a := hle_xz_sum hxz_s
      obtain ⟨r, ha_g, hy_g, hz_g, hx_g⟩ :=
        hsmall_all (u := y) (v := z) (w := x) (by omega) (by omega) (by omega) hy5
          (Or.inl hD.symm) (Or.inr hD_opp)
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
    · obtain ⟨r, ha_g, hy_g, hz_g, hx_g⟩ :=
        htwo_eq_one_other hyz hD (hle_yz_eq hD) hy5 hx5 hB hD_opp
      exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
  -- Case E: `x, y, z` are pairwise distinct mod 5 in `{1, 2, 3, 4}`
  have hxne : x % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hx5
  have hyne : y % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hy5
  have hzne : z % 5 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hz5
  have hx_c : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hy_c : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  have hz_c : z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  have hE : (x + y) % 5 = 0 ∨ (x + z) % 5 = 0 ∨ (y + z) % 5 = 0 := by
    rcases hx_c with h1 | h1 | h1 | h1 <;>
    rcases hy_c with h2 | h2 | h2 | h2 <;>
    rcases hz_c with h3 | h3 | h3 | h3 <;> omega
  rcases hE with hxy_s | hxz_s | hyz_s
  · obtain ⟨r, ha_g, hx_g, hy_g, hz_g⟩ :=
      htwo_opp_one_other hx0 (by omega) hxy_s (hle_xy_sum hxy_s) hx5 hz5 (Ne.symm hC) (by omega)
    exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
  · obtain ⟨r, ha_g, hx_g, hz_g, hy_g⟩ :=
      htwo_opp_one_other hx0 (by omega) hxz_s (hle_xz_sum hxz_s) hx5 hy5 (Ne.symm hB) (by omega)
    exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩
  · obtain ⟨r, ha_g, hy_g, hz_g, hx_g⟩ :=
      htwo_opp_one_other (by omega) (by omega) hyz_s (hle_yz_sum hyz_s) hy5 hx5 hB (by omega)
    exact ⟨t₀ + (r.1 : ℝ) / 5, ha_g, hx_g, hy_g, hz_g⟩

/-- **Lonely Runner Conjecture for `k = 5` runners (positive integer speeds, gap `1/5`).** -/
theorem lonelyRunnerPosInt_four : LonelyRunnerPosInt 4 ((1 : ℝ) / ((4 : ℕ) + 1)) := by
  classical
  have hmain : ∀ (S : ℕ) (v : Fin 4 → ℕ),
      (∑ i : Fin 4, v i) = S → Function.Injective v → (∀ i, 0 < v i) →
      ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 4, (1 : ℝ) / 5 ≤ distToInt ((v i : ℝ) * t) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro v hS hv_inj hv_pos
      -- If all four speeds are divisible by 5, divide by 5 and apply strong induction
      by_cases hall5 : ∀ i : Fin 4, 5 ∣ v i
      · let w : Fin 4 → ℕ := fun i => v i / 5
        have hvw : ∀ i : Fin 4, v i = 5 * w i := fun i => (Nat.mul_div_cancel' (hall5 i)).symm
        have hw_pos : ∀ i : Fin 4, 0 < w i := fun i => by
          have := hvw i; have := hv_pos i; omega
        have hw_inj : Function.Injective w := fun i j hij => hv_inj (by rw [hvw i, hvw j, hij])
        have hsum_lt : (∑ i : Fin 4, w i) < S := by
          rw [← hS]
          have hsum_eq : ∑ i : Fin 4, v i = 5 * ∑ i : Fin 4, w i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hvw i
          have hpos_sum : 0 < ∑ i : Fin 4, w i :=
            Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
          omega
        obtain ⟨t, ht, hdist⟩ := ih _ hsum_lt w rfl hw_inj hw_pos
        refine ⟨t / 5, by linarith, fun i => ?_⟩
        have hmul : (v i : ℝ) * (t / 5) = (w i : ℝ) * t := by
          have : (v i : ℝ) = 5 * (w i : ℝ) := by exact_mod_cast hvw i
          rw [this]; ring
        rw [hmul]
        exact hdist i
      -- Partition `Fin 4` into `A = {i | 5 ∣ v i}` and `B = {i | ¬ 5 ∣ v i}`
      let A : Finset (Fin 4) := Finset.univ.filter (fun i => 5 ∣ v i)
      let B : Finset (Fin 4) := Finset.univ.filter (fun i => ¬ 5 ∣ v i)
      have hAB_card : A.card + B.card = 4 := by
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro i hiA hiB
          exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
        have hunion : A ∪ B = Finset.univ := by
          ext i
          simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hB_pos : 1 ≤ B.card := by
        push Not at hall5
        obtain ⟨i, hi⟩ := hall5
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hA_le3 : A.card ≤ 3 := by omega
      -- Subcase `|A| = 0`: `t = 1 / 5` works immediately
      by_cases hA0 : A.card = 0
      · refine ⟨1 / 5, by norm_num, fun i => ?_⟩
        have hiB : ¬ 5 ∣ v i := by
          intro h5
          have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h5⟩
          have : 0 < A.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have hndvdZ : ¬ ((5 : ℤ) ∣ (v i : ℤ)) := fun h => hiB (Int.ofNat_dvd.mp h)
        rw [mul_one_div]
        simpa using distToInt_int_div_ge (a := (v i : ℤ)) (q := 5) (by norm_num) hndvdZ
      -- Subcase `|A| ≥ 2` (so `|B| ≤ 2`): solve `A` via `k = 3` or `k = 4`, then shift by `r / 5`
      by_cases hA2 : 2 ≤ A.card
      · have hB_le2 : B.card ≤ 2 := by omega
        let eA := A.equivFin
        let vA : Fin A.card → ℝ := fun j => (v (eA.symm j).1 : ℝ)
        have hvA_inj : Function.Injective vA := fun a b hab =>
          eA.symm.injective (Subtype.ext (hv_inj (Nat.cast_injective hab)))
        have hvA_pos : ∀ j : Fin A.card, 0 < vA j := fun j =>
          Nat.cast_pos.mpr (hv_pos (eA.symm j).1)
        have hA_sol : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ j : Fin A.card, (1 : ℝ) / 4 ≤ distToInt (vA j * t₀) := by
          have hcases : A.card = 2 ∨ A.card = 3 := by omega
          rcases hcases with h2 | h3
          · let vA2 : Fin 2 → ℝ := fun j => vA (j.cast h2.symm)
            have hinj2 : Function.Injective vA2 := fun a b hab =>
              Fin.ext (by simpa using congrArg Fin.val (hvA_inj hab))
            have hpos2 : ∀ j : Fin 2, 0 < vA2 j := fun j => hvA_pos _
            obtain ⟨t₀, ht₀, hd⟩ := lonelyRunnerPosReal_two vA2 hinj2 hpos2
            refine ⟨t₀, ht₀, fun j => ?_⟩
            have hdj := hd (j.cast h2)
            have hcast : vA2 (j.cast h2) = vA j := by
              dsimp only [vA2]; congr 1
            rw [hcast] at hdj
            norm_num at hdj
            linarith
          · let vA3 : Fin 3 → ℝ := fun j => vA (j.cast h3.symm)
            have hinj3 : Function.Injective vA3 := fun a b hab =>
              Fin.ext (by simpa using congrArg Fin.val (hvA_inj hab))
            have hpos3 : ∀ j : Fin 3, 0 < vA3 j := fun j => hvA_pos _
            obtain ⟨t₀, ht₀, hd⟩ := lonelyRunnerPosReal_three vA3 hinj3 hpos3
            refine ⟨t₀, ht₀, fun j => ?_⟩
            have hdj := hd (j.cast h3)
            have hcast : vA3 (j.cast h3) = vA j := by
              dsimp only [vA3]; congr 1
            rw [hcast] at hdj
            norm_num at hdj
            linarith
        obtain ⟨t₀, ht₀, hA_dist⟩ := hA_sol
        let badAll : Finset (Fin 5) := B.biUnion (fun i => badMod5 (v i) t₀)
        have hbad_lt : badAll.card < (Finset.univ : Finset (Fin 5)).card := by
          have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
          have hle : badAll.card ≤ B.card * 2 := by
            calc badAll.card ≤ ∑ i ∈ B, (badMod5 (v i) t₀).card := Finset.card_biUnion_le
              _ ≤ ∑ _i ∈ B, 2 := Finset.sum_le_sum fun i hi =>
                  card_badMod5_le_two (Finset.mem_filter.mp hi).2 t₀
              _ = B.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          omega
        obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
        refine ⟨t₀ + (r.1 : ℝ) / 5, by positivity, fun i => ?_⟩
        by_cases hi5 : 5 ∣ v i
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi5⟩
          obtain ⟨k, hk⟩ := hi5
          have hshift : (v i : ℝ) * (t₀ + (r.1 : ℝ) / 5) = (v i : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
            have : (v i : ℝ) = 5 * (k : ℝ) := by exact_mod_cast hk
            rw [this]; push_cast; ring
          rw [hshift, distToInt_add_natCast]
          let j : Fin A.card := eA ⟨i, hiA⟩
          have hvj : vA j = (v i : ℝ) := by simp only [vA, j, Equiv.symm_apply_apply]
          have hdj := hA_dist j
          rw [hvj] at hdj
          linarith
        · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi5⟩
          have hr_not_i : r ∉ badMod5 (v i) t₀ := fun h =>
            hr_not (Finset.mem_biUnion.mpr ⟨i, hiB, h⟩)
          simp only [badMod5, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not_i
          exact hr_not_i
      -- Subcase `|A| = 1, |B| = 3`: extract the unique `i₀ ∈ A` and apply `five_runners_one_div5`
      have hA1 : A.card = 1 := by omega
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA1
      have hi₀_mem : i₀ ∈ A := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      have hi₀_div : 5 ∣ v i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hnot5 : ∀ i : Fin 4, i ≠ i₀ → ¬ 5 ∣ v i := by
        intro i hne h5
        have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h5⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem
        exact hne hmem
      let j₀ : Fin 4 := i₀.succAbove 0
      let j₁ : Fin 4 := i₀.succAbove 1
      let j₂ : Fin 4 := i₀.succAbove 2
      have hj01 : v j₀ ≠ v j₁ := fun h => by
        have := i₀.succAbove_right_injective (hv_inj h); exact absurd this (by decide)
      have hj02 : v j₀ ≠ v j₂ := fun h => by
        have := i₀.succAbove_right_injective (hv_inj h); exact absurd this (by decide)
      have hj12 : v j₁ ≠ v j₂ := fun h => by
        have := i₀.succAbove_right_injective (hv_inj h); exact absurd this (by decide)
      obtain ⟨t, ht0, ht1, ht2, ht3⟩ := five_runners_one_div5
        (hv_pos i₀) hi₀_div (hv_pos j₀) (hv_pos j₁) (hv_pos j₂)
        (hnot5 j₀ (i₀.succAbove_ne 0)) (hnot5 j₁ (i₀.succAbove_ne 1)) (hnot5 j₂ (i₀.succAbove_ne 2))
        hj01 hj02 hj12
      refine exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by norm_num) ⟨t, fun i => ?_⟩
      by_cases hi : i = i₀
      · rw [hi]; exact ht0
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        fin_cases k
        · exact ht1
        · exact ht2
        · exact ht3
  intro v hv_inj hv_pos
  obtain ⟨t, ht, hdist⟩ := hmain _ v rfl hv_inj hv_pos
  refine ⟨t, ht, fun i => ?_⟩
  have h5 : (1 : ℝ) / (((4 : ℕ) : ℝ) + 1) = (1 : ℝ) / 5 := by norm_num
  rw [h5]
  exact hdist i

/-- **Lonely Runner Conjecture for `k = 5` runners (arbitrary real speeds):**
proved by combining `lonelyRunnerPosInt_four` with the Bohman–Holzman–Kleitman
real-to-integer reduction (`lonelyRunnerConjecture_of_posInt`). -/
theorem lonelyRunnerConjecture_five : LonelyRunnerConjecture 5 := by
  apply lonelyRunnerConjecture_of_posInt 4
  intro m hm
  have hcast_inj : ∀ {n : ℕ} {v : Fin n → ℕ}, Function.Injective v →
      Function.Injective (fun i => (v i : ℝ)) := fun hv _ _ h => hv (Nat.cast_injective h)
  have hcast_pos : ∀ {n : ℕ} {v : Fin n → ℕ}, (∀ i, 0 < v i) →
      ∀ i, 0 < (v i : ℝ) := fun hv i => Nat.cast_pos.mpr (hv i)
  match m with
  | 0 => exact fun v hv hp => lonelyRunnerPosReal_zero _ (hcast_inj hv) (hcast_pos hp)
  | 1 => exact fun v hv hp => lonelyRunnerPosReal_one _ (hcast_inj hv) (hcast_pos hp)
  | 2 => exact fun v hv hp => lonelyRunnerPosReal_two _ (hcast_inj hv) (hcast_pos hp)
  | 3 => exact fun v hv hp => lonelyRunnerPosReal_three _ (hcast_inj hv) (hcast_pos hp)
  | 4 => exact lonelyRunnerPosInt_four

/-- **Summary Theorem:** The Lonely Runner Conjecture holds for all `k ≤ 5` runners
with arbitrary distinct real speeds. -/
theorem lonelyRunnerConjecture_le_five {k : ℕ} (hk : k ≤ 5) : LonelyRunnerConjecture k := by
  match k with
  | 0 => exact lonelyRunnerConjecture_zero
  | 1 => exact lonelyRunnerConjecture_one
  | 2 => exact lonelyRunnerConjecture_two
  | 3 => exact lonelyRunnerConjecture_three
  | 4 => exact lonelyRunnerConjecture_four
  | 5 => exact lonelyRunnerConjecture_five

end FiveRunners

end LonelyRunner
