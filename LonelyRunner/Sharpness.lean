module

public import LonelyRunner.Basic
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-!
# Sharpness of the `1 / k` Threshold (Dirichlet's Pigeonhole Principle)

This file proves that the conjectured loneliness threshold `1 / k` is **sharp** for every `k ≥ 2`:
* For speeds `0, 1, ..., k - 1`, at *every* time `t : ℝ`, some runner `j ≠ 0` is at distance
  at most `1 / k` from runner `0` (`dirichlet_pigeonhole_speeds` and `sharpness_upper_bound`).
* Conversely, at time `t = 1 / k`, *every* runner is at distance at least `1 / k` from all others
  (`sharpness_achievable`).
* Therefore, no universal threshold `δ > 1 / k` can hold for `k` runners
  (`not_lonelyRunnerGap_of_gt_inv`).
-/

namespace LonelyRunner

/-- **Dirichlet's Pigeonhole Principle for `1, 2, ..., n`:**
for every `n ≥ 1` and every `t : ℝ`, there exists `m ∈ {1, ..., n}` with
`distToInt (m * t) ≤ 1 / (n + 1)`. -/
theorem dirichlet_pigeonhole_speeds {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ distToInt ((m : ℝ) * t) ≤ (1 : ℝ) / (n + 1) := by
  by_contra h
  push Not at h
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let x : Fin n → ℝ := fun i => Int.fract (((i.1 + 1 : ℕ) : ℝ) * t)
  have hx_bounds : ∀ i : Fin n, 1 < ((n : ℝ) + 1) * x i ∧ ((n : ℝ) + 1) * x i < (n : ℝ) := by
    intro i
    have hi := h (i.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.2)
    rw [lt_distToInt_iff_fract] at hi
    constructor
    · have h1 : (1 : ℝ) / ((n : ℝ) + 1) < x i := hi.1
      have := (div_lt_iff₀ hn1pos).mp h1
      linarith
    · have h2 : x i < 1 - (1 : ℝ) / ((n : ℝ) + 1) := hi.2
      have hsub : 1 - (1 : ℝ) / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp; ring
      rw [hsub] at h2
      have := (lt_div_iff₀ hn1pos).mp h2
      linarith
  have hfloor_ge1 : ∀ i : Fin n, 1 ≤ Nat.floor (((n : ℝ) + 1) * x i) := fun i =>
    Nat.le_floor (by simp only [Nat.cast_one]; linarith [(hx_bounds i).1])
  let bucket : Fin n → Fin (n - 1) := fun i =>
    ⟨Nat.floor (((n : ℝ) + 1) * x i) - 1, by
      have ⟨hlo, hhi⟩ := hx_bounds i
      have hge1 := hfloor_ge1 i
      have hlt : Nat.floor (((n : ℝ) + 1) * x i) < n :=
        (Nat.floor_lt (by linarith)).mpr hhi
      omega⟩
  have hcard : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hfl_eq : Nat.floor (((n : ℝ) + 1) * x a) = Nat.floor (((n : ℝ) + 1) * x b) := by
    have hval := congrArg Fin.val hbuck
    dsimp only [bucket] at hval
    have ha1 := hfloor_ge1 a
    have hb1 := hfloor_ge1 b
    omega
  have hdiff_lt : |x b - x a| < (1 : ℝ) / ((n : ℝ) + 1) := by
    set c : ℕ := Nat.floor (((n : ℝ) + 1) * x a)
    have ha_lo : (c : ℝ) ≤ ((n : ℝ) + 1) * x a :=
      Nat.floor_le (by linarith [(hx_bounds a).1])
    have ha_hi : ((n : ℝ) + 1) * x a < (c : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb_lo : (c : ℝ) ≤ ((n : ℝ) + 1) * x b := by
      rw [hfl_eq]; exact Nat.floor_le (by linarith [(hx_bounds b).1])
    have hb_hi : ((n : ℝ) + 1) * x b < (c : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have habs : |((n : ℝ) + 1) * (x b - x a)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hn1pos] at habs
    exact (lt_div_iff₀ hn1pos).mpr (by linarith)
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let d : ℕ := b.1 - a.1
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by omega
    have hcast : (d : ℝ) * t = ((b.1 + 1 : ℕ) : ℝ) * t - ((a.1 + 1 : ℕ) : ℝ) * t := by
      have : (d : ℝ) = ((b.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ) := by
        have hnat : d + (a.1 + 1) = b.1 + 1 := by omega
        have hR : (d : ℝ) + ((a.1 + 1 : ℕ) : ℝ) = ((b.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [this, sub_mul]
    have hle : distToInt ((d : ℝ) * t) ≤ |x b - x a| := by
      rw [hcast, ← distToInt_fract_sub_fract]
      exact distToInt_le_abs _
    have hgt := h d hd1 hdn
    linarith
  · let d : ℕ := a.1 - b.1
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by omega
    have hcast : (d : ℝ) * t = ((a.1 + 1 : ℕ) : ℝ) * t - ((b.1 + 1 : ℕ) : ℝ) * t := by
      have : (d : ℝ) = ((a.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ) := by
        have hnat : d + (b.1 + 1) = a.1 + 1 := by omega
        have hR : (d : ℝ) + ((b.1 + 1 : ℕ) : ℝ) = ((a.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [this, sub_mul]
    have hle : distToInt ((d : ℝ) * t) ≤ |x b - x a| := by
      rw [hcast, ← distToInt_fract_sub_fract, ← distToInt_neg, neg_sub]
      exact distToInt_le_abs _
    have hgt := h d hd1 hdn
    linarith

/-- For the canonical `k`-runner speed vector `v i = i` (`0, 1, ..., k - 1`), at *every* time `t`,
runner `0` has distance at most `1 / k` to some other runner. -/
theorem sharpness_upper_bound {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ∃ j : Fin k, j ≠ ⟨0, by omega⟩ ∧
      distToInt (((0 : ℝ) - (j.1 : ℝ)) * t) ≤ (1 : ℝ) / k := by
  obtain ⟨m, hm1, hmn, hle⟩ := dirichlet_pigeonhole_speeds (n := k - 1) (by omega) t
  have hmk : m < k := by omega
  refine ⟨⟨m, hmk⟩, ?_, ?_⟩
  · intro heq
    have hval : m = 0 := congrArg Fin.val heq
    omega
  · have hkEq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    rw [hkEq] at hle
    simpa [distToInt_neg] using hle

/-- Achievability on the canonical speeds `0, 1, ..., k - 1`: at time `t = 1 / k`, *every* runner
is at distance at least `1 / k` from every other runner. -/
theorem sharpness_achievable {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ∀ j : Fin k, j ≠ i →
      (1 : ℝ) / k ≤ distToInt (((i.1 : ℝ) - (j.1 : ℝ)) * ((1 : ℝ) / k)) := by
  intro j hji
  have hne : (i.1 : ℤ) - (j.1 : ℤ) ≠ 0 := by
    intro h
    apply hji
    exact Fin.ext (by omega)
  have hndvd : ¬ ((k : ℤ) ∣ (i.1 : ℤ) - (j.1 : ℤ)) := by
    rintro ⟨c, hc⟩
    have habs : |(i.1 : ℤ) - (j.1 : ℤ)| < (k : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      exact hne hc
    have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
    have hmul : (k : ℤ) ≤ |(k : ℤ) * c| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)]
      nlinarith
    rw [← hc] at hmul
    omega
  have hdiv := distToInt_int_div_ge (a := (i.1 : ℤ) - (j.1 : ℤ)) (q := k) hk hndvd
  have hEq : (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (k : ℝ) =
      ((i.1 : ℝ) - (j.1 : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
    push_cast
    ring
  rw [← hEq]
  exact hdiv

/-- No universal threshold `δ > 1 / (n + 1)` can hold for `n ≥ 1` moving runners. -/
theorem not_lonelyRunnerGap_of_gt_inv {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : (1 : ℝ) / (n + 1) < δ) : ¬ LonelyRunnerGap n δ := by
  intro H
  let v : Fin n → ℝ := fun i => ((i.1 + 1 : ℕ) : ℝ)
  have hv_inj : Function.Injective v := by
    intro a b hab
    dsimp only [v] at hab
    have hnat : a.1 + 1 = b.1 + 1 := by exact_mod_cast hab
    exact Fin.ext (by omega)
  have hv_nz : ∀ i, v i ≠ 0 := fun i => by positivity
  obtain ⟨t, _, hd⟩ := H v hv_inj hv_nz
  obtain ⟨m, hm1, hmn, hle⟩ := dirichlet_pigeonhole_speeds hn t
  let i : Fin n := ⟨m - 1, by omega⟩
  have hvi : v i = (m : ℝ) := by
    dsimp only [v, i]
    have : m - 1 + 1 = m := by omega
    exact_mod_cast this
  have hdi := hd i
  rw [hvi] at hdi
  linarith

end LonelyRunner
