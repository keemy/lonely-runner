module

public import LonelyRunner.Basic
public import LonelyRunner.Reductions
public import LonelyRunner.SmallCases
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 6` Runners (`n = 5` Moving Runners, Gap `1/6`)

This file proves the **full real-speed** Lonely Runner Conjecture for `k = 6` runners:
* `lonelyRunnerPosInt_five`: elementary proof for 5 distinct positive integer speeds with gap `1/6`.
  After reducing to `gcd = 1`, counting multiples of `3` (`|A₃|`) and `6` (`|A₆|`) reduces to:
  - `|A₃| = 0`: `t = 1 / 3` works immediately.
  - `|A₃| ∈ {3, 4}`: solve `A₃` via `k = 4` or `k = 5` and shift by `r / 3`.
  - `|A₃| = 2` (`six_runners_two_div3`): combines the lacunary lemma (`exists_lonely_of_lacunary`),
    small-time shift elimination on `(0, 1 / (6 * b₂)]`, and bad-density counting at
    `(2m + 1) / (6 * bᵢ)`.
  - `|A₃| = 1`: `|A₆| ≥ 1` gives `6 ∣ a`, and `|A₂| ≤ 3` (via `k = 5` plus a `1/2` shift) limits
    the number of even speeds among the four remaining runners to `2`, `1`, or `0`:
    * 2 even, 2 odd (`six_runners_one_div6_two_even`): signed mod-6 arc/collapse shifts.
    * 1 even, 3 odd (`six_runners_one_div6_one_even`): signed mod-6 arc/collapse shifts plus
      the doubling bound `‖y‖ > 1/3 → ‖2y‖ < 1/3`.
    * 0 even, 4 odd (`six_runners_one_div6_zero_even`): signed mod-6 arc/collapse shifts plus
      the triple-gap theorem (a triple of cyclic gaps in `(1/6, 1/2)` cannot persist under `m ↦ 3m`).
* `lonelyRunnerConjecture_six`: full real-speed `LonelyRunnerConjecture 6`, obtained by lifting
  `lonelyRunnerPosInt_five` via the Bohman–Holzman–Kleitman real-to-integer reduction
  (`lonelyRunnerConjecture_of_posInt`).
* `lonelyRunnerConjecture_le_six`: unified theorem `∀ k ≤ 6, LonelyRunnerConjecture k`.
-/

namespace LonelyRunner

open scoped BigOperators

section SixRunners

/-! ### Helper Lemmas on `distToInt`, Bezout Shifts, and `Fin 3` / `Fin 6` Bad Sets -/

/-- Shifting by `1/2` reflects `distToInt` across `1/4`: `‖x + 1/2‖ = 1/2 - ‖x‖`. -/
private theorem distToInt_add_half (x : ℝ) : distToInt (x + 1 / 2) = 1 / 2 - distToInt x := by
  have h1 : x + 1 / 2 = (Int.fract x + 1 / 2) + (⌊x⌋ : ℝ) := by
    simp only [Int.fract]; ring
  rw [h1, distToInt_add_intCast]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h : Int.fract x ≤ 1 / 2
  · have hd : distToInt x = Int.fract x := by
      unfold distToInt; exact min_eq_left (by linarith)
    rw [hd, distToInt_of_mem_Icc (by linarith) (by linarith)]
    rw [min_eq_right (by linarith)]
    ring
  · have hd : distToInt x = 1 - Int.fract x := by
      unfold distToInt; exact min_eq_right (by linarith)
    have hshift : Int.fract x + 1 / 2 = (Int.fract x - 1 / 2) + ((1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hd, hshift, distToInt_add_intCast, distToInt_of_mem_Icc (by linarith) (by linarith)]
    rw [min_eq_left (by linarith)]
    ring

/-- If `‖y‖ > 1/3`, then `‖2 * y‖ < 1/3`. -/
private theorem double_distToInt_lt_third {y : ℝ} (hy : (1 : ℝ) / 3 < distToInt y) :
    distToInt (2 * y) < 1 / 3 := by
  have hf : (1 : ℝ) / 3 < Int.fract y ∧ Int.fract y < 2 / 3 := by
    have h := lt_distToInt_iff_fract.mp hy
    exact ⟨h.1, by linarith [h.2]⟩
  have h2y : 2 * y = (2 * Int.fract y - 1) + ((2 * ⌊y⌋ + 1 : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  rw [h2y, distToInt_add_intCast]
  exact lt_of_le_of_lt (distToInt_le_abs _) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Bezout specialization: for any `a, s : ℕ` with `s > 0`, letting `g = Nat.gcd a s` and
`q = s / g`, for any `k : ℕ` there exists `m : ℤ` such that for all `c : ℤ`,
`distToInt (a * (c * m / s)) = distToInt (c * k / q)`. -/
private theorem exists_bezout_mul_div (a : ℕ) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    ∃ m : ℤ, ∀ c : ℤ,
      distToInt ((a : ℝ) * (((c * m : ℤ) : ℝ) / (s : ℝ))) =
        distToInt (((c * (k : ℤ) : ℤ) : ℝ) / ((s / Nat.gcd a s : ℕ) : ℝ)) := by
  let g : ℕ := Nat.gcd a s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hs
  let a' : ℕ := a / g
  let q : ℕ := s / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a s)).symm
  have hs_eq : s = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right a s)) hg_pos
  have hcop : Nat.gcd a' q = 1 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hbez : (1 : ℤ) = (a' : ℤ) * Nat.gcdA a' q + (q : ℤ) * Nat.gcdB a' q := by
    have h := Nat.gcd_eq_gcd_ab a' q
    rw [hcop] at h
    exact_mod_cast h
  let m : ℤ := Nat.gcdA a' q * (k : ℤ)
  refine ⟨m, fun c => ?_⟩
  have hEq : (a : ℝ) * (((c * m : ℤ) : ℝ) / (s : ℝ)) =
      (((c * (k : ℤ) : ℤ) : ℝ) / (q : ℝ)) - ((c * Nat.gcdB a' q * (k : ℤ) : ℤ) : ℝ) := by
    have haR : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
    have hsR : (s : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hs_eq
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hbezR : (a' : ℝ) * (Nat.gcdA a' q : ℝ) = 1 - (q : ℝ) * (Nat.gcdB a' q : ℝ) := by
      have : (1 : ℝ) = (a' : ℝ) * (Nat.gcdA a' q : ℝ) + (q : ℝ) * (Nat.gcdB a' q : ℝ) := by
        exact_mod_cast hbez
      linarith
    rw [haR, hsR]
    dsimp only [m]
    push_cast
    field_simp
    calc (a' : ℝ) * (c : ℝ) * (Nat.gcdA a' q : ℝ) * (k : ℝ)
        = (c : ℝ) * (k : ℝ) * ((a' : ℝ) * (Nat.gcdA a' q : ℝ)) := by ring
      _ = (c : ℝ) * (k : ℝ) * (1 - (q : ℝ) * (Nat.gcdB a' q : ℝ)) := by rw [hbezR]
  rw [hEq, distToInt_sub_intCast]

/-- For any `x : ℝ`, there exists `r : Fin 6` such that `Int.fract (x + r / 6) ∈ [1/6, 2/6)`. -/
private theorem exists_fin6_fract_mem (x : ℝ) :
    ∃ r : Fin 6, (1 : ℝ) / 6 ≤ Int.fract (x + (r.1 : ℝ) / 6) ∧
      Int.fract (x + (r.1 : ℝ) / 6) < 2 / 6 := by
  let f : ℝ := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  let k : ℕ := Nat.floor (6 * f)
  have hk_lt : k < 6 := by
    have : (k : ℝ) < 6 := lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith)
    exact_mod_cast this
  have hk_le : (k : ℝ) ≤ 6 * f := Nat.floor_le (by positivity)
  have hk_hi : 6 * f < (k : ℝ) + 1 := Nat.lt_floor_add_one (6 * f)
  let rval : ℕ := (7 - k) % 6
  have hr_lt : rval < 6 := Nat.mod_lt _ (by norm_num)
  refine ⟨⟨rval, hr_lt⟩, ?_⟩
  have hsum : (k + rval = 1 ∨ k + rval = 7) := by
    dsimp only [rval]; omega
  rcases hsum with h1 | h7
  · have hEq : x + (rval : ℝ) / 6 = (f + (rval : ℝ) / 6) + (⌊x⌋ : ℝ) := by
      dsimp only [f]; simp only [Int.fract]; ring
    have hlo : (1 : ℝ) / 6 ≤ f + (rval : ℝ) / 6 := by
      have : (k : ℝ) + (rval : ℝ) = 1 := by exact_mod_cast h1
      linarith
    have hhi : f + (rval : ℝ) / 6 < 2 / 6 := by
      have : (k : ℝ) + (rval : ℝ) = 1 := by exact_mod_cast h1
      linarith
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hlo, hhi⟩
  · have hEq : x + (rval : ℝ) / 6 = (f + (rval : ℝ) / 6 - 1) + ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      dsimp only [f]; simp only [Int.fract]; push_cast; ring
    have hlo : (1 : ℝ) / 6 ≤ f + (rval : ℝ) / 6 - 1 := by
      have : (k : ℝ) + (rval : ℝ) = 7 := by exact_mod_cast h7
      linarith
    have hhi : f + (rval : ℝ) / 6 - 1 < 2 / 6 := by
      have : (k : ℝ) + (rval : ℝ) = 7 := by exact_mod_cast h7
      linarith
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hlo, hhi⟩

/-- Bad mod-3 shifts for a speed `b` at base time `t₀` with gap `1/6`. -/
private noncomputable def badMod3 (b : ℕ) (t₀ : ℝ) : Finset (Fin 3) :=
  Finset.univ.filter (fun r : Fin 3 => distToInt ((b : ℝ) * (t₀ + (r.1 : ℝ) / 3)) < 1 / 6)

/-- Any speed `b` not divisible by `3` eliminates at most `1` shift in `Fin 3`. -/
private theorem card_badMod3_le_one {b : ℕ} (hb : ¬ 3 ∣ b) (t₀ : ℝ) :
    (badMod3 b t₀).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  by_contra hne
  have h1 : distToInt ((b : ℝ) * (t₀ + (r₁.1 : ℝ) / 3)) < 1 / 6 := (Finset.mem_filter.mp hr₁).2
  have h2 : distToInt ((b : ℝ) * (t₀ + (r₂.1 : ℝ) / 3)) < 1 / 6 := (Finset.mem_filter.mp hr₂).2
  have hsub : (b : ℝ) * (t₀ + (r₁.1 : ℝ) / 3) - (b : ℝ) * (t₀ + (r₂.1 : ℝ) / 3) =
      (((b : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) : ℤ) : ℝ) / (3 : ℕ) := by
    push_cast; ring
  have hndvd : ¬ ((3 : ℤ) ∣ (b : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ))) := by
    intro h
    have hb3 : b % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hb
    have hrne : r₁.1 ≠ r₂.1 := fun heq => hne (Fin.ext heq)
    have hr1 : r₁.1 < 3 := r₁.2
    have hr2 : r₂.1 < 3 := r₂.2
    obtain ⟨k, hk⟩ := h
    have hmod : ((b : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ))) % 3 = 0 := by omega
    rw [Int.mul_emod] at hmod
    have hbm : (b : ℤ) % 3 = 1 ∨ (b : ℤ) % 3 = 2 := by omega
    have hrm : ((r₁.1 : ℤ) - (r₂.1 : ℤ)) % 3 = 1 ∨ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) % 3 = 2 := by omega
    rcases hbm with hb1 | hb2 <;> rcases hrm with hr'1 | hr'2 <;> simp_all
  have hge : (1 : ℝ) / 3 ≤ distToInt ((b : ℝ) * (t₀ + (r₁.1 : ℝ) / 3) -
      (b : ℝ) * (t₀ + (r₂.1 : ℝ) / 3)) := by
    rw [hsub]
    simpa using distToInt_int_div_ge (q := 3) (by norm_num) hndvd
  have htri := distToInt_sub_le ((b : ℝ) * (t₀ + (r₁.1 : ℝ) / 3)) ((b : ℝ) * (t₀ + (r₂.1 : ℝ) / 3))
  linarith

/-- At `t₀ = (2m + 1) / (6b)`, speed `b` is good for ALL three mod-3 shifts `t₀ + r / 3`. -/
private theorem distToInt_odd_sixth_mod3 {b : ℕ} (hb : 0 < b) (m : ℤ) (r : Fin 3) :
    (1 : ℝ) / 6 ≤ distToInt ((b : ℝ) * (((2 * m + 1 : ℤ) : ℝ) / (6 * (b : ℝ)) + (r.1 : ℝ) / 3)) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hEq : (b : ℝ) * (((2 * m + 1 : ℤ) : ℝ) / (6 * (b : ℝ)) + (r.1 : ℝ) / 3) =
      (((2 * m + 1 + 2 * (b : ℤ) * (r.1 : ℤ) : ℤ) : ℝ)) / (6 : ℕ) := by
    push_cast; field_simp; ring
  rw [hEq]
  have hndvd : ¬ ((6 : ℤ) ∣ (2 * m + 1 + 2 * (b : ℤ) * (r.1 : ℤ))) := by
    rintro ⟨k, hk⟩
    have hk' : 2 * m + 1 + 2 * ((b : ℤ) * (r.1 : ℤ)) = 6 * k := by linarith
    set t : ℤ := (b : ℤ) * (r.1 : ℤ)
    omega
  simpa using distToInt_int_div_ge (q := 6) (by norm_num) hndvd

/-- An even speed `e` with `3 ∤ e` eliminates at most ONE residue class modulo `3` among
`Fin 6` shifts `t₀ + r / 6`. -/
private theorem even_mod6_bad_mod3_eq {e : ℕ} (he2 : 2 ∣ e) (he3 : ¬ 3 ∣ e) {t₀ : ℝ}
    {r₁ r₂ : Fin 6}
    (h1 : distToInt ((e : ℝ) * (t₀ + (r₁.1 : ℝ) / 6)) < 1 / 6)
    (h2 : distToInt ((e : ℝ) * (t₀ + (r₂.1 : ℝ) / 6)) < 1 / 6) :
    r₁.1 % 3 = r₂.1 % 3 := by
  by_contra hne
  obtain ⟨e', rfl⟩ := he2
  have he'3 : ¬ 3 ∣ e' := fun ⟨c, hc⟩ => he3 ⟨2 * c, by omega⟩
  have hsub : ((2 * e' : ℕ) : ℝ) * (t₀ + (r₁.1 : ℝ) / 6) -
      ((2 * e' : ℕ) : ℝ) * (t₀ + (r₂.1 : ℝ) / 6) =
      (((e' : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) : ℤ) : ℝ) / (3 : ℕ) := by
    push_cast; ring
  have hndvd : ¬ ((3 : ℤ) ∣ (e' : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ))) := by
    rintro ⟨k, hk⟩
    have hmod : ((e' : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ))) % 3 = 0 := by omega
    rw [Int.mul_emod] at hmod
    have he'm : e' % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp he'3
    have h1m : (e' : ℤ) % 3 = 1 ∨ (e' : ℤ) % 3 = 2 := by omega
    have h2m : ((r₁.1 : ℤ) - (r₂.1 : ℤ)) % 3 = 1 ∨ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) % 3 = 2 := by omega
    rcases h1m with h | h <;> rcases h2m with h' | h' <;> simp_all
  have hge : (1 : ℝ) / 3 ≤ distToInt (((2 * e' : ℕ) : ℝ) * (t₀ + (r₁.1 : ℝ) / 6) -
      ((2 * e' : ℕ) : ℝ) * (t₀ + (r₂.1 : ℝ) / 6)) := by
    rw [hsub]
    simpa using distToInt_int_div_ge (q := 3) (by norm_num) hndvd
  have htri := distToInt_sub_le (((2 * e' : ℕ) : ℝ) * (t₀ + (r₁.1 : ℝ) / 6))
    (((2 * e' : ℕ) : ℝ) * (t₀ + (r₂.1 : ℝ) / 6))
  linarith

/-- Bad mod-6 shift set for a real point `x` under `x + r / 6`. -/
private noncomputable def badShift6 (x : ℝ) : Finset (Fin 6) :=
  Finset.univ.filter (fun r : Fin 6 => distToInt (x + (r.1 : ℝ) / 6) < 1 / 6)

/-- Any real `x` has at most `2` bad shifts in `Fin 6`. -/
private theorem card_badShift6_le_two (x : ℝ) : (badShift6 x).card ≤ 2 := by
  have hpair : ∀ r₁ r₂ : Fin 6, r₁ ∈ badShift6 x → r₂ ∈ badShift6 x →
      (r₁.1 + 6 - r₂.1) % 6 ≤ 1 ∨ (r₁.1 + 6 - r₂.1) % 6 = 5 := by
    intro r₁ r₂ h1 h2
    have hd1 : distToInt (x + (r₁.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp h1).2
    have hd2 : distToInt (x + (r₂.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp h2).2
    have htri : distToInt (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / 6) < 1 / 3 := by
      have hsub : (x + (r₁.1 : ℝ) / 6) - (x + (r₂.1 : ℝ) / 6) = ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / 6 := by
        ring
      rw [← hsub]
      exact lt_of_le_of_lt (distToInt_sub_le _ _) (by linarith)
    let d : ℕ := (r₁.1 + 6 - r₂.1) % 6
    have hd_lt : d < 6 := Nat.mod_lt _ (by norm_num)
    have hEq : distToInt (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / 6) = distToInt ((d : ℝ) / 6) := by
      have hdiv : ∃ k : ℤ, (r₁.1 : ℤ) - (r₂.1 : ℤ) = (d : ℤ) + 6 * k := by
        refine ⟨((r₁.1 : ℤ) - (r₂.1 : ℤ) - (d : ℤ)) / 6, ?_⟩
        dsimp only [d]; omega
      obtain ⟨k, hk⟩ := hdiv
      have hkR : ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / 6 = (d : ℝ) / 6 + (k : ℝ) := by
        have : (r₁.1 : ℝ) - (r₂.1 : ℝ) = (d : ℝ) + 6 * (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [hkR, distToInt_add_intCast]
    rw [hEq] at htri
    by_contra hbad
    have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with h | h | h
    · rw [h] at htri
      have : (1 : ℝ) / 3 ≤ distToInt ((2 : ℝ) / 6) :=
        le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
      linarith
    · rw [h] at htri
      have : (1 : ℝ) / 3 ≤ distToInt ((3 : ℝ) / 6) :=
        le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
      linarith
    · rw [h] at htri
      have : (1 : ℝ) / 3 ≤ distToInt ((4 : ℝ) / 6) :=
        le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
      linarith
  -- If `S = badShift6 x` is empty, done; otherwise pick `a ∈ S`, then `S ⊆ {a, a+1, a+5}`
  -- and `a+1, a+5` cannot both be in `S` (their difference is `2` mod `6`).
  by_cases hemp : badShift6 x = ∅
  · rw [hemp]; simp
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    let p : Fin 6 := ⟨(a.1 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
    let q : Fin 6 := ⟨(a.1 + 5) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hsub : badShift6 x ⊆ ({a, p, q} : Finset (Fin 6)) := by
      intro r hr
      have hp := hpair r a hr ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have ha6 : a.1 < 6 := a.2
      have hr6 : r.1 < 6 := r.2
      have hcases : r.1 = a.1 ∨ r.1 = (a.1 + 1) % 6 ∨ r.1 = (a.1 + 5) % 6 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    by_cases hp_mem : p ∈ badShift6 x
    · have hq_not : q ∉ badShift6 x := by
        intro hq_mem
        have h := hpair p q hp_mem hq_mem
        dsimp only [p, q] at h
        have ha6 : a.1 < 6 := a.2
        omega
      have hsub2 : badShift6 x ⊆ ({a, p} : Finset (Fin 6)) := by
        intro r hr
        have hm := hsub hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hr hq_not
      exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_insert_le _ _) (by simp))
    · have hsub2 : badShift6 x ⊆ ({a, q} : Finset (Fin 6)) := by
        intro r hr
        have hm := hsub hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hr hp_mem
        · exact Or.inr rfl
      exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_insert_le _ _) (by simp))

/-- If two real points `x, y` satisfy `distToInt (y - x) ≤ 1/6`, then
`(badShift6 x ∪ badShift6 y).card ≤ 3` (at most one element from each opposite pair `{r, r+3}`). -/
private theorem card_badShift6_union_le_three {x y : ℝ} (hxy : distToInt (y - x) ≤ 1 / 6) :
    (badShift6 x ∪ badShift6 y).card ≤ 3 := by
  have hopp : ∀ r : Fin 3,
      let r₁ : Fin 6 := ⟨r.1, by omega⟩
      let r₂ : Fin 6 := ⟨r.1 + 3, by omega⟩
      ¬ (r₁ ∈ badShift6 x ∪ badShift6 y ∧ r₂ ∈ badShift6 x ∪ badShift6 y) := by
    intro r r₁ r₂ ⟨h1, h2⟩
    have hnot_same : ∀ z : ℝ, ¬ (r₁ ∈ badShift6 z ∧ r₂ ∈ badShift6 z) := by
      intro z ⟨hz1, hz2⟩
      have hd1 : distToInt (z + (r₁.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp hz1).2
      have hd2 : distToInt (z + (r₂.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp hz2).2
      have hsub : (z + (r₂.1 : ℝ) / 6) - (z + (r₁.1 : ℝ) / 6) = 1 / 2 := by
        dsimp only [r₁, r₂]; push_cast; ring
      have htri := distToInt_sub_le (z + (r₂.1 : ℝ) / 6) (z + (r₁.1 : ℝ) / 6)
      rw [hsub, distToInt_half] at htri
      linarith
    have hnot_cross : ∀ u v : ℝ, distToInt (v - u) ≤ 1 / 6 →
        ¬ (r₁ ∈ badShift6 u ∧ r₂ ∈ badShift6 v) := by
      intro u v huv ⟨hu1, hv2⟩
      have hd1 : distToInt (u + (r₁.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp hu1).2
      have hd2 : distToInt (v + (r₂.1 : ℝ) / 6) < 1 / 6 := (Finset.mem_filter.mp hv2).2
      have hsub : (v + (r₂.1 : ℝ) / 6) - (u + (r₁.1 : ℝ) / 6) = (v - u) + 1 / 2 := by
        dsimp only [r₁, r₂]; push_cast; ring
      have htri := distToInt_sub_le (v + (r₂.1 : ℝ) / 6) (u + (r₁.1 : ℝ) / 6)
      rw [hsub, distToInt_add_half] at htri
      linarith
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with h1x | h1y <;> rcases h2 with h2x | h2y
    · exact hnot_same x ⟨h1x, h2x⟩
    · exact hnot_cross x y hxy ⟨h1x, h2y⟩
    · have hyx : distToInt (x - y) ≤ 1 / 6 := by
        rw [← distToInt_neg, neg_sub]; exact hxy
      exact hnot_cross y x hyx ⟨h1y, h2x⟩
    · exact hnot_same y ⟨h1y, h2y⟩
  let S : Finset (Fin 6) := badShift6 x ∪ badShift6 y
  let f : Fin 6 → Fin 3 := fun r => ⟨r.1 % 3, Nat.mod_lt _ (by norm_num)⟩
  have hinj : Set.InjOn f S := by
    intro a ha b hb hfab
    have hmod : a.1 % 3 = b.1 % 3 := congrArg Fin.val hfab
    by_contra hne
    have hab_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    have ha6 : a.1 < 6 := a.2
    have hb6 : b.1 < 6 := b.2
    let r : Fin 3 := ⟨a.1 % 3, Nat.mod_lt _ (by norm_num)⟩
    have hcases : (a.1 = r.1 ∧ b.1 = r.1 + 3) ∨ (b.1 = r.1 ∧ a.1 = r.1 + 3) := by
      dsimp only [r]; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha' : (⟨r.1, by omega⟩ : Fin 6) = a := Fin.ext h1.symm
      have hb' : (⟨r.1 + 3, by omega⟩ : Fin 6) = b := Fin.ext h2.symm
      exact hopp r ⟨ha' ▸ ha, hb' ▸ hb⟩
    · have hb' : (⟨r.1, by omega⟩ : Fin 6) = b := Fin.ext h1.symm
      have ha' : (⟨r.1 + 3, by omega⟩ : Fin 6) = a := Fin.ext h2.symm
      exact hopp r ⟨hb' ▸ hb, ha' ▸ ha⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := Fintype.card_fin 3

/-- **Triple-Gap Theorem:** For any real numbers `y₁, y₂, y₃`, it is impossible that BOTH
`{y₁, y₂, y₃}` and `{3 * y₁, 3 * y₂, 3 * y₃}` fail to have a good shift in `Fin 6`!
Proof: If `{y₁, y₂, y₃}` has no good shift in `Fin 6`, then the three points cannot fit in any
closed arc of length `1/2`, and no two can be within `1/6` mod `1`. Hence their three cyclic gaps
`g₁, g₂, g₃` all lie in `(1/6, 1/2)`. Writing `gᵢ = 1/3 + εᵢ` with `|εᵢ| < 1/6` and `∑ εᵢ = 0`,
multiplying by `3` maps the three points mod `1` to `u₀ + {0, 3ε₁, -3ε₃}`, whose pairwise
differences are `|3εᵢ| < 1/2`; hence `{3y₁, 3y₂, 3y₃}` lies in a closed arc of length `< 1/2`,
so `exists_fin6_fract_mem` gives a good shift in `Fin 6`. -/
private theorem exists_fin6_shift_single_or_triple (y₁ y₂ y₃ : ℝ) :
    (∃ r : Fin 6,
      (1 : ℝ) / 6 ≤ distToInt (y₁ + (r.1 : ℝ) / 6) ∧
      (1 : ℝ) / 6 ≤ distToInt (y₂ + (r.1 : ℝ) / 6) ∧
      (1 : ℝ) / 6 ≤ distToInt (y₃ + (r.1 : ℝ) / 6)) ∨
    (∃ r : Fin 6,
      (1 : ℝ) / 6 ≤ distToInt (3 * y₁ + (r.1 : ℝ) / 6) ∧
      (1 : ℝ) / 6 ≤ distToInt (3 * y₂ + (r.1 : ℝ) / 6) ∧
      (1 : ℝ) / 6 ≤ distToInt (3 * y₃ + (r.1 : ℝ) / 6)) := by
  classical
  -- Helper: if `z₁, z₂, z₃` lie in an arc `[c, c + 1/2]` mod `1`, there is a good shift in `Fin 6`.
  have harc : ∀ z₁ z₂ z₃ : ℝ,
      (∃ c : ℝ, ∃ k₁ k₂ k₃ : ℤ,
        0 ≤ z₁ - c - k₁ ∧ z₁ - c - k₁ ≤ 1 / 2 ∧
        0 ≤ z₂ - c - k₂ ∧ z₂ - c - k₂ ≤ 1 / 2 ∧
        0 ≤ z₃ - c - k₃ ∧ z₃ - c - k₃ ≤ 1 / 2) →
      ∃ r : Fin 6,
        (1 : ℝ) / 6 ≤ distToInt (z₁ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (z₂ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (z₃ + (r.1 : ℝ) / 6) := by
    rintro z₁ z₂ z₃ ⟨c, k₁, k₂, k₃, h1l, h1u, h2l, h2u, h3l, h3u⟩
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_fin6_fract_mem c
    refine ⟨r, ?_, ?_, ?_⟩
    · have hEq : z₁ + (r.1 : ℝ) / 6 =
          (Int.fract (c + (r.1 : ℝ) / 6) + (z₁ - c - k₁)) + ((⌊c + (r.1 : ℝ) / 6⌋ + k₁ : ℤ) : ℝ) := by
        simp only [Int.fract]; push_cast; ring
      rw [hEq, distToInt_add_intCast]
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have hEq : z₂ + (r.1 : ℝ) / 6 =
          (Int.fract (c + (r.1 : ℝ) / 6) + (z₂ - c - k₂)) + ((⌊c + (r.1 : ℝ) / 6⌋ + k₂ : ℤ) : ℝ) := by
        simp only [Int.fract]; push_cast; ring
      rw [hEq, distToInt_add_intCast]
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    · have hEq : z₃ + (r.1 : ℝ) / 6 =
          (Int.fract (c + (r.1 : ℝ) / 6) + (z₃ - c - k₃)) + ((⌊c + (r.1 : ℝ) / 6⌋ + k₃ : ℤ) : ℝ) := by
        simp only [Int.fract]; push_cast; ring
      rw [hEq, distToInt_add_intCast]
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  -- Helper: if any two of `y₁, y₂, y₃` have `distToInt (yᵢ - yⱼ) ≤ 1/6`, then left disjunct holds.
  have hclose : ∀ a b c : ℝ, distToInt (b - a) ≤ 1 / 6 →
      ∃ r : Fin 6,
        (1 : ℝ) / 6 ≤ distToInt (a + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (b + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (c + (r.1 : ℝ) / 6) := by
    intro a b c hab
    have hcard : (badShift6 a ∪ badShift6 b ∪ badShift6 c).card <
        (Finset.univ : Finset (Fin 6)).card := by
      calc (badShift6 a ∪ badShift6 b ∪ badShift6 c).card
          ≤ (badShift6 a ∪ badShift6 b).card + (badShift6 c).card := Finset.card_union_le _ _
        _ ≤ 3 + 2 := add_le_add (card_badShift6_union_le_three hab) (card_badShift6_le_two c)
        _ < 6 := by norm_num
    obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_union, badShift6, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hr_not
    exact ⟨r, hr_not.1.1, hr_not.1.2, hr_not.2⟩
  -- Check pairwise closeness first
  by_cases h12 : distToInt (y₂ - y₁) ≤ 1 / 6
  · exact Or.inl (hclose y₁ y₂ y₃ h12)
  by_cases h13 : distToInt (y₃ - y₁) ≤ 1 / 6
  · obtain ⟨r, h1, h3, h2⟩ := hclose y₁ y₃ y₂ h13
    exact Or.inl ⟨r, h1, h2, h3⟩
  by_cases h23 : distToInt (y₃ - y₂) ≤ 1 / 6
  · obtain ⟨r, h2, h3, h1⟩ := hclose y₂ y₃ y₁ h23
    exact Or.inl ⟨r, h1, h2, h3⟩
  push Not at h12 h13 h23
  -- Look at the fractional offsets `α = fract (y₂ - y₁)` and `β = fract (y₃ - y₁)`.
  let α : ℝ := Int.fract (y₂ - y₁)
  let β : ℝ := Int.fract (y₃ - y₁)
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hα1 : α < 1 := Int.fract_lt_one _
  have hβ0 : 0 ≤ β := Int.fract_nonneg _
  have hβ1 : β < 1 := Int.fract_lt_one _
  have hα_range : 1 / 6 < α ∧ α < 5 / 6 := by
    have h := lt_distToInt_iff_fract.mp h12
    exact ⟨h.1, by linarith [h.2]⟩
  have hβ_range : 1 / 6 < β ∧ β < 5 / 6 := by
    have h := lt_distToInt_iff_fract.mp h13
    exact ⟨h.1, by linarith [h.2]⟩
  -- Helper: given ordered `a, b ∈ (1/6, 5/6)` with `b - a > 1/6`, either one of the 3 gaps is
  -- `≥ 1/2` (so `y` fits in an arc of length `≤ 1/2`), OR all 3 gaps are in `(1/6, 1/2)` and
  -- then `3 * y` fits in an arc of length `< 1/2`.
  have hordered : ∀ u₁ u₂ u₃ : ℝ,
      let p : ℝ := Int.fract (u₂ - u₁)
      let q : ℝ := Int.fract (u₃ - u₁)
      1 / 6 < p → p < q → q < 5 / 6 → 1 / 6 < q - p →
      (∃ r : Fin 6,
        (1 : ℝ) / 6 ≤ distToInt (u₁ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (u₂ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (u₃ + (r.1 : ℝ) / 6)) ∨
      (∃ r : Fin 6,
        (1 : ℝ) / 6 ≤ distToInt (3 * u₁ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (3 * u₂ + (r.1 : ℝ) / 6) ∧
        (1 : ℝ) / 6 ≤ distToInt (3 * u₃ + (r.1 : ℝ) / 6)) := by
    intro u₁ u₂ u₃ p q hp hpq hq hqp
    have hu2 : u₂ - u₁ = p + (⌊u₂ - u₁⌋ : ℝ) := by dsimp only [p]; simp only [Int.fract]; ring
    have hu3 : u₃ - u₁ = q + (⌊u₃ - u₁⌋ : ℝ) := by dsimp only [q]; simp only [Int.fract]; ring
    -- Check if any of the 3 cyclic gaps `p`, `q - p`, `1 - q` is `≥ 1/2`
    by_cases hg3 : 1 / 2 ≤ 1 - q
    · -- Arc `[u₁, u₁ + 1/2]`
      exact Or.inl (harc u₁ u₂ u₃ ⟨u₁, 0, ⌊u₂ - u₁⌋, ⌊u₃ - u₁⌋,
        by simp, by simp, by linarith, by linarith, by linarith, by linarith⟩)
    by_cases hg1 : 1 / 2 ≤ p
    · -- Arc `[u₁ + p, u₁ + p + 1/2]` contains `u₂`, `u₃`, and `u₁ + 1`!
      exact Or.inl (harc u₁ u₂ u₃ ⟨u₁ + p, -1, ⌊u₂ - u₁⌋, ⌊u₃ - u₁⌋,
        by push_cast; linarith, by push_cast; linarith,
        by linarith, by linarith, by linarith, by linarith⟩)
    by_cases hg2 : 1 / 2 ≤ q - p
    · -- Arc `[u₁ + q, u₁ + q + 1/2]` contains `u₃`, `u₁ + 1`, and `u₂ + 1`!
      exact Or.inl (harc u₁ u₂ u₃ ⟨u₁ + q, -1, ⌊u₂ - u₁⌋ - 1, ⌊u₃ - u₁⌋,
        by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by push_cast; linarith,
        by linarith, by linarith⟩)
    push Not at hg1 hg2 hg3
    -- Now ALL THREE cyclic gaps `g₁ = p`, `g₂ = q - p`, `g₃ = 1 - q` lie in `(1/6, 1/2)`!
    -- Set `e₁ = 3p - 1 ∈ (-1/2, 1/2)` and `e₂ = 3q - 2 ∈ (-1/2, 1/2)`, with `|e₂ - e₁| < 1/2`.
    let e₁ : ℝ := 3 * p - 1
    let e₂ : ℝ := 3 * q - 2
    let m : ℝ := min 0 (min e₁ e₂)
    have h1_lo : 0 ≤ (0 : ℝ) - m := by dsimp only [m]; linarith [min_le_left (0 : ℝ) (min e₁ e₂)]
    have h2_lo : 0 ≤ e₁ - m := by
      dsimp only [m]; linarith [le_trans (min_le_right (0 : ℝ) (min e₁ e₂)) (min_le_left e₁ e₂)]
    have h3_lo : 0 ≤ e₂ - m := by
      dsimp only [m]; linarith [le_trans (min_le_right (0 : ℝ) (min e₁ e₂)) (min_le_right e₁ e₂)]
    have he1_lo : -1 / 2 < e₁ := by dsimp only [e₁]; linarith
    have he1_hi : e₁ < 1 / 2 := by dsimp only [e₁]; linarith
    have he2_lo : -1 / 2 < e₂ := by dsimp only [e₂]; linarith
    have he2_hi : e₂ < 1 / 2 := by dsimp only [e₂]; linarith
    have he12_lo : -1 / 2 < e₂ - e₁ := by dsimp only [e₁, e₂]; linarith
    have he12_hi : e₂ - e₁ < 1 / 2 := by dsimp only [e₁, e₂]; linarith
    have h1_hi : (0 : ℝ) - m ≤ 1 / 2 := by
      have : -1 / 2 ≤ m := by
        dsimp only [m]; simp only [le_min_iff]
        exact ⟨by norm_num, by linarith, by linarith⟩
      linarith
    have h2_hi : e₁ - m ≤ 1 / 2 := by
      have : e₁ - 1 / 2 ≤ m := by
        dsimp only [m]; simp only [le_min_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      linarith
    have h3_hi : e₂ - m ≤ 1 / 2 := by
      have : e₂ - 1 / 2 ≤ m := by
        dsimp only [m]; simp only [le_min_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      linarith
    refine Or.inr (harc (3 * u₁) (3 * u₂) (3 * u₃)
      ⟨3 * u₁ + m, 0, 3 * ⌊u₂ - u₁⌋ + 1, 3 * ⌊u₃ - u₁⌋ + 2, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · push_cast; linarith
    · push_cast; linarith
    · have : 3 * u₂ - (3 * u₁ + m) - ((3 * ⌊u₂ - u₁⌋ + 1 : ℤ) : ℝ) = e₁ - m := by
        dsimp only [e₁]; push_cast; linarith
      linarith
    · have : 3 * u₂ - (3 * u₁ + m) - ((3 * ⌊u₂ - u₁⌋ + 1 : ℤ) : ℝ) = e₁ - m := by
        dsimp only [e₁]; push_cast; linarith
      linarith
    · have : 3 * u₃ - (3 * u₁ + m) - ((3 * ⌊u₃ - u₁⌋ + 2 : ℤ) : ℝ) = e₂ - m := by
        dsimp only [e₂]; push_cast; linarith
      linarith
    · have : 3 * u₃ - (3 * u₁ + m) - ((3 * ⌊u₃ - u₁⌋ + 2 : ℤ) : ℝ) = e₂ - m := by
        dsimp only [e₂]; push_cast; linarith
      linarith
  -- Compare `α` and `β`
  have hαβ_ne : α ≠ β := by
    intro heq
    have hsub : y₃ - y₂ = (y₃ - y₁) - (y₂ - y₁) := by ring
    have hd : distToInt (y₃ - y₂) = distToInt (β - α) := by
      rw [hsub, ← distToInt_fract_sub_fract]
    rw [heq, sub_self, distToInt_zero] at hd
    linarith
  have hdiff_gt : 1 / 6 < |β - α| := by
    have hsub : y₃ - y₂ = (y₃ - y₁) - (y₂ - y₁) := by ring
    have hd : distToInt (y₃ - y₂) = distToInt (β - α) := by
      rw [hsub, ← distToInt_fract_sub_fract]
    rw [hd] at h23
    exact lt_of_lt_of_le h23 (distToInt_le_abs (β - α))
  rcases lt_or_gt_of_ne hαβ_ne with hlt | hgt
  · have hba : 1 / 6 < β - α := by rwa [abs_of_pos (by linarith)] at hdiff_gt
    exact hordered y₁ y₂ y₃ hα_range.1 hlt hβ_range.2 hba
  · have hab : 1 / 6 < α - β := by
      have : |β - α| = α - β := by rw [abs_of_neg (by linarith)]; ring
      linarith
    rcases hordered y₁ y₃ y₂ hβ_range.1 hgt hα_range.2 hab with ⟨r, h1, h3, h2⟩ | ⟨r, h1, h3, h2⟩
    · exact Or.inl ⟨r, h1, h2, h3⟩
    · exact Or.inr ⟨r, h1, h2, h3⟩

/-! ### Section 3: Eliminating `|A₃| = 2` (`six_runners_two_div3`) -/

/-- Bad index set for `a` at `t_m = (2m + 1) / (6b)` over `m : Fin b`. -/
private noncomputable def badOdd6 (a b : ℕ) : Finset (Fin b) :=
  Finset.univ.filter (fun m : Fin b =>
    distToInt ((a : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b : ℝ)))) < 1 / 6)

/-- Bad index set on `Fin q` for `distToInt (u * (2m + 1) / (2q)) < 1/6`. -/
private noncomputable def badOddQ (u q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter (fun m : Fin q =>
    distToInt ((u : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)))) < 1 / 6)

/-- Exact fiber-count relation: if `a = 3 * (g * u)` and `b = g * q`, then
`(badOdd6 a b).card = g * (badOddQ u q).card`. -/
private theorem card_badOdd6_eq_mul_badOddQ {a b g u q : ℕ} (hg : 0 < g) (hq : 0 < q)
    (ha : a = 3 * (g * u)) (hb : b = g * q) :
    (badOdd6 a b).card = g * (badOddQ u q).card := by
  let S : Finset (Fin g × Fin q) := (Finset.univ : Finset (Fin g)) ×ˢ badOddQ u q
  let φ : Fin g × Fin q → Fin b := fun p =>
    ⟨p.1.1 * q + p.2.1, by
      rw [hb]
      have h1 : p.1.1 + 1 ≤ g := p.1.2
      have h2 : p.2.1 < q := p.2.2
      nlinarith⟩
  have hinj : Set.InjOn φ S := by
    intro p₁ _ p₂ _ heq
    have hv : p₁.1.1 * q + p₁.2.1 = p₂.1.1 * q + p₂.2.1 := congrArg Fin.val heq
    have hq1 : p₁.2.1 < q := p₁.2.2
    have hq2 : p₂.2.1 < q := p₂.2.2
    have hrem : p₁.2.1 = p₂.2.1 := by
      have := congrArg (· % q) hv
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at this
      exact this
    have hquot : p₁.1.1 = p₂.1.1 := by nlinarith
    exact Prod.ext (Fin.ext hquot) (Fin.ext hrem)
  have himg : S.image φ = badOdd6 a b := by
    ext m
    simp only [Finset.mem_image, S, Finset.mem_product, Finset.mem_univ, true_and,
      badOddQ, badOdd6, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, j⟩, hj, rfl⟩
      have hEq : (a : ℝ) * (((2 * (i.1 * q + j.1) + 1 : ℕ) : ℝ) / (6 * (b : ℝ))) =
          (u : ℝ) * (((2 * j.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) + ((u * i.1 : ℕ) : ℝ) := by
        have haR : (a : ℝ) = 3 * ((g : ℝ) * (u : ℝ)) := by exact_mod_cast ha
        have hbR : (b : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hb
        have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
        rw [haR, hbR]; push_cast; field_simp; ring
      rw [hEq, distToInt_add_natCast]
      exact hj
    · intro hm
      let i : Fin g := ⟨m.1 / q, by
        have hm_lt : m.1 < g * q := hb ▸ m.2
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hm_lt)⟩
      let j : Fin q := ⟨m.1 % q, Nat.mod_lt _ hq⟩
      have hm_eq : φ (i, j) = m := by
        refine Fin.ext ?_
        dsimp only [φ, i, j]
        have := Nat.div_add_mod m.1 q
        linarith
      refine ⟨(i, j), ?_, hm_eq⟩
      have hEq : (a : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b : ℝ))) =
          (u : ℝ) * (((2 * j.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) + ((u * i.1 : ℕ) : ℝ) := by
        have hmi : m.1 = i.1 * q + j.1 := by
          have := congrArg Fin.val hm_eq; exact this.symm
        have haR : (a : ℝ) = 3 * ((g : ℝ) * (u : ℝ)) := by exact_mod_cast ha
        have hbR : (b : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hb
        have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
        rw [hmi, haR, hbR]; push_cast; field_simp; ring
      rw [hEq, distToInt_add_natCast] at hm
      exact hm
  rw [← himg, Finset.card_image_of_injOn hinj]
  simp [S]

/-- Density bound on `badOddQ u q` when `Nat.gcd u q = 1` and `¬ 3 ∣ q`:
* `2 * (badOddQ u q).card < q` unless `(q = 1 ∧ u % 2 = 0)` or `(q = 4 ∧ u % 2 = 1)`.
* When `q = 4 ∧ u % 2 = 1`, `2 * (badOddQ u q).card ≤ q`. -/
private theorem card_badOddQ_bound {u q : ℕ} (hq : 0 < q) (hq3 : ¬ 3 ∣ q)
    (hcop : Nat.gcd u q = 1) :
    (q = 1 ∧ u % 2 = 0) ∨
    (q = 4 ∧ u % 2 = 1 ∧ 2 * (badOddQ u q).card ≤ q) ∨
    2 * (badOddQ u q).card < q := by
  by_cases hu_even : u % 2 = 0
  · by_cases hq1 : q = 1
    · exact Or.inl ⟨hq1, hu_even⟩
    -- `u` is even and `gcd u q = 1`, so `q` is odd and `¬ 3 ∣ q`, hence `q ≥ 5`.
    have hq_odd : q % 2 = 1 := by
      by_contra h
      have h2q : 2 ∣ q := by omega
      have h2u : 2 ∣ u := by omega
      have h2g : 2 ∣ Nat.gcd u q := Nat.dvd_gcd h2u h2q
      rw [hcop] at h2g
      omega
    have hq5 : 5 ≤ q := by
      have hq3' : q % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hq3
      omega
    refine Or.inr (Or.inr ?_)
    let u' : ℕ := u / 2
    have hu_eq : u = 2 * u' := by omega
    have hcop2u' : Nat.gcd (2 * u') q = 1 := hu_eq ▸ hcop
    let f : Fin q → Fin q := fun m => ⟨(u' * (2 * m.1 + 1)) % q, Nat.mod_lt _ hq⟩
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ heq
      have hmod : (u' * (2 * m₁.1 + 1)) % q = (u' * (2 * m₂.1 + 1)) % q := congrArg Fin.val heq
      have hdvd : (q : ℤ) ∣ ((2 * u' : ℕ) : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ)) := by
        have h1 : (q : ℤ) ∣ ((u' * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u' * (2 * m₂.1 + 1) : ℕ) : ℤ) := by
          have : (((u' * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u' * (2 * m₂.1 + 1) : ℕ) : ℤ)) % (q : ℤ) = 0 := by
            rw [Int.sub_emod]
            have hm1 : ((u' * (2 * m₁.1 + 1) : ℕ) : ℤ) % (q : ℤ) = ((u' * (2 * m₁.1 + 1)) % q : ℕ) := by
              exact_mod_cast rfl
            have hm2 : ((u' * (2 * m₂.1 + 1) : ℕ) : ℤ) % (q : ℤ) = ((u' * (2 * m₂.1 + 1)) % q : ℕ) := by
              exact_mod_cast rfl
            rw [hm1, hm2, hmod, sub_self, Int.zero_emod]
          exact Int.dvd_of_emod_eq_zero this
        have h2 : ((u' * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u' * (2 * m₂.1 + 1) : ℕ) : ℤ) =
            ((2 * u' : ℕ) : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ)) := by push_cast; ring
        rwa [h2] at h1
      have hdvd_m : (q : ℤ) ∣ (m₁.1 : ℤ) - (m₂.1 : ℤ) := by
        obtain ⟨t, ht⟩ := hdvd
        have hbez : (1 : ℤ) = ((2 * u' : ℕ) : ℤ) * Nat.gcdA (2 * u') q + (q : ℤ) * Nat.gcdB (2 * u') q := by
          have h := Nat.gcd_eq_gcd_ab (2 * u') q
          rw [hcop2u'] at h
          exact_mod_cast h
        refine ⟨t * Nat.gcdA (2 * u') q + ((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB (2 * u') q, ?_⟩
        calc (m₁.1 : ℤ) - (m₂.1 : ℤ)
            = ((m₁.1 : ℤ) - (m₂.1 : ℤ)) *
                (((2 * u' : ℕ) : ℤ) * Nat.gcdA (2 * u') q + (q : ℤ) * Nat.gcdB (2 * u') q) := by
              rw [← hbez, mul_one]
          _ = (((2 * u' : ℕ) : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ))) * Nat.gcdA (2 * u') q +
                (q : ℤ) * (((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB (2 * u') q) := by ring
          _ = ((q : ℤ) * t) * Nat.gcdA (2 * u') q +
                (q : ℤ) * (((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB (2 * u') q) := by rw [ht]
          _ = (q : ℤ) * (t * Nat.gcdA (2 * u') q + ((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB (2 * u') q) := by
              ring
      obtain ⟨k, hk⟩ := hdvd_m
      have hm1 : m₁.1 < q := m₁.2
      have hm2 : m₂.1 < q := m₂.2
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by omega)
    let c : ℕ := (q - 1) / 6
    let L : Finset (Fin q) := Finset.univ.filter (fun x : Fin q => x.1 ≤ c)
    let R : Finset (Fin q) := Finset.univ.filter (fun x : Fin q => q - c ≤ x.1)
    have himg_sub : (badOddQ u q).image f ⊆ L ∪ R := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      have hbad : distToInt ((u : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)))) < 1 / 6 :=
        (Finset.mem_filter.mp hm).2
      have hEq : (u : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) =
          ((f m).1 : ℝ) / (q : ℝ) + ((u' * (2 * m.1 + 1) / q : ℕ) : ℝ) := by
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
        have huR : (u : ℝ) = 2 * (u' : ℝ) := by exact_mod_cast hu_eq
        have hdm : u' * (2 * m.1 + 1) = (u' * (2 * m.1 + 1) / q) * q + (f m).1 := by
          dsimp only [f]; linarith [Nat.div_add_mod (u' * (2 * m.1 + 1)) q]
        have hdmR : (u' : ℝ) * ((2 * m.1 + 1 : ℕ) : ℝ) =
            ((u' * (2 * m.1 + 1) / q : ℕ) : ℝ) * (q : ℝ) + ((f m).1 : ℝ) := by
          exact_mod_cast hdm
        rw [huR]; field_simp; linarith
      rw [hEq, distToInt_add_natCast] at hbad
      have hf_lt : ((f m).1 : ℝ) / (q : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr (f m).2)
      rw [distToInt_of_mem_Icc (by positivity) (le_of_lt hf_lt)] at hbad
      simp only [min_lt_iff] at hbad
      simp only [Finset.mem_union, L, R, Finset.mem_filter, Finset.mem_univ, true_and]
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      rcases hbad with h1 | h2
      · left
        have h6 : 6 * ((f m).1 : ℝ) < (q : ℝ) := by
          have := (div_lt_div_iff₀ hqR (by norm_num)).mp h1; linarith
        have h6N : 6 * (f m).1 < q := by exact_mod_cast h6
        dsimp only [c]; omega
      · right
        have h6 : 6 * ((q : ℝ) - ((f m).1 : ℝ)) < (q : ℝ) := by
          have : 1 - ((f m).1 : ℝ) / (q : ℝ) = ((q : ℝ) - ((f m).1 : ℝ)) / (q : ℝ) := by field_simp
          rw [this] at h2
          have := (div_lt_div_iff₀ hqR (by norm_num)).mp h2; linarith
        have h6N : 6 * (q - (f m).1) < q := by
          have hfm_le : (f m).1 ≤ q := le_of_lt (f m).2
          have : ((6 * (q - (f m).1) : ℕ) : ℝ) < (q : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub hfm_le]; push_cast; linarith
          exact_mod_cast this
        dsimp only [c]; omega
    have hL_card : L.card ≤ c + 1 := by
      have hinjL : Set.InjOn (fun x : Fin q => x.1) L := fun a _ b _ h => Fin.ext h
      have hsubL : L.image (fun x : Fin q => x.1) ⊆ Finset.range (c + 1) := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        have hxle : x.1 ≤ c := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
      calc L.card = (L.image (fun x : Fin q => x.1)).card := (Finset.card_image_of_injOn hinjL).symm
        _ ≤ (Finset.range (c + 1)).card := Finset.card_le_card hsubL
        _ = c + 1 := Finset.card_range _
    have hR_card : R.card ≤ c := by
      have hinjR : Set.InjOn (fun x : Fin q => q - 1 - x.1) R := by
        intro a _ b _ h
        dsimp only at h
        have ha_lt : a.1 < q := a.2
        have hb_lt : b.1 < q := b.2
        exact Fin.ext (by omega)
      have hsubR : R.image (fun x : Fin q => q - 1 - x.1) ⊆ Finset.range c := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        have hxge : q - c ≤ x.1 := (Finset.mem_filter.mp hx).2
        have hxlt : x.1 < q := x.2
        exact Finset.mem_range.mpr (by omega)
      calc R.card = (R.image (fun x : Fin q => q - 1 - x.1)).card :=
            (Finset.card_image_of_injOn hinjR).symm
        _ ≤ (Finset.range c).card := Finset.card_le_card hsubR
        _ = c := Finset.card_range _
    have hcard : (badOddQ u q).card ≤ 2 * c + 1 := by
      calc (badOddQ u q).card = ((badOddQ u q).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (L ∪ R).card := Finset.card_le_card himg_sub
        _ ≤ L.card + R.card := Finset.card_union_le L R
        _ ≤ (c + 1) + c := add_le_add hL_card hR_card
        _ = 2 * c + 1 := by omega
    dsimp only [c] at hcard
    omega
  · -- `u` is odd
    have hu_odd : u % 2 = 1 := by omega
    let f : Fin q → Fin q := fun m => ⟨((u * (2 * m.1 + 1)) % (2 * q)) / 2, by
      have : (u * (2 * m.1 + 1)) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      omega⟩
    have hf_odd : ∀ m : Fin q, (u * (2 * m.1 + 1)) % (2 * q) = 2 * (f m).1 + 1 := by
      intro m
      have hodd : (u * (2 * m.1 + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hu_odd]; omega
      have hrem_odd : ((u * (2 * m.1 + 1)) % (2 * q)) % 2 = 1 := by
        have hdm := Nat.div_add_mod (u * (2 * m.1 + 1)) (2 * q)
        set quot := u * (2 * m.1 + 1) / (2 * q)
        have hmul : 2 * q * quot = 2 * (q * quot) := by ring
        rw [hmul] at hdm
        set s := q * quot
        omega
      dsimp only [f]; omega
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ heq
      have hmod : (u * (2 * m₁.1 + 1)) % (2 * q) = (u * (2 * m₂.1 + 1)) % (2 * q) := by
        rw [hf_odd m₁, hf_odd m₂, congrArg Fin.val heq]
      have hdvd2 : ((2 * q : ℕ) : ℤ) ∣
          ((u * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u * (2 * m₂.1 + 1) : ℕ) : ℤ) := by
        have hzero : (((u * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u * (2 * m₂.1 + 1) : ℕ) : ℤ)) %
            ((2 * q : ℕ) : ℤ) = 0 := by
          rw [Int.sub_emod]
          have hm1 : ((u * (2 * m₁.1 + 1) : ℕ) : ℤ) % ((2 * q : ℕ) : ℤ) =
              ((u * (2 * m₁.1 + 1)) % (2 * q) : ℕ) := by exact_mod_cast rfl
          have hm2 : ((u * (2 * m₂.1 + 1) : ℕ) : ℤ) % ((2 * q : ℕ) : ℤ) =
              ((u * (2 * m₂.1 + 1)) % (2 * q) : ℕ) := by exact_mod_cast rfl
          rw [hm1, hm2, hmod, sub_self, Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero hzero
      have hdvd : (q : ℤ) ∣ (u : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ)) := by
        obtain ⟨k, hk⟩ := hdvd2
        refine ⟨k, ?_⟩
        have h2 : ((u * (2 * m₁.1 + 1) : ℕ) : ℤ) - ((u * (2 * m₂.1 + 1) : ℕ) : ℤ) =
            2 * ((u : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ))) := by push_cast; ring
        rw [h2] at hk
        push_cast at hk
        linarith
      have hdvd_m : (q : ℤ) ∣ (m₁.1 : ℤ) - (m₂.1 : ℤ) := by
        obtain ⟨t, ht⟩ := hdvd
        have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u q + (q : ℤ) * Nat.gcdB u q := by
          have h := Nat.gcd_eq_gcd_ab u q
          rw [hcop] at h
          exact_mod_cast h
        refine ⟨t * Nat.gcdA u q + ((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB u q, ?_⟩
        calc (m₁.1 : ℤ) - (m₂.1 : ℤ)
            = ((m₁.1 : ℤ) - (m₂.1 : ℤ)) *
                ((u : ℤ) * Nat.gcdA u q + (q : ℤ) * Nat.gcdB u q) := by
              rw [← hbez, mul_one]
          _ = ((u : ℤ) * ((m₁.1 : ℤ) - (m₂.1 : ℤ))) * Nat.gcdA u q +
                (q : ℤ) * (((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB u q) := by ring
          _ = ((q : ℤ) * t) * Nat.gcdA u q +
                (q : ℤ) * (((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB u q) := by rw [ht]
          _ = (q : ℤ) * (t * Nat.gcdA u q + ((m₁.1 : ℤ) - (m₂.1 : ℤ)) * Nat.gcdB u q) := by ring
      obtain ⟨k, hk⟩ := hdvd_m
      have hm1 : m₁.1 < q := m₁.2
      have hm2 : m₂.1 < q := m₂.2
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by omega)
    let L : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => 6 * j.1 + 3 < q)
    let R : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => 6 * (q - 1 - j.1) + 3 < q)
    have himg_sub : (badOddQ u q).image f ⊆ L ∪ R := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      have hbad : distToInt ((u : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)))) < 1 / 6 :=
        (Finset.mem_filter.mp hm).2
      have hEq : (u : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) =
          ((2 * (f m).1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) +
            ((u * (2 * m.1 + 1) / (2 * q) : ℕ) : ℝ) := by
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
        have hdm : u * (2 * m.1 + 1) = (u * (2 * m.1 + 1) / (2 * q)) * (2 * q) +
            (2 * (f m).1 + 1) := by
          rw [← hf_odd m]; linarith [Nat.div_add_mod (u * (2 * m.1 + 1)) (2 * q)]
        have hdmR : (u : ℝ) * ((2 * m.1 + 1 : ℕ) : ℝ) =
            ((u * (2 * m.1 + 1) / (2 * q) : ℕ) : ℝ) * (2 * (q : ℝ)) +
              ((2 * (f m).1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast hdm
        field_simp; linarith
      rw [hEq, distToInt_add_natCast] at hbad
      have hlt1 : ((2 * (f m).1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have hfm : 2 * (f m).1 + 1 < 2 * q := by have := (f m).2; omega
        exact_mod_cast hfm
      rw [distToInt_of_mem_Icc (by positivity) (le_of_lt hlt1)] at hbad
      simp only [min_lt_iff] at hbad
      simp only [Finset.mem_union, L, R, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2qR : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      rcases hbad with h1 | h2
      · left
        have h6 : 6 * ((2 * (f m).1 + 1 : ℕ) : ℝ) < 2 * (q : ℝ) := by
          have := (div_lt_div_iff₀ h2qR (by norm_num)).mp h1; linarith
        have h6N : 6 * (2 * (f m).1 + 1) < 2 * q := by exact_mod_cast h6
        omega
      · right
        have h6 : 6 * (2 * (q : ℝ) - ((2 * (f m).1 + 1 : ℕ) : ℝ)) < 2 * (q : ℝ) := by
          have : 1 - ((2 * (f m).1 + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) =
              (2 * (q : ℝ) - ((2 * (f m).1 + 1 : ℕ) : ℝ)) / (2 * (q : ℝ)) := by field_simp
          rw [this] at h2
          have := (div_lt_div_iff₀ h2qR (by norm_num)).mp h2; linarith
        have hfm_lt : (f m).1 < q := (f m).2
        have h6N : 6 * (2 * q - (2 * (f m).1 + 1)) < 2 * q := by
          have hle : 2 * (f m).1 + 1 ≤ 2 * q := by omega
          have : ((6 * (2 * q - (2 * (f m).1 + 1)) : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast at h6 ⊢; linarith
          exact_mod_cast this
        omega
    by_cases hq3_le : q ≤ 3
    · have hL0 : L = ∅ := by
        ext j; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      have hR0 : R = ∅ := by
        ext j; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      have hcard0 : (badOddQ u q).card = 0 := by
        have h := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ hf_inj, hL0, hR0] at h
        simpa using h
      exact Or.inr (Or.inr (by omega))
    -- Now `q ≥ 4`
    let c : ℕ := (q + 2) / 6
    have hL_card : L.card ≤ c := by
      have hinjL : Set.InjOn (fun j : Fin q => j.1) L := fun a _ b _ h => Fin.ext h
      have hsubL : L.image (fun j : Fin q => j.1) ⊆ Finset.range c := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
        have hlt : 6 * j.1 + 3 < q := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by dsimp only [c]; omega)
      calc L.card = (L.image (fun j : Fin q => j.1)).card := (Finset.card_image_of_injOn hinjL).symm
        _ ≤ (Finset.range c).card := Finset.card_le_card hsubL
        _ = c := Finset.card_range _
    have hR_card : R.card ≤ c := by
      have hinjR : Set.InjOn (fun j : Fin q => q - 1 - j.1) R := by
        intro a _ b _ h
        dsimp only at h
        have ha : a.1 < q := a.2
        have hb : b.1 < q := b.2
        exact Fin.ext (by omega)
      have hsubR : R.image (fun j : Fin q => q - 1 - j.1) ⊆ Finset.range c := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
        have hlt : 6 * (q - 1 - j.1) + 3 < q := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by dsimp only [c]; omega)
      calc R.card = (R.image (fun j : Fin q => q - 1 - j.1)).card :=
            (Finset.card_image_of_injOn hinjR).symm
        _ ≤ (Finset.range c).card := Finset.card_le_card hsubR
        _ = c := Finset.card_range _
    have hcard : (badOddQ u q).card ≤ 2 * c := by
      calc (badOddQ u q).card = ((badOddQ u q).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (L ∪ R).card := Finset.card_le_card himg_sub
        _ ≤ L.card + R.card := Finset.card_union_le L R
        _ ≤ c + c := add_le_add hL_card hR_card
        _ = 2 * c := by omega
    by_cases hq4 : q = 4
    · refine Or.inr (Or.inl ⟨hq4, hu_odd, ?_⟩)
      dsimp only [c] at hcard; omega
    · refine Or.inr (Or.inr ?_)
      dsimp only [c] at hcard; omega

/-- Dichotomy for `(a₁, a₂, b)` when NO `m : Fin b` makes `t_m = (2m+1)/(6b)` simultaneously
good for `a₁` and `a₂`: either `6 * b ∣ a₁`, or `6 * b ∣ a₂`, or `b = 4g, a₁ = 3gu₁, a₂ = 3gu₂`
with `u₁, u₂` odd. -/
private theorem badOdd6_dichotomy {a₁ a₂ b : ℕ} (hb : 0 < b) (hb3 : ¬ 3 ∣ b)
    (ha1 : 3 ∣ a₁) (ha2 : 3 ∣ a₂)
    (hnone : ∀ m : Fin b,
      distToInt ((a₁ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b : ℝ)))) < 1 / 6 ∨
      distToInt ((a₂ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b : ℝ)))) < 1 / 6) :
    6 * b ∣ a₁ ∨ 6 * b ∣ a₂ ∨
      ∃ g u₁ u₂ : ℕ, 0 < g ∧ b = 4 * g ∧ a₁ = 3 * g * u₁ ∧ a₂ = 3 * g * u₂ ∧
        u₁ % 2 = 1 ∧ u₂ % 2 = 1 := by
  have huniv : badOdd6 a₁ b ∪ badOdd6 a₂ b = Finset.univ := by
    ext m
    simp only [Finset.mem_union, badOdd6, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hnone m
  have hsum_ge : b ≤ (badOdd6 a₁ b).card + (badOdd6 a₂ b).card := by
    have h := Finset.card_union_le (badOdd6 a₁ b) (badOdd6 a₂ b)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h
    exact h
  obtain ⟨a₁', ha1'⟩ := ha1
  obtain ⟨a₂', ha2'⟩ := ha2
  let g₁ := Nat.gcd a₁' b
  let g₂ := Nat.gcd a₂' b
  have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right a₁' hb
  have hg2_pos : 0 < g₂ := Nat.gcd_pos_of_pos_right a₂' hb
  let u₁ := a₁' / g₁
  let q₁ := b / g₁
  let u₂ := a₂' / g₂
  let q₂ := b / g₂
  have hq1_pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a₁' b)) hg1_pos
  have hq2_pos : 0 < q₂ := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a₂' b)) hg2_pos
  have hb1_eq : b = g₁ * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁' b)).symm
  have hb2_eq : b = g₂ * q₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂' b)).symm
  have ha1_eq : a₁ = 3 * (g₁ * u₁) := by
    rw [ha1', Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁' b)]
  have ha2_eq : a₂ = 3 * (g₂ * u₂) := by
    rw [ha2', Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂' b)]
  have hq1_3 : ¬ 3 ∣ q₁ := fun ⟨c, hc⟩ => hb3 ⟨g₁ * c, by rw [hb1_eq, hc]; ring⟩
  have hq2_3 : ¬ 3 ∣ q₂ := fun ⟨c, hc⟩ => hb3 ⟨g₂ * c, by rw [hb2_eq, hc]; ring⟩
  have hcop1 : Nat.gcd u₁ q₁ = 1 := Nat.coprime_div_gcd_div_gcd hg1_pos
  have hcop2 : Nat.gcd u₂ q₂ = 1 := Nat.coprime_div_gcd_div_gcd hg2_pos
  have hc1 := card_badOdd6_eq_mul_badOddQ hg1_pos hq1_pos ha1_eq hb1_eq
  have hc2 := card_badOdd6_eq_mul_badOddQ hg2_pos hq2_pos ha2_eq hb2_eq
  rcases card_badOddQ_bound hq1_pos hq1_3 hcop1 with ⟨hq1_1, hu1_ev⟩ | ⟨hq1_4, hu1_odd, hle1⟩ | hlt1
  · left
    refine ⟨u₁ / 2, ?_⟩
    have hb_eq : b = g₁ := by rw [hb1_eq, hq1_1, mul_one]
    have hu : u₁ = 2 * (u₁ / 2) := by omega
    calc a₁ = 3 * (g₁ * u₁) := ha1_eq
      _ = 3 * (g₁ * (2 * (u₁ / 2))) := by rw [← hu]
      _ = 6 * b * (u₁ / 2) := by rw [hb_eq]; ring
  · rcases card_badOddQ_bound hq2_pos hq2_3 hcop2 with ⟨hq2_1, hu2_ev⟩ | ⟨hq2_4, hu2_odd, hle2⟩ | hlt2
    · right; left
      refine ⟨u₂ / 2, ?_⟩
      have hb_eq : b = g₂ := by rw [hb2_eq, hq2_1, mul_one]
      have hu : u₂ = 2 * (u₂ / 2) := by omega
      calc a₂ = 3 * (g₂ * u₂) := ha2_eq
        _ = 3 * (g₂ * (2 * (u₂ / 2))) := by rw [← hu]
        _ = 6 * b * (u₂ / 2) := by rw [hb_eq]; ring
    · right; right
      have hg_eq : g₁ = g₂ := by
        have h1 : b = g₁ * 4 := hq1_4 ▸ hb1_eq
        have h2 : b = g₂ * 4 := hq2_4 ▸ hb2_eq
        omega
      refine ⟨g₁, u₁, u₂, hg1_pos, by rw [hb1_eq, hq1_4]; ring,
        by rw [ha1_eq]; ring, by rw [ha2_eq, ← hg_eq]; ring, hu1_odd, hu2_odd⟩
    · exfalso
      have h1 : 2 * (badOdd6 a₁ b).card ≤ b := by
        rw [hc1, hb1_eq]; nlinarith
      have h2 : 2 * (badOdd6 a₂ b).card < b := by
        rw [hc2, hb2_eq]; nlinarith
      omega
  · rcases card_badOddQ_bound hq2_pos hq2_3 hcop2 with ⟨hq2_1, hu2_ev⟩ | ⟨hq2_4, hu2_odd, hle2⟩ | hlt2
    · right; left
      refine ⟨u₂ / 2, ?_⟩
      have hb_eq : b = g₂ := by rw [hb2_eq, hq2_1, mul_one]
      have hu : u₂ = 2 * (u₂ / 2) := by omega
      calc a₂ = 3 * (g₂ * u₂) := ha2_eq
        _ = 3 * (g₂ * (2 * (u₂ / 2))) := by rw [← hu]
        _ = 6 * b * (u₂ / 2) := by rw [hb_eq]; ring
    · exfalso
      have h1 : 2 * (badOdd6 a₁ b).card < b := by
        rw [hc1, hb1_eq]; nlinarith
      have h2 : 2 * (badOdd6 a₂ b).card ≤ b := by
        rw [hc2, hb2_eq]; nlinarith
      omega
    · exfalso
      have h1 : 2 * (badOdd6 a₁ b).card < b := by
        rw [hc1, hb1_eq]; nlinarith
      have h2 : 2 * (badOdd6 a₂ b).card < b := by
        rw [hc2, hb2_eq]; nlinarith
      omega

/-- **Section 3 (`|A₃| = 2`):** Two multiples of `3` (`a₁ < a₂`) and three non-multiples of `3`
(`b₁ < b₂ < b₃`) always admit a lonely time with gap `1/6`. -/
private theorem six_runners_two_div3 {a₁ a₂ b₁ b₂ b₃ : ℕ}
    (ha10 : 0 < a₁) (ha12 : a₁ < a₂) (ha1_3 : 3 ∣ a₁) (ha2_3 : 3 ∣ a₂)
    (hb10 : 0 < b₁) (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (hb1_3 : ¬ 3 ∣ b₁) (hb2_3 : ¬ 3 ∣ b₂) (hb3_3 : ¬ 3 ∣ b₃) :
    ∃ t : ℝ,
      (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((b₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((b₂ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((b₃ : ℝ) * t) := by
  classical
  have hb20 : 0 < b₂ := lt_trans hb10 hb12
  have hb30 : 0 < b₃ := lt_trans hb20 hb23
  have ha20 : 0 < a₂ := lt_trans ha10 ha12
  -- Helper: if `a₂ ≥ 5 * max a₁ b₃`, the lacunary lemma + `k = 5` solves all 5 runners!
  by_cases hlac : 5 * a₁ ≤ a₂ ∧ 5 * b₃ ≤ a₂
  · let w4 : Fin 4 → ℕ := ![a₁, b₁, b₂, b₃]
    have hw4_inj : Function.Injective w4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [w4] at hij ⊢ <;> omega
    have hw4_pos : ∀ i : Fin 4, 0 < w4 i := by
      intro i; fin_cases i <;> simp [w4] <;> omega
    obtain ⟨t₀, ht₀, hd₀⟩ := lonelyRunnerPosInt_four w4 hw4_inj hw4_pos
    let w5 : Fin 5 → ℝ := fun i =>
      Fin.lastCases (a₂ : ℝ) (fun j => (w4 j : ℝ)) i
    have hw5_pos : ∀ i : Fin 5, 0 < w5 i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [w5, Fin.lastCases_last]; exact Nat.cast_pos.mpr ha20
      · intro j; simp only [w5, Fin.lastCases_castSucc]; exact Nat.cast_pos.mpr (hw4_pos j)
    have hw5_lac : ∀ j : Fin 4, ((4 + 1 : ℕ) : ℝ) * w5 j.castSucc ≤ w5 (Fin.last 4) := by
      intro j
      simp only [w5, Fin.lastCases_castSucc, Fin.lastCases_last]
      fin_cases j <;> simp [w4]
      · exact_mod_cast hlac.1
      · have : 5 * b₁ ≤ a₂ := by omega
        exact_mod_cast this
      · have : 5 * b₂ ≤ a₂ := by omega
        exact_mod_cast this
      · exact_mod_cast hlac.2
    have hprev : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ j : Fin 4, (1 : ℝ) / (4 + 1) ≤ distToInt (w5 j.castSucc * t₀) := by
      refine ⟨t₀, ht₀, fun j => ?_⟩
      simp only [w5, Fin.lastCases_castSucc]
      simpa using hd₀ j
    obtain ⟨t, _, hdt⟩ := exists_lonely_of_lacunary (n := 4) (by norm_num) hw5_pos hw5_lac hprev
    have hdt_j : ∀ j : Fin 4, (1 : ℝ) / 6 ≤ distToInt ((w4 j : ℝ) * t) := by
      intro j
      have hj := hdt j.castSucc
      simp only [w5, Fin.lastCases_castSucc] at hj
      norm_num at hj ⊢; exact hj
    refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [w4] using hdt_j 0
    · have h4 := hdt (Fin.last 4)
      simp only [w5, Fin.lastCases_last] at h4
      norm_num at h4 ⊢; exact h4
    · simpa [w4] using hdt_j 1
    · simpa [w4] using hdt_j 2
    · simpa [w4] using hdt_j 3
  -- Helper: any `t₀ ∈ (0, 1 / (6 * b₂)]` good for `a₁, a₂` immediately solves all 5 via `t₀ + r/3`!
  have hsmall_win : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 / (6 * (b₂ : ℝ)) →
      (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t₀) →
      (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t₀) →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₃ : ℝ) * t) := by
    intro t₀ ht₀_pos ht₀_le ha1_ok ha2_ok
    have hshift_a : ∀ {a : ℕ} (ha3 : 3 ∣ a) (r : Fin 3),
        distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 3)) = distToInt ((a : ℝ) * t₀) := by
      intro a ⟨k, hk⟩ r
      have hEq : (a : ℝ) * (t₀ + (r.1 : ℝ) / 3) = (a : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
        have : (a : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
        rw [this]; push_cast; ring
      rw [hEq, distToInt_add_natCast]
    rcases eq_or_lt_of_le ht₀_le with rfl | ht₀_lt
    · -- `t₀ = 1 / (6 * b₂)`: `b₂` eliminates 0 shifts, `b₁, b₃` eliminate ≤ 1 each!
      have hcard : (badMod3 b₁ (1 / (6 * (b₂ : ℝ))) ∪ badMod3 b₃ (1 / (6 * (b₂ : ℝ)))).card <
          (Finset.univ : Finset (Fin 3)).card := by
        calc (badMod3 b₁ _ ∪ badMod3 b₃ _).card
            ≤ (badMod3 b₁ _).card + (badMod3 b₃ _).card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := add_le_add (card_badMod3_le_one hb1_3 _) (card_badMod3_le_one hb3_3 _)
          _ < 3 := by norm_num
      obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_union, badMod3, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hr_not
      refine ⟨1 / (6 * (b₂ : ℝ)) + (r.1 : ℝ) / 3,
        by rw [hshift_a ha1_3 r]; exact ha1_ok,
        by rw [hshift_a ha2_3 r]; exact ha2_ok,
        hr_not.1, ?_, hr_not.2⟩
      simpa using distToInt_odd_sixth_mod3 hb20 0 r
    · -- `0 < t₀ < 1 / (6 * b₂)`: both `b₁` and `b₂` are good for `r = 1` and `r = 2`!
      have hgood_12 : ∀ {b : ℕ}, ¬ 3 ∣ b → (b : ℝ) * t₀ < 1 / 6 →
          ∀ r : Fin 3, r.1 ≠ 0 → (1 : ℝ) / 6 ≤ distToInt ((b : ℝ) * (t₀ + (r.1 : ℝ) / 3)) := by
        intro b hb3 hbt r hr0
        have hbt0 : 0 ≤ (b : ℝ) * t₀ := by positivity
        have hrem : (b * r.1) % 3 = 1 ∨ (b * r.1) % 3 = 2 := by
          have hb3' : b % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hb3
          have hr3 : r.1 < 3 := r.2
          have h1 : b % 3 = 1 ∨ b % 3 = 2 := by omega
          have h2 : r.1 = 1 ∨ r.1 = 2 := by omega
          rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
            rw [Nat.mul_mod, h1', h2'] <;> omega
        have hEq : (b : ℝ) * (t₀ + (r.1 : ℝ) / 3) =
            ((b : ℝ) * t₀ + ((b * r.1 % 3 : ℕ) : ℝ) / 3) + ((b * r.1 / 3 : ℕ) : ℝ) := by
          have hdm : b * r.1 = (b * r.1 / 3) * 3 + b * r.1 % 3 := by
            linarith [Nat.div_add_mod (b * r.1) 3]
          have hdmR : (b : ℝ) * (r.1 : ℝ) = ((b * r.1 / 3 : ℕ) : ℝ) * 3 + ((b * r.1 % 3 : ℕ) : ℝ) := by
            exact_mod_cast hdm
          linarith
        rw [hEq, distToInt_add_natCast]
        rcases hrem with h1 | h2
        · rw [h1]; exact le_distToInt_of_mem_Icc 0 (by norm_num; linarith) (by norm_num; linarith)
        · rw [h2]; exact le_distToInt_of_mem_Icc 0 (by norm_num; linarith) (by norm_num; linarith)
      have hb2_lt : (b₂ : ℝ) * t₀ < 1 / 6 := by
        have hb2R : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb20
        have := mul_lt_mul_of_pos_left ht₀_lt hb2R
        have heq : (b₂ : ℝ) * (1 / (6 * (b₂ : ℝ))) = 1 / 6 := by field_simp
        linarith
      have hb1_lt : (b₁ : ℝ) * t₀ < 1 / 6 := by
        have : (b₁ : ℝ) < (b₂ : ℝ) := Nat.cast_lt.mpr hb12
        nlinarith
      have hcard : (({0} : Finset (Fin 3)) ∪ badMod3 b₃ t₀).card <
          (Finset.univ : Finset (Fin 3)).card := by
        calc (({0} : Finset (Fin 3)) ∪ badMod3 b₃ t₀).card
            ≤ ({0} : Finset (Fin 3)).card + (badMod3 b₃ t₀).card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := add_le_add le_rfl (card_badMod3_le_one hb3_3 t₀)
          _ < 3 := by norm_num
      obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_union, Finset.mem_singleton, badMod3, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_lt] at hr_not
      have hr0 : r.1 ≠ 0 := fun h => hr_not.1 (Fin.ext h)
      exact ⟨t₀ + (r.1 : ℝ) / 3,
        by rw [hshift_a ha1_3 r]; exact ha1_ok,
        by rw [hshift_a ha2_3 r]; exact ha2_ok,
        hgood_12 hb1_3 hb1_lt r hr0,
        hgood_12 hb2_3 hb2_lt r hr0,
        hr_not.2⟩
  -- Helper: interval criterion inside `(0, 1 / (6 * b₂)]`!
  have hinterval_win : b₂ < a₁ →
      (5 * b₂ ≤ a₁ ∨ 2 * a₁ * b₂ ≤ a₂ * (a₁ - b₂)) →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((b₃ : ℝ) * t) := by
    intro hba hcond
    have ha1R : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha10
    have ha2R : (0 : ℝ) < (a₂ : ℝ) := Nat.cast_pos.mpr ha20
    have hb2R : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb20
    let lo : ℝ := 1 / (6 * (a₁ : ℝ))
    let hi : ℝ := min (5 / (6 * (a₁ : ℝ))) (1 / (6 * (b₂ : ℝ)))
    have hlen : 2 * ((1 : ℝ) / 6) ≤ (a₂ : ℝ) * hi - (a₂ : ℝ) * lo := by
      rcases hcond with h5 | hmul
      · have hhi : hi = 5 / (6 * (a₁ : ℝ)) := by
          dsimp only [hi]
          refine min_eq_left ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (5 : ℝ) * (b₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast h5
          nlinarith
        rw [hhi]
        dsimp only [lo]
        have hEq : (a₂ : ℝ) * (5 / (6 * (a₁ : ℝ))) - (a₂ : ℝ) * (1 / (6 * (a₁ : ℝ))) =
            2 * (a₂ : ℝ) / (3 * (a₁ : ℝ)) := by field_simp; ring
        rw [hEq]
        rw [le_div_iff₀ (by positivity)]
        have : (a₁ : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr ha12
        linarith
      · by_cases h5 : 5 * b₂ ≤ a₁
        · have hhi : hi = 5 / (6 * (a₁ : ℝ)) := by
            dsimp only [hi]
            refine min_eq_left ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (5 : ℝ) * (b₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast h5
            nlinarith
          rw [hhi]
          dsimp only [lo]
          have hEq : (a₂ : ℝ) * (5 / (6 * (a₁ : ℝ))) - (a₂ : ℝ) * (1 / (6 * (a₁ : ℝ))) =
              2 * (a₂ : ℝ) / (3 * (a₁ : ℝ)) := by field_simp; ring
          rw [hEq, le_div_iff₀ (by positivity)]
          have : (a₁ : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr ha12
          linarith
        · have hhi : hi = 1 / (6 * (b₂ : ℝ)) := by
            dsimp only [hi]
            refine min_eq_right ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (a₁ : ℝ) ≤ 5 * (b₂ : ℝ) := by
              have : a₁ ≤ 5 * b₂ := by omega
              exact_mod_cast this
            nlinarith
          rw [hhi]
          dsimp only [lo]
          have hEq : (a₂ : ℝ) * (1 / (6 * (b₂ : ℝ))) - (a₂ : ℝ) * (1 / (6 * (a₁ : ℝ))) =
              (a₂ : ℝ) * ((a₁ : ℝ) - (b₂ : ℝ)) / (6 * (a₁ : ℝ) * (b₂ : ℝ)) := by field_simp
          rw [hEq, le_div_iff₀ (by positivity)]
          have hmulR : 2 * (a₁ : ℝ) * (b₂ : ℝ) ≤ (a₂ : ℝ) * ((a₁ : ℝ) - (b₂ : ℝ)) := by
            have hle : b₂ ≤ a₁ := le_of_lt hba
            have h1 : ((2 * a₁ * b₂ : ℕ) : ℝ) ≤ ((a₂ * (a₁ - b₂) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hmul
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle] at h1
            push_cast at h1; linarith
          linarith
    obtain ⟨y, hy_lo, hy_hi, hy_dist⟩ :=
      exists_distToInt_ge_of_length (by norm_num) (by norm_num) hlen
    let t₀ : ℝ := y / (a₂ : ℝ)
    have ht₀_lo : lo ≤ t₀ := (le_div_iff₀ ha2R).mpr (by linarith)
    have ht₀_hi : t₀ ≤ hi := (div_le_iff₀ ha2R).mpr (by linarith)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by dsimp only [lo]; positivity) ht₀_lo
    have ht₀_b2 : t₀ ≤ 1 / (6 * (b₂ : ℝ)) := le_trans ht₀_hi (min_le_right _ _)
    have ht₀_a1_hi : t₀ ≤ 5 / (6 * (a₁ : ℝ)) := le_trans ht₀_hi (min_le_left _ _)
    have ha1_ok : (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t₀) := by
      refine le_distToInt_of_mem_Icc 0 ?_ ?_
      · simp only [Int.cast_zero, zero_add]
        have := mul_le_mul_of_nonneg_left ht₀_lo (le_of_lt ha1R)
        have h1 : (a₁ : ℝ) * lo = 1 / 6 := by dsimp only [lo]; field_simp
        linarith
      · simp only [Int.cast_zero, zero_add]
        have := mul_le_mul_of_nonneg_left ht₀_a1_hi (le_of_lt ha1R)
        have h1 : (a₁ : ℝ) * (5 / (6 * (a₁ : ℝ))) = 5 / 6 := by field_simp
        linarith
    have ha2_ok : (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t₀) := by
      have : (a₂ : ℝ) * t₀ = y := mul_div_cancel₀ y (ne_of_gt ha2R)
      rw [this]; exact hy_dist
    exact hsmall_win t₀ ht₀_pos ht₀_b2 ha1_ok ha2_ok
  -- Helper: check `t_m = (2m+1)/(6 bᵢ) + r/3` for `bᵢ ∈ {b₂, b₃}`; if none works, get dichotomy!
  by_cases hm2 : ∃ m : Fin b₂,
      (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₂ : ℝ)))) ∧
      (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₂ : ℝ))))
  · obtain ⟨m, h1, h2⟩ := hm2
    let t₀ : ℝ := ((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₂ : ℝ))
    have hcard : (badMod3 b₁ t₀ ∪ badMod3 b₃ t₀).card < (Finset.univ : Finset (Fin 3)).card := by
      calc (badMod3 b₁ t₀ ∪ badMod3 b₃ t₀).card
          ≤ (badMod3 b₁ t₀).card + (badMod3 b₃ t₀).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add (card_badMod3_le_one hb1_3 t₀) (card_badMod3_le_one hb3_3 t₀)
        _ < 3 := by norm_num
    obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_union, badMod3, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hr_not
    have hshift : ∀ {a : ℕ} (ha3 : 3 ∣ a),
        distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 3)) = distToInt ((a : ℝ) * t₀) := by
      intro a ⟨k, hk⟩
      have : (a : ℝ) * (t₀ + (r.1 : ℝ) / 3) = (a : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
        have : (a : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
        rw [this]; push_cast; ring
      rw [this, distToInt_add_natCast]
    refine ⟨t₀ + (r.1 : ℝ) / 3,
      by rw [hshift ha1_3]; exact h1,
      by rw [hshift ha2_3]; exact h2,
      hr_not.1, ?_, hr_not.2⟩
    simpa [t₀] using distToInt_odd_sixth_mod3 hb20 (m.1 : ℤ) r
  by_cases hm3 : ∃ m : Fin b₃,
      (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₃ : ℝ)))) ∧
      (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₃ : ℝ))))
  · obtain ⟨m, h1, h2⟩ := hm3
    let t₀ : ℝ := ((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₃ : ℝ))
    have hcard : (badMod3 b₁ t₀ ∪ badMod3 b₂ t₀).card < (Finset.univ : Finset (Fin 3)).card := by
      calc (badMod3 b₁ t₀ ∪ badMod3 b₂ t₀).card
          ≤ (badMod3 b₁ t₀).card + (badMod3 b₂ t₀).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add (card_badMod3_le_one hb1_3 t₀) (card_badMod3_le_one hb2_3 t₀)
        _ < 3 := by norm_num
    obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_union, badMod3, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hr_not
    have hshift : ∀ {a : ℕ} (ha3 : 3 ∣ a),
        distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 3)) = distToInt ((a : ℝ) * t₀) := by
      intro a ⟨k, hk⟩
      have : (a : ℝ) * (t₀ + (r.1 : ℝ) / 3) = (a : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
        have : (a : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
        rw [this]; push_cast; ring
      rw [this, distToInt_add_natCast]
    refine ⟨t₀ + (r.1 : ℝ) / 3,
      by rw [hshift ha1_3]; exact h1,
      by rw [hshift ha2_3]; exact h2,
      hr_not.1, hr_not.2, ?_⟩
    simpa [t₀] using distToInt_odd_sixth_mod3 hb30 (m.1 : ℤ) r
  -- Apply dichotomy to both `b₂` and `b₃`
  have hnone2 : ∀ m : Fin b₂,
      distToInt ((a₁ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₂ : ℝ)))) < 1 / 6 ∨
      distToInt ((a₂ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₂ : ℝ)))) < 1 / 6 := by
    intro m
    by_contra h
    push Not at h
    exact hm2 ⟨m, h⟩
  have hnone3 : ∀ m : Fin b₃,
      distToInt ((a₁ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₃ : ℝ)))) < 1 / 6 ∨
      distToInt ((a₂ : ℝ) * (((2 * m.1 + 1 : ℕ) : ℝ) / (6 * (b₃ : ℝ)))) < 1 / 6 := by
    intro m
    by_contra h
    push Not at h
    exact hm3 ⟨m, h⟩
  have hdich2 := badOdd6_dichotomy hb20 hb2_3 ha1_3 ha2_3 hnone2
  have hdich3 := badOdd6_dichotomy hb30 hb3_3 ha1_3 ha2_3 hnone3
  have hlac' : a₂ < 5 * a₁ ∨ a₂ < 5 * b₃ := by
    by_contra h; push Not at h; exact hlac h
  -- Case split on `b₂`
  rcases hdich2 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨g, u₁, u₂, hg0, hb2_eq, ha1_eq, ha2_eq, hu1_odd, hu2_odd⟩
  · -- Subbranch 1a: `a₁ = 6 * b₂ * k` (`k ≥ 1`) ⇒ `a₁ ≥ 5 * b₂`!
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    have h6le : 6 * b₂ ≤ a₁ := by
      calc 6 * b₂ = 6 * b₂ * 1 := (mul_one _).symm
        _ ≤ 6 * b₂ * k := Nat.mul_le_mul_left _ hk1
        _ = a₁ := hk.symm
    exact hinterval_win (by omega) (Or.inl (by omega))
  · -- Subbranch 1b/1c: `a₂ = 6 * b₂ * k` (`k ≥ 1`)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
    by_cases ha2_lt_5a1 : a₂ < 5 * a₁
    · -- Subbranch 1b: `a₂ = 6 * b₂ * k < 5 * a₁`
      by_cases hk1_eq : k = 1
      · have ha2_eq : a₂ = 6 * b₂ := by rw [hk, hk1_eq, mul_one]
        by_cases h3 : 3 * b₂ ≤ a₁
        · refine hinterval_win (by omega) (Or.inr ?_)
          rw [ha2_eq]
          have hlin : 2 * a₁ ≤ 6 * (a₁ - b₂) := by omega
          calc 2 * a₁ * b₂ = (2 * a₁) * b₂ := rfl
            _ ≤ 6 * (a₁ - b₂) * b₂ := Nat.mul_le_mul_right b₂ hlin
            _ = 6 * b₂ * (a₁ - b₂) := by ring
        · -- `6 * b₂ < 5 * a₁` and `a₁ < 3 * b₂`: `t₀ = 1 / (6 * a₁)` works directly!
          have hba : b₂ < a₁ := by omega
          let t₀ : ℝ := 1 / (6 * (a₁ : ℝ))
          have ha1R : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha10
          have hb2R : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb20
          refine hsmall_win t₀ (by positivity) ?_ ?_ ?_
          · dsimp only [t₀]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (b₂ : ℝ) < (a₁ : ℝ) := Nat.cast_lt.mpr hba
            linarith
          · have : (a₁ : ℝ) * t₀ = 1 / 6 := by dsimp only [t₀]; field_simp
            rw [this]
            exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
          · have hEq : (a₂ : ℝ) * t₀ = (b₂ : ℝ) / (a₁ : ℝ) := by
              have : (a₂ : ℝ) = 6 * (b₂ : ℝ) := by exact_mod_cast ha2_eq
              dsimp only [t₀]; rw [this]; field_simp
            rw [hEq]
            refine le_distToInt_of_mem_Icc 0 ?_ ?_
            · simp only [Int.cast_zero, zero_add]
              rw [div_le_div_iff₀ (by norm_num) ha1R]
              have : (a₁ : ℝ) < 3 * (b₂ : ℝ) := by
                have : a₁ < 3 * b₂ := by omega
                exact_mod_cast this
              linarith
            · simp only [Int.cast_zero, zero_add]
              rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ ha1R (by norm_num)]
              have : 6 * (b₂ : ℝ) < 5 * (a₁ : ℝ) := by
                have : 6 * b₂ < 5 * a₁ := by omega
                exact_mod_cast this
              linarith
      · -- `k ≥ 2`: `12 * b₂ ≤ a₂ < 5 * a₁`, so `2 * a₁ * b₂ ≤ a₂ * (a₁ - b₂)`!
        have hk2 : 2 ≤ k := by omega
        have h12 : 12 * b₂ ≤ a₂ := by
          calc 12 * b₂ = 6 * b₂ * 2 := by ring
            _ ≤ 6 * b₂ * k := Nat.mul_le_mul_left _ hk2
            _ = a₂ := hk.symm
        have h1 : 12 * b₂ < 5 * a₁ := lt_of_le_of_lt h12 ha2_lt_5a1
        have hba : b₂ < a₁ := by omega
        refine hinterval_win hba (Or.inr ?_)
        have h3 : 2 * a₁ ≤ 12 * (a₁ - b₂) := by omega
        calc 2 * a₁ * b₂ = (2 * a₁) * b₂ := rfl
          _ ≤ 12 * (a₁ - b₂) * b₂ := Nat.mul_le_mul_right b₂ h3
          _ = 12 * b₂ * (a₁ - b₂) := by ring
          _ ≤ a₂ * (a₁ - b₂) := Nat.mul_le_mul_right (a₁ - b₂) h12
    · -- Subbranch 1c: `5 * a₁ ≤ a₂` and `a₂ < 5 * b₃`!
      have ha2_lt_5b3 : a₂ < 5 * b₃ := by omega
      have ha2_ge_5a1 : 5 * a₁ ≤ a₂ := by omega
      have h6b2_le : 6 * b₂ ≤ a₂ := by
        calc 6 * b₂ = 6 * b₂ * 1 := (mul_one _).symm
          _ ≤ 6 * b₂ * k := Nat.mul_le_mul_left _ hk1
          _ = a₂ := hk.symm
      rcases hdich3 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨g, u₁, u₂, hg0, hb3_eq, ha1_eq, ha2_eq, hu1_odd, hu2_odd⟩
      · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hc; omega)
        have h6b3 : 6 * b₃ ≤ a₁ := by
          calc 6 * b₃ = 6 * b₃ * 1 := (mul_one _).symm
            _ ≤ 6 * b₃ * c := Nat.mul_le_mul_left _ hc1
            _ = a₁ := hc.symm
        omega
      · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hc; omega)
        have h6b3 : 6 * b₃ ≤ a₂ := by
          calc 6 * b₃ = 6 * b₃ * 1 := (mul_one _).symm
            _ ≤ 6 * b₃ * c := Nat.mul_le_mul_left _ hc1
            _ = a₂ := hc.symm
        omega
      · -- `b₃ = 4g, a₁ = 3gu₁, a₂ = 3gu₂`, `5a₁ ≤ a₂ < 5b₃` forces `u₁ = 1, u₂ = 5`!
        have hu1_lt2 : u₁ < 2 := by
          by_contra h
          have h2 : 2 ≤ u₁ := by omega
          have h30 : 30 * g ≤ a₂ := by
            have h6 : 6 * g ≤ a₁ := by
              calc 6 * g = 3 * g * 2 := by ring
                _ ≤ 3 * g * u₁ := Nat.mul_le_mul_left _ h2
                _ = a₁ := ha1_eq.symm
            omega
          omega
        have hu1_1 : u₁ = 1 := by omega
        have ha1_3g : a₁ = 3 * g := by rw [ha1_eq, hu1_1, mul_one]
        have hu2_ge5 : 5 ≤ u₂ := by
          by_contra h
          have h4 : u₂ ≤ 4 := by omega
          have h12 : a₂ ≤ 12 * g := by
            calc a₂ = 3 * g * u₂ := ha2_eq
              _ ≤ 3 * g * 4 := Nat.mul_le_mul_left _ h4
              _ = 12 * g := by ring
          omega
        have hu2_le6 : u₂ ≤ 6 := by
          by_contra h
          have h7 : 7 ≤ u₂ := by omega
          have h21 : 21 * g ≤ a₂ := by
            calc 21 * g = 3 * g * 7 := by ring
              _ ≤ 3 * g * u₂ := Nat.mul_le_mul_left _ h7
              _ = a₂ := ha2_eq.symm
          omega
        have hu2_5 : u₂ = 5 := by omega
        have ha2_15g : a₂ = 15 * g := by rw [ha2_eq, hu2_5]; ring
        have hb2_le : b₂ ≤ a₁ := by omega
        -- `t₀ = 1 / (6 * a₁)` lies in `(0, 1 / (6 * b₂)]` and gives `a₁ t₀ = 1/6, a₂ t₀ = 5/6`!
        let t₀ : ℝ := 1 / (6 * (a₁ : ℝ))
        have ha1R : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha10
        refine hsmall_win t₀ (by positivity) ?_ ?_ ?_
        · dsimp only [t₀]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (b₂ : ℝ) ≤ (a₁ : ℝ) := Nat.cast_le.mpr hb2_le
          linarith
        · have : (a₁ : ℝ) * t₀ = 1 / 6 := by dsimp only [t₀]; field_simp
          rw [this]
          exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
        · have hEq : (a₂ : ℝ) * t₀ = 5 / 6 := by
            have h5 : (a₂ : ℝ) = 5 * (a₁ : ℝ) := by
              have : a₂ = 5 * a₁ := by omega
              exact_mod_cast this
            dsimp only [t₀]; rw [h5]; field_simp
          rw [hEq]
          exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
  · -- Branch 2: `b₂ = 4g, a₁ = 3gu₁, a₂ = 3gu₂` with `u₁ < u₂` odd!
    have hu12 : u₁ < u₂ := by
      by_contra h
      have hle : u₂ ≤ u₁ := by omega
      have : a₂ ≤ a₁ := by rw [ha1_eq, ha2_eq]; exact Nat.mul_le_mul_left _ hle
      omega
    by_cases hu1_ge3 : 3 ≤ u₁
    · -- Subbranch 2a: `u₁ ≥ 3, u₂ ≥ 5` ⇒ `2 * a₁ * b₂ ≤ a₂ * (a₁ - b₂)`!
      have hu2_ge5 : 5 ≤ u₂ := by omega
      have hba : b₂ < a₁ := by
        have : 9 * g ≤ a₁ := by
          calc 9 * g = 3 * g * 3 := by ring
            _ ≤ 3 * g * u₁ := Nat.mul_le_mul_left _ hu1_ge3
            _ = a₁ := ha1_eq.symm
        omega
      refine hinterval_win hba (Or.inr ?_)
      have hsub : a₁ - b₂ = g * (3 * u₁ - 4) := by
        rw [ha1_eq, hb2_eq]
        have h1 : 3 * g * u₁ = g * (3 * u₁) := by ring
        have h2 : 4 * g = g * 4 := by ring
        rw [h1, h2, ← Nat.mul_sub]
      rw [hsub, ha1_eq, ha2_eq, hb2_eq]
      have hkey : 24 * u₁ ≤ 3 * u₂ * (3 * u₁ - 4) := by
        have : 3 * 5 * (3 * u₁ - 4) ≤ 3 * u₂ * (3 * u₁ - 4) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hg2 : 2 * (3 * g * u₁) * (4 * g) = g * g * (24 * u₁) := by ring
      have hg3 : 3 * g * u₂ * (g * (3 * u₁ - 4)) = g * g * (3 * u₂ * (3 * u₁ - 4)) := by ring
      rw [hg2, hg3]
      exact Nat.mul_le_mul_left (g * g) hkey
    · -- Subbranch 2b: `u₁ = 1`, so `a₁ = 3g, b₂ = 4g, a₂ = 3gu₂` (`u₂ ≥ 3` odd)!
      have hu1_1 : u₁ = 1 := by omega
      have ha1_3g : a₁ = 3 * g := by rw [ha1_eq, hu1_1, mul_one]
      have hu2_ge3 : 3 ≤ u₂ := by omega
      -- Now examine `b₃ > b₂ = 4g` via `hdich3`!
      exfalso
      rcases hdich3 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨g', u₁', u₂', hg'0, hb3_eq, ha1_eq', _, hu1'_odd, _⟩
      · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hc; omega)
        have h6b3 : 6 * b₃ ≤ a₁ := by
          calc 6 * b₃ = 6 * b₃ * 1 := (mul_one _).symm
            _ ≤ 6 * b₃ * c := Nat.mul_le_mul_left _ hc1
            _ = a₁ := hc.symm
        omega
      · -- `6 * b₃ ∣ a₂`, so `b₃ ≤ a₂ / 6`, hence `5 * b₃ < a₂`, forcing `a₂ < 5 * a₁ = 15g`!
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hc; omega)
        have h6b3 : 6 * b₃ ≤ a₂ := by
          calc 6 * b₃ = 6 * b₃ * 1 := (mul_one _).symm
            _ ≤ 6 * b₃ * c := Nat.mul_le_mul_left _ hc1
            _ = a₂ := hc.symm
        have ha2_lt_5a1 : a₂ < 5 * a₁ := by
          rcases hlac' with h | h
          · exact h
          · omega
        have hu2_lt5 : u₂ < 5 := by
          by_contra h
          have h5 : 5 ≤ u₂ := by omega
          have h15 : 15 * g ≤ a₂ := by
            calc 15 * g = 3 * g * 5 := by ring
              _ ≤ 3 * g * u₂ := Nat.mul_le_mul_left _ h5
              _ = a₂ := ha2_eq.symm
          omega
        have hu2_3 : u₂ = 3 := by omega
        have ha2_9g : a₂ = 9 * g := by rw [ha2_eq, hu2_3]; ring
        omega
      · -- `b₃ = 4g'` and `a₁ = 3g' u₁' = 3g` ⇒ `g' ≤ g` ⇒ `b₃ ≤ 4g = b₂`, contradiction!
        have hu1'_ge1 : 1 ≤ u₁' := by omega
        have h3g' : 3 * g' ≤ a₁ := by
          calc 3 * g' = 3 * g' * 1 := (mul_one _).symm
            _ ≤ 3 * g' * u₁' := Nat.mul_le_mul_left _ hu1'_ge1
            _ = a₁ := ha1_eq'.symm
        omega

/-! ### Sections 4, 5, 6: Case `|A₃| = 1` (`6 ∣ a` and four runners not divisible by `3`) -/

/-- Sign an odd positive integer coprime to `3` so it becomes congruent to `1 (mod 6)`. -/
private def signMod6 (b : ℕ) : ℤ :=
  if b % 6 = 1 then (b : ℤ) else -(b : ℤ)

private theorem signMod6_emod (b : ℕ) (hb2 : ¬ 2 ∣ b) (hb3 : ¬ 3 ∣ b) :
    signMod6 b % 6 = 1 := by
  have h2 : b % 2 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hb2
  have h3 : b % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hb3
  unfold signMod6
  split_ifs with h
  · omega
  · have h5 : b % 6 = 5 := by omega
    omega

private theorem distToInt_signMod6_mul (b : ℕ) (t : ℝ) :
    distToInt ((signMod6 b : ℝ) * t) = distToInt ((b : ℝ) * t) := by
  unfold signMod6
  split_ifs
  · simp
  · push_cast; rw [neg_mul, distToInt_neg]

private theorem signMod6_ne {b₁ b₂ : ℕ} (h1 : 0 < b₁) (h2 : 0 < b₂) (hne : b₁ ≠ b₂) :
    signMod6 b₁ ≠ signMod6 b₂ := by
  unfold signMod6
  split_ifs <;> omega

/-- Shifting `u * (t₀ + r / 6)` when `u % 6 = 1` equals `u * t₀ + r / 6` modulo `1`. -/
private theorem distToInt_mod6_one_shift {u : ℤ} (hu : u % 6 = 1) (t₀ : ℝ) (r : Fin 6) :
    distToInt ((u : ℝ) * (t₀ + (r.1 : ℝ) / 6)) = distToInt ((u : ℝ) * t₀ + (r.1 : ℝ) / 6) := by
  have hu_eq : u = 6 * (u / 6) + 1 := by omega
  have hEq : (u : ℝ) * (t₀ + (r.1 : ℝ) / 6) =
      ((u : ℝ) * t₀ + (r.1 : ℝ) / 6) + (((u / 6) * (r.1 : ℤ) : ℤ) : ℝ) := by
    have huR : (u : ℝ) = 6 * ((u / 6 : ℤ) : ℝ) + 1 := by exact_mod_cast hu_eq
    push_cast
    calc (u : ℝ) * (t₀ + (r.1 : ℝ) / 6)
        = (u : ℝ) * t₀ + (u : ℝ) * ((r.1 : ℝ) / 6) := by ring
      _ = (u : ℝ) * t₀ + (6 * ((u / 6 : ℤ) : ℝ) + 1) * ((r.1 : ℝ) / 6) := by rw [huR]
      _ = (u : ℝ) * t₀ + (r.1 : ℝ) / 6 + ((u / 6 : ℤ) : ℝ) * (r.1 : ℝ) := by ring
  rw [hEq, distToInt_add_intCast]

/-- Shifting `a * (t₀ + r / 6)` when `6 ∣ a` preserves `distToInt`. -/
private theorem distToInt_div6_shift {a : ℕ} (ha6 : 6 ∣ a) (t₀ : ℝ) (r : Fin 6) :
    distToInt ((a : ℝ) * (t₀ + (r.1 : ℝ) / 6)) = distToInt ((a : ℝ) * t₀) := by
  obtain ⟨k, hk⟩ := ha6
  have hEq : (a : ℝ) * (t₀ + (r.1 : ℝ) / 6) = (a : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
    have haR : (a : ℝ) = 6 * (k : ℝ) := by exact_mod_cast hk
    rw [haR]; push_cast; ring
  rw [hEq, distToInt_add_natCast]

/-- **Section 4 (`6 ∣ a`, 2 even, 2 odd):** Always admits a lonely time with gap `1/6`. -/
private theorem six_runners_one_div6_two_even {a e₁ e₂ o₁ o₂ : ℕ}
    (ha0 : 0 < a) (ha6 : 6 ∣ a)
    (he1_2 : 2 ∣ e₁) (he1_3 : ¬ 3 ∣ e₁)
    (he2_2 : 2 ∣ e₂) (he2_3 : ¬ 3 ∣ e₂)
    (ho10 : 0 < o₁) (ho20 : 0 < o₂) (ho12 : o₁ ≠ o₂)
    (ho1_2 : ¬ 2 ∣ o₁) (ho1_3 : ¬ 3 ∣ o₁)
    (ho2_2 : ¬ 2 ∣ o₂) (ho2_3 : ¬ 3 ∣ o₂) :
    ∃ t : ℝ,
      (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((e₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((e₂ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₂ : ℝ) * t) := by
  -- Work with signed speeds `u₁ < u₂` both `≡ 1 (mod 6)`.
  suffices hmain : ∀ (u₁ u₂ : ℤ), u₁ < u₂ → u₁ % 6 = 1 → u₂ % 6 = 1 →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * t) by
    have hne := signMod6_ne ho10 ho20 ho12
    have hm1 := signMod6_emod o₁ ho1_2 ho1_3
    have hm2 := signMod6_emod o₂ ho2_2 ho2_3
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ha, he1, he2, hu1, hu2⟩ := hmain _ _ hlt hm1 hm2
      exact ⟨t, ha, he1, he2, by rwa [distToInt_signMod6_mul] at hu1,
        by rwa [distToInt_signMod6_mul] at hu2⟩
    · obtain ⟨t, ha, he1, he2, hu2, hu1⟩ := hmain _ _ hgt hm2 hm1
      exact ⟨t, ha, he1, he2, by rwa [distToInt_signMod6_mul] at hu1,
        by rwa [distToInt_signMod6_mul] at hu2⟩
  intro u₁ u₂ hu12 hm1 hm2
  -- Helper: if `t₀` is good for `a` and `u₁ t₀, u₂ t₀` lie in an arc of length `≤ 1/6`,
  -- then 3 consecutive shifts `r₀, r₀+1, r₀+2` are good for `u₁, u₂`, and one survives `e₁, e₂`!
  have hwin : ∀ (t₀ : ℝ), (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t₀) →
      (∃ k : ℤ, 0 ≤ (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - k ∧
        (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - k ≤ 1 / 6) →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * t) := by
    rintro t₀ ha_ok ⟨k, hkl, hku⟩
    obtain ⟨r₀, hr0_lo, hr0_hi⟩ := exists_fin6_fract_mem ((u₁ : ℝ) * t₀)
    let r : Fin 3 → Fin 6 := fun j => ⟨(r₀.1 + j.1) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hr_good_u : ∀ j : Fin 3,
        (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * (t₀ + ((r j).1 : ℝ) / 6)) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * (t₀ + ((r j).1 : ℝ) / 6)) := by
      intro j
      rw [distToInt_mod6_one_shift hm1, distToInt_mod6_one_shift hm2]
      let qj : ℕ := (r₀.1 + j.1) / 6
      have hdiv : ((r j).1 : ℝ) / 6 = (r₀.1 : ℝ) / 6 + (j.1 : ℝ) / 6 - (qj : ℝ) := by
        have hdm : r₀.1 + j.1 = qj * 6 + (r j).1 := by
          dsimp only [r, qj]; linarith [Nat.div_add_mod (r₀.1 + j.1) 6]
        have hdmR : (r₀.1 : ℝ) + (j.1 : ℝ) = (qj : ℝ) * 6 + ((r j).1 : ℝ) := by
          exact_mod_cast hdm
        linarith
      have hjR : (j.1 : ℝ) ≤ 2 := by have := j.2; exact_mod_cast (show j.1 ≤ 2 by omega)
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      constructor
      · have hEq : (u₁ : ℝ) * t₀ + ((r j).1 : ℝ) / 6 =
            (Int.fract ((u₁ : ℝ) * t₀ + (r₀.1 : ℝ) / 6) + (j.1 : ℝ) / 6) +
              ((⌊(u₁ : ℝ) * t₀ + (r₀.1 : ℝ) / 6⌋ - (qj : ℤ) : ℤ) : ℝ) := by
          rw [hdiv]; simp only [Int.fract]; push_cast; ring
        rw [hEq, distToInt_add_intCast]
        exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
      · have hEq : (u₂ : ℝ) * t₀ + ((r j).1 : ℝ) / 6 =
            (Int.fract ((u₁ : ℝ) * t₀ + (r₀.1 : ℝ) / 6) + (j.1 : ℝ) / 6 +
              ((u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - k)) +
              ((⌊(u₁ : ℝ) * t₀ + (r₀.1 : ℝ) / 6⌋ + k - (qj : ℤ) : ℤ) : ℝ) := by
          rw [hdiv]; simp only [Int.fract]; push_cast; ring
        rw [hEq, distToInt_add_intCast]
        exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    -- The 3 shifts `r 0, r 1, r 2` have pairwise distinct residues mod 3, so `e₁` and `e₂`
    -- each eliminate at most 1 of them!
    have hr_mod3_inj : ∀ j₁ j₂ : Fin 3, (r j₁).1 % 3 = (r j₂).1 % 3 → j₁ = j₂ := by
      intro j₁ j₂ h
      dsimp only [r] at h
      have h1 : r₀.1 < 6 := r₀.2
      have h2 : j₁.1 < 3 := j₁.2
      have h3 : j₂.1 < 3 := j₂.2
      exact Fin.ext (by omega)
    let B₁ : Finset (Fin 3) := Finset.univ.filter (fun j =>
      distToInt ((e₁ : ℝ) * (t₀ + ((r j).1 : ℝ) / 6)) < 1 / 6)
    let B₂ : Finset (Fin 3) := Finset.univ.filter (fun j =>
      distToInt ((e₂ : ℝ) * (t₀ + ((r j).1 : ℝ) / 6)) < 1 / 6)
    have hB1 : B₁.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 =>
      hr_mod3_inj j₁ j₂ (even_mod6_bad_mod3_eq he1_2 he1_3
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hB2 : B₂.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 =>
      hr_mod3_inj j₁ j₂ (even_mod6_bad_mod3_eq he2_2 he2_3
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hcard : (B₁ ∪ B₂).card < (Finset.univ : Finset (Fin 3)).card := by
      calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
        _ ≤ 1 + 1 := add_le_add hB1 hB2
        _ < 3 := by norm_num
    obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_union, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hj_not
    exact ⟨t₀ + ((r j).1 : ℝ) / 6,
      by rw [distToInt_div6_shift ha6]; exact ha_ok,
      hj_not.1, hj_not.2, (hr_good_u j).1, (hr_good_u j).2⟩
  let s : ℕ := (u₂ - u₁).toNat
  have hs_pos : 0 < s := by dsimp only [s]; omega
  have hs_eq : (s : ℤ) = u₂ - u₁ := by dsimp only [s]; omega
  by_cases hsa : s ≤ a
  · -- Case 4A: `s ≤ a`, use `t₀ = 1 / (6 * a)`!
    let t₀ : ℝ := 1 / (6 * (a : ℝ))
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
    refine hwin t₀ ?_ ⟨0, ?_, ?_⟩
    · have : (a : ℝ) * t₀ = 1 / 6 := by dsimp only [t₀]; field_simp
      rw [this]; exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
    · have hsub : (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - (0 : ℤ) = (s : ℝ) / (6 * (a : ℝ)) := by
        have hsR : (s : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        dsimp only [t₀]; rw [Int.cast_zero, sub_zero, ← sub_mul, ← hsR]; ring
      rw [hsub]; positivity
    · have hsub : (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - (0 : ℤ) = (s : ℝ) / (6 * (a : ℝ)) := by
        have hsR : (s : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        dsimp only [t₀]; rw [Int.cast_zero, sub_zero, ← sub_mul, ← hsR]; ring
      rw [hsub, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (s : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hsa
      linarith
  · -- Case 4B: `s > a`, so `q = s / gcd(a, s) ≥ 2`; pick `k = q / 2` via Bezout!
    let g := Nat.gcd a s
    let q := s / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hs_pos
    have hq_ge2 : 2 ≤ q := by
      have hg_le : g ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a s)
      have hs_eq' : s = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
      nlinarith
    obtain ⟨m, hm⟩ := exists_bezout_mul_div a hs_pos (q / 2)
    let t₀ : ℝ := (m : ℝ) / (s : ℝ)
    refine hwin t₀ ?_ ⟨m, ?_, ?_⟩
    · have h1 := hm 1
      simp only [one_mul] at h1
      rw [show (a : ℝ) * t₀ = (a : ℝ) * ((m : ℝ) / (s : ℝ)) by rfl, h1]
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      refine le_distToInt_of_mem_Icc 0 ?_ ?_
      · simp only [Int.cast_zero, zero_add, Int.cast_natCast]
        rw [div_le_div_iff₀ (by norm_num) hqR]
        have : q ≤ 6 * (q / 2) := by omega
        have hR : (q : ℝ) ≤ 6 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · simp only [Int.cast_zero, zero_add, Int.cast_natCast]
        rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hqR (by norm_num)]
        have : 6 * (q / 2) ≤ 5 * q := by omega
        have hR : 6 * ((q / 2 : ℕ) : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast this
        linarith
    · have hEq : (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - (m : ℝ) = 0 := by
        have hsR : (s : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        have hsNe : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
        dsimp only [t₀]; rw [← sub_mul, ← hsR]; field_simp; ring
      linarith
    · have hEq : (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - (m : ℝ) = 0 := by
        have hsR : (s : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        have hsNe : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
        dsimp only [t₀]; rw [← sub_mul, ← hsR]; field_simp; ring
      linarith

/-- **Section 5 (`6 ∣ a`, 1 even, 3 odd):** Always admits a lonely time with gap `1/6`. -/
private theorem six_runners_one_div6_one_even {a e o₁ o₂ o₃ : ℕ}
    (ha0 : 0 < a) (ha6 : 6 ∣ a)
    (he2 : 2 ∣ e) (he3 : ¬ 3 ∣ e)
    (ho10 : 0 < o₁) (ho20 : 0 < o₂) (ho30 : 0 < o₃)
    (ho12 : o₁ ≠ o₂) (ho13 : o₁ ≠ o₃) (ho23 : o₂ ≠ o₃)
    (ho1_2 : ¬ 2 ∣ o₁) (ho1_3 : ¬ 3 ∣ o₁)
    (ho2_2 : ¬ 2 ∣ o₂) (ho2_3 : ¬ 3 ∣ o₂)
    (ho3_2 : ¬ 2 ∣ o₃) (ho3_3 : ¬ 3 ∣ o₃) :
    ∃ t : ℝ,
      (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₂ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₃ : ℝ) * t) := by
  -- Sort the three signed speeds `u₁ < u₂ < u₃` (`≡ 1 mod 6`).
  suffices hmain : ∀ (u₁ u₂ u₃ : ℤ), u₁ < u₂ → u₂ < u₃ →
      u₁ % 6 = 1 → u₂ % 6 = 1 → u₃ % 6 = 1 →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₃ : ℝ) * t) by
    let s₁ := signMod6 o₁
    let s₂ := signMod6 o₂
    let s₃ := signMod6 o₃
    have h12 : s₁ ≠ s₂ := signMod6_ne ho10 ho20 ho12
    have h13 : s₁ ≠ s₃ := signMod6_ne ho10 ho30 ho13
    have h23 : s₂ ≠ s₃ := signMod6_ne ho20 ho30 ho23
    have hm1 : s₁ % 6 = 1 := signMod6_emod o₁ ho1_2 ho1_3
    have hm2 : s₂ % 6 = 1 := signMod6_emod o₂ ho2_2 ho2_3
    have hm3 : s₃ % 6 = 1 := signMod6_emod o₃ ho3_2 ho3_3
    have hfin : ∀ {t : ℝ},
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) →
        (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t) →
        (1 : ℝ) / 6 ≤ distToInt ((s₁ : ℝ) * t) →
        (1 : ℝ) / 6 ≤ distToInt ((s₂ : ℝ) * t) →
        (1 : ℝ) / 6 ≤ distToInt ((s₃ : ℝ) * t) →
        ∃ t' : ℝ,
          (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t') ∧
          (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t') ∧
          (1 : ℝ) / 6 ≤ distToInt ((o₁ : ℝ) * t') ∧
          (1 : ℝ) / 6 ≤ distToInt ((o₂ : ℝ) * t') ∧
          (1 : ℝ) / 6 ≤ distToInt ((o₃ : ℝ) * t') := fun ha he hs1 hs2 hs3 =>
      ⟨_, ha, he, by rwa [distToInt_signMod6_mul] at hs1,
        by rwa [distToInt_signMod6_mul] at hs2, by rwa [distToInt_signMod6_mul] at hs3⟩
    rcases lt_or_gt_of_ne h12 with h12' | h21'
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · obtain ⟨t, ha, he, h1, h2, h3⟩ := hmain s₁ s₂ s₃ h12' h23' hm1 hm2 hm3
        exact hfin ha he h1 h2 h3
      · rcases lt_or_gt_of_ne h13 with h13' | h31'
        · obtain ⟨t, ha, he, h1, h3, h2⟩ := hmain s₁ s₃ s₂ h13' h32' hm1 hm3 hm2
          exact hfin ha he h1 h2 h3
        · obtain ⟨t, ha, he, h3, h1, h2⟩ := hmain s₃ s₁ s₂ h31' h12' hm3 hm1 hm2
          exact hfin ha he h1 h2 h3
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · obtain ⟨t, ha, he, h2, h1, h3⟩ := hmain s₂ s₁ s₃ h21' h13' hm2 hm1 hm3
        exact hfin ha he h1 h2 h3
      · rcases lt_or_gt_of_ne h23 with h23' | h32'
        · obtain ⟨t, ha, he, h2, h3, h1⟩ := hmain s₂ s₃ s₁ h23' h31' hm2 hm3 hm1
          exact hfin ha he h1 h2 h3
        · obtain ⟨t, ha, he, h3, h2, h1⟩ := hmain s₃ s₂ s₁ h32' h21' hm3 hm2 hm1
          exact hfin ha he h1 h2 h3
  intro u₁ u₂ u₃ hu12 hu23 hm1 hm2 hm3
  -- Helper: if `t₀` is good for `a` and `{u₁ t₀, u₂ t₀, u₃ t₀}` fits in an arc `[c, c + 1/3]` mod `1`,
  -- then 2 adjacent shifts `r₀, r₀ + 1` are good for `u₁, u₂, u₃`, and one survives `e`!
  have harc_win : ∀ (t₀ : ℝ), (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t₀) →
      (∃ c : ℝ, ∃ k₁ k₂ k₃ : ℤ,
        0 ≤ (u₁ : ℝ) * t₀ - c - k₁ ∧ (u₁ : ℝ) * t₀ - c - k₁ ≤ 1 / 3 ∧
        0 ≤ (u₂ : ℝ) * t₀ - c - k₂ ∧ (u₂ : ℝ) * t₀ - c - k₂ ≤ 1 / 3 ∧
        0 ≤ (u₃ : ℝ) * t₀ - c - k₃ ∧ (u₃ : ℝ) * t₀ - c - k₃ ≤ 1 / 3) →
      ∃ t : ℝ,
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * t) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u₃ : ℝ) * t) := by
    rintro t₀ ha_ok ⟨c, k₁, k₂, k₃, h1l, h1u, h2l, h2u, h3l, h3u⟩
    obtain ⟨r₀, hr0_lo, hr0_hi⟩ := exists_fin6_fract_mem c
    let r₁ : Fin 6 := r₀
    let r₂ : Fin 6 := ⟨(r₀.1 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hr_good : ∀ (u : ℤ) (k : ℤ), u % 6 = 1 →
        0 ≤ (u : ℝ) * t₀ - c - k → (u : ℝ) * t₀ - c - k ≤ 1 / 3 →
        (1 : ℝ) / 6 ≤ distToInt ((u : ℝ) * (t₀ + (r₁.1 : ℝ) / 6)) ∧
        (1 : ℝ) / 6 ≤ distToInt ((u : ℝ) * (t₀ + (r₂.1 : ℝ) / 6)) := by
      intro u k hm hlo hhi
      rw [distToInt_mod6_one_shift hm, distToInt_mod6_one_shift hm]
      constructor
      · have hEq : (u : ℝ) * t₀ + (r₁.1 : ℝ) / 6 =
            (Int.fract (c + (r₀.1 : ℝ) / 6) + ((u : ℝ) * t₀ - c - k)) +
              ((⌊c + (r₀.1 : ℝ) / 6⌋ + k : ℤ) : ℝ) := by
          dsimp only [r₁]; simp only [Int.fract]; push_cast; ring
        rw [hEq, distToInt_add_intCast]
        exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
      · let qr : ℕ := (r₀.1 + 1) / 6
        have hdiv : (r₂.1 : ℝ) / 6 = (r₀.1 : ℝ) / 6 + 1 / 6 - (qr : ℝ) := by
          have hdm : r₀.1 + 1 = qr * 6 + r₂.1 := by
            dsimp only [r₂, qr]; linarith [Nat.div_add_mod (r₀.1 + 1) 6]
          have hdmR : (r₀.1 : ℝ) + 1 = (qr : ℝ) * 6 + (r₂.1 : ℝ) := by
            exact_mod_cast hdm
          linarith
        have hEq : (u : ℝ) * t₀ + (r₂.1 : ℝ) / 6 =
            (Int.fract (c + (r₀.1 : ℝ) / 6) + 1 / 6 + ((u : ℝ) * t₀ - c - k)) +
              ((⌊c + (r₀.1 : ℝ) / 6⌋ + k - (qr : ℤ) : ℤ) : ℝ) := by
          rw [hdiv]; simp only [Int.fract]; push_cast; ring
        rw [hEq, distToInt_add_intCast]
        exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
    have hmod_ne : r₁.1 % 3 ≠ r₂.1 % 3 := by
      dsimp only [r₁, r₂]; have := r₀.2; omega
    by_cases he_r1 : (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * (t₀ + (r₁.1 : ℝ) / 6))
    · exact ⟨t₀ + (r₁.1 : ℝ) / 6,
        by rw [distToInt_div6_shift ha6]; exact ha_ok,
        he_r1,
        (hr_good u₁ k₁ hm1 h1l h1u).1,
        (hr_good u₂ k₂ hm2 h2l h2u).1,
        (hr_good u₃ k₃ hm3 h3l h3u).1⟩
    · push Not at he_r1
      have he_r2 : (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * (t₀ + (r₂.1 : ℝ) / 6)) := by
        by_contra h
        push Not at h
        exact hmod_ne (even_mod6_bad_mod3_eq he2 he3 he_r1 h)
      exact ⟨t₀ + (r₂.1 : ℝ) / 6,
        by rw [distToInt_div6_shift ha6]; exact ha_ok,
        he_r2,
        (hr_good u₁ k₁ hm1 h1l h1u).2,
        (hr_good u₂ k₂ hm2 h2l h2u).2,
        (hr_good u₃ k₃ hm3 h3l h3u).2⟩
  let s : ℕ := (u₃ - u₁).toNat
  have hs_pos : 0 < s := by dsimp only [s]; omega
  have hs_eq : (s : ℤ) = u₃ - u₁ := by dsimp only [s]; omega
  by_cases hs2a : s ≤ 2 * a
  · -- Case 5A: `u₃ - u₁ ≤ 2 * a`, use `t₀ = 1 / (6 * a)`!
    let t₀ : ℝ := 1 / (6 * (a : ℝ))
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
    have hdu3 : (u₃ : ℝ) * t₀ - (u₁ : ℝ) * t₀ ≤ 1 / 3 := by
      have hEq : (u₃ : ℝ) * t₀ - (u₁ : ℝ) * t₀ = (s : ℝ) / (6 * (a : ℝ)) := by
        have hsR : (s : ℝ) = (u₃ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        dsimp only [t₀]; rw [← sub_mul, ← hsR]; ring
      rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (s : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hs2a
      linarith
    have hdu2_lo : 0 ≤ (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ := by
      have : (u₁ : ℝ) < (u₂ : ℝ) := Int.cast_lt.mpr hu12
      have ht0 : 0 < t₀ := by dsimp only [t₀]; positivity
      nlinarith
    have hdu2_hi : (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ ≤ (u₃ : ℝ) * t₀ - (u₁ : ℝ) * t₀ := by
      have : (u₂ : ℝ) < (u₃ : ℝ) := Int.cast_lt.mpr hu23
      have ht0 : 0 < t₀ := by dsimp only [t₀]; positivity
      nlinarith
    refine harc_win t₀ ?_ ⟨(u₁ : ℝ) * t₀, 0, 0, 0,
      by simp, by simp, by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩
    have : (a : ℝ) * t₀ = 1 / 6 := by dsimp only [t₀]; field_simp
    rw [this]; exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
  · -- Case 5B: `s > 2 * a`, so `q = s / gcd(a, s) ≥ 3`; use `k = (q + 5) / 6` and `{m/s, 2m/s}`!
    let g := Nat.gcd a s
    let q := s / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hs_pos
    have hq_ge3 : 3 ≤ q := by
      have hg_le : g ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a s)
      have hs_eq' : s = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
      nlinarith
    let k : ℕ := (q + 5) / 6
    obtain ⟨m, hm⟩ := exists_bezout_mul_div a hs_pos k
    -- Helper: if `t₀ = c * m / s` is good for `a` and `‖(u₂ - u₁) * t₀‖ ≤ 1/3`, we win via `harc_win`!
    have hcollapse : ∀ (c : ℤ),
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((c * m : ℤ) : ℝ) / (s : ℝ))) →
        distToInt (((u₂ - u₁ : ℤ) : ℝ) * (((c * m : ℤ) : ℝ) / (s : ℝ))) ≤ 1 / 3 →
        ∃ t : ℝ,
          (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
          (1 : ℝ) / 6 ≤ distToInt ((e : ℝ) * t) ∧
          (1 : ℝ) / 6 ≤ distToInt ((u₁ : ℝ) * t) ∧
          (1 : ℝ) / 6 ≤ distToInt ((u₂ : ℝ) * t) ∧
          (1 : ℝ) / 6 ≤ distToInt ((u₃ : ℝ) * t) := by
      intro c ha_ok hd_le
      let t₀ : ℝ := ((c * m : ℤ) : ℝ) / (s : ℝ)
      have hu31 : (u₃ : ℝ) * t₀ - (u₁ : ℝ) * t₀ = ((c * m : ℤ) : ℝ) := by
        have hsR : (s : ℝ) = (u₃ : ℝ) - (u₁ : ℝ) := by exact_mod_cast hs_eq
        have hsNe : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
        dsimp only [t₀]; rw [← sub_mul, ← hsR]; field_simp
      obtain ⟨n, hn⟩ := exists_eq_abs_sub_intCast (((u₂ - u₁ : ℤ) : ℝ) * t₀)
      rw [hn] at hd_le
      have hdiff : ((u₂ - u₁ : ℤ) : ℝ) * t₀ = (u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ := by
        push_cast; ring
      rw [hdiff] at hd_le
      rcases le_total 0 ((u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - n) with hpos | hneg
      · -- `0 ≤ u₂ t₀ - u₁ t₀ - n ≤ 1/3`: arc starts at `u₁ t₀`!
        rw [abs_of_nonneg hpos] at hd_le
        exact harc_win t₀ ha_ok ⟨(u₁ : ℝ) * t₀, 0, n, c * m,
          by simp, by simp, hpos, hd_le, by linarith, by linarith⟩
      · -- `-1/3 ≤ u₂ t₀ - u₁ t₀ - n ≤ 0`: arc starts at `u₂ t₀`!
        have hle : -((u₂ : ℝ) * t₀ - (u₁ : ℝ) * t₀ - n) ≤ 1 / 3 := by
          rwa [abs_of_nonpos hneg] at hd_le
        have hu31' : (u₃ : ℝ) * t₀ - (u₁ : ℝ) * t₀ = (c : ℝ) * (m : ℝ) := by
          simpa using hu31
        exact harc_win t₀ ha_ok ⟨(u₂ : ℝ) * t₀, -n, 0, c * m - n,
          by push_cast; linarith, by push_cast; linarith,
          by simp, by simp, by push_cast; linarith, by push_cast; linarith⟩
    have ha_c1 : (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((1 * m : ℤ) : ℝ) / (s : ℝ))) := by
      rw [hm 1]
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      refine le_distToInt_of_mem_Icc 0 ?_ ?_
      · simp only [Int.cast_zero, zero_add, one_mul, Int.cast_natCast]
        rw [div_le_div_iff₀ (by norm_num) hqR]
        have : q ≤ 6 * k := by dsimp only [k]; omega
        have hR : (q : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast this
        linarith
      · simp only [Int.cast_zero, zero_add, one_mul, Int.cast_natCast]
        rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hqR (by norm_num)]
        have : 6 * k ≤ 5 * q := by dsimp only [k]; omega
        have hR : 6 * (k : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast this
        linarith
    have ha_c2 : (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((2 * m : ℤ) : ℝ) / (s : ℝ))) := by
      rw [hm 2]
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      refine le_distToInt_of_mem_Icc 0 ?_ ?_
      · simp only [Int.cast_zero, zero_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        rw [div_le_div_iff₀ (by norm_num) hqR]
        have : q ≤ 12 * k := by dsimp only [k]; omega
        have hR : (q : ℝ) ≤ 12 * (k : ℝ) := by exact_mod_cast this
        linarith
      · simp only [Int.cast_zero, zero_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hqR (by norm_num)]
        have : 12 * k ≤ 5 * q := by dsimp only [k]; omega
        have hR : 12 * (k : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast this
        linarith
    by_cases h1 : distToInt (((u₂ - u₁ : ℤ) : ℝ) * (((1 * m : ℤ) : ℝ) / (s : ℝ))) ≤ 1 / 3
    · exact hcollapse 1 ha_c1 h1
    · push Not at h1
      have h2 : distToInt (((u₂ - u₁ : ℤ) : ℝ) * (((2 * m : ℤ) : ℝ) / (s : ℝ))) ≤ 1 / 3 := by
        have hEq : ((u₂ - u₁ : ℤ) : ℝ) * (((2 * m : ℤ) : ℝ) / (s : ℝ)) =
            2 * (((u₂ - u₁ : ℤ) : ℝ) * (((1 * m : ℤ) : ℝ) / (s : ℝ))) := by
          push_cast; ring
        rw [hEq]
        exact le_of_lt (double_distToInt_lt_third h1)
      exact hcollapse 2 ha_c2 h2

/-- **Section 6 (`6 ∣ a`, 0 even, 4 odd):** Always admits a lonely time with gap `1/6`. -/
private theorem six_runners_one_div6_zero_even {a o₁ o₂ o₃ o₄ : ℕ}
    (ha0 : 0 < a) (ha6 : 6 ∣ a)
    (ho10 : 0 < o₁) (ho20 : 0 < o₂) (ho30 : 0 < o₃) (ho40 : 0 < o₄)
    (ho12 : o₁ ≠ o₂) (ho13 : o₁ ≠ o₃) (ho14 : o₁ ≠ o₄)
    (ho23 : o₂ ≠ o₃) (ho24 : o₂ ≠ o₄) (ho34 : o₃ ≠ o₄)
    (ho1_2 : ¬ 2 ∣ o₁) (ho1_3 : ¬ 3 ∣ o₁)
    (ho2_2 : ¬ 2 ∣ o₂) (ho2_3 : ¬ 3 ∣ o₂)
    (ho3_2 : ¬ 2 ∣ o₃) (ho3_3 : ¬ 3 ∣ o₃)
    (ho4_2 : ¬ 2 ∣ o₄) (ho4_3 : ¬ 3 ∣ o₄) :
    ∃ t : ℝ,
      (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₁ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₂ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₃ : ℝ) * t) ∧
      (1 : ℝ) / 6 ≤ distToInt ((o₄ : ℝ) * t) := by
  -- Work with a `Fin 4 → ℤ` of 4 distinct signed speeds all `≡ 1 (mod 6)`, then pick min & max!
  let u : Fin 4 → ℤ := ![signMod6 o₁, signMod6 o₂, signMod6 o₃, signMod6 o₄]
  have hu_mod : ∀ i : Fin 4, u i % 6 = 1 := by
    intro i; fin_cases i
    · exact signMod6_emod o₁ ho1_2 ho1_3
    · exact signMod6_emod o₂ ho2_2 ho2_3
    · exact signMod6_emod o₃ ho3_2 ho3_3
    · exact signMod6_emod o₄ ho4_2 ho4_3
  have hu_inj : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    all_goals first
      | exact absurd hij (signMod6_ne ho10 ho20 ho12)
      | exact absurd hij (signMod6_ne ho10 ho30 ho13)
      | exact absurd hij (signMod6_ne ho10 ho40 ho14)
      | exact absurd hij (signMod6_ne ho20 ho10 ho12.symm)
      | exact absurd hij (signMod6_ne ho20 ho30 ho23)
      | exact absurd hij (signMod6_ne ho20 ho40 ho24)
      | exact absurd hij (signMod6_ne ho30 ho10 ho13.symm)
      | exact absurd hij (signMod6_ne ho30 ho20 ho23.symm)
      | exact absurd hij (signMod6_ne ho30 ho40 ho34)
      | exact absurd hij (signMod6_ne ho40 ho10 ho14.symm)
      | exact absurd hij (signMod6_ne ho40 ho20 ho24.symm)
      | exact absurd hij (signMod6_ne ho40 ho30 ho34.symm)
  suffices hfin : ∃ t : ℝ,
      (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
      ∀ i : Fin 4, (1 : ℝ) / 6 ≤ distToInt ((u i : ℝ) * t) by
    obtain ⟨t, ha, hu⟩ := hfin
    exact ⟨t, ha,
      by simpa [u, distToInt_signMod6_mul] using hu 0,
      by simpa [u, distToInt_signMod6_mul] using hu 1,
      by simpa [u, distToInt_signMod6_mul] using hu 2,
      by simpa [u, distToInt_signMod6_mul] using hu 3⟩
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hmin_lt_max : u i_min < u i_max := by
    have hle : u i_min ≤ u i_max := hmin i_max (Finset.mem_univ _)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have h01 : u 0 ≠ u 1 := fun h => by
        have : (0 : Fin 4) = 1 := hu_inj h; exact absurd this (by decide)
      have h0 : u i_min ≤ u 0 ∧ u 0 ≤ u i_max := ⟨hmin 0 (Finset.mem_univ _), hmax 0 (Finset.mem_univ _)⟩
      have h1 : u i_min ≤ u 1 ∧ u 1 ≤ u i_max := ⟨hmin 1 (Finset.mem_univ _), hmax 1 (Finset.mem_univ _)⟩
      omega
    · exact hlt
  let s : ℕ := (u i_max - u i_min).toNat
  have hs_pos : 0 < s := by dsimp only [s]; omega
  have hs_eq : (s : ℤ) = u i_max - u i_min := by dsimp only [s]; omega
  by_cases hs3a : s ≤ 3 * a
  · -- Case 6A: `u i_max - u i_min ≤ 3 * a`, use `t₀ = 1 / (6 * a)` + `exists_fin6_fract_mem`!
    let t₀ : ℝ := 1 / (6 * (a : ℝ))
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_fin6_fract_mem ((u i_min : ℝ) * t₀)
    refine ⟨t₀ + (r.1 : ℝ) / 6, ?_, fun i => ?_⟩
    · rw [distToInt_div6_shift ha6]
      have : (a : ℝ) * t₀ = 1 / 6 := by dsimp only [t₀]; field_simp
      rw [this]; exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
    · rw [distToInt_mod6_one_shift (hu_mod i)]
      have hlo_i : 0 ≤ (u i : ℝ) * t₀ - (u i_min : ℝ) * t₀ := by
        have hle : (u i_min : ℝ) ≤ (u i : ℝ) := Int.cast_le.mpr (hmin i (Finset.mem_univ _))
        have ht0 : 0 < t₀ := by dsimp only [t₀]; positivity
        nlinarith
      have hhi_i : (u i : ℝ) * t₀ - (u i_min : ℝ) * t₀ ≤ 1 / 2 := by
        have hle : (u i : ℝ) ≤ (u i_max : ℝ) := Int.cast_le.mpr (hmax i (Finset.mem_univ _))
        have ht0 : 0 < t₀ := by dsimp only [t₀]; positivity
        have hspan : (u i_max : ℝ) * t₀ - (u i_min : ℝ) * t₀ = (s : ℝ) / (6 * (a : ℝ)) := by
          have hsR : (s : ℝ) = (u i_max : ℝ) - (u i_min : ℝ) := by exact_mod_cast hs_eq
          dsimp only [t₀]; rw [← sub_mul, ← hsR]; ring
        have hspan_le : (s : ℝ) / (6 * (a : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (s : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hs3a
          linarith
        nlinarith
      have hEq : (u i : ℝ) * t₀ + (r.1 : ℝ) / 6 =
          (Int.fract ((u i_min : ℝ) * t₀ + (r.1 : ℝ) / 6) +
            ((u i : ℝ) * t₀ - (u i_min : ℝ) * t₀)) +
            (⌊(u i_min : ℝ) * t₀ + (r.1 : ℝ) / 6⌋ : ℝ) := by
        simp only [Int.fract]; ring
      rw [hEq, distToInt_add_intCast]
      exact le_distToInt_of_mem_Icc 0 (by simp; linarith) (by simp; linarith)
  · -- Case 6B: `s > 3 * a`, so `q = s / gcd(a, s) ∉ {1, 3}` (i.e. `q = 2 ∨ 4 ≤ q`)!
    let g := Nat.gcd a s
    let q := s / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hs_pos
    have hq_ne13 : q = 2 ∨ 4 ≤ q := by
      have hg_le : g ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a s)
      have hs_eq' : s = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
      have hq_gt3 : 3 < q ∨ q = 2 := by
        by_contra h
        have hq_le3 : q ≤ 3 := by omega
        nlinarith
      omega
    obtain ⟨m, hm⟩ := exists_bezout_mul_div a hs_pos (q / 2)
    -- Extract the two remaining indices `j₁, j₂ ∈ Fin 4 \ {i_min, i_max}`!
    let rem : Finset (Fin 4) := Finset.univ.erase i_min |>.erase i_max
    have hne_mm : i_min ≠ i_max := fun h => by rw [h] at hmin_lt_max; exact lt_irrefl _ hmin_lt_max
    have hrem_card : rem.card = 2 := by
      have hmem : i_max ∈ (Finset.univ : Finset (Fin 4)).erase i_min :=
        Finset.mem_erase.mpr ⟨hne_mm.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨j₁, j₂, hj12, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hcov : ∀ i : Fin 4, i = i_min ∨ i = i_max ∨ i = j₁ ∨ i = j₂ := by
      intro i
      by_cases hi1 : i = i_min
      · exact Or.inl hi1
      by_cases hi2 : i = i_max
      · exact Or.inr (Or.inl hi2)
      have hmem : i ∈ rem :=
        Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩
      rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact Or.inr (Or.inr hmem)
    -- Both `c = 1` and `c = 3` keep `a` at distance `≥ 1/6`!
    have hq_pos : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have ha_c1 : (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((1 * m : ℤ) : ℝ) / (s : ℝ))) := by
      rw [hm 1]
      refine le_distToInt_of_mem_Icc 0 ?_ ?_
      · simp only [Int.cast_zero, zero_add, one_mul, Int.cast_natCast]
        rw [div_le_div_iff₀ (by norm_num) hqR]
        have : q ≤ 6 * (q / 2) := by omega
        have hR : (q : ℝ) ≤ 6 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · simp only [Int.cast_zero, zero_add, one_mul, Int.cast_natCast]
        rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hqR (by norm_num)]
        have : 6 * (q / 2) ≤ 5 * q := by omega
        have hR : 6 * ((q / 2 : ℕ) : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast this
        linarith
    have ha_c3 : (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((3 * m : ℤ) : ℝ) / (s : ℝ))) := by
      rw [hm 3]
      by_cases hq_even : q % 2 = 0
      · have hEq : (((3 * ((q / 2 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) = 1 / 2 + 1 := by
          have hq2 : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) := by
            have : q = 2 * (q / 2) := by omega
            exact_mod_cast this
          simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          have hqNe : (q : ℝ) ≠ 0 := ne_of_gt hqR
          field_simp; linarith
        rw [hEq, show (1 : ℝ) / 2 + 1 = 1 / 2 + ((1 : ℤ) : ℝ) by norm_num, distToInt_add_intCast,
          distToInt_half]
        norm_num
      · -- `q` is odd and `q ≠ 1, 3`, so `q ≥ 5`!
        have hq5 : 5 ≤ q := by omega
        refine le_distToInt_of_mem_Icc 1 ?_ ?_
        · simp only [Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num, div_le_div_iff₀ (by norm_num) hqR]
          have : 7 * q ≤ 18 * (q / 2) := by omega
          have hR : 7 * (q : ℝ) ≤ 18 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        · simp only [Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          rw [show (1 : ℝ) + 1 - 1 / 6 = 11 / 6 by norm_num, div_le_div_iff₀ hqR (by norm_num)]
          have : 18 * (q / 2) ≤ 11 * q := by omega
          have hR : 18 * ((q / 2 : ℕ) : ℝ) ≤ 11 * (q : ℝ) := by exact_mod_cast this
          linarith
    -- Apply the 4-line Triple-Gap Theorem to `(u i_min * t₀, u j₁ * t₀, u j₂ * t₀)` where `t₀ = m / s`!
    let t₀ : ℝ := (m : ℝ) / (s : ℝ)
    have hfinish_c : ∀ (c : ℤ) (r : Fin 6),
        (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * (((c * m : ℤ) : ℝ) / (s : ℝ))) →
        (1 : ℝ) / 6 ≤ distToInt ((c : ℝ) * ((u i_min : ℝ) * t₀) + (r.1 : ℝ) / 6) →
        (1 : ℝ) / 6 ≤ distToInt ((c : ℝ) * ((u j₁ : ℝ) * t₀) + (r.1 : ℝ) / 6) →
        (1 : ℝ) / 6 ≤ distToInt ((c : ℝ) * ((u j₂ : ℝ) * t₀) + (r.1 : ℝ) / 6) →
        ∃ t : ℝ,
          (1 : ℝ) / 6 ≤ distToInt ((a : ℝ) * t) ∧
          ∀ i : Fin 4, (1 : ℝ) / 6 ≤ distToInt ((u i : ℝ) * t) := by
      intro c r ha_ok hmin_ok hj1_ok hj2_ok
      let tc : ℝ := ((c * m : ℤ) : ℝ) / (s : ℝ)
      have htc : ∀ x : ℤ, (x : ℝ) * tc = (c : ℝ) * ((x : ℝ) * t₀) := by
        intro x; dsimp only [tc, t₀]; push_cast; ring
      refine ⟨tc + (r.1 : ℝ) / 6, by rw [distToInt_div6_shift ha6]; exact ha_ok, fun i => ?_⟩
      rw [distToInt_mod6_one_shift (hu_mod i), htc]
      rcases hcov i with hi | hi | hi | hi
      · rw [hi]; exact hmin_ok
      · rw [hi]
        have hEq : (c : ℝ) * ((u i_max : ℝ) * t₀) + (r.1 : ℝ) / 6 =
            ((c : ℝ) * ((u i_min : ℝ) * t₀) + (r.1 : ℝ) / 6) + ((c * m : ℤ) : ℝ) := by
          have hsR : (s : ℝ) = (u i_max : ℝ) - (u i_min : ℝ) := by exact_mod_cast hs_eq
          have hsNe : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
          dsimp only [t₀]; push_cast
          have : (u i_max : ℝ) = (u i_min : ℝ) + (s : ℝ) := by linarith
          rw [this]; field_simp; ring
        rw [hEq, distToInt_add_intCast]
        exact hmin_ok
      · rw [hi]; exact hj1_ok
      · rw [hi]; exact hj2_ok
    rcases exists_fin6_shift_single_or_triple ((u i_min : ℝ) * t₀) ((u j₁ : ℝ) * t₀)
        ((u j₂ : ℝ) * t₀) with ⟨r, h1, h2, h3⟩ | ⟨r, h1, h2, h3⟩
    · exact hfinish_c 1 r ha_c1 (by simpa using h1) (by simpa using h2) (by simpa using h3)
    · exact hfinish_c 3 r ha_c3 (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-! ### Assembly: `lonelyRunnerPosInt_five`, `lonelyRunnerConjecture_six`, `lonelyRunnerConjecture_le_six` -/

/-- **Five Moving Runners with Positive Integer Speeds (`k = 6`, gap `1/6`):**
for any five distinct positive integers `v₀, v₁, v₂, v₃, v₄`, there exists `t > 0` such that
`distToInt (v i * t) ≥ 1 / 6` for all `i : Fin 5`. -/
theorem lonelyRunnerPosInt_five : LonelyRunnerPosInt 5 ((1 : ℝ) / ((5 : ℕ) + 1)) := by
  have hmain : ∀ S : ℕ, ∀ v : Fin 5 → ℕ, (∑ i : Fin 5, v i) = S →
      Function.Injective v → (∀ i, 0 < v i) →
      ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 5, (1 : ℝ) / 6 ≤ distToInt ((v i : ℝ) * t) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro v hS hv_inj hv_pos
      classical
      -- Step 1: Reduction to `gcd = 1` (no `d ≥ 2` divides all five speeds)
      by_cases hcommon : ∃ d : ℕ, 2 ≤ d ∧ ∀ i : Fin 5, d ∣ v i
      · obtain ⟨d, hd2, hdvd⟩ := hcommon
        let w : Fin 5 → ℕ := fun i => v i / d
        have hw_eq : ∀ i, d * w i = v i := fun i => Nat.mul_div_cancel' (hdvd i)
        have hw_pos : ∀ i, 0 < w i := fun i =>
          Nat.div_pos (Nat.le_of_dvd (hv_pos i) (hdvd i)) (by omega)
        have hw_inj : Function.Injective w := fun i j hij =>
          hv_inj (by rw [← hw_eq i, ← hw_eq j, hij])
        have hw_sum_lt : (∑ i : Fin 5, w i) < S := by
          rw [← hS]
          have hsum_eq : d * (∑ i : Fin 5, w i) = ∑ i : Fin 5, v i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => hw_eq i
          have hw_sum_pos : 0 < ∑ i : Fin 5, w i :=
            Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
          nlinarith
        obtain ⟨t, ht, hdist⟩ := ih (∑ i, w i) hw_sum_lt w rfl hw_inj hw_pos
        have hdR : (0 : ℝ) < (d : ℝ) := by positivity
        refine ⟨t / (d : ℝ), div_pos ht hdR, fun i => ?_⟩
        have hmul : (v i : ℝ) * (t / (d : ℝ)) = (w i : ℝ) * t := by
          have hvR : (v i : ℝ) = (d : ℝ) * (w i : ℝ) := by exact_mod_cast (hw_eq i).symm
          rw [hvR]; field_simp
        rw [hmul]; exact hdist i
      -- Step 2: Partition `Fin 5` by divisibility by `3`
      let A3 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => 3 ∣ v i)
      let B3 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => ¬ 3 ∣ v i)
      have hcard_add : A3.card + B3.card = 5 := by
        have hdisj : Disjoint A3 B3 := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
        have hunion : A3 ∪ B3 = Finset.univ := by
          ext i; simp only [A3, B3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact em (3 ∣ v i)
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      -- Case `|A3| = 0`: `t = 1 / 3` works!
      by_cases hA3_0 : A3.card = 0
      · refine ⟨1 / 3, by norm_num, fun i => ?_⟩
        have hnot3 : ¬ 3 ∣ v i := by
          intro h3
          have hmem : i ∈ A3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3⟩
          have : 0 < A3.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have hndvd : ¬ ((3 : ℤ) ∣ (v i : ℤ)) := fun ⟨k, hk⟩ =>
          hnot3 ⟨k.toNat, by omega⟩
        have hge := distToInt_int_div_ge (q := 3) (a := (v i : ℤ)) (by norm_num) hndvd
        have hEq : (v i : ℝ) * (1 / 3 : ℝ) = ((v i : ℤ) : ℝ) / (3 : ℕ) := by push_cast; ring
        rw [hEq]; norm_num at hge ⊢; linarith
      -- Case `|A3| = 5`: contradicts `¬ hcommon` for `d = 3`!
      have hA3_ne5 : A3.card ≠ 5 := by
        intro h5
        apply hcommon
        refine ⟨3, by norm_num, fun i => ?_⟩
        have hA3_univ : A3 = Finset.univ :=
          Finset.eq_univ_of_card A3 (by simpa [Fintype.card_fin] using h5)
        have hmem : i ∈ A3 := hA3_univ.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      -- Case `|A3| = 3` or `|A3| = 4`: solve `A3` via `k = 4` or `k = 5` and shift by `r / 3`!
      by_cases hA3_34 : A3.card = 3 ∨ A3.card = 4
      · let eA : A3 ≃ Fin A3.card := Fintype.equivFinOfCardEq (Fintype.card_coe A3)
        let vA : Fin A3.card → ℕ := fun j => v (eA.symm j).1
        have hvA_inj : Function.Injective vA := fun j₁ j₂ h =>
          eA.symm.injective (Subtype.ext (hv_inj h))
        have hvA_pos : ∀ j, 0 < vA j := fun j => hv_pos _
        have hA_sol : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ j : Fin A3.card, (1 : ℝ) / 6 ≤ distToInt ((vA j : ℝ) * t₀) := by
          rcases hA3_34 with h3 | h4
          · let vA3 : Fin 3 → ℝ := fun j => (vA (j.cast h3.symm) : ℝ)
            have hinj3 : Function.Injective vA3 := fun a b hab =>
              Fin.ext (by simpa using congrArg Fin.val (hvA_inj (Nat.cast_injective hab)))
            have hpos3 : ∀ j : Fin 3, 0 < vA3 j := fun j => Nat.cast_pos.mpr (hvA_pos _)
            obtain ⟨t₀, ht₀, hd⟩ := lonelyRunnerPosReal_three vA3 hinj3 hpos3
            refine ⟨t₀, ht₀, fun j => ?_⟩
            have hdj := hd (j.cast h3)
            have hcast : vA3 (j.cast h3) = (vA j : ℝ) := by dsimp only [vA3]; congr 1
            rw [hcast] at hdj; norm_num at hdj; linarith
          · let vA4 : Fin 4 → ℕ := fun j => vA (j.cast h4.symm)
            have hinj4 : Function.Injective vA4 := fun a b hab =>
              Fin.ext (by simpa using congrArg Fin.val (hvA_inj hab))
            have hpos4 : ∀ j : Fin 4, 0 < vA4 j := fun j => hvA_pos _
            obtain ⟨t₀, ht₀, hd⟩ := lonelyRunnerPosInt_four vA4 hinj4 hpos4
            refine ⟨t₀, ht₀, fun j => ?_⟩
            have hdj := hd (j.cast h4)
            have hcast : vA4 (j.cast h4) = vA j := by dsimp only [vA4]; congr 1
            rw [hcast] at hdj; norm_num at hdj; linarith
        obtain ⟨t₀, ht₀, hA_dist⟩ := hA_sol
        let badAll : Finset (Fin 3) := B3.biUnion (fun i => badMod3 (v i) t₀)
        have hbad_lt : badAll.card < (Finset.univ : Finset (Fin 3)).card := by
          have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
          have hle : badAll.card ≤ B3.card := by
            calc badAll.card ≤ ∑ i ∈ B3, (badMod3 (v i) t₀).card := Finset.card_biUnion_le
              _ ≤ ∑ _i ∈ B3, 1 := Finset.sum_le_sum fun i hi =>
                  card_badMod3_le_one (Finset.mem_filter.mp hi).2 t₀
              _ = B3.card := by simp
          omega
        obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
        refine ⟨t₀ + (r.1 : ℝ) / 3, by positivity, fun i => ?_⟩
        by_cases hi3 : 3 ∣ v i
        · have hiA : i ∈ A3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
          obtain ⟨k, hk⟩ := hi3
          have hshift : (v i : ℝ) * (t₀ + (r.1 : ℝ) / 3) = (v i : ℝ) * t₀ + ((k * r.1 : ℕ) : ℝ) := by
            have : (v i : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
            rw [this]; push_cast; ring
          rw [hshift, distToInt_add_natCast]
          let j : Fin A3.card := eA ⟨i, hiA⟩
          have hvj : vA j = v i := by simp only [vA, j, Equiv.symm_apply_apply]
          simpa [hvj] using hA_dist j
        · have hiB : i ∈ B3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
          have hr_not_i : r ∉ badMod3 (v i) t₀ := fun h =>
            hr_not (Finset.mem_biUnion.mpr ⟨i, hiB, h⟩)
          simp only [badMod3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not_i
          exact hr_not_i
      -- Case `|A3| = 2, |B3| = 3`: apply Section 3 (`six_runners_two_div3`)!
      by_cases hA3_2 : A3.card = 2
      · have hB3_3 : B3.card = 3 := by omega
        obtain ⟨i₁, i₂, hi12, hA3_eq⟩ := Finset.card_eq_two.mp hA3_2
        obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, hB3_eq⟩ := Finset.card_eq_three.mp hB3_3
        have hmemA1 : i₁ ∈ A3 := by rw [hA3_eq]; simp
        have hmemA2 : i₂ ∈ A3 := by rw [hA3_eq]; simp
        have hmemB1 : j₁ ∈ B3 := by rw [hB3_eq]; simp
        have hmemB2 : j₂ ∈ B3 := by rw [hB3_eq]; simp
        have hmemB3 : j₃ ∈ B3 := by rw [hB3_eq]; simp
        have hdA1 : 3 ∣ v i₁ := (Finset.mem_filter.mp hmemA1).2
        have hdA2 : 3 ∣ v i₂ := (Finset.mem_filter.mp hmemA2).2
        have hdB1 : ¬ 3 ∣ v j₁ := (Finset.mem_filter.mp hmemB1).2
        have hdB2 : ¬ 3 ∣ v j₂ := (Finset.mem_filter.mp hmemB2).2
        have hdB3 : ¬ 3 ∣ v j₃ := (Finset.mem_filter.mp hmemB3).2
        -- Helper to solve unordered `(a₁, a₂, b₁, b₂, b₃)` by sorting `(a₁, a₂)` and `(b₁, b₂, b₃)`
        have hunord : ∀ (a₁ a₂ b₁ b₂ b₃ : ℕ),
            0 < a₁ → 0 < a₂ → a₁ ≠ a₂ → 3 ∣ a₁ → 3 ∣ a₂ →
            0 < b₁ → 0 < b₂ → 0 < b₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
            ¬ 3 ∣ b₁ → ¬ 3 ∣ b₂ → ¬ 3 ∣ b₃ →
            ∃ t : ℝ,
              (1 : ℝ) / 6 ≤ distToInt ((a₁ : ℝ) * t) ∧
              (1 : ℝ) / 6 ≤ distToInt ((a₂ : ℝ) * t) ∧
              (1 : ℝ) / 6 ≤ distToInt ((b₁ : ℝ) * t) ∧
              (1 : ℝ) / 6 ≤ distToInt ((b₂ : ℝ) * t) ∧
              (1 : ℝ) / 6 ≤ distToInt ((b₃ : ℝ) * t) := by
          intro a₁ a₂ b₁ b₂ b₃ ha10 ha20 ha12 ha1_3 ha2_3 hb10 hb20 hb30 hb12 hb13 hb23 hb1_3 hb2_3 hb3_3
          have hord_a : ∀ (x₁ x₂ : ℕ), 0 < x₁ → x₁ < x₂ → 3 ∣ x₁ → 3 ∣ x₂ →
              ∃ t : ℝ,
                (1 : ℝ) / 6 ≤ distToInt ((x₁ : ℝ) * t) ∧
                (1 : ℝ) / 6 ≤ distToInt ((x₂ : ℝ) * t) ∧
                (1 : ℝ) / 6 ≤ distToInt ((b₁ : ℝ) * t) ∧
                (1 : ℝ) / 6 ≤ distToInt ((b₂ : ℝ) * t) ∧
                (1 : ℝ) / 6 ≤ distToInt ((b₃ : ℝ) * t) := by
            intro x₁ x₂ hx10 hx12 hx1_3 hx2_3
            rcases lt_or_gt_of_ne hb12 with h12 | h21
            · rcases lt_or_gt_of_ne hb23 with h23 | h32
              · exact six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb10 h12 h23 hb1_3 hb2_3 hb3_3
              · rcases lt_or_gt_of_ne hb13 with h13 | h31
                · obtain ⟨t, h1, h2, h3, h5, h4⟩ :=
                    six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb10 h13 h32 hb1_3 hb3_3 hb2_3
                  exact ⟨t, h1, h2, h3, h4, h5⟩
                · obtain ⟨t, h1, h2, h5, h3, h4⟩ :=
                    six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb30 h31 h12 hb3_3 hb1_3 hb2_3
                  exact ⟨t, h1, h2, h3, h4, h5⟩
            · rcases lt_or_gt_of_ne hb13 with h13 | h31
              · obtain ⟨t, h1, h2, h4, h3, h5⟩ :=
                  six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb20 h21 h13 hb2_3 hb1_3 hb3_3
                exact ⟨t, h1, h2, h3, h4, h5⟩
              · rcases lt_or_gt_of_ne hb23 with h23 | h32
                · obtain ⟨t, h1, h2, h4, h5, h3⟩ :=
                    six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb20 h23 h31 hb2_3 hb3_3 hb1_3
                  exact ⟨t, h1, h2, h3, h4, h5⟩
                · obtain ⟨t, h1, h2, h5, h4, h3⟩ :=
                    six_runners_two_div3 hx10 hx12 hx1_3 hx2_3 hb30 h32 h21 hb3_3 hb2_3 hb1_3
                  exact ⟨t, h1, h2, h3, h4, h5⟩
          rcases lt_or_gt_of_ne ha12 with h12 | h21
          · exact hord_a a₁ a₂ ha10 h12 ha1_3 ha2_3
          · obtain ⟨t, h2, h1, h3, h4, h5⟩ := hord_a a₂ a₁ ha20 h21 ha2_3 ha1_3
            exact ⟨t, h1, h2, h3, h4, h5⟩
        obtain ⟨t, ht1, ht2, ht3, ht4, ht5⟩ := hunord (v i₁) (v i₂) (v j₁) (v j₂) (v j₃)
          (hv_pos i₁) (hv_pos i₂) (fun h => hi12 (hv_inj h)) hdA1 hdA2
          (hv_pos j₁) (hv_pos j₂) (hv_pos j₃)
          (fun h => hj12 (hv_inj h)) (fun h => hj13 (hv_inj h)) (fun h => hj23 (hv_inj h))
          hdB1 hdB2 hdB3
        refine exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by norm_num) ⟨t, fun i => ?_⟩
        by_cases hi3 : 3 ∣ v i
        · have hmem : i ∈ A3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
          rw [hA3_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact ht1
          · exact ht2
        · have hmem : i ∈ B3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
          rw [hB3_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact ht3
          · exact ht4
          · exact ht5
      -- Remaining case: `|A3| = 1`, `|B3| = 4`!
      have hA3_1 : A3.card = 1 := by omega
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA3_1
      have hi₀_mem : i₀ ∈ A3 := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      have hi₀_div3 : 3 ∣ v i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hnot3 : ∀ i : Fin 5, i ≠ i₀ → ¬ 3 ∣ v i := by
        intro i hne h3
        have hmem : i ∈ A3 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem
        exact hne hmem
      -- If `¬ 6 ∣ v i₀`, then NO speed is divisible by `6`, so `t = 1 / 6` works!
      by_cases hi₀_div6 : ¬ 6 ∣ v i₀
      · refine ⟨1 / 6, by norm_num, fun i => ?_⟩
        have hnot6 : ¬ 6 ∣ v i := by
          by_cases hi : i = i₀
          · exact hi ▸ hi₀_div6
          · intro ⟨k, hk⟩; exact hnot3 i hi ⟨2 * k, by omega⟩
        have hndvd : ¬ ((6 : ℤ) ∣ (v i : ℤ)) := fun ⟨k, hk⟩ =>
          hnot6 ⟨k.toNat, by omega⟩
        have hge := distToInt_int_div_ge (q := 6) (a := (v i : ℤ)) (by norm_num) hndvd
        have hEq : (v i : ℝ) * (1 / 6 : ℝ) = ((v i : ℤ) : ℝ) / (6 : ℕ) := by push_cast; ring
        rw [hEq]; exact hge
      push Not at hi₀_div6
      -- Now `6 ∣ v i₀` (so `2 ∣ v i₀`). Count even speeds among all 5 runners!
      let A2 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i)
      let B2 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => ¬ 2 ∣ v i)
      have hA2_add : A2.card + B2.card = 5 := by
        have hdisj : Disjoint A2 B2 := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
        have hunion : A2 ∪ B2 = Finset.univ := by
          ext i; simp only [A2, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact em (2 ∣ v i)
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      -- `|A2| ≠ 5` (contradicts `¬ hcommon` for `d = 2`)
      have hA2_ne5 : A2.card ≠ 5 := by
        intro h5
        apply hcommon
        refine ⟨2, le_rfl, fun i => ?_⟩
        have hA2_univ : A2 = Finset.univ :=
          Finset.eq_univ_of_card A2 (by simpa [Fintype.card_fin] using h5)
        have hmem : i ∈ A2 := by rw [hA2_univ]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      -- Case `|A2| = 4`: solve the 4 even speeds via `k = 5` and try `t₀` or `t₀ + 1/2`!
      by_cases hA2_4 : A2.card = 4
      · have hB2_1 : B2.card = 1 := by omega
        obtain ⟨j_odd, hj_odd_eq⟩ := Finset.card_eq_one.mp hB2_1
        have hj_odd_mem : j_odd ∈ B2 := by rw [hj_odd_eq]; exact Finset.mem_singleton_self j_odd
        have hj_odd_not2 : ¬ 2 ∣ v j_odd := (Finset.mem_filter.mp hj_odd_mem).2
        have hothers_even : ∀ i : Fin 5, i ≠ j_odd → 2 ∣ v i := by
          intro i hne
          by_contra h
          have hmem : i ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hj_odd_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        let vE : Fin 4 → ℕ := fun k => v (j_odd.succAbove k)
        have hvE_inj : Function.Injective vE := fun a b h =>
          j_odd.succAbove_right_injective (hv_inj h)
        have hvE_pos : ∀ k, 0 < vE k := fun k => hv_pos _
        obtain ⟨t₀, ht₀, hd₀⟩ := lonelyRunnerPosInt_four vE hvE_inj hvE_pos
        have heven_ok : ∀ (c : ℕ), ∀ i : Fin 5, i ≠ j_odd →
            (1 : ℝ) / 6 ≤ distToInt ((v i : ℝ) * (t₀ + (c : ℝ) / 2)) := by
          intro c i hne
          obtain ⟨q, hq⟩ := hothers_even i hne
          have hshift : (v i : ℝ) * (t₀ + (c : ℝ) / 2) = (v i : ℝ) * t₀ + ((q * c : ℕ) : ℝ) := by
            have : (v i : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
            rw [this]; push_cast; ring
          rw [hshift, distToInt_add_natCast]
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          have hk := hd₀ k
          norm_num at hk; linarith
        by_cases hodd0 : (1 : ℝ) / 6 ≤ distToInt ((v j_odd : ℝ) * t₀)
        · refine ⟨t₀, ht₀, fun i => ?_⟩
          by_cases hi : i = j_odd
          · exact hi ▸ hodd0
          · simpa using heven_ok 0 i hi
        · refine ⟨t₀ + 1 / 2, by positivity, fun i => ?_⟩
          by_cases hi : i = j_odd
          · rw [hi]
            have hodd_mod : v j_odd % 2 = 1 := by
              have := Nat.dvd_iff_mod_eq_zero.not.mp hj_odd_not2; omega
            have hshift : (v j_odd : ℝ) * (t₀ + 1 / 2) =
                ((v j_odd : ℝ) * t₀ + 1 / 2) + ((v j_odd / 2 : ℕ) : ℝ) := by
              have : v j_odd = 2 * (v j_odd / 2) + 1 := by omega
              have hR : (v j_odd : ℝ) = 2 * ((v j_odd / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
              rw [hR]; ring
            rw [hshift, distToInt_add_natCast, distToInt_add_half]
            push Not at hodd0; linarith
          · simpa using heven_ok 1 i hi
      -- Now `i₀ ∈ A2` (since `6 ∣ v i₀`), so `1 ≤ A2.card ≤ 3`!
      have hi₀_A2 : i₀ ∈ A2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, dvd_trans (by decide : 2 ∣ 6) hi₀_div6⟩
      let E : Finset (Fin 5) := A2.erase i₀
      have hE_card : E.card = A2.card - 1 := Finset.card_erase_of_mem hi₀_A2
      have hA2_pos : 1 ≤ A2.card := Finset.card_pos.mpr ⟨i₀, hi₀_A2⟩
      have hA2_le3 : A2.card ≤ 3 := by omega
      -- Split on `E.card ∈ {2, 1, 0}`: Sections 4, 5, 6!
      have hE_cases : E.card = 2 ∨ E.card = 1 ∨ E.card = 0 := by omega
      rcases hE_cases with hE2 | hE1 | hE0
      · -- Section 4: `E = {e₁, e₂}`, `B2 = {o₁, o₂}`!
        have hB2_2 : B2.card = 2 := by omega
        obtain ⟨k₁, k₂, hk12, hE_eq⟩ := Finset.card_eq_two.mp hE2
        obtain ⟨m₁, m₂, hm12, hB2_eq⟩ := Finset.card_eq_two.mp hB2_2
        have hk1_mem : k₁ ∈ E := by rw [hE_eq]; simp
        have hk2_mem : k₂ ∈ E := by rw [hE_eq]; simp
        have hm1_mem : m₁ ∈ B2 := by rw [hB2_eq]; simp
        have hm2_mem : m₂ ∈ B2 := by rw [hB2_eq]; simp
        have hk1_ne : k₁ ≠ i₀ := (Finset.mem_erase.mp hk1_mem).1
        have hk2_ne : k₂ ≠ i₀ := (Finset.mem_erase.mp hk2_mem).1
        have hk1_2 : 2 ∣ v k₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hk1_mem).2).2
        have hk2_2 : 2 ∣ v k₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hk2_mem).2).2
        have hm1_n2 : ¬ 2 ∣ v m₁ := (Finset.mem_filter.mp hm1_mem).2
        have hm2_n2 : ¬ 2 ∣ v m₂ := (Finset.mem_filter.mp hm2_mem).2
        have hm1_ne : m₁ ≠ i₀ := fun h => hm1_n2 (h ▸ (Finset.mem_filter.mp hi₀_A2).2)
        have hm2_ne : m₂ ≠ i₀ := fun h => hm2_n2 (h ▸ (Finset.mem_filter.mp hi₀_A2).2)
        obtain ⟨t, ht0, hte1, hte2, hto1, hto2⟩ := six_runners_one_div6_two_even
          (hv_pos i₀) hi₀_div6 hk1_2 (hnot3 k₁ hk1_ne) hk2_2 (hnot3 k₂ hk2_ne)
          (hv_pos m₁) (hv_pos m₂) (fun h => hm12 (hv_inj h))
          hm1_n2 (hnot3 m₁ hm1_ne) hm2_n2 (hnot3 m₂ hm2_ne)
        refine exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by norm_num) ⟨t, fun i => ?_⟩
        by_cases hi : i = i₀
        · exact hi ▸ ht0
        · by_cases hi2 : 2 ∣ v i
          · have hmem : i ∈ E := Finset.mem_erase.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩⟩
            rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact hte1
            · exact hte2
          · have hmem : i ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩
            rw [hB2_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact hto1
            · exact hto2
      · -- Section 5: `E = {e}`, `B2 = {o₁, o₂, o₃}`!
        have hB2_3 : B2.card = 3 := by omega
        obtain ⟨k₁, hE_eq⟩ := Finset.card_eq_one.mp hE1
        obtain ⟨m₁, m₂, m₃, hm12, hm13, hm23, hB2_eq⟩ := Finset.card_eq_three.mp hB2_3
        have hk1_mem : k₁ ∈ E := by rw [hE_eq]; simp
        have hm1_mem : m₁ ∈ B2 := by rw [hB2_eq]; simp
        have hm2_mem : m₂ ∈ B2 := by rw [hB2_eq]; simp
        have hm3_mem : m₃ ∈ B2 := by rw [hB2_eq]; simp
        have hk1_ne : k₁ ≠ i₀ := (Finset.mem_erase.mp hk1_mem).1
        have hk1_2 : 2 ∣ v k₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hk1_mem).2).2
        have hm1_n2 : ¬ 2 ∣ v m₁ := (Finset.mem_filter.mp hm1_mem).2
        have hm2_n2 : ¬ 2 ∣ v m₂ := (Finset.mem_filter.mp hm2_mem).2
        have hm3_n2 : ¬ 2 ∣ v m₃ := (Finset.mem_filter.mp hm3_mem).2
        have hm1_ne : m₁ ≠ i₀ := fun h => hm1_n2 (h ▸ (Finset.mem_filter.mp hi₀_A2).2)
        have hm2_ne : m₂ ≠ i₀ := fun h => hm2_n2 (h ▸ (Finset.mem_filter.mp hi₀_A2).2)
        have hm3_ne : m₃ ≠ i₀ := fun h => hm3_n2 (h ▸ (Finset.mem_filter.mp hi₀_A2).2)
        obtain ⟨t, ht0, hte, hto1, hto2, hto3⟩ := six_runners_one_div6_one_even
          (hv_pos i₀) hi₀_div6 hk1_2 (hnot3 k₁ hk1_ne)
          (hv_pos m₁) (hv_pos m₂) (hv_pos m₃)
          (fun h => hm12 (hv_inj h)) (fun h => hm13 (hv_inj h)) (fun h => hm23 (hv_inj h))
          hm1_n2 (hnot3 m₁ hm1_ne) hm2_n2 (hnot3 m₂ hm2_ne) hm3_n2 (hnot3 m₃ hm3_ne)
        refine exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by norm_num) ⟨t, fun i => ?_⟩
        by_cases hi : i = i₀
        · exact hi ▸ ht0
        · by_cases hi2 : 2 ∣ v i
          · have hmem : i ∈ E := Finset.mem_erase.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩⟩
            rw [hE_eq, Finset.mem_singleton] at hmem
            exact hmem ▸ hte
          · have hmem : i ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩
            rw [hB2_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact hto1
            · exact hto2
            · exact hto3
      · -- Section 6: `E = ∅`, all four `i₀.succAbove k` are odd and coprime to `3`!
        have hnot2 : ∀ i : Fin 5, i ≠ i₀ → ¬ 2 ∣ v i := by
          intro i hne h2
          have hmem : i ∈ E := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩⟩
          have : 0 < E.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        let j₀ : Fin 5 := i₀.succAbove 0
        let j₁ : Fin 5 := i₀.succAbove 1
        let j₂ : Fin 5 := i₀.succAbove 2
        let j₃ : Fin 5 := i₀.succAbove 3
        have hne_v : ∀ a b : Fin 4, a ≠ b → v (i₀.succAbove a) ≠ v (i₀.succAbove b) :=
          fun a b hab h => hab (i₀.succAbove_right_injective (hv_inj h))
        obtain ⟨t, ht0, hto0, hto1, hto2, hto3⟩ := six_runners_one_div6_zero_even
          (hv_pos i₀) hi₀_div6
          (hv_pos j₀) (hv_pos j₁) (hv_pos j₂) (hv_pos j₃)
          (hne_v 0 1 (by decide)) (hne_v 0 2 (by decide)) (hne_v 0 3 (by decide))
          (hne_v 1 2 (by decide)) (hne_v 1 3 (by decide)) (hne_v 2 3 (by decide))
          (hnot2 j₀ (i₀.succAbove_ne 0)) (hnot3 j₀ (i₀.succAbove_ne 0))
          (hnot2 j₁ (i₀.succAbove_ne 1)) (hnot3 j₁ (i₀.succAbove_ne 1))
          (hnot2 j₂ (i₀.succAbove_ne 2)) (hnot3 j₂ (i₀.succAbove_ne 2))
          (hnot2 j₃ (i₀.succAbove_ne 3)) (hnot3 j₃ (i₀.succAbove_ne 3))
        refine exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by norm_num) ⟨t, fun i => ?_⟩
        by_cases hi : i = i₀
        · exact hi ▸ ht0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          fin_cases k
          · exact hto0
          · exact hto1
          · exact hto2
          · exact hto3
  intro v hv_inj hv_pos
  obtain ⟨t, ht, hdist⟩ := hmain _ v rfl hv_inj hv_pos
  refine ⟨t, ht, fun i => ?_⟩
  have h6 : (1 : ℝ) / (((5 : ℕ) : ℝ) + 1) = (1 : ℝ) / 6 := by norm_num
  rw [h6]
  exact hdist i

/-- **Lonely Runner Conjecture for `k = 6` runners (arbitrary real speeds):**
proved by combining `lonelyRunnerPosInt_five` with the Bohman–Holzman–Kleitman
real-to-integer reduction (`lonelyRunnerConjecture_of_posInt`). -/
theorem lonelyRunnerConjecture_six : LonelyRunnerConjecture 6 := by
  apply lonelyRunnerConjecture_of_posInt 5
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
  | 5 => exact lonelyRunnerPosInt_five

/-- **Summary Theorem:** The Lonely Runner Conjecture holds for all `k ≤ 6` runners
with arbitrary distinct real speeds. -/
theorem lonelyRunnerConjecture_le_six {k : ℕ} (hk : k ≤ 6) : LonelyRunnerConjecture k := by
  match k with
  | 0 => exact lonelyRunnerConjecture_zero
  | 1 => exact lonelyRunnerConjecture_one
  | 2 => exact lonelyRunnerConjecture_two
  | 3 => exact lonelyRunnerConjecture_three
  | 4 => exact lonelyRunnerConjecture_four
  | 5 => exact lonelyRunnerConjecture_five
  | 6 => exact lonelyRunnerConjecture_six

end SixRunners

end LonelyRunner
