module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fiber inclusion (Trakulthongchai Lemma 7)

If `m = c * ell`, then `(n, m, p)`-improper tuples reduce modulo `ell * p` to
`(n, ell, p)`-improper tuples. Equivalently, properness lifts along the fiber
`u i = v i + a i * ell * p` with `a i < c`.
-/

namespace LonelyRunner

open scoped BigOperators

/-- Clearing the fiber scaling: `c t (v + a q) / (c q) = t v / q + a t`. -/
theorem lift_time_eq (c t v a ell p : ℕ) (hc : 0 < c) (hq : 0 < ell * p) :
    ((c * t : ℕ) : ℝ) * (v + a * (ell * p) : ℕ) / (((c * ell) * p : ℕ) : ℝ) =
      (t : ℝ) * v / (ell * p : ℕ) + (a * t : ℕ) := by
  have hassoc : ((c * ell) * p : ℕ) = c * (ell * p) := by
    simp [mul_assoc]
  rw [hassoc]
  let q : ℝ := (ell * p : ℕ)
  let cR : ℝ := c
  let tR : ℝ := t
  let vR : ℝ := v
  let aR : ℝ := a
  have hqR : q ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  have hcR : cR ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc)
  have hleft :
      ((c * t : ℕ) : ℝ) * (v + a * (ell * p) : ℕ) / ((c * (ell * p) : ℕ) : ℝ) =
        cR * tR * (vR + aR * q) / (cR * q) := by
    simp [cR, tR, vR, aR, q]
  have hright : (t : ℝ) * v / (ell * p : ℕ) + (a * t : ℕ) = tR * vR / q + aR * tR := by
    simp [tR, vR, aR, q]
  rw [hleft, hright]
  field_simp [hcR, hqR]

/-- A grid witness at level `ell` scales to a grid witness at level `c * ell`. -/
theorem hasTimeWitness_lift {n ell p c : ℕ} (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    {v a : Fin n → ℕ} (h : hasTimeWitness ell p v) :
    hasTimeWitness (c * ell) p (fun i => v i + a i * (ell * p)) := by
  obtain ⟨t, ht, hd⟩ := h
  refine ⟨c * t, ?_, fun i => ?_⟩
  · have hlt : c * t < c * (ell * p) := Nat.mul_lt_mul_of_pos_left ht hc
    simpa [mul_assoc] using hlt
  · have hq : 0 < ell * p := Nat.mul_pos hell hp
    have heq := lift_time_eq c t (v i) (a i) ell p hc hq
    rw [heq, add_comm, distToInt_add_natCast]
    simpa [add_comm] using hd i

/-- A GCD obstruction at level `ell` remains a GCD obstruction at level `c * ell`. -/
theorem gcdExcept_lift_ne_one {n ell p c : ℕ} {v a : Fin n → ℕ} {i : Fin n}
    (h : Nat.gcd (gcdExcept v i) (ell * p) ≠ 1) :
    Nat.gcd (gcdExcept (fun j => v j + a j * (ell * p)) i) ((c * ell) * p) ≠ 1 := by
  intro h1
  apply h
  set d := Nat.gcd (gcdExcept v i) (ell * p)
  have hd_left : d ∣ gcdExcept v i := Nat.gcd_dvd_left _ _
  have hd_right : d ∣ ell * p := Nat.gcd_dvd_right _ _
  have hd_mp : d ∣ (c * ell) * p := by
    have : ell * p ∣ (c * ell) * p := by
      rw [mul_assoc]
      exact dvd_mul_left _ _
    exact hd_right.trans this
  have hd_u : d ∣ gcdExcept (fun j => v j + a j * (ell * p)) i := by
    refine Finset.dvd_gcd ?_
    intro j hj
    rw [Finset.mem_erase] at hj
    have hdv : d ∣ v j := hd_left.trans (gcdExcept_dvd hj.1)
    exact Nat.dvd_add hdv (hd_right.mul_left (a j))
  have : d ∣ Nat.gcd (gcdExcept (fun j => v j + a j * (ell * p)) i) ((c * ell) * p) :=
    Nat.dvd_gcd hd_u hd_mp
  rw [h1] at this
  exact Nat.dvd_one.mp this

/-- **Trakulthongchai Lemma 7 (properness lifts).**
If `m = c * ell` and `u i = v i + a i * ell * p` with `a i < c`, then
`isProper ell p v` implies `isProper m p u`. -/
theorem isProper_lift {n ell p c : ℕ} (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    {v a : Fin n → ℕ} (_ha : ∀ i, a i < c) (h : isProper ell p v) :
    isProper (c * ell) p (fun i => v i + a i * (ell * p)) := by
  rcases h with hgcd | hwit
  · left
    obtain ⟨i, hi⟩ := hgcd
    exact ⟨i, gcdExcept_lift_ne_one hi⟩
  · right
    exact hasTimeWitness_lift hell hp hc hwit

/-- **Trakulthongchai Lemma 7 (fiber inclusion).**
`I(n, c * ell, p) ⊆ δ_{c*ell} I(n, ell, p)`: an improper tuple at the finer level
reduces modulo `ell * p` to an improper tuple at the coarser level. -/
theorem isImproper_of_mod {n ell p c : ℕ} (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    {u : Fin n → ℕ} (h : isImproper (c * ell) p u) :
    isImproper ell p (fun i => u i % (ell * p)) := by
  obtain ⟨hB, hnp⟩ := h
  have hq : 0 < ell * p := Nat.mul_pos hell hp
  refine ⟨fun i => inB_of_mod hp hell (hB i).2, ?_⟩
  intro hproper
  apply hnp
  let v : Fin n → ℕ := fun i => u i % (ell * p)
  let a : Fin n → ℕ := fun i => u i / (ell * p)
  have ha : ∀ i, a i < c := by
    intro i
    rw [Nat.div_lt_iff_lt_mul hq]
    have : u i < (c * ell) * p := (hB i).1
    simpa [mul_assoc] using this
  have hu : u = fun i => v i + a i * (ell * p) := by
    ext i
    dsimp [v, a]
    calc u i
        = (ell * p) * (u i / (ell * p)) + u i % (ell * p) :=
            (Nat.div_add_mod (u i) (ell * p)).symm
      _ = (u i / (ell * p)) * (ell * p) + u i % (ell * p) := by rw [mul_comm]
      _ = u i % (ell * p) + (u i / (ell * p)) * (ell * p) := add_comm _ _
  have hlift := isProper_lift hell hp hc ha hproper
  rwa [← hu] at hlift

end LonelyRunner
