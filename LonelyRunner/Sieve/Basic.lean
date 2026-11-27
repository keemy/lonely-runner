module

public import LonelyRunner.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Sieve Engine — Definitions and Computational `distToInt` Lemmas

This file sets up the Rosenfeld / Trakulthongchai modular sieve for the Lonely Runner
Conjecture, for an arbitrary number `n` of moving runners:

* `HasLR v`: the tuple `v` of `n` positive integer speeds has a lonely time with gap `1/(n+1)`.
* `inB ell p x`: membership in the residue set `B(ℓ,p) = {0,…,ℓp-1} \ pℕ`.
* `isGcdCoprime`, `hasTimeWitness`, `isProper`, `isImproper`: the
  `(n,ℓ,p)`-properness predicate of Trakulthongchai (Definition 3 / Rosenfeld Lemma 6).
* Integer formulas for `distToInt (a / q)` used by the executable prime-gate checker.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Lonely-runner property for a single integer speed tuple -/

/-- The tuple `v` of `n` integer speeds has the lonely-runner property with gap `1/(n+1)`. -/
def HasLR {n : ℕ} (v : Fin n → ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, (1 : ℝ) / (n + 1) ≤ distToInt ((v i : ℝ) * t)

theorem lonelyRunnerPosInt_iff_hasLR (n : ℕ) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) ↔
      ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) → HasLR v :=
  Iff.rfl

theorem hasLR_of_posInt {n : ℕ} (H : LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) : HasLR v :=
  H v hinj hpos

/-- Scaling all speeds by `d > 0` preserves the lonely-runner property (time is divided by `d`). -/
theorem hasLR_mul {n d : ℕ} (hd : 0 < d) {v : Fin n → ℕ} (h : HasLR v) :
    HasLR (fun i => d * v i) := by
  obtain ⟨t, ht, hd'⟩ := h
  refine ⟨t / d, div_pos ht (Nat.cast_pos.mpr hd), fun i => ?_⟩
  have : ((d * v i : ℕ) : ℝ) * (t / d) = (v i : ℝ) * t := by
    push_cast
    field_simp
  rw [this]
  exact hd' i

theorem hasLR_of_mul {n d : ℕ} (hd : 0 < d) {v : Fin n → ℕ}
    (h : HasLR (fun i => d * v i)) : HasLR v := by
  obtain ⟨t, ht, hd'⟩ := h
  refine ⟨d * t, mul_pos (Nat.cast_pos.mpr hd) ht, fun i => ?_⟩
  have : (v i : ℝ) * (d * t) = ((d * v i : ℕ) : ℝ) * t := by
    push_cast
    ring
  rw [this]
  exact hd' i

theorem hasLR_mul_iff {n d : ℕ} (hd : 0 < d) {v : Fin n → ℕ} :
    HasLR (fun i => d * v i) ↔ HasLR v :=
  ⟨hasLR_of_mul hd, hasLR_mul hd⟩

/-! ### `distToInt` vs rounding and integer ratios -/

theorem distToInt_eq_abs_sub_round (x : ℝ) : distToInt x = |x - round x| := by
  unfold distToInt
  exact (abs_sub_round_eq_min x).symm

/-- Integer formula: `‖a / q‖ = min(a % q, q - a % q) / q`. -/
theorem distToInt_nat_div (a q : ℕ) (_hq : 0 < q) :
    distToInt ((a : ℝ) / q) = ((min (a % q) (q - a % q) : ℕ) : ℝ) / q := by
  rw [distToInt_eq_abs_sub_round, abs_sub_round_div_natCast_eq]

/-- Distance-to-integer of a lattice ratio, computed with a natural-number remainder. -/
def distToIntNat (a q : ℕ) : ℕ :=
  min (a % q) (q - a % q)

theorem distToInt_nat_div' (a q : ℕ) (hq : 0 < q) :
    distToInt ((a : ℝ) / q) = (distToIntNat a q : ℝ) / q :=
  distToInt_nat_div a q hq

theorem distToInt_mul_mod (t v q : ℕ) (hq : 0 < q) :
    distToInt (((t * v : ℕ) : ℝ) / q) = (distToIntNat (t * v) q : ℝ) / q :=
  distToInt_nat_div' (t * v) q hq

/-- `1/(n+1) ≤ ‖(t v)/q‖` iff `(n+1) * distToIntNat (t v) q ≥ q`. -/
theorem le_distToInt_nat_div_iff (n t v q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / (n + 1) ≤ distToInt (((t * v : ℕ) : ℝ) / q) ↔
      q ≤ (n + 1) * distToIntNat (t * v) q := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [distToInt_mul_mod t v q hq, div_le_div_iff₀ hn1 hqR, one_mul]
  rw [← Nat.cast_succ n, ← Nat.cast_mul, Nat.cast_le, mul_comm]

/-! ### Residue class `B(ℓ, p)` and properness -/

/-- Residue class `B(ℓ, p) = {0,…,ℓp − 1} \ pℕ`. -/
def inB (ell p x : ℕ) : Prop :=
  x < ell * p ∧ ¬ p ∣ x

theorem not_dvd_mod_of_not_dvd {ell p w : ℕ} (hw : ¬ p ∣ w) :
    ¬ p ∣ w % (ell * p) := by
  intro h
  apply hw
  have hlevel : p ∣ ell * p := dvd_mul_left p ell
  have hdecomp : w = ell * p * (w / (ell * p)) + w % (ell * p) :=
    (Nat.div_add_mod w (ell * p)).symm
  rw [hdecomp]
  exact Nat.dvd_add (hlevel.mul_right _) h

theorem inB_of_mod {ell p w : ℕ} (hp : 0 < p) (hell : 0 < ell) (hw : ¬ p ∣ w) :
    inB ell p (w % (ell * p)) :=
  ⟨Nat.mod_lt w (Nat.mul_pos hell hp), not_dvd_mod_of_not_dvd hw⟩

/-- Reducing a speed modulo the level `ℓ p` does not change `‖t · / (ℓ p)‖`. -/
theorem distToInt_mod_level (t v ell p : ℕ) :
    distToInt ((t : ℝ) * v / (ell * p : ℕ)) =
      distToInt ((t : ℝ) * (v % (ell * p) : ℕ) / (ell * p : ℕ)) := by
  set q := ell * p
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · have : (q : ℝ) = 0 := by exact_mod_cast hq0
    simp [this]
  have hqR : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  have hsplit : (v : ℝ) = (q : ℝ) * (v / q : ℕ) + (v % q : ℕ) := by
    have h := (Nat.div_add_mod v q).symm
    exact_mod_cast h
  have heq : (t : ℝ) * v / q = (t * (v / q) : ℕ) + (t : ℝ) * (v % q : ℕ) / q := by
    rw [hsplit, mul_add, add_div]
    congr 1
    field_simp [hqR]
    push_cast
    ring
  rw [heq, add_comm, distToInt_add_natCast]

/-- GCD of all speeds except index `i`. -/
def gcdExcept {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.erase i).gcd v

theorem gcdExcept_dvd {n : ℕ} {v : Fin n → ℕ} {i j : Fin n} (h : j ≠ i) :
    gcdExcept v i ∣ v j :=
  Finset.gcd_dvd (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

/-- Every `(n−1)`-subset of speeds is coprime to the level `ℓ p`. -/
def isGcdCoprime {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, Nat.gcd (gcdExcept v i) (ell * p) = 1

/-- Some grid time `t / (ℓ p)` is a lonely-runner witness for `v`. -/
def hasTimeWitness {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  ∃ t : ℕ, t < ell * p ∧
    ∀ i : Fin n, (1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * v i / (ell * p : ℕ))

/-- `(n, ℓ, p)`-properness (Trakulthongchai Definition 3): either some `(n−1)`-subset
shares a common factor with the level, or a grid time is a lonely-runner witness. -/
def isProper {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  (∃ i : Fin n, Nat.gcd (gcdExcept v i) (ell * p) ≠ 1) ∨ hasTimeWitness ell p v

/-- `(n, ℓ, p)`-improperness: residues in `B(ℓ,p)` that are not proper. -/
def isImproper {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  (∀ i, inB ell p (v i)) ∧ ¬ isProper ell p v

theorem isImproper_iff {n : ℕ} {ell p : ℕ} {v : Fin n → ℕ} :
    isImproper ell p v ↔
      (∀ i, inB ell p (v i)) ∧ isGcdCoprime ell p v ∧ ¬ hasTimeWitness ell p v := by
  constructor
  · rintro ⟨hB, hnp⟩
    rw [isProper, not_or, not_exists] at hnp
    refine ⟨hB, fun i => ?_, hnp.2⟩
    exact of_not_not (hnp.1 i)
  · rintro ⟨hB, hg, ht⟩
    refine ⟨hB, ?_⟩
    rw [isProper, not_or, not_exists]
    exact ⟨fun i => by simp [hg i], ht⟩

/-- GCD of all coordinates of `v`. -/
def speedGcd {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd v

theorem speedGcd_dvd {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : speedGcd v ∣ v i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem speedGcd_dvd_gcdExcept {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    speedGcd v ∣ gcdExcept v i :=
  Finset.gcd_mono (Finset.erase_subset i Finset.univ)

/-- Product of all speeds. -/
def speedProd {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, v i

theorem dvd_speedProd {n : ℕ} {v : Fin n → ℕ} {p : ℕ} {i : Fin n} (h : p ∣ v i) :
    p ∣ speedProd v := by
  classical
  unfold speedProd
  have : v i ∣ ∏ j : Fin n, v j := by
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
    exact Nat.dvd_mul_right _ _
  exact h.trans this

end LonelyRunner
