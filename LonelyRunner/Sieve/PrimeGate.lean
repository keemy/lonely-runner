module

public import LonelyRunner.Sieve.GcdShift
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Prime-gate soundness (Rosenfeld Lemma 6 / Trakulthongchai Lemma 5)

If there is no `(n, ell, p)`-improper tuple, then any injective positive counterexample
has `p` dividing the product of its speeds. The level `ell` may be any positive integer;
Rosenfeld's original statement is the case `ell = n + 1`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Indexing wrapper for `hasLR_of_gcdExcept` -/

/-- `hasLR_of_gcdExcept` is stated for `Fin (n+1)`. This is the same lemma for `Fin n`
with `n ≥ 3`, using `LonelyRunnerPosInt (n-1) (1/n)`. -/
theorem hasLR_of_gcdExcept_moving {n : ℕ} (hn : 3 ≤ n)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hprim : speedGcd v = 1) {i₀ : Fin n} (hg : 2 ≤ gcdExcept v i₀) : HasLR v := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 3) hn)).symm⟩
  subst hm
  have hm2 : 2 ≤ m := by omega
  have H' : LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
    simpa [Nat.add_one_sub_one] using H
  exact hasLR_of_gcdExcept hm2 H' hinj hpos hprim hg

/-! ### Primitive reduction -/

theorem speedGcd_pos {n : ℕ} {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i) (hn : 0 < n) :
    0 < speedGcd v := by
  have i : Fin n := ⟨0, hn⟩
  exact Nat.pos_of_dvd_of_pos (speedGcd_dvd v i) (hpos i)

theorem gcdExcept_pos {n : ℕ} {v : Fin n → ℕ} {i : Fin n}
    (hpos : ∀ j, 0 < v j) (hn : 2 ≤ n) : 0 < gcdExcept v i := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ne_of_apply_ne Fin.val (by simp)⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact Nat.pos_of_dvd_of_pos (gcdExcept_dvd hj) (hpos j)

theorem speedGcd_div {n : ℕ} {v : Fin n → ℕ} (hd : 0 < speedGcd v) :
    speedGcd (fun i => v i / speedGcd v) = 1 := by
  set d := speedGcd v
  set e := speedGcd (fun i => v i / d)
  have hde : d * e ∣ d := by
    refine Finset.dvd_gcd ?_
    intro i _
    have : d * e ∣ d * (v i / d) := mul_dvd_mul_left d (speedGcd_dvd _ i)
    rwa [Nat.mul_div_cancel' (speedGcd_dvd v i)] at this
  have : e ∣ 1 := (mul_dvd_mul_iff_left (ne_of_gt hd)).mp (by simpa [mul_one] using hde)
  exact Nat.dvd_one.mp this

theorem injective_div_speedGcd {n : ℕ} {v : Fin n → ℕ}
    (hinj : Function.Injective v) (_hd : 0 < speedGcd v) :
    Function.Injective (fun i => v i / speedGcd v) := by
  intro i j h
  apply hinj
  have hi := Nat.mul_div_cancel' (speedGcd_dvd v i)
  have hj := Nat.mul_div_cancel' (speedGcd_dvd v j)
  have h' : v i / speedGcd v = v j / speedGcd v := h
  rw [← hi, ← hj, h']

theorem div_speedGcd_pos {n : ℕ} {v : Fin n → ℕ} {i : Fin n} (hpos : 0 < v i) :
    0 < v i / speedGcd v := by
  have hdvd := speedGcd_dvd v i
  have hdpos : 0 < speedGcd v := Nat.pos_of_dvd_of_pos hdvd hpos
  exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) hdpos

theorem speedProd_mul {n d : ℕ} (v : Fin n → ℕ) :
    speedProd (fun i => d * v i) = d ^ n * speedProd v := by
  unfold speedProd
  simp [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Residue GCD transfer -/

theorem dvd_of_dvd_mod_level {d ell p w : ℕ}
    (hd : d ∣ ell * p) (hw : d ∣ w % (ell * p)) : d ∣ w := by
  have hdecomp : w = ell * p * (w / (ell * p)) + w % (ell * p) :=
    (Nat.div_add_mod w (ell * p)).symm
  rw [hdecomp]
  exact Nat.dvd_add (hd.mul_right _) hw

theorem gcd_gcdExcept_mod_dvd {n ell p : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    Nat.gcd (gcdExcept (fun j => v j % (ell * p)) i) (ell * p) ∣
      Nat.gcd (gcdExcept v i) (ell * p) := by
  apply Nat.dvd_gcd
  · have hL := Nat.gcd_dvd_left (gcdExcept (fun j => v j % (ell * p)) i) (ell * p)
    have hR := Nat.gcd_dvd_right (gcdExcept (fun j => v j % (ell * p)) i) (ell * p)
    refine Finset.dvd_gcd ?_
    intro j hj
    rw [Finset.mem_erase] at hj
    exact dvd_of_dvd_mod_level hR (hL.trans (gcdExcept_dvd hj.1))
  · exact Nat.gcd_dvd_right _ _

theorem gcd_gcdExcept_mod_ne_one {n ell p : ℕ} {v : Fin n → ℕ} {i : Fin n}
    (h : Nat.gcd (gcdExcept (fun j => v j % (ell * p)) i) (ell * p) ≠ 1) :
    Nat.gcd (gcdExcept v i) (ell * p) ≠ 1 := by
  intro h1
  have hdvd := gcd_gcdExcept_mod_dvd (v := v) (ell := ell) (p := p) i
  rw [h1] at hdvd
  exact h (Nat.dvd_one.mp hdvd)

theorem two_le_gcdExcept_of_gcd_ne_one {n ell p : ℕ} (hell : 0 < ell) (hp : 0 < p)
    {v : Fin n → ℕ} {i : Fin n} (hpos : ∀ j, 0 < v j) (hn : 2 ≤ n)
    (h : Nat.gcd (gcdExcept v i) (ell * p) ≠ 1) : 2 ≤ gcdExcept v i := by
  set g := Nat.gcd (gcdExcept v i) (ell * p)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hell hp)
  have hg2 : 2 ≤ g := by omega
  have hexc : 0 < gcdExcept v i := gcdExcept_pos hpos hn
  exact le_trans hg2 (Nat.le_of_dvd hexc (Nat.gcd_dvd_left _ _))

/-! ### Time-witness ⇒ `HasLR` -/

theorem hasLR_of_hasTimeWitness {n ell p : ℕ} (hn : 0 < n) (hlevel : 0 < ell * p)
    {v : Fin n → ℕ} (hw : hasTimeWitness ell p v) : HasLR v := by
  obtain ⟨t, _, hd⟩ := hw
  have i0 : Fin n := ⟨0, hn⟩
  have htpos : 0 < t := by
    by_contra ht0
    have ht00 : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hdist := hd i0
    simp [ht00] at hdist
    have hpos' : (0 : ℝ) < 1 / (n + 1) := one_div_pos.mpr (by positivity)
    linarith
  refine ⟨(t : ℝ) / (ell * p : ℕ),
    div_pos (Nat.cast_pos.mpr htpos) (Nat.cast_pos.mpr hlevel), fun i => ?_⟩
  have hmul : (v i : ℝ) * ((t : ℝ) / (ell * p : ℕ)) =
      (t : ℝ) * v i / (ell * p : ℕ) := by
    ring
  rw [hmul]
  exact hd i

/-! ### Main lemma -/

/-- **Rosenfeld Lemma 6 / Trakulthongchai Lemma 5.**
If `n ≥ 3`, the `(n-1)`-runner case holds, and there is no `(n, ell, p)`-improper
tuple, then every injective positive counterexample is divisible by `p` in some
coordinate (hence `p` divides the speed product). -/
theorem dvd_speedProd_of_not_hasLR_of_no_improper
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    (hI : ∀ w : Fin n → ℕ, ¬ isImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v := by
  by_contra hnd
  let d := speedGcd v
  have hdpos : 0 < d := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / d
  have hv : ∀ i, v i = d * v' i := fun i =>
    (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hdpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hdpos
  have hnot' : ¬ HasLR v' := by
    intro hLR
    apply hnot
    have : v = fun i => d * v' i := funext hv
    rw [this]
    exact hasLR_mul hdpos hLR
  have hnd' : ¬ p ∣ speedProd v' := by
    intro hp'
    apply hnd
    have hprod : speedProd v = d ^ n * speedProd v' := by
      have : v = fun i => d * v' i := funext hv
      rw [this, speedProd_mul]
    rw [hprod]
    exact dvd_mul_of_dvd_right hp' _
  let r : Fin n → ℕ := fun i => v' i % (ell * p)
  have hB : ∀ i, inB ell p (r i) := fun i =>
    inB_of_mod hp hell fun hpdiv => hnd' (dvd_speedProd hpdiv)
  have hproper : isProper ell p r := by
    have hni := hI r
    unfold isImproper at hni
    exact of_not_not ((not_and.mp hni) hB)
  rcases hproper with hgcd | hwit
  · obtain ⟨i, hi⟩ := hgcd
    have hne : Nat.gcd (gcdExcept v' i) (ell * p) ≠ 1 :=
      gcd_gcdExcept_mod_ne_one hi
    have hg : 2 ≤ gcdExcept v' i :=
      two_le_gcdExcept_of_gcd_ne_one hell hp hpos' (le_trans (by norm_num : 2 ≤ 3) hn) hne
    exact hnot' (hasLR_of_gcdExcept_moving hn H hinj' hpos' hprim hg)
  · have hwit' : hasTimeWitness ell p v' := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v' i) ell p] at this
    exact hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hp) hwit')

/-- Rosenfeld's original statement: emptiness of `I(n, n+1, p)` forces `p` to divide
the speed product of any injective positive counterexample. -/
theorem dvd_speedProd_of_not_hasLR_of_no_improper_succ
    {n p : ℕ} (hn : 3 ≤ n) (hp : 0 < p)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    (hI : ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_improper hn (Nat.succ_pos n) hp H hI hinj hpos hnot

end LonelyRunner
