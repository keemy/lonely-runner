module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.PrimeGate
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Prime-power extra divisibility (`PrimePowerGate`)

Formalizes two layers of prime-power divisibility gates and their logarithmic `ln D`
assembly lemmas:

1. **Coordinatewise composite gates** (`dvd_speedProd_of_no_extImproper_pow`,
   `dvd_speedProd_of_no_improper_pow`, `dvd_speedProd_of_no_extImproper_prime_pow`):
   directly instantiate `PrimeGate` / `CompositeElim` at `p = q ^ e`.
2. **Product-nondivisible Prime-Power Rosenfeld Lemma 6** (`inBProd`, `isPrimePowImproper`,
   `isExtPrimePowImproper`, `dvd_speedProd_of_no_primePowImproper`,
   `dvd_speedProd_of_no_extPrimePowImproper`):
   replaces coordinatewise `¬ q ^ e ∣ w i` with the strictly tighter product condition
   `¬ q ^ e ∣ speedProd w` (equivalently `∑ i, (w i).factorization q < e`), automatically
   discarding all `q`-block tuples with `∑ v_q ≥ e` since they already satisfy `q ^ e ∣ speedProd v`.
   Includes structural bounds (`card_dvd_lt_of_inBProd_pow`,
   `exists_dvd_of_isPrimePowImproper`, `exists_unique_dvd_of_isPrimePowImproper_sq`),
   orbit symmetries (`isExtPrimePowImproper_comp_perm`, `isExtPrimePowImproper_signFlip`,
   `isExtPrimePowImproper_unitScale`), level descent (`isExtPrimePowImproper_of_dvd_level`),
   and CRT factoring (`crt_lift_factors_extPrimePowImproper`).
3. **Logarithmic `ln D` glue lemmas** (`log_lcm_pow_of_gcd_eq_pow`,
   `log_lcm_pow_of_coprime`, `log_speedProd_ge_add_primePow`,
   `log_speedProd_ge_add_coprime_primePow`, `log_speedProd_ge_lcm_mul_primes`)
   and concrete `k = 20` (`n = 19`) / `k = 21` (`n = 20`) prime-power modulus certificates
   (`49, 121, 169, 289, 361` and `343`), while retaining all `n = 10..18` extra prime-power
   definitions and certificates.

All proofs are pure-kernel (`0` `sorry`, `0` `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Gates at a (possibly composite) modulus `p = q ^ e` -/

/-- Prime-power form of the extended gate: `p` may be `q ^ e`. -/
theorem dvd_speedProd_of_no_extImproper_pow
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_extImproper hn hell hp Hprev hI hinj hpos hnot

/-- Prime-power form of Rosenfeld's original gate: `p` may be `q ^ e`. -/
theorem dvd_speedProd_of_no_improper_pow
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    (hI : ∀ w : Fin n → ℕ, ¬ isImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_improper hn hell hp H hI hinj hpos hnot

/-- Specialized to `p = q ^ e`. -/
theorem dvd_speedProd_of_no_extImproper_prime_pow
    {n ell q e : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtImproper ell (q ^ e) w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : q ^ e ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_pow hn hell (Nat.pow_pos hq) Hprev hI hinj hpos hnot

/-! ### Product-nondivisible Prime-Power Rosenfeld Lemma 6 -/

/-- Residue tuples modulo `ell * p` whose speed product is not divisible by `p`.
For `p = q ^ e` (`q` prime, `e ≥ 2`), this eliminates every `q`-block tuple with
`∑ i, (w i).factorization q ≥ e` at the definition level. -/
def inBProd {n : ℕ} (ell p : ℕ) (w : Fin n → ℕ) : Prop :=
  (∀ i, w i < ell * p) ∧ ¬ p ∣ speedProd w

/-- Prime-power improperness at level `ell` and modulus `q ^ e`:
product-nondivisible residues `< ell * q ^ e` that are not `(ell, q ^ e)`-proper. -/
def isPrimePowImproper {n : ℕ} (ell q e : ℕ) (w : Fin n → ℕ) : Prop :=
  inBProd ell (q ^ e) w ∧ ¬ isProper ell (q ^ e) w

/-- Extended prime-power improperness at level `ell` and modulus `q ^ e`
(including Allikvere Lemma 4.6 few-exception prime shifts for `d ∣ ell * q ^ e`). -/
def isExtPrimePowImproper {n : ℕ} (ell q e : ℕ) (w : Fin n → ℕ) : Prop :=
  inBProd ell (q ^ e) w ∧ ¬ isExtProper ell (q ^ e) w

theorem inB_of_inBProd {n ell p : ℕ} {w : Fin n → ℕ} (h : inBProd ell p w) (i : Fin n) :
    inB ell p (w i) :=
  ⟨h.1 i, fun hdvd => h.2 (dvd_speedProd hdvd)⟩

theorem ne_zero_of_inBProd {n ell p : ℕ} {w : Fin n → ℕ} (h : inBProd ell p w) (i : Fin n) :
    w i ≠ 0 :=
  fun h0 => h.2 (dvd_speedProd (h0 ▸ dvd_zero p))

theorem isPrimePowImproper_of_isExtPrimePowImproper {n ell q e : ℕ} {w : Fin n → ℕ}
    (h : isExtPrimePowImproper ell q e w) : isPrimePowImproper ell q e w :=
  ⟨h.1, fun hp => h.2 (Or.inl hp)⟩

theorem isExtImproper_of_isExtPrimePowImproper {n ell q e : ℕ} {w : Fin n → ℕ}
    (h : isExtPrimePowImproper ell q e w) : isExtImproper ell (q ^ e) w :=
  ⟨inB_of_inBProd h.1, h.2⟩

theorem isImproper_of_isPrimePowImproper {n ell q e : ℕ} {w : Fin n → ℕ}
    (h : isPrimePowImproper ell q e w) : isImproper ell (q ^ e) w :=
  ⟨inB_of_inBProd h.1, h.2⟩

/-- Reducing every coordinate modulo `ell * p` preserves `speedProd` modulo `p`. -/
theorem speedProd_mod_modEq {n ell p : ℕ} (v : Fin n → ℕ) :
    speedProd (fun i => v i % (ell * p)) ≡ speedProd v [MOD p] := by
  classical
  unfold speedProd
  have haux : ∀ s : Finset (Fin n),
      (∏ i ∈ s, v i % (ell * p)) ≡ (∏ i ∈ s, v i) [MOD p] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq.rfl]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_mod : v a % (ell * p) ≡ v a [MOD p] :=
        Nat.mod_mod_of_dvd (v a) (dvd_mul_left p ell)
      exact ha_mod.mul ih
  exact haux Finset.univ

theorem dvd_speedProd_mod_iff {n ell p : ℕ} (v : Fin n → ℕ) :
    p ∣ speedProd (fun i => v i % (ell * p)) ↔ p ∣ speedProd v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, speedProd_mod_modEq v]

theorem inBProd_of_mod {n ell p : ℕ} (hp : 0 < p) (hell : 0 < ell)
    {v : Fin n → ℕ} (hnd : ¬ p ∣ speedProd v) :
    inBProd ell p (fun i => v i % (ell * p)) :=
  ⟨fun _ => Nat.mod_lt _ (Nat.mul_pos hell hp), mt (dvd_speedProd_mod_iff v).mp hnd⟩

/-- Valuation characterization of `¬ q ^ e ∣ speedProd w` for prime `q`. -/
theorem not_pow_dvd_speedProd_iff_sum_factorization_lt
    {n q e : ℕ} (hq : Nat.Prime q) {w : Fin n → ℕ} (hpos : ∀ i, w i ≠ 0) :
    ¬ q ^ e ∣ speedProd w ↔ ∑ i : Fin n, (w i).factorization q < e := by
  have hprod_ne : speedProd w ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hpos i
  rw [hq.pow_dvd_iff_le_factorization hprod_ne, not_le]
  have hfac : (speedProd w).factorization q = ∑ i : Fin n, (w i).factorization q := by
    unfold speedProd
    rw [Nat.factorization_prod (fun i _ => hpos i)]
    simp
  rw [hfac]

/-- Characterization of `inBProd ell (q ^ e)` via total `q`-adic valuation `< e`. -/
theorem inBProd_prime_pow_iff_sum_factorization_lt
    {n ell q e : ℕ} (hq : Nat.Prime q) {w : Fin n → ℕ} :
    inBProd ell (q ^ e) w ↔
      (∀ i, 0 < w i ∧ w i < ell * q ^ e) ∧ ∑ i : Fin n, (w i).factorization q < e := by
  constructor
  · intro h
    have hpos : ∀ i, w i ≠ 0 := ne_zero_of_inBProd h
    refine ⟨fun i => ⟨Nat.pos_of_ne_zero (hpos i), h.1 i⟩, ?_⟩
    exact (not_pow_dvd_speedProd_iff_sum_factorization_lt hq hpos).mp h.2
  · rintro ⟨hbounds, hsum⟩
    have hpos : ∀ i, w i ≠ 0 := fun i => (hbounds i).1.ne'
    exact ⟨fun i => (hbounds i).2,
      (not_pow_dvd_speedProd_iff_sum_factorization_lt hq hpos).mpr hsum⟩

/-- Any tuple in `inBProd ell (q ^ e)` has strictly fewer than `e` coordinates divisible by `q`. -/
theorem card_dvd_lt_of_inBProd_pow {n ell q e : ℕ} {w : Fin n → ℕ}
    (h : inBProd ell (q ^ e) w) :
    (Finset.univ.filter fun i : Fin n => q ∣ w i).card < e := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => q ∣ w i
  by_contra hge
  push Not at hge
  have hpow_dvd_S : q ^ S.card ∣ ∏ i ∈ S, w i := by
    have h1 : (∏ _i ∈ S, q) ∣ ∏ i ∈ S, w i :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i hi => (Finset.mem_filter.mp hi).2
    simpa [Finset.prod_const] using h1
  have hS_dvd_prod : (∏ i ∈ S, w i) ∣ speedProd w := by
    unfold speedProd
    exact Finset.prod_dvd_prod_of_subset S Finset.univ w (Finset.subset_univ S)
  exact h.2 ((Nat.pow_dvd_pow q hge).trans (hpow_dvd_S.trans hS_dvd_prod))

/-- If `2 ≤ q ≤ n + 1` and `1 ≤ e`, every `(ell, q^e)`-prime-power-improper tuple has at least
one coordinate divisible by `q` (otherwise the grid time `t = ell * q^(e-1)`, i.e. `1/q`, is a
lonely time witness). -/
theorem exists_dvd_of_isPrimePowImproper
    {n ell q e : ℕ} (hell : 0 < ell) (hq2 : 2 ≤ q) (hqle : q ≤ n + 1) (he : 1 ≤ e)
    {w : Fin n → ℕ} (h : isPrimePowImproper ell q e w) :
    ∃ i : Fin n, q ∣ w i := by
  by_contra hnone
  push Not at hnone
  apply h.2
  right
  refine ⟨ell * q ^ (e - 1), ?_, fun i => ?_⟩
  · have hqpos : 0 < q := by omega
    have hpow : q ^ (e - 1) < q ^ e :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.mul_lt_mul_of_pos_left hpow hell
  · have hqpos : 0 < q := by omega
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    have hell_ne : (ell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hell.ne'
    have hpow_eq : q ^ e = q ^ (e - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpow_ne : ((q ^ (e - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pow_pos hqpos).ne'
    have hratio :
        ((ell * q ^ (e - 1) : ℕ) : ℝ) * (w i : ℕ) / ((ell * q ^ e : ℕ) : ℝ) =
          (w i : ℝ) / (q : ℝ) := by
      rw [hpow_eq]
      push_cast
      field_simp [hell_ne, hpow_ne, hq_ne]
    rw [hratio]
    have hgap : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (q : ℝ) := by
      refine one_div_le_one_div_of_le (Nat.cast_pos.mpr hqpos) ?_
      exact_mod_cast hqle
    exact le_trans hgap (distToInt_div_of_not_dvd (by omega) (hnone i))

/-- **Unique `q`-multiple lemma for `q²`:** for `2 ≤ q ≤ n + 1` and `0 < ell`, every
`(ell, q²)`-prime-power-improper tuple has a **unique** coordinate `i₀` divisible by `q`
(and `¬ q² ∣ w i₀`). -/
theorem exists_unique_dvd_of_isPrimePowImproper_sq
    {n ell q : ℕ} (hell : 0 < ell) (hq2 : 2 ≤ q) (hqle : q ≤ n + 1)
    {w : Fin n → ℕ} (h : isPrimePowImproper ell q 2 w) :
    ∃! i₀ : Fin n, q ∣ w i₀ := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_dvd_of_isPrimePowImproper hell hq2 hqle (by omega) h
  refine ⟨i₀, hi₀, fun j hj => ?_⟩
  by_contra hne
  have hcard := card_dvd_lt_of_inBProd_pow h.1
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => q ∣ w i
  have hsub : ({j, i₀} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have h2 : 2 ≤ S.card := by
    calc 2 = ({j, i₀} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Prime-Power Rosenfeld Lemma 6 (ordinary properness):**
If `n ≥ 3`, `LonelyRunnerPosInt (n - 1) (1 / n)` holds, and there is no
product-nondivisible `(n, ell, q^e)`-improper tuple (`isPrimePowImproper ell q e`),
then `q ^ e ∣ speedProd v` for every injective positive counterexample `v`. -/
theorem dvd_speedProd_of_no_primePowImproper
    {n ell q e : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    (hI : ∀ w : Fin n → ℕ, ¬ isPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : q ^ e ∣ speedProd v := by
  have hp : 0 < q ^ e := Nat.pow_pos hq
  by_contra hnd
  let d := speedGcd v
  have hdpos : 0 < d := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / d
  have hv : ∀ i, v i = d * v' i := fun i =>
    (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hdpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hdpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => d * v' i := funext hv; rw [this]; exact hasLR_mul hdpos hLR)
  have hnd' : ¬ q ^ e ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = d ^ n * speedProd v' := by
        have : v = fun i => d * v' i := funext hv; rw [this, speedProd_mul]
      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)
  let r : Fin n → ℕ := fun i => v' i % (ell * q ^ e)
  have hB : inBProd ell (q ^ e) r := inBProd_of_mod hp hell hnd'
  have hproper : isProper ell (q ^ e) r := by
    have hni := hI r
    unfold isPrimePowImproper at hni
    exact of_not_not ((not_and.mp hni) hB)
  rcases hproper with hgcd | hwit
  · obtain ⟨i, hi⟩ := hgcd
    have hne : Nat.gcd (gcdExcept v' i) (ell * q ^ e) ≠ 1 :=
      gcd_gcdExcept_mod_ne_one hi
    have hg : 2 ≤ gcdExcept v' i :=
      two_le_gcdExcept_of_gcd_ne_one hell hp hpos' (by omega) hne
    exact hnot' (hasLR_of_gcdExcept_moving hn H hinj' hpos' hprim hg)
  · have hwit' : hasTimeWitness ell (q ^ e) v' := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v' i) ell (q ^ e)] at this
    exact hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hp) hwit')

/-- **Prime-Power Rosenfeld Lemma 6 (extended properness with Allikvere Lemma 4.6):**
If `n ≥ 3`, `LonelyRunnerPosInt m (1 / (m + 1))` holds for all `m < n`, and there is no
product-nondivisible `(n, ell, q^e)`-extended-improper tuple (`isExtPrimePowImproper ell q e`),
then `q ^ e ∣ speedProd v` for every injective positive counterexample `v`. -/
theorem dvd_speedProd_of_no_extPrimePowImproper
    {n ell q e : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : q ^ e ∣ speedProd v := by
  have hp : 0 < q ^ e := Nat.pow_pos hq
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ q ^ e ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ n * speedProd v' := by
        have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)
  let r : Fin n → ℕ := fun i => v' i % (ell * q ^ e)
  have hB : inBProd ell (q ^ e) r := inBProd_of_mod hp hell hnd'
  have hext : isExtProper ell (q ^ e) r := by
    have hni := hI r
    unfold isExtPrimePowImproper at hni
    exact of_not_not ((not_and.mp hni) hB)
  rcases hext with (hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩
  · obtain ⟨i, hi⟩ := hgcd
    have hne := gcd_gcdExcept_mod_ne_one hi
    have hg2 := two_le_gcdExcept_of_gcd_ne_one hell hp hpos' (by omega) hne
    have Hn1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h := Hprev (n - 1) (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel (by omega)]
      simpa [hcast] using h
    exact hnot' (hasLR_of_gcdExcept_moving hn Hn1 hinj' hpos' hprim hg2)
  · have hwit' : hasTimeWitness ell (q ^ e) v' := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v' i) ell (q ^ e)] at this
    exact hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hp) hwit')
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot' (hasLR_of_few_exceptions hd_prime hinj' hpos' h1 h2 h3
      (Hprev _ (by omega)))

/-! ### Orbit symmetries, level descent, and CRT factoring for `isExtPrimePowImproper` -/

theorem inBProd_comp_perm {n ell p : ℕ} {w : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (h : inBProd ell p w) : inBProd ell p (w ∘ σ) := by
  refine ⟨fun i => h.1 (σ i), ?_⟩
  have hprod : speedProd (w ∘ σ) = speedProd w := by
    unfold speedProd
    exact Equiv.prod_comp σ w
  rw [hprod]
  exact h.2

theorem isExtPrimePowImproper_comp_perm {n ell q e : ℕ} {w : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (h : isExtPrimePowImproper ell q e w) :
    isExtPrimePowImproper ell q e (w ∘ σ) :=
  ⟨inBProd_comp_perm σ h.1, (isExtImproper_comp_perm σ (isExtImproper_of_isExtPrimePowImproper h)).2⟩

private theorem signFlip_speedProd_modEq_int {n ell p : ℕ} (flip : Fin n → Bool)
    {w : Fin n → ℕ} (hle : ∀ i, w i ≤ ell * p) :
    ((speedProd (signFlip ell p flip w) : ℕ) : ℤ) ≡
      (∏ i : Fin n, if flip i then (-1 : ℤ) else 1) * ((speedProd w : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
  classical
  unfold speedProd
  have haux : ∀ s : Finset (Fin n),
      ((∏ i ∈ s, signFlip ell p flip w i : ℕ) : ℤ) ≡
        (∏ i ∈ s, if flip i then (-1 : ℤ) else 1) * ((∏ i ∈ s, w i : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      push_cast
      have ha_mod :
          ((signFlip ell p flip w a : ℕ) : ℤ) ≡
            (if flip a then (-1 : ℤ) else 1) * (w a : ℤ) [ZMOD (p : ℤ)] := by
        unfold signFlip
        cases flip a
        · simp
        · simp only [↓reduceIte]
          rw [Nat.cast_sub (hle a), Int.modEq_iff_dvd]
          refine ⟨-(ell : ℤ), ?_⟩
          push_cast
          ring
      have hmul := ha_mod.mul ih
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact haux Finset.univ

theorem inBProd_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {w : Fin n → ℕ}
    (h : inBProd ell p w) : inBProd ell p (signFlip ell p flip w) := by
  refine ⟨fun i => (inB_signFlip flip (inB_of_inBProd h) i).1, ?_⟩
  intro hdvd
  apply h.2
  have hdvdZ : (p : ℤ) ∣ ((speedProd (signFlip ell p flip w) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have hmod := signFlip_speedProd_modEq_int flip (fun i => Nat.le_of_lt (h.1 i))
  have hdvd_rhs : (p : ℤ) ∣
      (∏ i : Fin n, if flip i then (-1 : ℤ) else 1) * ((speedProd w : ℕ) : ℤ) :=
    (Int.ModEq.dvd_iff hmod).mp hdvdZ
  have hsq : (∏ i : Fin n, if flip i then (-1 : ℤ) else 1) *
      (∏ i : Fin n, if flip i then (-1 : ℤ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    cases flip i <;> norm_num
  have hdvd_wZ : (p : ℤ) ∣ ((speedProd w : ℕ) : ℤ) := by
    have h1 := hdvd_rhs.mul_left (∏ i : Fin n, if flip i then (-1 : ℤ) else 1)
    rw [← mul_assoc, hsq, one_mul] at h1
    exact h1
  exact Int.natCast_dvd_natCast.mp hdvd_wZ

theorem isExtPrimePowImproper_signFlip {n ell q e : ℕ} (flip : Fin n → Bool) {w : Fin n → ℕ}
    (h : isExtPrimePowImproper ell q e w) :
    isExtPrimePowImproper ell q e (signFlip ell (q ^ e) flip w) :=
  ⟨inBProd_signFlip flip h.1,
    (isExtImproper_signFlip flip (isExtImproper_of_isExtPrimePowImproper h)).2⟩

theorem inBProd_unitScale {n ell p a : ℕ} (hell : 0 < ell) (hp : 0 < p)
    (hcop : Nat.Coprime a (ell * p)) {w : Fin n → ℕ} (h : inBProd ell p w) :
    inBProd ell p (unitScale ell p a w) := by
  refine ⟨fun _ => Nat.mod_lt _ (Nat.mul_pos hell hp), ?_⟩
  intro hdvd
  apply h.2
  have hmod : speedProd (unitScale ell p a w) ≡ speedProd (fun i => a * w i) [MOD p] :=
    speedProd_mod_modEq (fun i => a * w i)
  have hdvd_mul : p ∣ a ^ n * speedProd w := by
    rw [← speedProd_mul]
    exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod.symm (Nat.dvd_iff_mod_eq_zero.mp hdvd))
  have hcop_ap : Nat.Coprime (a ^ n) p :=
    (hcop.coprime_dvd_right (dvd_mul_left p ell)).pow_left n
  exact hcop_ap.symm.dvd_of_dvd_mul_left hdvd_mul

theorem isExtPrimePowImproper_unitScale {n ell q e a : ℕ} (hell : 0 < ell) (hq : 0 < q)
    (hcop : Nat.Coprime a (ell * q ^ e)) {w : Fin n → ℕ} (h : isExtPrimePowImproper ell q e w) :
    isExtPrimePowImproper ell q e (unitScale ell (q ^ e) a w) :=
  ⟨inBProd_unitScale hell (Nat.pow_pos hq) hcop h.1,
    (isExtImproper_unitScale hell (Nat.pow_pos hq) hcop
      (isExtImproper_of_isExtPrimePowImproper h)).2⟩

theorem isExtPrimePowImproper_of_dvd_level {n f ell q e : ℕ}
    (hf : 0 < f) (hell : 0 < ell) (hq : 0 < q) (hdvd : f ∣ ell)
    {u : Fin n → ℕ} (hu : isExtPrimePowImproper ell q e u) :
    isExtPrimePowImproper f q e (fun i => u i % (f * q ^ e)) :=
  ⟨inBProd_of_mod (Nat.pow_pos hq) hf hu.1.2,
    (isExtImproper_of_dvd_level hf hell (Nat.pow_pos hq) hdvd
      (isExtImproper_of_isExtPrimePowImproper hu)).2⟩

/-- **CRT factoring for `isExtPrimePowImproper`:**
for coprime `f₁, f₂`, every extended prime-power-improper tuple at level `f₁ * f₂` projects to
compatible extended prime-power-improper tuples at levels `f₁` and `f₂`, and is uniquely
determined modulo `(f₁ * f₂) * q ^ e`. -/
theorem crt_lift_factors_extPrimePowImproper {n f₁ f₂ q e : ℕ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hq : 0 < q) (hcop : Nat.Coprime f₁ f₂)
    {u : Fin n → ℕ} (hu : isExtPrimePowImproper (f₁ * f₂) q e u) :
    isExtPrimePowImproper f₁ q e (fun i => u i % (f₁ * q ^ e)) ∧
    isExtPrimePowImproper f₂ q e (fun i => u i % (f₂ * q ^ e)) ∧
    (∀ i : Fin n, (u i % (f₁ * q ^ e)) % (q ^ e) = (u i % (f₂ * q ^ e)) % (q ^ e)) ∧
    (∀ w : Fin n → ℕ, (∀ i, w i < (f₁ * f₂) * q ^ e) →
      (∀ i, w i % (f₁ * q ^ e) = u i % (f₁ * q ^ e)) →
      (∀ i, w i % (f₂ * q ^ e) = u i % (f₂ * q ^ e)) → w = u) := by
  have hell : 0 < f₁ * f₂ := Nat.mul_pos hf₁ hf₂
  have hcrt := crt_lift_factors_extImproper hf₁ hf₂ (Nat.pow_pos hq) hcop
    (isExtImproper_of_isExtPrimePowImproper hu)
  exact ⟨isExtPrimePowImproper_of_dvd_level hf₁ hell hq (dvd_mul_right f₁ f₂) hu,
    isExtPrimePowImproper_of_dvd_level hf₂ hell hq (dvd_mul_left f₂ f₁) hu,
    hcrt.2.2.1, hcrt.2.2.2⟩

/-! ### `baseLcm` vs extra powers -/

/-- Every `j ∈ {2, …, n+1}` divides `baseLcm n`. -/
theorem dvd_baseLcm_of_mem_Icc {n j : ℕ} (h2 : 2 ≤ j) (hle : j ≤ n + 1) :
    j ∣ baseLcm n := by
  unfold baseLcm
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h2, hle⟩)

/-- In particular every prime power `q ^ e ≤ n + 1` (with `q ^ e ≥ 2`) already
divides `baseLcm n`. Extra divisibility requires `q ^ e > n + 1`. -/
theorem pow_dvd_baseLcm_of_le {n q e : ℕ} (h2 : 2 ≤ q ^ e) (hle : q ^ e ≤ n + 1) :
    q ^ e ∣ baseLcm n :=
  dvd_baseLcm_of_mem_Icc h2 hle

/-- If `gcd(q ^ e, M) = q ^ e₀` with `e₀ ≤ e`, then
`lcm(q ^ e, M) = q ^ (e - e₀) * M`. This is the extra factor contributed by a
prime-power gate on top of a modulus `M` already divisible by `q ^ e₀`
(e.g. `M = baseLcm n`). -/
theorem lcm_pow_of_gcd_eq_pow {q e e0 M : ℕ}
    (hq : 0 < q) (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) M = q ^ e0) :
    Nat.lcm (q ^ e) M = q ^ (e - e0) * M := by
  have hpos : 0 < q ^ e0 := Nat.pow_pos hq
  have h := Nat.gcd_mul_lcm (q ^ e) M
  rw [hg] at h
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    q ^ e0 * Nat.lcm (q ^ e) M = q ^ e * M := h
    _ = q ^ (e0 + (e - e0)) * M := by rw [Nat.add_sub_of_le he]
    _ = q ^ e0 * q ^ (e - e0) * M := by rw [pow_add]
    _ = q ^ e0 * (q ^ (e - e0) * M) := by rw [mul_assoc]

/-! ### Logarithmic `ln D` glue lemmas -/

theorem log_le_log_speedProd_of_dvd {n D : ℕ} (hD : 0 < D)
    {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i) (hdvd : D ∣ speedProd v) :
    Real.log (D : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hprod_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hpos i
  exact Real.log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hdvd))

/-- Incremental `ln D` gain of a prime-power gate `q ^ e` over a modulus `D` with
`gcd(q ^ e, D) = q ^ e₀`: `log (lcm (q ^ e) D) = log D + (e - e₀) * log q`. -/
theorem log_lcm_pow_of_gcd_eq_pow {q e e0 D : ℕ}
    (hq : 0 < q) (hD : 0 < D) (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) D = q ^ e0) :
    Real.log (Nat.lcm (q ^ e) D : ℝ) =
      Real.log (D : ℝ) + ((e - e0 : ℕ) : ℝ) * Real.log (q : ℝ) := by
  rw [lcm_pow_of_gcd_eq_pow hq he hg, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')) (Nat.cast_ne_zero.mpr hD.ne'),
    Real.log_pow, add_comm]

/-- Coprime `ln D` gain of a prime-power gate `q ^ e` coprime to `D`:
`log (lcm (q ^ e) D) = log D + e * log q`. -/
theorem log_lcm_pow_of_coprime {q e D : ℕ}
    (hq : 0 < q) (hD : 0 < D) (hcop : Nat.Coprime (q ^ e) D) :
    Real.log (Nat.lcm (q ^ e) D : ℝ) =
      Real.log (D : ℝ) + (e : ℝ) * Real.log (q : ℝ) := by
  have hg : Nat.gcd (q ^ e) D = q ^ 0 := by
    rw [pow_zero]
    exact hcop.gcd_eq_one
  simpa using log_lcm_pow_of_gcd_eq_pow hq hD (Nat.zero_le e) hg

/-- **Abstract `PrimePowerGate` `ln D` glue lemma:**
combining `D ∣ speedProd v` with `q ^ e ∣ speedProd v` (`gcd(q^e, D) = q^e₀`) boosts both the
divisible modulus to `lcm(q^e, D)` and the lower bound on `log (speedProd v)` by `(e - e₀) * log q`. -/
theorem log_speedProd_ge_add_primePow_of_dvd
    {n q e e0 D : ℕ} (hq : 0 < q) (hD : 0 < D) (he : e0 ≤ e)
    (hg : Nat.gcd (q ^ e) D = q ^ e0)
    {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i)
    (hD_dvd : D ∣ speedProd v) (hqe_dvd : q ^ e ∣ speedProd v) :
    Nat.lcm (q ^ e) D ∣ speedProd v ∧
      Real.log (D : ℝ) + ((e - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hlcm_dvd : Nat.lcm (q ^ e) D ∣ speedProd v := Nat.lcm_dvd hqe_dvd hD_dvd
  have hlcm_pos : 0 < Nat.lcm (q ^ e) D := by
    rw [lcm_pow_of_gcd_eq_pow hq he hg]
    exact Nat.mul_pos (Nat.pow_pos hq) hD
  refine ⟨hlcm_dvd, ?_⟩
  rw [← log_lcm_pow_of_gcd_eq_pow hq hD he hg]
  exact log_le_log_speedProd_of_dvd hlcm_pos hpos hlcm_dvd

/-- **`PrimePowerGate` `ln D` glue lemma (incremental over `D` with `gcd(q^e, D) = q^e₀`):**
an empty product-nondivisible `(n, ell, q^e)`-extended-improper set adds `(e - e₀) * log q`
to `log D ≤ log (speedProd v)` for every injective positive counterexample `v`. -/
theorem log_speedProd_ge_add_primePow
    {n ell q e e0 D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)
    (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) D = q ^ e0)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    Nat.lcm (q ^ e) D ∣ speedProd v ∧
      Real.log (D : ℝ) + ((e - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_ge_add_primePow_of_dvd hq hD he hg hpos hD_dvd
    (dvd_speedProd_of_no_extPrimePowImproper hn hell hq Hprev hI hinj hpos hnot)

/-- **`PrimePowerGate` `ln D` glue lemma (coprime `q ^ e`, adding full `e * log q`):**
when `Nat.Coprime (q ^ e) D`, an empty `(n, ell, q^e)`-extended-improper set yields
`q ^ e * D ∣ speedProd v` and adds `e * log q` to `log D ≤ log (speedProd v)`. -/
theorem log_speedProd_ge_add_coprime_primePow
    {n ell q e D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)
    (hcop : Nat.Coprime (q ^ e) D)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    q ^ e * D ∣ speedProd v ∧
      Real.log (D : ℝ) + (e : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hg : Nat.gcd (q ^ e) D = q ^ 0 := by rw [pow_zero]; exact hcop.gcd_eq_one
  have hres := log_speedProd_ge_add_primePow hn hell hq hD (Nat.zero_le e) hg Hprev hI
    hinj hpos hnot hD_dvd
  rw [hcop.lcm_eq_mul] at hres
  simpa using hres

/-- Fold `Nat.lcm` over a list of divisors of `M`. -/
theorem foldl_lcm_dvd_of_dvd {init M : ℕ} {ms : List ℕ}
    (hinit : init ∣ M) (hms : ∀ m ∈ ms, m ∣ M) :
    ms.foldl Nat.lcm init ∣ M := by
  induction ms generalizing init with
  | nil => simpa
  | cons m rest ih =>
    simp only [List.foldl_cons]
    refine ih (Nat.lcm_dvd hinit (hms m (by simp))) ?_
    intro x hx
    exact hms x (by simp [hx])

/-- Combine `baseLcm n` with a list of prime-power gate triples `(ell, q, e)`. -/
theorem dvd_speedProd_foldl_primePowGates
    {n : ℕ} (hn : 3 ≤ n)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (gates : List (ℕ × ℕ × ℕ))
    (hgates : ∀ g ∈ gates, 0 < g.1 ∧ 0 < g.2.1 ∧
      ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper g.1 g.2.1 g.2.2 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    (gates.map fun g => g.2.1 ^ g.2.2).foldl Nat.lcm (baseLcm n) ∣ speedProd v := by
  refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
  intro m hm
  obtain ⟨⟨ell, q, e⟩, hmem, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hell, hq, hI⟩ := hgates (ell, q, e) hmem
  exact dvd_speedProd_of_no_extPrimePowImproper hn hell hq Hprev hI hinj hpos hnot

/-- Combine a base+prime-power divisor `D ∣ speedProd v` with a finite set `Q` of primes
coprime to `D` that also divide `speedProd v`:
`log D + ∑ p ∈ Q, log p ≤ log (speedProd v)`. -/
theorem log_speedProd_ge_lcm_mul_primes
    {n D : ℕ} (hD : 0 < D) (Q : Finset ℕ)
    (hQ_prime : ∀ p ∈ Q, Nat.Prime p)
    (hQ_cop : ∀ p ∈ Q, Nat.Coprime p D)
    {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i)
    (hD_dvd : D ∣ speedProd v) (hQ_dvd : ∀ p ∈ Q, p ∣ speedProd v) :
    D * (∏ p ∈ Q, p) ∣ speedProd v ∧
      Real.log (D : ℝ) + ∑ p ∈ Q, Real.log (p : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hQ_prod_dvd : (∏ p ∈ Q, p) ∣ speedProd v := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ speedProd v) →
        (∏ p ∈ S, p) ∣ speedProd v := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hSp hSd
        rw [Finset.prod_insert ha]
        have ha_prime : Nat.Prime a := hSp a (Finset.mem_insert_self a s)
        have hcop_as : Nat.Coprime a (∏ p ∈ s, p) := by
          refine Finset.prod_induction (fun p => p) (Nat.Coprime a) ?_ ?_ ?_
          · intro x y hx hy; exact hx.mul_right hy
          · exact Nat.coprime_one_right a
          · intro p hp
            have hp_prime := hSp p (Finset.mem_insert_of_mem hp)
            have hne : a ≠ p := fun h => ha (h ▸ hp)
            exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
        exact hcop_as.mul_dvd_of_dvd_of_dvd (hSd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hSp p (Finset.mem_insert_of_mem hp))
              (fun p hp => hSd p (Finset.mem_insert_of_mem hp)))
    exact haux Q hQ_prime hQ_dvd
  have hcop_prod : Nat.Coprime D (∏ p ∈ Q, p) := by
    refine Finset.prod_induction (fun p => p) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb; exact ha.mul_right hb
    · exact Nat.coprime_one_right D
    · intro p hp; exact (hQ_cop p hp).symm
  have hmul_dvd : D * (∏ p ∈ Q, p) ∣ speedProd v :=
    hcop_prod.mul_dvd_of_dvd_of_dvd hD_dvd hQ_prod_dvd
  have hQ_pos : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ_prime p hp).pos
  have hmul_pos : 0 < D * (∏ p ∈ Q, p) := Nat.mul_pos hD hQ_pos
  refine ⟨hmul_dvd, ?_⟩
  have hlog := log_le_log_speedProd_of_dvd hmul_pos hpos hmul_dvd
  have hlog_eq : Real.log ((D * ∏ p ∈ Q, p : ℕ) : ℝ) =
      Real.log (D : ℝ) + ∑ p ∈ Q, Real.log (p : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hD.ne')
      (Nat.cast_ne_zero.mpr hQ_pos.ne'), Nat.cast_prod,
      Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hQ_prime p hp).ne_zero]
  linarith

/-! ### First extra prime powers for `n = 10..18` (`k = 11..19`)

For each prime `q ≤ n+1`, the next power `q^{e+1}` with `e = max { k | q^k ≤ n+1 }`.
The extra factor in `lcm(extra, baseLcm n)` is exactly `∏_{q ≤ n+1} q`. -/

def extraPrimePowersTen : List ℕ := [16, 25, 27, 49, 121]

def extraPrimePowersEleven : List ℕ := extraPrimePowersTen

def extraPrimePowersTwelve : List ℕ := [16, 25, 27, 49, 121, 169]

def extraPrimePowersThirteen : List ℕ := extraPrimePowersTwelve

def extraPrimePowersFourteen : List ℕ := extraPrimePowersTwelve

def extraPrimePowersFifteen : List ℕ := [25, 27, 32, 49, 121, 169]

def extraPrimePowersSixteen : List ℕ := [25, 27, 32, 49, 121, 169, 289]

def extraPrimePowersSeventeen : List ℕ := extraPrimePowersSixteen

def extraPrimePowersEighteen : List ℕ := [25, 27, 32, 49, 121, 169, 289, 361]

theorem extraPrimePowersTen_pos {m : ℕ} (hm : m ∈ extraPrimePowersTen) : 1 < m := by
  simp [extraPrimePowersTen] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega

theorem extraPrimePowersTen_pow {m : ℕ} (hm : m ∈ extraPrimePowersTen) :
    ∃ q e, Nat.Prime q ∧ 0 < e ∧ m = q ^ e ∧ 11 < m := by
  simp [extraPrimePowersTen] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 4, by decide, by omega, rfl, by omega⟩
  · exact ⟨5, 2, by decide, by omega, rfl, by omega⟩
  · exact ⟨3, 3, by decide, by omega, rfl, by omega⟩
  · exact ⟨7, 2, by decide, by omega, rfl, by omega⟩
  · exact ⟨11, 2, by decide, by omega, rfl, by omega⟩

/-- Concrete extra factor for `n = 10`: `lcm(16,25,27,49,121, baseLcm 10) = 2310 * baseLcm 10`.
(`2310 = 2·3·5·7·11`.) Unfolded so it does not depend on a `baseLcm` evaluation theorem. -/
theorem lcm_extraPrimePowersTen_base :
    extraPrimePowersTen.foldl Nat.lcm (baseLcm 10) = 2310 * baseLcm 10 := by
  unfold extraPrimePowersTen baseLcm
  decide

/-- `n = 11`: same extras as `n = 10` (`2310 = 2·3·5·7·11`). -/
theorem lcm_extraPrimePowersEleven_base :
    extraPrimePowersEleven.foldl Nat.lcm (baseLcm 11) = 2310 * baseLcm 11 := by
  unfold extraPrimePowersEleven extraPrimePowersTen baseLcm
  decide

/-- `n = 12`: extras include `13²`; extra factor `30030 = 2·3·5·7·11·13`. -/
theorem lcm_extraPrimePowersTwelve_base :
    extraPrimePowersTwelve.foldl Nat.lcm (baseLcm 12) = 30030 * baseLcm 12 := by
  unfold extraPrimePowersTwelve baseLcm
  decide

theorem lcm_extraPrimePowersThirteen_base :
    extraPrimePowersThirteen.foldl Nat.lcm (baseLcm 13) = 30030 * baseLcm 13 := by
  unfold extraPrimePowersThirteen extraPrimePowersTwelve baseLcm
  decide

theorem lcm_extraPrimePowersFourteen_base :
    extraPrimePowersFourteen.foldl Nat.lcm (baseLcm 14) = 30030 * baseLcm 14 := by
  unfold extraPrimePowersFourteen extraPrimePowersTwelve baseLcm
  decide

/-- `n = 15`: extras start at `2⁵`; extra factor still `30030`. -/
theorem lcm_extraPrimePowersFifteen_base :
    extraPrimePowersFifteen.foldl Nat.lcm (baseLcm 15) = 30030 * baseLcm 15 := by
  unfold extraPrimePowersFifteen baseLcm
  decide

/-- `n = 16`: extras include `17²`; extra factor `510510 = 2·3·5·7·11·13·17`. -/
theorem lcm_extraPrimePowersSixteen_base :
    extraPrimePowersSixteen.foldl Nat.lcm (baseLcm 16) = 510510 * baseLcm 16 := by
  unfold extraPrimePowersSixteen baseLcm
  decide

theorem lcm_extraPrimePowersSeventeen_base :
    extraPrimePowersSeventeen.foldl Nat.lcm (baseLcm 17) = 510510 * baseLcm 17 := by
  unfold extraPrimePowersSeventeen extraPrimePowersSixteen baseLcm
  decide

/-- `n = 18`: extras include `19²`; extra factor `9699690 = 2·3·5·7·11·13·17·19`. -/
theorem lcm_extraPrimePowersEighteen_base :
    extraPrimePowersEighteen.foldl Nat.lcm (baseLcm 18) = 9699690 * baseLcm 18 := by
  unfold extraPrimePowersEighteen baseLcm
  decide

/-! ### `k = 20` (`n = 19`) and `k = 21` (`n = 20`) prime-power certificates -/

theorem ppBaseLcm_nineteen : baseLcm 19 = 232792560 := by
  unfold baseLcm
  decide

theorem ppBaseLcm_twenty : baseLcm 20 = 232792560 := by
  unfold baseLcm
  decide

/-- All five `q²` prime-power gates (`q ∈ {7, 11, 13, 17, 19}`): extra factor `323323 = 7·11·13·17·19`
(`+12.6864` nats over `baseLcm 19 = baseLcm 20`). -/
def extraPrimePowersK20_q2 : List ℕ := [49, 121, 169, 289, 361]

/-- All five `q²` plus `7³ = 343` (which subsumes `7² = 49`): extra factor
`2263261 = 7²·11·13·17·19` (`+14.6323` nats over `baseLcm 19 = baseLcm 20`). -/
def extraPrimePowersK20_q2_7c : List ℕ := [343, 121, 169, 289, 361]

/-- The four `q ≥ 11` square gates (`11², 13², 17², 19²`): extra factor `46189 = 11·13·17·19`
(`+10.7405` nats). -/
def extraPrimePowersK20_no7 : List ℕ := [121, 169, 289, 361]

/-- The three high square gates (`13², 17², 19²`): extra factor `4199 = 13·17·19`
(`+8.3426` nats). -/
def extraPrimePowersK20_high : List ℕ := [169, 289, 361]

theorem lcm_extraPrimePowersK20_q2_base :
    extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 19) = 323323 * baseLcm 19 := by
  rw [ppBaseLcm_nineteen]; unfold extraPrimePowersK20_q2; decide

theorem lcm_extraPrimePowersK20_q2_7c_base :
    extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 19) = 2263261 * baseLcm 19 := by
  rw [ppBaseLcm_nineteen]; unfold extraPrimePowersK20_q2_7c; decide

theorem lcm_extraPrimePowersK20_no7_base :
    extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 19) = 46189 * baseLcm 19 := by
  rw [ppBaseLcm_nineteen]; unfold extraPrimePowersK20_no7; decide

theorem lcm_extraPrimePowersK20_high_base :
    extraPrimePowersK20_high.foldl Nat.lcm (baseLcm 19) = 4199 * baseLcm 19 := by
  rw [ppBaseLcm_nineteen]; unfold extraPrimePowersK20_high; decide

theorem lcm_extraPrimePowersK21_q2_base :
    extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 20) = 323323 * baseLcm 20 := by
  rw [ppBaseLcm_twenty]; unfold extraPrimePowersK20_q2; decide

theorem lcm_extraPrimePowersK21_q2_7c_base :
    extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 20) = 2263261 * baseLcm 20 := by
  rw [ppBaseLcm_twenty]; unfold extraPrimePowersK20_q2_7c; decide

theorem lcm_extraPrimePowersK21_no7_base :
    extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 20) = 46189 * baseLcm 20 := by
  rw [ppBaseLcm_twenty]; unfold extraPrimePowersK20_no7; decide

theorem lcm_extraPrimePowersK21_high_base :
    extraPrimePowersK20_high.foldl Nat.lcm (baseLcm 20) = 4199 * baseLcm 20 := by
  rw [ppBaseLcm_twenty]; unfold extraPrimePowersK20_high; decide

private theorem log_323323 :
    Real.log (323323 : ℝ) =
      Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  have h : (323323 : ℝ) = 7 * (11 * (13 * (17 * 19))) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_2263261 :
    Real.log (2263261 : ℝ) =
      2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  have h : (2263261 : ℝ) = 7 * 323323 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_323323]
  ring

private theorem log_46189 :
    Real.log (46189 : ℝ) =
      Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  have h : (46189 : ℝ) = 11 * (13 * (17 * 19)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem log_lcm_extraPrimePowersK20_q2_base :
    Real.log ((extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 19) : ℕ) : ℝ) =
      Real.log (baseLcm 19 : ℝ) +
        Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK20_q2_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_nineteen]; norm_num), log_323323]
  ring

theorem log_lcm_extraPrimePowersK20_q2_7c_base :
    Real.log ((extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 19) : ℕ) : ℝ) =
      Real.log (baseLcm 19 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK20_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_nineteen]; norm_num), log_2263261]
  ring

theorem log_lcm_extraPrimePowersK20_no7_base :
    Real.log ((extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 19) : ℕ) : ℝ) =
      Real.log (baseLcm 19 : ℝ) +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK20_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_nineteen]; norm_num), log_46189]
  ring

theorem log_lcm_extraPrimePowersK21_q2_base :
    Real.log ((extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 20) : ℕ) : ℝ) =
      Real.log (baseLcm 20 : ℝ) +
        Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK21_q2_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_twenty]; norm_num), log_323323]
  ring

theorem log_lcm_extraPrimePowersK21_q2_7c_base :
    Real.log ((extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 20) : ℕ) : ℝ) =
      Real.log (baseLcm 20 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK21_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_twenty]; norm_num), log_2263261]
  ring

theorem log_lcm_extraPrimePowersK21_no7_base :
    Real.log ((extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 20) : ℕ) : ℝ) =
      Real.log (baseLcm 20 : ℝ) +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK21_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [ppBaseLcm_twenty]; norm_num), log_46189]
  ring

/-- **End-to-end `k = 20` (`n = 19`) prime-power `ln D` assembly (`7³, 11², 13², 17², 19²`):**
adds `2 ln 7 + ln 11 + ln 13 + ln 17 + ln 19 ≈ +14.6323` nats over `baseLcm 19`. -/
theorem log_speedProd_k20_of_ppGates_q2_7c
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI7 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    2263261 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 19) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_q2_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 19) := by
    rw [lcm_extraPrimePowersK20_q2_7c_base, ppBaseLcm_nineteen]; omega
  refine ⟨lcm_extraPrimePowersK20_q2_7c_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK20_q2_7c_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- **End-to-end `k = 21` (`n = 20`) prime-power `ln D` assembly (`7³, 11², 13², 17², 19²`):**
adds `2 ln 7 + ln 11 + ln 13 + ln 17 + ln 19 ≈ +14.6323` nats over `baseLcm 20`. -/
theorem log_speedProd_k21_of_ppGates_q2_7c
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI7 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    2263261 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 20) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_q2_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_q2_7c.foldl Nat.lcm (baseLcm 20) := by
    rw [lcm_extraPrimePowersK21_q2_7c_base, ppBaseLcm_twenty]; omega
  refine ⟨lcm_extraPrimePowersK21_q2_7c_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK21_q2_7c_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- **End-to-end `k = 20` (`n = 19`) `q ≥ 11` prime-power `ln D` assembly (`11², 13², 17², 19²`):**
adds `ln 11 + ln 13 + ln 17 + ln 19 ≈ +10.7405` nats over `baseLcm 19`. -/
theorem log_speedProd_k20_of_ppGates_no7
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell11 ell13 ell17 ell19 : ℕ}
    (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI11 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    46189 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 19) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_no7, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 19) := by
    rw [lcm_extraPrimePowersK20_no7_base, ppBaseLcm_nineteen]; omega
  refine ⟨lcm_extraPrimePowersK20_no7_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK20_no7_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- **End-to-end `k = 21` (`n = 20`) `q ≥ 11` prime-power `ln D` assembly (`11², 13², 17², 19²`):**
adds `ln 11 + ln 13 + ln 17 + ln 19 ≈ +10.7405` nats over `baseLcm 20`. -/
theorem log_speedProd_k21_of_ppGates_no7
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell11 ell13 ell17 ell19 : ℕ}
    (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI11 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    46189 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 20) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_no7, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_no7.foldl Nat.lcm (baseLcm 20) := by
    rw [lcm_extraPrimePowersK21_no7_base, ppBaseLcm_twenty]; omega
  refine ⟨lcm_extraPrimePowersK21_no7_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK21_no7_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- **End-to-end `k = 20` (`n = 19`) prime-power `ln D` assembly (`7², 11², 13², 17², 19²`):**
adds `ln 7 + ln 11 + ln 13 + ln 17 + ln 19 ≈ +12.6864` nats over `baseLcm 19`. -/
theorem log_speedProd_k20_of_ppGates_q2
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI7 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell7 7 2 w)
    (hI11 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    323323 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) +
        Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 19) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_q2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 19) := by
    rw [lcm_extraPrimePowersK20_q2_base, ppBaseLcm_nineteen]; omega
  refine ⟨lcm_extraPrimePowersK20_q2_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK20_q2_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- **End-to-end `k = 21` (`n = 20`) prime-power `ln D` assembly (`7², 11², 13², 17², 19²`):**
adds `ln 7 + ln 11 + ln 13 + ln 17 + ln 19 ≈ +12.6864` nats over `baseLcm 20`. -/
theorem log_speedProd_k21_of_ppGates_q2
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI7 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell7 7 2 w)
    (hI11 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    323323 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) +
        Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  have hdvd : extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 20) ∣ speedProd v := by
    refine foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) ?_
    intro m hm
    simp only [extraPrimePowersK20_q2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
    · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  have hDpos : 0 < extraPrimePowersK20_q2.foldl Nat.lcm (baseLcm 20) := by
    rw [lcm_extraPrimePowersK21_q2_base, ppBaseLcm_twenty]; omega
  refine ⟨lcm_extraPrimePowersK21_q2_base ▸ hdvd, ?_⟩
  rw [← log_lcm_extraPrimePowersK21_q2_base]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-! ### `k = 12..19` (`n = 11..18`) unobstructed prime-power bundles & `ln D` certificates

Screening across `k = 12..19` shows:
* `2⁴ = 16`, `2⁵ = 32`, `3³ = 27`, `3⁴ = 81`, and standalone `5² = 25` / `7² = 49` suffer
  absorption or small-modulus direct-cover obstructions at small coprime levels `ℓ`.
* Upgrading `5² → 5³ = 125` (`+2 ln 5`) and `7² → 7³ = 343` (`+2 ln 7`) clears the absorption
  barrier cleanly across all `k = 12..19`, alongside all `q²` for `q ∈ {11, 13, 17, 19}` (`q ≤ k`).

For every `k = 12..19` we provide three unobstructed bundles:
* `no7`: `q²` for `11 ≤ q ≤ k` (conservative `q ≥ 11` squares),
* `q2_7c`: `7³ = 343` plus `q²` for `11 ≤ q ≤ k` (recommended `q ≥ 7` suite),
* `5c_7c`: `5³ = 125`, `7³ = 343`, plus `q²` for `11 ≤ q ≤ k` (maximum unobstructed suite). -/

private theorem baseLcm_eleven_val : baseLcm 11 = 27720 := by unfold baseLcm; decide
private theorem baseLcm_twelve_val : baseLcm 12 = 360360 := by unfold baseLcm; decide
private theorem baseLcm_thirteen_val : baseLcm 13 = 360360 := by unfold baseLcm; decide
private theorem baseLcm_fourteen_val : baseLcm 14 = 360360 := by unfold baseLcm; decide
private theorem baseLcm_fifteen_val : baseLcm 15 = 720720 := by unfold baseLcm; decide
private theorem baseLcm_sixteen_val : baseLcm 16 = 12252240 := by unfold baseLcm; decide
private theorem baseLcm_seventeen_val : baseLcm 17 = 12252240 := by unfold baseLcm; decide
private theorem baseLcm_eighteen_val : baseLcm 18 = 232792560 := by unfold baseLcm; decide

def extraPrimePowersK12_no7 : List ℕ := [121]
def extraPrimePowersK12_q2_7c : List ℕ := [343, 121]
def extraPrimePowersK12_5c_7c : List ℕ := [125, 343, 121]

def extraPrimePowersK13_no7 : List ℕ := [121, 169]
def extraPrimePowersK13_q2_7c : List ℕ := [343, 121, 169]
def extraPrimePowersK13_5c_7c : List ℕ := [125, 343, 121, 169]

def extraPrimePowersK14_no7 : List ℕ := extraPrimePowersK13_no7
def extraPrimePowersK14_q2_7c : List ℕ := extraPrimePowersK13_q2_7c
def extraPrimePowersK14_5c_7c : List ℕ := extraPrimePowersK13_5c_7c

def extraPrimePowersK15_no7 : List ℕ := extraPrimePowersK13_no7
def extraPrimePowersK15_q2_7c : List ℕ := extraPrimePowersK13_q2_7c
def extraPrimePowersK15_5c_7c : List ℕ := extraPrimePowersK13_5c_7c

def extraPrimePowersK16_no7 : List ℕ := extraPrimePowersK13_no7
def extraPrimePowersK16_q2_7c : List ℕ := extraPrimePowersK13_q2_7c
def extraPrimePowersK16_5c_7c : List ℕ := extraPrimePowersK13_5c_7c

def extraPrimePowersK17_no7 : List ℕ := [121, 169, 289]
def extraPrimePowersK17_q2_7c : List ℕ := [343, 121, 169, 289]
def extraPrimePowersK17_5c_7c : List ℕ := [125, 343, 121, 169, 289]

def extraPrimePowersK18_no7 : List ℕ := extraPrimePowersK17_no7
def extraPrimePowersK18_q2_7c : List ℕ := extraPrimePowersK17_q2_7c
def extraPrimePowersK18_5c_7c : List ℕ := extraPrimePowersK17_5c_7c

def extraPrimePowersK19_no7 : List ℕ := extraPrimePowersK20_no7
def extraPrimePowersK19_q2_7c : List ℕ := extraPrimePowersK20_q2_7c
def extraPrimePowersK19_5c_7c : List ℕ := [125, 343, 121, 169, 289, 361]

/-! #### Exact `lcm` identities for `k = 12..19` -/

theorem lcm_extraPrimePowersK12_no7_base :
    extraPrimePowersK12_no7.foldl Nat.lcm (baseLcm 11) = 11 * baseLcm 11 := by
  rw [baseLcm_eleven_val]; unfold extraPrimePowersK12_no7; decide

theorem lcm_extraPrimePowersK12_q2_7c_base :
    extraPrimePowersK12_q2_7c.foldl Nat.lcm (baseLcm 11) = 539 * baseLcm 11 := by
  rw [baseLcm_eleven_val]; unfold extraPrimePowersK12_q2_7c; decide

theorem lcm_extraPrimePowersK12_5c_7c_base :
    extraPrimePowersK12_5c_7c.foldl Nat.lcm (baseLcm 11) = 13475 * baseLcm 11 := by
  rw [baseLcm_eleven_val]; unfold extraPrimePowersK12_5c_7c; decide

theorem lcm_extraPrimePowersK13_no7_base :
    extraPrimePowersK13_no7.foldl Nat.lcm (baseLcm 12) = 143 * baseLcm 12 := by
  rw [baseLcm_twelve_val]; unfold extraPrimePowersK13_no7; decide

theorem lcm_extraPrimePowersK13_q2_7c_base :
    extraPrimePowersK13_q2_7c.foldl Nat.lcm (baseLcm 12) = 7007 * baseLcm 12 := by
  rw [baseLcm_twelve_val]; unfold extraPrimePowersK13_q2_7c; decide

theorem lcm_extraPrimePowersK13_5c_7c_base :
    extraPrimePowersK13_5c_7c.foldl Nat.lcm (baseLcm 12) = 175175 * baseLcm 12 := by
  rw [baseLcm_twelve_val]; unfold extraPrimePowersK13_5c_7c; decide

theorem lcm_extraPrimePowersK14_no7_base :
    extraPrimePowersK14_no7.foldl Nat.lcm (baseLcm 13) = 143 * baseLcm 13 := by
  rw [baseLcm_thirteen_val]; unfold extraPrimePowersK14_no7 extraPrimePowersK13_no7; decide

theorem lcm_extraPrimePowersK14_q2_7c_base :
    extraPrimePowersK14_q2_7c.foldl Nat.lcm (baseLcm 13) = 7007 * baseLcm 13 := by
  rw [baseLcm_thirteen_val]; unfold extraPrimePowersK14_q2_7c extraPrimePowersK13_q2_7c; decide

theorem lcm_extraPrimePowersK14_5c_7c_base :
    extraPrimePowersK14_5c_7c.foldl Nat.lcm (baseLcm 13) = 175175 * baseLcm 13 := by
  rw [baseLcm_thirteen_val]; unfold extraPrimePowersK14_5c_7c extraPrimePowersK13_5c_7c; decide

theorem lcm_extraPrimePowersK15_no7_base :
    extraPrimePowersK15_no7.foldl Nat.lcm (baseLcm 14) = 143 * baseLcm 14 := by
  rw [baseLcm_fourteen_val]; unfold extraPrimePowersK15_no7 extraPrimePowersK13_no7; decide

theorem lcm_extraPrimePowersK15_q2_7c_base :
    extraPrimePowersK15_q2_7c.foldl Nat.lcm (baseLcm 14) = 7007 * baseLcm 14 := by
  rw [baseLcm_fourteen_val]; unfold extraPrimePowersK15_q2_7c extraPrimePowersK13_q2_7c; decide

theorem lcm_extraPrimePowersK15_5c_7c_base :
    extraPrimePowersK15_5c_7c.foldl Nat.lcm (baseLcm 14) = 175175 * baseLcm 14 := by
  rw [baseLcm_fourteen_val]; unfold extraPrimePowersK15_5c_7c extraPrimePowersK13_5c_7c; decide

theorem lcm_extraPrimePowersK16_no7_base :
    extraPrimePowersK16_no7.foldl Nat.lcm (baseLcm 15) = 143 * baseLcm 15 := by
  rw [baseLcm_fifteen_val]; unfold extraPrimePowersK16_no7 extraPrimePowersK13_no7; decide

theorem lcm_extraPrimePowersK16_q2_7c_base :
    extraPrimePowersK16_q2_7c.foldl Nat.lcm (baseLcm 15) = 7007 * baseLcm 15 := by
  rw [baseLcm_fifteen_val]; unfold extraPrimePowersK16_q2_7c extraPrimePowersK13_q2_7c; decide

theorem lcm_extraPrimePowersK16_5c_7c_base :
    extraPrimePowersK16_5c_7c.foldl Nat.lcm (baseLcm 15) = 175175 * baseLcm 15 := by
  rw [baseLcm_fifteen_val]; unfold extraPrimePowersK16_5c_7c extraPrimePowersK13_5c_7c; decide

theorem lcm_extraPrimePowersK17_no7_base :
    extraPrimePowersK17_no7.foldl Nat.lcm (baseLcm 16) = 2431 * baseLcm 16 := by
  rw [baseLcm_sixteen_val]; unfold extraPrimePowersK17_no7; decide

theorem lcm_extraPrimePowersK17_q2_7c_base :
    extraPrimePowersK17_q2_7c.foldl Nat.lcm (baseLcm 16) = 119119 * baseLcm 16 := by
  rw [baseLcm_sixteen_val]; unfold extraPrimePowersK17_q2_7c; decide

theorem lcm_extraPrimePowersK17_5c_7c_base :
    extraPrimePowersK17_5c_7c.foldl Nat.lcm (baseLcm 16) = 2977975 * baseLcm 16 := by
  rw [baseLcm_sixteen_val]; unfold extraPrimePowersK17_5c_7c; decide

theorem lcm_extraPrimePowersK18_no7_base :
    extraPrimePowersK18_no7.foldl Nat.lcm (baseLcm 17) = 2431 * baseLcm 17 := by
  rw [baseLcm_seventeen_val]; unfold extraPrimePowersK18_no7 extraPrimePowersK17_no7; decide

theorem lcm_extraPrimePowersK18_q2_7c_base :
    extraPrimePowersK18_q2_7c.foldl Nat.lcm (baseLcm 17) = 119119 * baseLcm 17 := by
  rw [baseLcm_seventeen_val]; unfold extraPrimePowersK18_q2_7c extraPrimePowersK17_q2_7c; decide

theorem lcm_extraPrimePowersK18_5c_7c_base :
    extraPrimePowersK18_5c_7c.foldl Nat.lcm (baseLcm 17) = 2977975 * baseLcm 17 := by
  rw [baseLcm_seventeen_val]; unfold extraPrimePowersK18_5c_7c extraPrimePowersK17_5c_7c; decide

theorem lcm_extraPrimePowersK19_no7_base :
    extraPrimePowersK19_no7.foldl Nat.lcm (baseLcm 18) = 46189 * baseLcm 18 := by
  rw [baseLcm_eighteen_val]; unfold extraPrimePowersK19_no7 extraPrimePowersK20_no7; decide

theorem lcm_extraPrimePowersK19_q2_7c_base :
    extraPrimePowersK19_q2_7c.foldl Nat.lcm (baseLcm 18) = 2263261 * baseLcm 18 := by
  rw [baseLcm_eighteen_val]; unfold extraPrimePowersK19_q2_7c extraPrimePowersK20_q2_7c; decide

theorem lcm_extraPrimePowersK19_5c_7c_base :
    extraPrimePowersK19_5c_7c.foldl Nat.lcm (baseLcm 18) = 56581525 * baseLcm 18 := by
  rw [baseLcm_eighteen_val]; unfold extraPrimePowersK19_5c_7c; decide

/-! #### Exact `Real.log` bonus identities for `k = 12..19` -/

private theorem log_539 : Real.log (539 : ℝ) = 2 * Real.log 7 + Real.log 11 := by
  have h : (539 : ℝ) = 7 * (7 * 11) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_13475 :
    Real.log (13475 : ℝ) = 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 := by
  have h : (13475 : ℝ) = 5 * (5 * 539) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    log_539]
  ring

private theorem log_143 : Real.log (143 : ℝ) = Real.log 11 + Real.log 13 := by
  have h : (143 : ℝ) = 11 * 13 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]

private theorem log_7007 :
    Real.log (7007 : ℝ) = 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  have h : (7007 : ℝ) = 539 * 13 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_539]

private theorem log_175175 :
    Real.log (175175 : ℝ) = 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  have h : (175175 : ℝ) = 13475 * 13 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_13475]

private theorem log_2431 :
    Real.log (2431 : ℝ) = Real.log 11 + Real.log 13 + Real.log 17 := by
  have h : (2431 : ℝ) = 143 * 17 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_143]

private theorem log_119119 :
    Real.log (119119 : ℝ) = 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  have h : (119119 : ℝ) = 7007 * 17 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_7007]

private theorem log_2977975 :
    Real.log (2977975 : ℝ) =
      2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  have h : (2977975 : ℝ) = 175175 * 17 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_175175]

private theorem log_56581525 :
    Real.log (56581525 : ℝ) =
      2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  have h : (56581525 : ℝ) = 2977975 * 19 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_2977975]

theorem log_lcm_extraPrimePowersK12_no7_base :
    Real.log ((extraPrimePowersK12_no7.foldl Nat.lcm (baseLcm 11) : ℕ) : ℝ) =
      Real.log (baseLcm 11 : ℝ) + Real.log 11 := by
  rw [lcm_extraPrimePowersK12_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eleven_val]; norm_num)]
  ring

theorem log_lcm_extraPrimePowersK12_q2_7c_base :
    Real.log ((extraPrimePowersK12_q2_7c.foldl Nat.lcm (baseLcm 11) : ℕ) : ℝ) =
      Real.log (baseLcm 11 : ℝ) + 2 * Real.log 7 + Real.log 11 := by
  rw [lcm_extraPrimePowersK12_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eleven_val]; norm_num), log_539]
  ring

theorem log_lcm_extraPrimePowersK12_5c_7c_base :
    Real.log ((extraPrimePowersK12_5c_7c.foldl Nat.lcm (baseLcm 11) : ℕ) : ℝ) =
      Real.log (baseLcm 11 : ℝ) + 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 := by
  rw [lcm_extraPrimePowersK12_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eleven_val]; norm_num), log_13475]
  ring

theorem log_lcm_extraPrimePowersK13_no7_base :
    Real.log ((extraPrimePowersK13_no7.foldl Nat.lcm (baseLcm 12) : ℕ) : ℝ) =
      Real.log (baseLcm 12 : ℝ) + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK13_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_twelve_val]; norm_num), log_143]
  ring

theorem log_lcm_extraPrimePowersK13_q2_7c_base :
    Real.log ((extraPrimePowersK13_q2_7c.foldl Nat.lcm (baseLcm 12) : ℕ) : ℝ) =
      Real.log (baseLcm 12 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK13_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_twelve_val]; norm_num), log_7007]
  ring

theorem log_lcm_extraPrimePowersK13_5c_7c_base :
    Real.log ((extraPrimePowersK13_5c_7c.foldl Nat.lcm (baseLcm 12) : ℕ) : ℝ) =
      Real.log (baseLcm 12 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK13_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_twelve_val]; norm_num), log_175175]
  ring

theorem log_lcm_extraPrimePowersK14_no7_base :
    Real.log ((extraPrimePowersK14_no7.foldl Nat.lcm (baseLcm 13) : ℕ) : ℝ) =
      Real.log (baseLcm 13 : ℝ) + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK14_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_thirteen_val]; norm_num), log_143]
  ring

theorem log_lcm_extraPrimePowersK14_q2_7c_base :
    Real.log ((extraPrimePowersK14_q2_7c.foldl Nat.lcm (baseLcm 13) : ℕ) : ℝ) =
      Real.log (baseLcm 13 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK14_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_thirteen_val]; norm_num), log_7007]
  ring

theorem log_lcm_extraPrimePowersK14_5c_7c_base :
    Real.log ((extraPrimePowersK14_5c_7c.foldl Nat.lcm (baseLcm 13) : ℕ) : ℝ) =
      Real.log (baseLcm 13 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK14_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_thirteen_val]; norm_num), log_175175]
  ring

theorem log_lcm_extraPrimePowersK15_no7_base :
    Real.log ((extraPrimePowersK15_no7.foldl Nat.lcm (baseLcm 14) : ℕ) : ℝ) =
      Real.log (baseLcm 14 : ℝ) + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK15_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fourteen_val]; norm_num), log_143]
  ring

theorem log_lcm_extraPrimePowersK15_q2_7c_base :
    Real.log ((extraPrimePowersK15_q2_7c.foldl Nat.lcm (baseLcm 14) : ℕ) : ℝ) =
      Real.log (baseLcm 14 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK15_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fourteen_val]; norm_num), log_7007]
  ring

theorem log_lcm_extraPrimePowersK15_5c_7c_base :
    Real.log ((extraPrimePowersK15_5c_7c.foldl Nat.lcm (baseLcm 14) : ℕ) : ℝ) =
      Real.log (baseLcm 14 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK15_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fourteen_val]; norm_num), log_175175]
  ring

theorem log_lcm_extraPrimePowersK16_no7_base :
    Real.log ((extraPrimePowersK16_no7.foldl Nat.lcm (baseLcm 15) : ℕ) : ℝ) =
      Real.log (baseLcm 15 : ℝ) + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK16_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fifteen_val]; norm_num), log_143]
  ring

theorem log_lcm_extraPrimePowersK16_q2_7c_base :
    Real.log ((extraPrimePowersK16_q2_7c.foldl Nat.lcm (baseLcm 15) : ℕ) : ℝ) =
      Real.log (baseLcm 15 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK16_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fifteen_val]; norm_num), log_7007]
  ring

theorem log_lcm_extraPrimePowersK16_5c_7c_base :
    Real.log ((extraPrimePowersK16_5c_7c.foldl Nat.lcm (baseLcm 15) : ℕ) : ℝ) =
      Real.log (baseLcm 15 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 := by
  rw [lcm_extraPrimePowersK16_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_fifteen_val]; norm_num), log_175175]
  ring

theorem log_lcm_extraPrimePowersK17_no7_base :
    Real.log ((extraPrimePowersK17_no7.foldl Nat.lcm (baseLcm 16) : ℕ) : ℝ) =
      Real.log (baseLcm 16 : ℝ) + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK17_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_sixteen_val]; norm_num), log_2431]
  ring

theorem log_lcm_extraPrimePowersK17_q2_7c_base :
    Real.log ((extraPrimePowersK17_q2_7c.foldl Nat.lcm (baseLcm 16) : ℕ) : ℝ) =
      Real.log (baseLcm 16 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK17_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_sixteen_val]; norm_num), log_119119]
  ring

theorem log_lcm_extraPrimePowersK17_5c_7c_base :
    Real.log ((extraPrimePowersK17_5c_7c.foldl Nat.lcm (baseLcm 16) : ℕ) : ℝ) =
      Real.log (baseLcm 16 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK17_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_sixteen_val]; norm_num), log_2977975]
  ring

theorem log_lcm_extraPrimePowersK18_no7_base :
    Real.log ((extraPrimePowersK18_no7.foldl Nat.lcm (baseLcm 17) : ℕ) : ℝ) =
      Real.log (baseLcm 17 : ℝ) + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK18_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_seventeen_val]; norm_num), log_2431]
  ring

theorem log_lcm_extraPrimePowersK18_q2_7c_base :
    Real.log ((extraPrimePowersK18_q2_7c.foldl Nat.lcm (baseLcm 17) : ℕ) : ℝ) =
      Real.log (baseLcm 17 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK18_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_seventeen_val]; norm_num), log_119119]
  ring

theorem log_lcm_extraPrimePowersK18_5c_7c_base :
    Real.log ((extraPrimePowersK18_5c_7c.foldl Nat.lcm (baseLcm 17) : ℕ) : ℝ) =
      Real.log (baseLcm 17 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_extraPrimePowersK18_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_seventeen_val]; norm_num), log_2977975]
  ring

theorem log_lcm_extraPrimePowersK19_no7_base :
    Real.log ((extraPrimePowersK19_no7.foldl Nat.lcm (baseLcm 18) : ℕ) : ℝ) =
      Real.log (baseLcm 18 : ℝ) +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK19_no7_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eighteen_val]; norm_num), log_46189]
  ring

theorem log_lcm_extraPrimePowersK19_q2_7c_base :
    Real.log ((extraPrimePowersK19_q2_7c.foldl Nat.lcm (baseLcm 18) : ℕ) : ℝ) =
      Real.log (baseLcm 18 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK19_q2_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eighteen_val]; norm_num), log_2263261]
  ring

theorem log_lcm_extraPrimePowersK19_5c_7c_base :
    Real.log ((extraPrimePowersK19_5c_7c.foldl Nat.lcm (baseLcm 18) : ℕ) : ℝ) =
      Real.log (baseLcm 18 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
  rw [lcm_extraPrimePowersK19_5c_7c_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [baseLcm_eighteen_val]; norm_num), log_56581525]
  ring

/-! #### End-to-end `k = 12..19` prime-power `ln D` assembly theorems -/

private theorem log_speedProd_of_foldl_pp {n C : ℕ} {ms : List ℕ} {rhs : ℝ}
    (hC : 0 < C) (hb : 0 < baseLcm n)
    (hlcm : ms.foldl Nat.lcm (baseLcm n) = C * baseLcm n)
    (hlog : Real.log ((ms.foldl Nat.lcm (baseLcm n) : ℕ) : ℝ) = rhs)
    {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v)
    (hms : ∀ m ∈ ms, m ∣ speedProd v) :
    C * baseLcm n ∣ speedProd v ∧ rhs ≤ Real.log (speedProd v : ℝ) := by
  have hdvd : ms.foldl Nat.lcm (baseLcm n) ∣ speedProd v :=
    foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) hms
  have hDpos : 0 < ms.foldl Nat.lcm (baseLcm n) := by rw [hlcm]; exact Nat.mul_pos hC hb
  refine ⟨hlcm ▸ hdvd, ?_⟩
  rw [← hlog]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-- `k = 12` (`n = 11`), `q ≥ 7` suite (`[7³ = 343, 11² = 121]`, `+6.2897` nats). -/
theorem log_speedProd_k12_of_ppGates_q2_7c
    (Hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11)
    (hI7 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    {v : Fin 11 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    539 * baseLcm 11 ∣ speedProd v ∧
      Real.log (baseLcm 11 : ℝ) + 2 * Real.log 7 + Real.log 11 ≤ Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_eleven_val]; omega)
    lcm_extraPrimePowersK12_q2_7c_base log_lcm_extraPrimePowersK12_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK12_q2_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot

/-- `k = 12` (`n = 11`), full unobstructed suite (`[5³ = 125, 7³ = 343, 11² = 121]`, `+9.5086` nats). -/
theorem log_speedProd_k12_of_ppGates_5c_7c
    (Hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 : ℕ} (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (hI5 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    {v : Fin 11 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    13475 * baseLcm 11 ∣ speedProd v ∧
      Real.log (baseLcm 11 : ℝ) + 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_eleven_val]; omega)
    lcm_extraPrimePowersK12_5c_7c_base log_lcm_extraPrimePowersK12_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK12_5c_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot

/-- `k = 13` (`n = 12`), `q ≥ 7` suite (`[343, 121, 169]`, `+8.8547` nats). -/
theorem log_speedProd_k13_of_ppGates_q2_7c
    (Hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI7 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 12 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    7007 * baseLcm 12 ∣ speedProd v ∧
      Real.log (baseLcm 12 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_twelve_val]; omega)
    lcm_extraPrimePowersK13_q2_7c_base log_lcm_extraPrimePowersK13_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK13_q2_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 13` (`n = 12`), full unobstructed suite (`[125, 343, 121, 169]`, `+12.0735` nats). -/
theorem log_speedProd_k13_of_ppGates_5c_7c
    (Hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 : ℕ} (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI5 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 12 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    175175 * baseLcm 12 ∣ speedProd v ∧
      Real.log (baseLcm 12 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_twelve_val]; omega)
    lcm_extraPrimePowersK13_5c_7c_base log_lcm_extraPrimePowersK13_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK13_5c_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 14` (`n = 13`), `q ≥ 7` suite (`[343, 121, 169]`, `+8.8547` nats). -/
theorem log_speedProd_k14_of_ppGates_q2_7c
    (Hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI7 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 13 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    7007 * baseLcm 13 ∣ speedProd v ∧
      Real.log (baseLcm 13 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_thirteen_val]; omega)
    lcm_extraPrimePowersK14_q2_7c_base log_lcm_extraPrimePowersK14_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK14_q2_7c, extraPrimePowersK13_q2_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 14` (`n = 13`), full unobstructed suite (`[125, 343, 121, 169]`, `+12.0735` nats). -/
theorem log_speedProd_k14_of_ppGates_5c_7c
    (Hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 : ℕ} (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI5 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 13 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    175175 * baseLcm 13 ∣ speedProd v ∧
      Real.log (baseLcm 13 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_thirteen_val]; omega)
    lcm_extraPrimePowersK14_5c_7c_base log_lcm_extraPrimePowersK14_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK14_5c_7c, extraPrimePowersK13_5c_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 15` (`n = 14`), `q ≥ 7` suite (`[343, 121, 169]`, `+8.8547` nats). -/
theorem log_speedProd_k15_of_ppGates_q2_7c
    (Hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI7 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 14 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    7007 * baseLcm 14 ∣ speedProd v ∧
      Real.log (baseLcm 14 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_fourteen_val]; omega)
    lcm_extraPrimePowersK15_q2_7c_base log_lcm_extraPrimePowersK15_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK15_q2_7c, extraPrimePowersK13_q2_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 15` (`n = 14`), full unobstructed suite (`[125, 343, 121, 169]`, `+12.0735` nats). -/
theorem log_speedProd_k15_of_ppGates_5c_7c
    (Hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 : ℕ} (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI5 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 14 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    175175 * baseLcm 14 ∣ speedProd v ∧
      Real.log (baseLcm 14 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_fourteen_val]; omega)
    lcm_extraPrimePowersK15_5c_7c_base log_lcm_extraPrimePowersK15_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK15_5c_7c, extraPrimePowersK13_5c_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 16` (`n = 15`), `q ≥ 7` suite (`[343, 121, 169]`, `+8.8547` nats). -/
theorem log_speedProd_k16_of_ppGates_q2_7c
    (Hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI7 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 15 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    7007 * baseLcm 15 ∣ speedProd v ∧
      Real.log (baseLcm 15 : ℝ) + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_fifteen_val]; omega)
    lcm_extraPrimePowersK16_q2_7c_base log_lcm_extraPrimePowersK16_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK16_q2_7c, extraPrimePowersK13_q2_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 16` (`n = 15`), full unobstructed suite (`[125, 343, 121, 169]`, `+12.0735` nats). -/
theorem log_speedProd_k16_of_ppGates_5c_7c
    (Hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 : ℕ} (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13)
    (hI5 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 15 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    175175 * baseLcm 15 ∣ speedProd v ∧
      Real.log (baseLcm 15 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_fifteen_val]; omega)
    lcm_extraPrimePowersK16_5c_7c_base log_lcm_extraPrimePowersK16_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK16_5c_7c, extraPrimePowersK13_5c_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 17` (`n = 16`), `q ≥ 7` suite (`[343, 121, 169, 289]`, `+11.6879` nats). -/
theorem log_speedProd_k17_of_ppGates_q2_7c
    (Hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17)
    (hI7 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    119119 * baseLcm 16 ∣ speedProd v ∧
      Real.log (baseLcm 16 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_sixteen_val]; omega)
    lcm_extraPrimePowersK17_q2_7c_base log_lcm_extraPrimePowersK17_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK17_q2_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot

/-- `k = 17` (`n = 16`), full unobstructed suite (`[125, 343, 121, 169, 289]`, `+14.9068` nats). -/
theorem log_speedProd_k17_of_ppGates_5c_7c
    (Hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 ell17 : ℕ}
    (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17)
    (hI5 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    2977975 * baseLcm 16 ∣ speedProd v ∧
      Real.log (baseLcm 16 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_sixteen_val]; omega)
    lcm_extraPrimePowersK17_5c_7c_base log_lcm_extraPrimePowersK17_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK17_5c_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot

/-- `k = 18` (`n = 17`), `q ≥ 7` suite (`[343, 121, 169, 289]`, `+11.6879` nats). -/
theorem log_speedProd_k18_of_ppGates_q2_7c
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 : ℕ} (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17)
    (hI7 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    119119 * baseLcm 17 ∣ speedProd v ∧
      Real.log (baseLcm 17 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_seventeen_val]; omega)
    lcm_extraPrimePowersK18_q2_7c_base log_lcm_extraPrimePowersK18_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK18_q2_7c, extraPrimePowersK17_q2_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot

/-- `k = 18` (`n = 17`), full unobstructed suite (`[125, 343, 121, 169, 289]`, `+14.9068` nats). -/
theorem log_speedProd_k18_of_ppGates_5c_7c
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 ell17 : ℕ}
    (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17)
    (hI5 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    2977975 * baseLcm 17 ∣ speedProd v ∧
      Real.log (baseLcm 17 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_seventeen_val]; omega)
    lcm_extraPrimePowersK18_5c_7c_base log_lcm_extraPrimePowersK18_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK18_5c_7c, extraPrimePowersK17_5c_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot

/-- `k = 19` (`n = 18`), `q ≥ 7` suite (`[343, 121, 169, 289, 361]`, `+14.6323` nats). -/
theorem log_speedProd_k19_of_ppGates_q2_7c
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI7 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    2263261 * baseLcm 18 ∣ speedProd v ∧
      Real.log (baseLcm 18 : ℝ) +
        2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_eighteen_val]; omega)
    lcm_extraPrimePowersK19_q2_7c_base log_lcm_extraPrimePowersK19_q2_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK19_q2_7c, extraPrimePowersK20_q2_7c, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot

/-- `k = 19` (`n = 18`), full unobstructed suite (`[125, 343, 121, 169, 289, 361]`, `+17.8512` nats). -/
theorem log_speedProd_k19_of_ppGates_5c_7c
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell5 ell7 ell11 ell13 ell17 ell19 : ℕ}
    (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11) (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19)
    (hI5 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    56581525 * baseLcm 18 ∣ speedProd v ∧
      Real.log (baseLcm 18 : ℝ) +
        2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp (by omega) (by rw [baseLcm_eighteen_val]; omega)
    lcm_extraPrimePowersK19_5c_7c_base log_lcm_extraPrimePowersK19_5c_7c_base hpos hnot ?_
  intro m hm
  simp only [extraPrimePowersK19_5c_7c, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot

end LonelyRunner
