module

public import LonelyRunner.Sieve.Basic
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.CompositeTightBase
public import LonelyRunner.Sieve.CompositeTightK20
public import LonelyRunner.Sieve.PrimeGate
public import LonelyRunner.Sieve.QuarticColoopBridge
public import LonelyRunner.Sieve.WeightedShiftC2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Units-Only Semiprime Disjunction Gates (`SemiprimeDisjunction`)

Formalizes the units-only semiprime disjunction gate for `M = p * q` (`p, q` distinct odd
primes, `p ≤ q`):

1. **Units-only extended-improper predicate** (`inBUnits`, `isUnitsExtImproper`):
   restricts residue tuples `w : Fin n → ℕ` modulo `ℓ * M` to coordinates coprime to `M`
   (`∀ i, Nat.Coprime (w i) M`), while retaining full grid-witness, `gcdExcept`, and
   `few_exceptions` elimination over all `ℓ * M` times.
2. **Disjunction gates** (`dvd_or_dvd_speedProd_of_no_unitsExtImproper`,
   `dvd_or_dvd_speedProd_of_units_tight_lift`):
   if every `(n, ℓ, p * q)`-units-extended-improper tuple is either eliminated directly or
   lies in a closed tight-lift orbit at `Q = ℓ * (p * q)`, then every injective positive
   counterexample `v` satisfies `p ∣ speedProd v ∨ q ∣ speedProd v`.
3. **Logarithmic `+ln(min(p, q))` composition** (`mul_le_speedProd_of_disj`,
   `log_speedProd_ge_add_semiprime_disj`):
   composes cleanly with any coprime base divisor `D ∣ speedProd v` (e.g. from
   `ProductBound` / `RustTrustV2`), unconditionally adding `+ln(p)` nats (`p ≤ q`).
4. **Triangle corollary** (`two_dvd_speedProd_of_triangle`,
   `log_speedProd_ge_add_triangle`):
   if all three semiprime pairs `{pq, pr, qr}` close for distinct primes `p < q < r`, then
   at least two of `{p, q, r}` divide `speedProd v`, giving a factor `≥ p * q`
   (`+ln(p) + ln(q)` nats).

All proofs are pure-kernel (`0` `sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Units-only residue set and extended-improper predicate -/

/-- Units-only residue set modulo `ℓ * M`: `x < ℓ * M` and `Nat.Coprime x M`. -/
def inBUnits (ell M x : ℕ) : Prop :=
  x < ell * M ∧ Nat.Coprime x M

/-- Units-only `(n, ℓ, M)`-extended-improper predicate: all coordinates lie in
`inBUnits ell M`, and the tuple is not extended-proper modulo `ℓ * M`. -/
def isUnitsExtImproper {n : ℕ} (ell M : ℕ) (w : Fin n → ℕ) : Prop :=
  (∀ i, inBUnits ell M (w i)) ∧ ¬ isExtProper ell M w

/-- Reducing a speed coprime to `M` modulo `ℓ * M` preserves coprimality to `M`. -/
theorem coprime_mod_mul_of_coprime {ell M w : ℕ} (hcop : Nat.Coprime w M) :
    Nat.Coprime (w % (ell * M)) M := by
  have hmod : (w % (ell * M)) % M = w % M := Nat.mod_mul_left_mod w ell M
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hcop

/-- Reducing `w` coprime to `M` modulo `ℓ * M` lands in `inBUnits ell M`. -/
theorem inBUnits_of_mod {ell M w : ℕ} (hM : 0 < M) (hell : 0 < ell)
    (hcop : Nat.Coprime w M) : inBUnits ell M (w % (ell * M)) :=
  ⟨Nat.mod_lt w (Nat.mul_pos hell hM), coprime_mod_mul_of_coprime hcop⟩

/-- If primes `p, q` do not divide `speedProd v`, then every coordinate `v i` is coprime to
`p * q`. -/
theorem coprime_mul_of_not_dvd_speedProd {n p q : ℕ} {v : Fin n → ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hnp : ¬ p ∣ speedProd v) (hnq : ¬ q ∣ speedProd v) (i : Fin n) :
    Nat.Coprime (v i) (p * q) := by
  have hpi : ¬ p ∣ v i := fun h => hnp (dvd_speedProd h)
  have hqi : ¬ q ∣ v i := fun h => hnq (dvd_speedProd h)
  exact Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hpi).symm
    (hq.coprime_iff_not_dvd.mpr hqi).symm

/-- If `v'` is a primitive counterexample (`¬ HasLR v'`) with neither `p` nor `q` dividing
`speedProd v'`, then its residue tuple modulo `ℓ * (p * q)` is units-extended-improper. -/
theorem isUnitsExtImproper_mod_of_not_hasLR {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v' : Fin n → ℕ} (hinj' : Function.Injective v') (hpos' : ∀ i, 0 < v' i)
    (hprim : speedGcd v' = 1) (hnot' : ¬ HasLR v')
    (hnp : ¬ p ∣ speedProd v') (hnq : ¬ q ∣ speedProd v') :
    isUnitsExtImproper ell (p * q) (fun i => v' i % (ell * (p * q))) := by
  let M := p * q
  have hM : 0 < M := Nat.mul_pos hp.pos hq.pos
  let r : Fin n → ℕ := fun i => v' i % (ell * M)
  have hU : ∀ i, inBUnits ell M (r i) := fun i =>
    inBUnits_of_mod hM hell (coprime_mul_of_not_dvd_speedProd hp hq hnp hnq i)
  refine ⟨hU, fun hext => ?_⟩
  rcases hext with (hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩
  · obtain ⟨i, hi⟩ := hgcd
    have hne := gcd_gcdExcept_mod_ne_one hi
    have hg2 := two_le_gcdExcept_of_gcd_ne_one hell hM hpos' (by omega) hne
    have Hn1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h := hprev (n - 1) (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel (by omega)]
      simpa [hcast] using h
    exact hnot' (hasLR_of_gcdExcept_moving hn Hn1 hinj' hpos' hprim hg2)
  · have hwit' : hasTimeWitness ell M v' := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v' i) ell M] at this
    exact hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hM) hwit')
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot' (hasLR_of_few_exceptions hd_prime hinj' hpos' h1 h2 h3
      (hprev _ (by omega)))

/-- Units-only W-extended `(n, ℓ, M)`-improper predicate: all coordinates lie in
`inBUnits ell M`, and the tuple is neither extended-proper nor eliminated by a
`WeightedShiftC2` weighted shift at any divisor `d ∣ ℓ * M`. -/
def isUnitsWShiftImproper {n : ℕ} (ell M : ℕ) (w : Fin n → ℕ) : Prop :=
  (∀ i, inBUnits ell M (w i)) ∧ ¬ isWExtProper ell M w

/-- Every units-W-extended-improper tuple is units-extended-improper. -/
theorem isUnitsExtImproper_of_isUnitsWShiftImproper {n ell M : ℕ} {w : Fin n → ℕ}
    (h : isUnitsWShiftImproper ell M w) : isUnitsExtImproper ell M w :=
  ⟨h.1, fun hp => h.2 (Or.inl hp)⟩

/-- If `v'` is a primitive counterexample (`¬ HasLR v'`) with neither `p` nor `q` dividing
`speedProd v'`, then its residue tuple modulo `ℓ * (p * q)` is units-W-extended-improper
(survives grid witnesses, `gcdExcept`, `few_exceptions`, and `WeightedShiftC2` weighted shifts
at every divisor `d ∣ ℓ * (p * q)`). -/
theorem isUnitsWShiftImproper_mod_of_not_hasLR {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v' : Fin n → ℕ} (hinj' : Function.Injective v') (hpos' : ∀ i, 0 < v' i)
    (hprim : speedGcd v' = 1) (hnot' : ¬ HasLR v')
    (hnp : ¬ p ∣ speedProd v') (hnq : ¬ q ∣ speedProd v') :
    isUnitsWShiftImproper ell (p * q) (fun i => v' i % (ell * (p * q))) := by
  have hU := isUnitsExtImproper_mod_of_not_hasLR hn hell hp hq hprev hinj' hpos' hprim hnot' hnp hnq
  refine ⟨hU.1, fun hw => ?_⟩
  rcases hw with hext | ⟨d, hd2, hd_dvd, ⟨i0, hi0⟩, hsum⟩
  · exact hU.2 hext
  · let r : Fin n → ℕ := fun i => v' i % (ell * (p * q))
    have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    have hD_ne : ∃ i : Fin n, d ∣ v' i :=
      ⟨i0, (dvd_mod_iff_of_dvd hd_dvd).mp hi0⟩
    have hE_ne : ∃ i : Fin n, ¬ d ∣ v' i := by
      by_contra hall
      push Not at hall
      have hd_g : d ∣ speedGcd v' := Finset.dvd_gcd fun i _ => hall i
      rw [hprim] at hd_g
      have := Nat.le_of_dvd (by omega) hd_g
      omega
    have hsum' : ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i).sum fun i =>
        Nat.gcd (v' i) d * ((2 * (d / Nat.gcd (v' i) d) - 1) / (n + 1) + 1)) < d := by
      rw [hfilt_eq]
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum
      have hgcd_eq : Nat.gcd (v' i) d = Nat.gcd (r i) d :=
        (gcd_mod_eq_of_dvd hd_dvd).symm
      rw [hgcd_eq]
    have hE_pos : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i).card := by
      obtain ⟨j0, hj0⟩ := hE_ne
      exact Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩)
    exact hnot' (hasLR_of_weightedShift hd2 hinj' hpos' hD_ne hE_ne hsum'
      (hprev _ (by omega)))

/-! ### Section 2: Semiprime disjunction gates (empty and tight-lift forms) -/

/-- Helper: congruence invariance of `CompositeTight.IsTightLift`. -/
theorem isTightLift_of_mod_units {n Q : ℕ} {v : Fin n → ℕ}
    (h : CompositeTight.IsTightLift n Q (fun i => ((v i % Q : ℕ) : ℤ))) :
    CompositeTight.IsTightLift n Q (fun i => (v i : ℤ)) := by
  obtain ⟨b, b', ε, σ, hbb', hε, hmod⟩ := h
  refine ⟨b, b', ε, σ, hbb', hε, fun i => ?_⟩
  have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (v i : ℤ) [ZMOD (Q : ℤ)] := by
    show ((v i % Q : ℕ) : ℤ) % (Q : ℤ) = (v i : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
  exact hcongr.symm.trans (hmod i)

/-- **Empty units-only semiprime disjunction gate:** if no `(n, ℓ, p * q)`-units-extended-improper
tuple exists, then any injective positive counterexample `v` satisfies
`p ∣ speedProd v ∨ q ∣ speedProd v`. -/
theorem dvd_or_dvd_speedProd_of_no_unitsExtImproper {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isUnitsExtImproper ell (p * q) w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hce : ¬ HasLR v) :
    p ∣ speedProd v ∨ q ∣ speedProd v := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnp, hnq⟩ := hneither
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hprod_eq : speedProd v = g ^ n * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  have hnp' : ¬ p ∣ speedProd v' := fun h => hnp (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hnq' : ¬ q ∣ speedProd v' := fun h => hnq (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  exact hI _ (isUnitsExtImproper_mod_of_not_hasLR hn hell hp hq hprev hinj' hpos' hprim hnot' hnp' hnq')

/-- **Tight-lift units-only semiprime disjunction gate:** if every `(n, ℓ, p * q)`-units-extended-improper
tuple is a tight lift modulo `Q = ℓ * (p * q)`, and tight lifts modulo `Q` satisfy `HasLR`
(e.g. via `CompositeTightK18` / `CompositeTightK20` / `CompositeTightK21` when `Q ≥ Q₀`), then
every injective positive counterexample `v` satisfies `p ∣ speedProd v ∨ q ∣ speedProd v`. -/
theorem dvd_or_dvd_speedProd_of_units_tight_lift {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, isUnitsExtImproper ell (p * q) w →
      CompositeTight.IsTightLift n (ell * (p * q)) (fun i => (w i : ℤ)))
    (hTL : ∀ v' : Fin n → ℕ, speedGcd v' = 1 →
      CompositeTight.IsTightLift n (ell * (p * q)) (fun i => (v' i : ℤ)) → HasLR v')
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hce : ¬ HasLR v) :
    p ∣ speedProd v ∨ q ∣ speedProd v := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnp, hnq⟩ := hneither
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hprod_eq : speedProd v = g ^ n * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  have hnp' : ¬ p ∣ speedProd v' := fun h => hnp (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hnq' : ¬ q ∣ speedProd v' := fun h => hnq (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hU := isUnitsExtImproper_mod_of_not_hasLR hn hell hp hq hprev hinj' hpos' hprim hnot' hnp' hnq'
  exact hnot' (hTL v' hprim (isTightLift_of_mod_units (hI _ hU)))

/-- Helper: congruence invariance of `CompositeTight.IsTightLiftBase`. -/
theorem isTightLiftBase_of_mod_units {K Q : ℕ} {base : Fin K → ℕ} {v : Fin K → ℕ}
    (h : CompositeTight.IsTightLiftBase K Q base (fun i => ((v i % Q : ℕ) : ℤ))) :
    CompositeTight.IsTightLiftBase K Q base (fun i => (v i : ℤ)) := by
  obtain ⟨b, b', ε, σ, hbb', hε, hmod⟩ := h
  refine ⟨b, b', ε, σ, hbb', hε, fun i => ?_⟩
  have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (v i : ℤ) [ZMOD (Q : ℤ)] := by
    show ((v i % Q : ℕ) : ℤ) % (Q : ℤ) = (v i : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
  exact hcongr.symm.trans (hmod i)

/-- **Empty W-shifted units-only semiprime disjunction gate:** if no
`(n, ℓ, p * q)`-units-W-extended-improper tuple exists, then any injective positive
counterexample `v` satisfies `p ∣ speedProd v ∨ q ∣ speedProd v`. -/
theorem dvd_or_dvd_speedProd_of_no_unitsWShiftImproper {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isUnitsWShiftImproper ell (p * q) w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hce : ¬ HasLR v) :
    p ∣ speedProd v ∨ q ∣ speedProd v := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnp, hnq⟩ := hneither
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hprod_eq : speedProd v = g ^ n * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  have hnp' : ¬ p ∣ speedProd v' := fun h => hnp (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hnq' : ¬ q ∣ speedProd v' := fun h => hnq (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  exact hI _ (isUnitsWShiftImproper_mod_of_not_hasLR hn hell hp hq hprev hinj' hpos' hprim hnot' hnp' hnq')

/-- **Tight-lift W-shifted units-only semiprime disjunction gate:** if every
`(n, ℓ, p * q)`-units-W-extended-improper tuple is a standard tight lift modulo
`Q = ℓ * (p * q)`, and tight lifts modulo `Q` satisfy `HasLR`, then every injective positive
counterexample `v` satisfies `p ∣ speedProd v ∨ q ∣ speedProd v`. -/
theorem dvd_or_dvd_speedProd_of_unitsWShift_tight_lift {n ell p q : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, isUnitsWShiftImproper ell (p * q) w →
      CompositeTight.IsTightLift n (ell * (p * q)) (fun i => (w i : ℤ)))
    (hTL : ∀ v' : Fin n → ℕ, speedGcd v' = 1 →
      CompositeTight.IsTightLift n (ell * (p * q)) (fun i => (v' i : ℤ)) → HasLR v')
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hce : ¬ HasLR v) :
    p ∣ speedProd v ∨ q ∣ speedProd v := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnp, hnq⟩ := hneither
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hprod_eq : speedProd v = g ^ n * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  have hnp' : ¬ p ∣ speedProd v' := fun h => hnp (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hnq' : ¬ q ∣ speedProd v' := fun h => hnq (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hU := isUnitsWShiftImproper_mod_of_not_hasLR hn hell hp hq hprev hinj' hpos' hprim hnot' hnp' hnq'
  exact hnot' (hTL v' hprim (isTightLift_of_mod_units (hI _ hU)))

/-- **`k = 20` (`n = 19`) tight-lift or `u19Base` units-only semiprime disjunction gate:**
if `Q = ℓ * (p * q) ≥ 2081` and every `(19, ℓ, p * q)`-units-W-extended-improper tuple is
EITHER a standard tight lift (`CompositeTight.IsTightLift 19 Q`, closed for `Q ≥ 1901`) OR
a `u19Base` tight lift (`CompositeTight.IsTightLiftBase 19 Q u19Base`, closed for `Q ≥ 2081`),
then every injective positive counterexample `v : Fin 19 → ℕ` satisfies
`p ∣ speedProd v ∨ q ∣ speedProd v`. -/
theorem dvd_or_dvd_speedProd_of_units_tight_or_u19 {ell p q : ℕ}
    (hell : 0 < ell) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hQ : 2081 ≤ ell * (p * q))
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin 19 → ℕ, isUnitsWShiftImproper ell (p * q) w →
      CompositeTight.IsTightLift 19 (ell * (p * q)) (fun i => (w i : ℤ)) ∨
      CompositeTight.IsTightLiftBase 19 (ell * (p * q)) CompositeTight.u19Base
        (fun i => (w i : ℤ)))
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hce : ¬ HasLR v) :
    p ∣ speedProd v ∨ q ∣ speedProd v := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnp, hnq⟩ := hneither
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin 19 → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hprod_eq : speedProd v = g ^ 19 * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  have hnp' : ¬ p ∣ speedProd v' := fun h => hnp (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hnq' : ¬ q ∣ speedProd v' := fun h => hnq (hprod_eq ▸ dvd_mul_of_dvd_right h _)
  have hU := isUnitsWShiftImproper_mod_of_not_hasLR (by omega) hell hp hq hprev hinj' hpos' hprim hnot' hnp' hnq'
  rcases hI _ hU with hstd | hu19
  · exact hnot' (CompositeTight.hasLR_tightLift19_ge1901 (by omega) hprim
      (isTightLift_of_mod_units hstd))
  · exact hnot' (CompositeTight.hasLR_u19Lift_ge2081 hQ hprim
      (isTightLiftBase_of_mod_units hu19))

/-! ### Section 3: Unconditional `+ln(min(p, q))` factor & log-bound composition -/

/-- A disjunction `p ∣ S ∨ q ∣ S` with `p ≤ q` and both coprime to `D ∣ S` unconditionally
yields `D * p ≤ S` (composable with any existing `ProductBound` / `RustTrustV2` divisor `D`). -/
theorem mul_le_of_dvd_or_dvd {D S p q : ℕ}
    (hS : 0 < S) (hD : D ∣ S) (hpq : p ≤ q)
    (hcp : Nat.Coprime D p) (hcq : Nat.Coprime D q)
    (hdisj : p ∣ S ∨ q ∣ S) :
    D * p ≤ S := by
  rcases hdisj with hp | hq
  · exact Nat.le_of_dvd hS (hcp.mul_dvd_of_dvd_of_dvd hD hp)
  · have hDq : D * q ≤ S := Nat.le_of_dvd hS (hcq.mul_dvd_of_dvd_of_dvd hD hq)
    exact le_trans (Nat.mul_le_mul_left D hpq) hDq

/-- Unconditional `+ln(min(p, q))` logarithmic contribution to `Real.log (speedProd v)`. -/
theorem log_speedProd_ge_add_semiprime_disj {n D p q : ℕ} {v : Fin n → ℕ}
    (hS : 0 < speedProd v) (hDpos : 0 < D) (hppos : 0 < p) (hpq : p ≤ q)
    (hD : D ∣ speedProd v) (hcp : Nat.Coprime D p) (hcq : Nat.Coprime D q)
    (hdisj : p ∣ speedProd v ∨ q ∣ speedProd v) :
    Real.log (D : ℝ) + Real.log (p : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hle : D * p ≤ speedProd v := mul_le_of_dvd_or_dvd hS hD hpq hcp hcq hdisj
  have hD_R : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hp_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hppos
  have hDp_R : (0 : ℝ) < ((D * p : ℕ) : ℝ) := by positivity
  rw [← Real.log_mul (ne_of_gt hD_R) (ne_of_gt hp_R), ← Nat.cast_mul]
  exact Real.log_le_log hDp_R (Nat.cast_le.mpr hle)

/-! ### Section 4: Triangle corollary (`{pq, pr, qr}` ⇒ factor `≥ p * q`) -/

/-- **Triangle corollary:** if `p, q, r` are pairwise distinct primes and all three semiprime
disjunctions `(p ∣ S ∨ q ∣ S)`, `(p ∣ S ∨ r ∣ S)`, `(q ∣ S ∨ r ∣ S)` hold, then at least two
of `{p, q, r}` divide `S`, hence `p * q ∣ S ∨ p * r ∣ S ∨ q * r ∣ S`. -/
theorem two_dvd_of_triangle {S p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : p ∣ S ∨ q ∣ S) (h2 : p ∣ S ∨ r ∣ S) (h3 : q ∣ S ∨ r ∣ S) :
    p * q ∣ S ∨ p * r ∣ S ∨ q * r ∣ S := by
  have cop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have cop_pr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have cop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  rcases h1 with hpS | hqS
  · rcases h3 with hqS | hrS
    · exact Or.inl (cop_pq.mul_dvd_of_dvd_of_dvd hpS hqS)
    · exact Or.inr (Or.inl (cop_pr.mul_dvd_of_dvd_of_dvd hpS hrS))
  · rcases h2 with hpS | hrS
    · exact Or.inl (cop_pq.mul_dvd_of_dvd_of_dvd hpS hqS)
    · exact Or.inr (Or.inr (cop_qr.mul_dvd_of_dvd_of_dvd hqS hrS))

/-- Unconditional `D * p * q ≤ S` from a closed semiprime triangle `{pq, pr, qr}` with
`p < q < r` and `D` coprime to `p, q, r`. -/
theorem mul_le_of_triangle {D S p q r : ℕ}
    (hS : 0 < S) (hD : D ∣ S)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p < q) (hqr : q < r)
    (hcp : Nat.Coprime D p) (hcq : Nat.Coprime D q) (hcr : Nat.Coprime D r)
    (h1 : p ∣ S ∨ q ∣ S) (h2 : p ∣ S ∨ r ∣ S) (h3 : q ∣ S ∨ r ∣ S) :
    D * (p * q) ≤ S := by
  have htri := two_dvd_of_triangle hp hq hr (ne_of_lt hpq) (ne_of_lt (lt_trans hpq hqr))
    (ne_of_lt hqr) h1 h2 h3
  rcases htri with hpqS | hprS | hqrS
  · exact Nat.le_of_dvd hS ((hcp.mul_right hcq).mul_dvd_of_dvd_of_dvd hD hpqS)
  · have hDpr : D * (p * r) ≤ S :=
      Nat.le_of_dvd hS ((hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd hD hprS)
    exact le_trans (Nat.mul_le_mul_left D (Nat.mul_le_mul_left p (le_of_lt hqr))) hDpr
  · have hDqr : D * (q * r) ≤ S :=
      Nat.le_of_dvd hS ((hcq.mul_right hcr).mul_dvd_of_dvd_of_dvd hD hqrS)
    have hle : p * q ≤ q * r := by
      calc p * q ≤ q * q := Nat.mul_le_mul_right q (le_of_lt hpq)
      _ ≤ q * r := Nat.mul_le_mul_left q (le_of_lt hqr)
    exact le_trans (Nat.mul_le_mul_left D hle) hDqr

/-- Unconditional `+ln(p) + ln(q)` logarithmic contribution from a closed semiprime triangle
`{pq, pr, qr}` (`p < q < r`). -/
theorem log_speedProd_ge_add_triangle {n D p q r : ℕ} {v : Fin n → ℕ}
    (hS : 0 < speedProd v) (hDpos : 0 < D)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p < q) (hqr : q < r)
    (hD : D ∣ speedProd v)
    (hcp : Nat.Coprime D p) (hcq : Nat.Coprime D q) (hcr : Nat.Coprime D r)
    (h1 : p ∣ speedProd v ∨ q ∣ speedProd v)
    (h2 : p ∣ speedProd v ∨ r ∣ speedProd v)
    (h3 : q ∣ speedProd v ∨ r ∣ speedProd v) :
    Real.log (D : ℝ) + Real.log (p : ℝ) + Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have hle : D * (p * q) ≤ speedProd v :=
    mul_le_of_triangle hS hD hp hq hr hpq hqr hcp hcq hcr h1 h2 h3
  have hD_R : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hp_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_R : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hDp_R : (0 : ℝ) < (D : ℝ) * (p : ℝ) := mul_pos hD_R hp_R
  have hDpq_R : (0 : ℝ) < ((D * (p * q) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hDpos (Nat.mul_pos hp.pos hq.pos))
  have hlog : Real.log (D : ℝ) + Real.log (p : ℝ) + Real.log (q : ℝ) =
      Real.log ((D * (p * q) : ℕ) : ℝ) := by
    rw [← Real.log_mul (ne_of_gt hD_R) (ne_of_gt hp_R),
        ← Real.log_mul (ne_of_gt hDp_R) (ne_of_gt hq_R),
        mul_assoc]
    push_cast
    rfl
  rw [hlog]
  exact Real.log_le_log hDpq_R (Nat.cast_le.mpr hle)

/-! ### Section 5: Direct `StagedCellsN2Delta18..21` (`W17QuarticPrimeCert`) Bridge -/

/-- **Prime-list realization for semiprime disjunctions:**
Given a base list of certified distinct primes `ps` (all prime, coprime to `D`, dividing `S`)
and a list of pairwise-disjoint semiprime pairs `pairs` (all prime, coprime to `D`, disjoint
from `ps` and each other via `(ps ++ pairs.flatMap (fun pq => [pq.1, pq.2])).Nodup`, with
`p_i ≤ q_i` and `p_i ∣ S ∨ q_i ∣ S`), there exists a concrete `Nodup` list `ps'` of primes
coprime to `D` dividing `S` with `ps.prod * (pairs.map Prod.fst).prod ≤ ps'.prod`. -/
theorem exists_primeList_of_semiprime_disjs {D S : ℕ}
    (ps : List ℕ) (pairs : List (ℕ × ℕ))
    (hnodup : (ps ++ pairs.flatMap (fun pq => [pq.1, pq.2])).Nodup)
    (hps_prime : ∀ r ∈ ps, Nat.Prime r)
    (hps_cop : ∀ r ∈ ps, Nat.Coprime r D)
    (hps_dvd : ∀ r ∈ ps, r ∣ S)
    (hpairs_prime : ∀ pq ∈ pairs, Nat.Prime pq.1 ∧ Nat.Prime pq.2)
    (hpairs_cop : ∀ pq ∈ pairs, Nat.Coprime pq.1 D ∧ Nat.Coprime pq.2 D)
    (hpairs_le : ∀ pq ∈ pairs, pq.1 ≤ pq.2)
    (hpairs_dvd : ∀ pq ∈ pairs, pq.1 ∣ S ∨ pq.2 ∣ S) :
    ∃ ps' : List ℕ,
      ps'.Nodup ∧
      (∀ r ∈ ps', Nat.Prime r) ∧
      (∀ r ∈ ps', Nat.Coprime r D) ∧
      (∀ r ∈ ps', r ∣ S) ∧
      ps.prod * (pairs.map Prod.fst).prod ≤ ps'.prod := by
  induction pairs generalizing ps with
  | nil =>
    refine ⟨ps, ?_, hps_prime, hps_cop, hps_dvd, by simp⟩
    simpa using hnodup
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    have hflat : (ps ++ ([p, q] ++ rest.flatMap (fun xy => [xy.1, xy.2]))).Nodup := by
      simpa [List.flatMap_cons] using hnodup
    have hperm_p : (p :: ps ++ rest.flatMap (fun xy => [xy.1, xy.2])).Nodup := by
      have h1 : (ps ++ p :: rest.flatMap (fun xy => [xy.1, xy.2])).Nodup := by
        have hsub : List.Sublist (ps ++ p :: rest.flatMap (fun xy => [xy.1, xy.2]))
            (ps ++ p :: q :: rest.flatMap (fun xy => [xy.1, xy.2])) :=
          List.Sublist.append_left (List.Sublist.cons_cons p (List.Sublist.cons q (List.Sublist.refl _))) ps
        exact hflat.sublist hsub
      exact (List.perm_middle.nodup_iff).mp h1
    have hperm_q : (q :: ps ++ rest.flatMap (fun xy => [xy.1, xy.2])).Nodup := by
      have h1 : (ps ++ q :: rest.flatMap (fun xy => [xy.1, xy.2])).Nodup := by
        have hsub : List.Sublist (ps ++ q :: rest.flatMap (fun xy => [xy.1, xy.2]))
            (ps ++ p :: q :: rest.flatMap (fun xy => [xy.1, xy.2])) :=
          List.Sublist.append_left (List.Sublist.cons p (List.Sublist.refl _)) ps
        exact hflat.sublist hsub
      exact (List.perm_middle.nodup_iff).mp h1
    have hprime_pq := hpairs_prime (p, q) (by simp)
    have hcop_pq := hpairs_cop (p, q) (by simp)
    have hle_pq : p ≤ q := hpairs_le (p, q) (by simp)
    have hdvd_pq := hpairs_dvd (p, q) (by simp)
    rcases hdvd_pq with hpS | hqS
    · obtain ⟨ps', hnd', hpr', hcp', hdv', hprod'⟩ := ih (p :: ps) hperm_p
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hprime_pq.1
          · exact hps_prime r hmem)
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hcop_pq.1
          · exact hps_cop r hmem)
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hpS
          · exact hps_dvd r hmem)
        (fun xy hxy => hpairs_prime xy (by simp [hxy]))
        (fun xy hxy => hpairs_cop xy (by simp [hxy]))
        (fun xy hxy => hpairs_le xy (by simp [hxy]))
        (fun xy hxy => hpairs_dvd xy (by simp [hxy]))
      refine ⟨ps', hnd', hpr', hcp', hdv', ?_⟩
      simp only [List.map_cons, List.prod_cons] at hprod' ⊢
      calc ps.prod * (p * (rest.map Prod.fst).prod)
          = p * ps.prod * (rest.map Prod.fst).prod := by ring
        _ ≤ ps'.prod := hprod'
    · obtain ⟨ps', hnd', hpr', hcp', hdv', hprod'⟩ := ih (q :: ps) hperm_q
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hprime_pq.2
          · exact hps_prime r hmem)
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hcop_pq.2
          · exact hps_cop r hmem)
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hqS
          · exact hps_dvd r hmem)
        (fun xy hxy => hpairs_prime xy (by simp [hxy]))
        (fun xy hxy => hpairs_cop xy (by simp [hxy]))
        (fun xy hxy => hpairs_le xy (by simp [hxy]))
        (fun xy hxy => hpairs_dvd xy (by simp [hxy]))
      refine ⟨ps', hnd', hpr', hcp', hdv', ?_⟩
      simp only [List.map_cons, List.prod_cons] at hprod' ⊢
      calc ps.prod * (p * (rest.map Prod.fst).prod)
          ≤ ps.prod * (q * (rest.map Prod.fst).prod) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle_pq)
        _ = q * ps.prod * (rest.map Prod.fst).prod := by ring
        _ ≤ ps'.prod := hprod'

/-- **Prime-list realization for a closed semiprime triangle `{pq, pr, qr}`:**
Given a base `Nodup` list `ps` of primes coprime to `D` dividing `S`, and three primes
`p < q < r` outside `ps` and coprime to `D` satisfying all three disjunctions
`p ∣ S ∨ q ∣ S`, `p ∣ S ∨ r ∣ S`, `q ∣ S ∨ r ∣ S`, there exists a concrete `Nodup` list `ps'`
of primes coprime to `D` dividing `S` with `ps.prod * (p * q) ≤ ps'.prod`. -/
theorem exists_primeList_of_triangle {D S p q r : ℕ}
    (ps : List ℕ)
    (hnodup : ps.Nodup)
    (hp_not : p ∉ ps) (hq_not : q ∉ ps) (hr_not : r ∉ ps)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p < q) (hqr : q < r)
    (hps_prime : ∀ x ∈ ps, Nat.Prime x)
    (hps_cop : ∀ x ∈ ps, Nat.Coprime x D)
    (hps_dvd : ∀ x ∈ ps, x ∣ S)
    (hcp : Nat.Coprime p D) (hcq : Nat.Coprime q D) (hcr : Nat.Coprime r D)
    (h1 : p ∣ S ∨ q ∣ S) (h2 : p ∣ S ∨ r ∣ S) (h3 : q ∣ S ∨ r ∣ S) :
    ∃ ps' : List ℕ,
      ps'.Nodup ∧
      (∀ x ∈ ps', Nat.Prime x) ∧
      (∀ x ∈ ps', Nat.Coprime x D) ∧
      (∀ x ∈ ps', x ∣ S) ∧
      ps.prod * (p * q) ≤ ps'.prod := by
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hpr_ne : p ≠ r := ne_of_lt (lt_trans hpq hqr)
  have hqr_ne : q ≠ r := ne_of_lt hqr
  have htwo : (p ∣ S ∧ q ∣ S) ∨ (p ∣ S ∧ r ∣ S) ∨ (q ∣ S ∧ r ∣ S) := by
    rcases h1 with hpS | hqS
    · rcases h3 with hqS | hrS
      · exact Or.inl ⟨hpS, hqS⟩
      · exact Or.inr (Or.inl ⟨hpS, hrS⟩)
    · rcases h2 with hpS | hrS
      · exact Or.inl ⟨hpS, hqS⟩
      · exact Or.inr (Or.inr ⟨hqS, hrS⟩)
  rcases htwo with ⟨hpS, hqS⟩ | ⟨hpS, hrS⟩ | ⟨hqS, hrS⟩
  · refine ⟨p :: q :: ps, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [hpq_ne, hp_not], List.nodup_cons.mpr ⟨hq_not, hnodup⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hq
        · exact hps_prime x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hcp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hcq
        · exact hps_cop x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpS
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hqS
        · exact hps_dvd x hx
    · simp only [List.prod_cons]
      exact le_of_eq (by ring)
  · refine ⟨p :: r :: ps, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [hpr_ne, hp_not], List.nodup_cons.mpr ⟨hr_not, hnodup⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hps_prime x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hcp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hcr
        · exact hps_cop x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpS
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hrS
        · exact hps_dvd x hx
    · simp only [List.prod_cons]
      calc ps.prod * (p * q) ≤ ps.prod * (p * r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_lt hqr))
        _ = p * (r * ps.prod) := by ring
  · refine ⟨q :: r :: ps, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [hqr_ne, hq_not], List.nodup_cons.mpr ⟨hr_not, hnodup⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hq
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hps_prime x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hcq
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hcr
        · exact hps_cop x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hqS
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hrS
        · exact hps_dvd x hx
    · simp only [List.prod_cons]
      have hle : p * q ≤ q * r := by
        calc p * q ≤ q * q := Nat.mul_le_mul_right q (le_of_lt hpq)
          _ ≤ q * r := Nat.mul_le_mul_left q (le_of_lt hqr)
      calc ps.prod * (p * q) ≤ ps.prod * (q * r) := Nat.mul_le_mul_left _ hle
        _ = q * (r * ps.prod) := by ring

private theorem primeOddLoop_of_prime {q d fuel : ℕ} (hq : Nat.Prime q)
    (hd3 : 3 ≤ d) (hd_le : d ≤ q + 2) (hfuel : q + 2 < d + 2 * fuel) :
    LinearMetricW.primeOddLoop q d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    unfold LinearMetricW.primeOddLoop
    split_ifs with hlt hdiv
    · rfl
    · exfalso
      have hmod0 : q % d = 0 := by simpa [beq_iff_eq] using hdiv
      have hd_dvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod0
      rcases hq.eq_one_or_self_of_dvd d hd_dvd with hd1 | hdq
      · omega
      · subst hdq
        have : d < d * d := by nlinarith
        omega
    · have hdsq : d * d ≤ q := Nat.le_of_not_lt hlt
      have hd2_le : d + 2 ≤ q + 2 := by nlinarith
      exact ih (by omega) hd2_le (by omega)

private theorem isPrimeFast_of_prime {q : ℕ} (hq : Nat.Prime q) :
    LinearMetricW.isPrimeFast q = true := by
  unfold LinearMetricW.isPrimeFast
  split_ifs with h2 hbad
  · rfl
  · exfalso
    rcases hbad with hlt2 | hmod2
    · exact absurd hq.two_le (by omega)
    · have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hmod2
      rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h1 | hq2
      · omega
      · exact h2 hq2.symm
  · have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    exact primeOddLoop_of_prime hq (by omega) (by omega) (by omega)

private theorem isStrictSorted_of_pairwise_lt {xs : List ℕ}
    (h : xs.Pairwise (· < ·)) : LinearMetricW.isStrictSorted xs = true := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.pairwise_cons] at h
      simp only [LinearMetricW.isStrictSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1 b (by simp), ih h.2⟩

private theorem isStrictSorted_mergeSort_of_nodup {xs : List ℕ} (hnd : xs.Nodup) :
    LinearMetricW.isStrictSorted (xs.mergeSort (· ≤ ·)) = true := by
  apply isStrictSorted_of_pairwise_lt
  have hle : (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (fun a b => by
        rcases le_total a b with h | h <;> simp [h])
      xs).imp (fun h => by simpa using h)
  have hnd' : (xs.mergeSort (· ≤ ·)).Nodup :=
    (List.mergeSort_perm xs (· ≤ ·)).nodup_iff.mpr hnd
  have hne : (xs.mergeSort (· ≤ ·)).Pairwise (· ≠ ·) := hnd'
  exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)

/-- **Direct `W17QuarticPrimeCert` lifting lemma (sorted list):**
If `pc_min.check = true` and `ps'` is a strictly sorted list of primes all coprime to
`pc_min.D` with `pc_min.primes.prod ≤ ps'.prod`, then replacing `primes` by `ps'` and
`modulus` by `pc_min.D * ps'.prod` preserves `W17QuarticPrimeCert.check = true` with zero
extra `native_decide`. -/
theorem primeCert_of_sorted_prod_le (pc_min : QuarticColoopBridge.W17QuarticPrimeCert)
    (hmin : pc_min.check = true)
    (ps' : List ℕ)
    (hsorted : LinearMetricW.isStrictSorted ps' = true)
    (hprime : ∀ q ∈ ps', Nat.Prime q)
    (hcop : ∀ q ∈ ps', Nat.Coprime q pc_min.D)
    (hle : pc_min.primes.prod ≤ ps'.prod) :
    ({ pc_min with primes := ps', modulus := pc_min.D * ps'.prod } :
      QuarticColoopBridge.W17QuarticPrimeCert).check = true := by
  unfold QuarticColoopBridge.W17QuarticPrimeCert.check LinearMetricW.checkPrimeCert at hmin ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmin ⊢
  rcases hmin with ⟨⟨⟨⟨⟨⟨hD, hd, hN⟩, _⟩, _⟩, hprod⟩, hB⟩, hpow⟩
  have hN_le : pc_min.modulus ≤ pc_min.D * ps'.prod := by
    rw [← hprod]
    exact Nat.mul_le_mul_left pc_min.D hle
  have hN'_pos : 0 < pc_min.D * ps'.prod := lt_of_lt_of_le hN hN_le
  have hall : ps'.all (fun q => LinearMetricW.isPrimeFast q && decide (¬ q ∣ pc_min.D)) = true := by
    rw [List.all_eq_true]
    intro q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨isPrimeFast_of_prime (hprime q hq), fun hdvd => ?_⟩
    have h1 : q ∣ Nat.gcd q pc_min.D := Nat.dvd_gcd dvd_rfl hdvd
    rw [(hcop q hq).gcd_eq_one] at h1
    exact (hprime q hq).not_dvd_one h1
  have hpow' : 13591409143 ^ pc_min.m_c * pc_min.d_c ^ pc_min.k_c <
      pc_min.D * ps'.prod * 5000000000 ^ pc_min.m_c * (pc_min.c_c + pc_min.d_c) ^ pc_min.k_c := by
    refine lt_of_lt_of_le hpow ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN_le)
  exact ⟨⟨⟨⟨⟨⟨hD, hd, hN'_pos⟩, hsorted⟩, hall⟩, trivial⟩, hB⟩, hpow'⟩

/-- **Direct `W17QuarticPrimeCert` lifting lemma (arbitrary `Nodup` list):**
If `pc_min.check = true` and `ps'` is any `Nodup` list of primes all coprime to `pc_min.D`
with `pc_min.primes.prod ≤ ps'.prod`, then sorting `ps'` via `mergeSort` yields a valid
`W17QuarticPrimeCert` with identical `D`, `B_cert`, and `primes.toFinset = ps'.toFinset`
satisfying `pc'.check = true` — plugging directly into `lonelyRunnerPosInt_N2_{17..20}_of_primeCert`
with zero extra `native_decide` and zero edits to `StagedCellsN2Delta18..21`. -/
theorem primeCert_of_prod_le (pc_min : QuarticColoopBridge.W17QuarticPrimeCert)
    (hmin : pc_min.check = true)
    (ps' : List ℕ)
    (hnodup : ps'.Nodup)
    (hprime : ∀ q ∈ ps', Nat.Prime q)
    (hcop : ∀ q ∈ ps', Nat.Coprime q pc_min.D)
    (hle : pc_min.primes.prod ≤ ps'.prod) :
    let ps_sorted := ps'.mergeSort (· ≤ ·)
    let pc' : QuarticColoopBridge.W17QuarticPrimeCert :=
      { pc_min with primes := ps_sorted, modulus := pc_min.D * ps_sorted.prod }
    pc'.D = pc_min.D ∧
    pc'.B_cert = pc_min.B_cert ∧
    pc'.primes.toFinset = ps'.toFinset ∧
    pc'.check = true := by
  intro ps_sorted pc'
  have hperm : ps_sorted.Perm ps' := List.mergeSort_perm ps' (· ≤ ·)
  have hsorted : LinearMetricW.isStrictSorted ps_sorted = true :=
    isStrictSorted_mergeSort_of_nodup hnodup
  have hprime' : ∀ q ∈ ps_sorted, Nat.Prime q := fun q hq => hprime q (hperm.subset hq)
  have hcop' : ∀ q ∈ ps_sorted, Nat.Coprime q pc_min.D := fun q hq => hcop q (hperm.subset hq)
  have hprod_eq : ps_sorted.prod = ps'.prod := hperm.prod_eq
  have hfin : ps_sorted.toFinset = ps'.toFinset := by
    ext q
    simp only [List.mem_toFinset]
    exact hperm.mem_iff
  refine ⟨rfl, rfl, hfin, ?_⟩
  exact primeCert_of_sorted_prod_le pc_min hmin ps_sorted hsorted hprime' hcop'
    (hprod_eq ▸ hle)

end LonelyRunner
