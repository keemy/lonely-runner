module

public import LonelyRunner.Sieve.PrimePowerGate
public import LonelyRunner.Sieve.CompositeTightBridge
public import LonelyRunner.Sieve.CompositeTightQ0
public import LonelyRunner.Sieve.ConcreteQCertsK20D5Extra

@[expose] public section

/-!
# Leaf Gates for Prime-Power Sieve (`LeafGates`)

Conditional interfaces connecting extended prime-power improper residue classification
(`isExtPrimePowImproper`) to divisibility of `speedProd` via tight-lift and concrete-modulus
closures for `n = 18` (`k = 19`) and `n = 19` (`k = 20`).

The residue classification obligation (`classify`) remains an explicit hypothesis so that
any verified classifier (pure-kernel or otherwise) can plug directly into `pp19`, `gate19`,
and `gate20`.

All proofs in this module are pure-kernel (`0` `sorry`, `0` `native_decide`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner

open CompositeTight

/-- Generic prime-power residue divisibility gate: if every `isExtPrimePowImproper ell q e`
residue satisfies `leaf` and every primitive vector `v` whose mod-`ell * q ^ e` residue satisfies
`leaf` has the Lonely Runner property, then any counterexample `v` satisfies `q ^ e ∣ speedProd v`. -/
theorem residueDvd {n q e ell : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (leaf : (Fin n → ℕ) → Prop)
    (classify : ∀ w, isExtPrimePowImproper ell q e w → leaf w)
    (close : ∀ v : Fin n → ℕ, speedGcd v = 1 →
      leaf (fun i => v i % (ell * q ^ e)) → HasLR v)
    {v : Fin n → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q ^ e ∣ speedProd v := by
  by_contra h
  have hr := isExtImproper_mod_of_not_hasLR hn hell (Nat.pow_pos hq) prev hi hp hg hc h
  exact hc (close v hg (classify _ ⟨inBProd_of_mod (Nat.pow_pos hq) hell h, hr.2⟩))

/-- Direct prime-power tight-lift gate for `n = 18` (`k = 19`) when `325 ≤ ell * q ^ e`. -/
theorem pp19 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q) (hQ : 325 ≤ ell * q ^ e)
    (prev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (classify : ∀ w : Fin 18 → ℕ, isExtPrimePowImproper ell q e w →
      isTightLiftMod (ell * q ^ e) w)
    {v : Fin 18 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q ^ e ∣ speedProd v :=
  residueDvd (by decide : 3 ≤ 18) hell hq prev _ classify
    (fun _ h t => CompositeTightQ0.hasLR_tightLift18_ge325 hQ h (isTightLiftMod_of_mod t))
    hi hp hg hc

/-- Divisor-level tight-lift leaf predicate for `n = 18` (`k = 19`). -/
def leaf19 (M : ℕ) (w : Fin 18 → ℕ) : Prop :=
  ∃ Q, Q ∣ M ∧ 325 ≤ Q ∧ isTightLiftMod Q (fun i => w i % Q)

/-- Divisor-level prime-power tight-lift gate for `n = 18` (`k = 19`). -/
theorem gate19 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (classify : ∀ w : Fin 18 → ℕ, isExtPrimePowImproper ell q e w →
      leaf19 (ell * q ^ e) w)
    {v : Fin 18 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q ^ e ∣ speedProd v := by
  refine residueDvd (by decide : 3 ≤ 18) hell hq prev _ classify ?_ hi hp hg hc
  intro u hu t
  obtain ⟨Q, hd, hQ, hs⟩ := t
  simp only [Nat.mod_mod_of_dvd _ hd] at hs
  exact CompositeTightQ0.hasLR_tightLift18_ge325 hQ hu (isTightLiftMod_of_mod hs)

/-- Divisor-level leaf predicate for `n = 19` (`k = 20`), combining the `Q ≥ 1901` tight-lift
closure, the concrete `k20ConcreteFullModuliAll` closure, and the `Q ≥ 2081` `u19Base` closure. -/
def leaf20 (M : ℕ) (w : Fin 19 → ℕ) : Prop :=
  ∃ Q, Q ∣ M ∧
    (((1901 ≤ Q ∨ Q ∈ k20ConcreteFullModuliAll) ∧ isTightLiftMod Q (fun i => w i % Q)) ∨
    (2081 ≤ Q ∧ IsTightLiftBase 19 Q u19Base (fun i => ((w i % Q : ℕ) : ℤ))))

/-- Leaf closure for `n = 19` (`k = 20`): any primitive vector whose mod-`M` residue satisfies
`leaf20 M` has the Lonely Runner property. -/
theorem close20 (M : ℕ) (v : Fin 19 → ℕ) (hg : speedGcd v = 1)
    (h : leaf20 M (fun i => v i % M)) : HasLR v := by
  obtain ⟨Q, hd, t⟩ := h
  simp only [Nat.mod_mod_of_dvd _ hd] at t
  rcases t with ⟨hQ, hs⟩ | ⟨hQ, hu⟩
  · have hl := isTightLiftMod_of_mod hs
    rcases hQ with h1 | h1
    · exact hasLR_tightLift19_ge1901 h1 hg hl
    · exact hasLR_tightLift19_of_dvd_mem_fullModuliAll h1 (dvd_refl Q) hg hl
  · apply hasLR_u19Lift_ge2081 hQ hg
    obtain ⟨b, b', ε, σ, hi, he, hm⟩ := hu
    refine ⟨b, b', ε, σ, hi, he, fun i => Int.ModEq.trans ?_ (hm i)⟩
    show (v i : ℤ) % (Q : ℤ) = ((v i % Q : ℕ) : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]

/-- Divisor-level prime-power leaf gate for `n = 19` (`k = 20`). -/
theorem gate20 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (classify : ∀ w : Fin 19 → ℕ, isExtPrimePowImproper ell q e w →
      leaf20 (ell * q ^ e) w)
    {v : Fin 19 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q ^ e ∣ speedProd v :=
  residueDvd (by decide : 3 ≤ 19) hell hq prev _ classify (close20 _) hi hp hg hc

end LonelyRunner
