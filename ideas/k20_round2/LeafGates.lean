import LonelyRunner.Sieve.PrimePowerGate
import LonelyRunner.Sieve.CompositeTightBridge
import LonelyRunner.Sieve.CompositeTightQ0
import LonelyRunner.Sieve.ConcreteQCertsK20D5Extra

/- Conditional interfaces. The residue classification remains an explicit obligation. -/
namespace LonelyRunner.RoundTwo
open CompositeTight

theorem residueDvd {n q e ell : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m+1)))
    (leaf : (Fin n → ℕ) → Prop)
    (classify : ∀ w, isExtPrimePowImproper ell q e w → leaf w)
    (close : ∀ v : Fin n → ℕ, speedGcd v = 1 →
      leaf (fun i => v i % (ell * q^e)) → HasLR v)
    {v : Fin n → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q^e ∣ speedProd v := by
  by_contra h
  have hr := isExtImproper_mod_of_not_hasLR hn hell (Nat.pow_pos hq) prev hi hp hg hc h
  exact hc (close v hg (classify _ ⟨inBProd_of_mod (Nat.pow_pos hq) hell h, hr.2⟩))

theorem pp19 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q) (hQ : 325 ≤ ell * q^e)
    (prev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m+1)))
    (classify : ∀ w : Fin 18 → ℕ, isExtPrimePowImproper ell q e w →
      isTightLiftMod (ell * q^e) w)
    {v : Fin 18 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q^e ∣ speedProd v :=
  residueDvd (by decide : 3 ≤ 18) hell hq prev _ classify
    (fun _ h t => CompositeTightQ0.hasLR_tightLift18_ge325 hQ h (isTightLiftMod_of_mod t))
    hi hp hg hc

def leaf19 (M : ℕ) (w : Fin 18 → ℕ) : Prop :=
  ∃ Q, Q ∣ M ∧ 325 ≤ Q ∧ isTightLiftMod Q (fun i => w i % Q)

theorem gate19 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m+1)))
    (classify : ∀ w : Fin 18 → ℕ, isExtPrimePowImproper ell q e w →
      leaf19 (ell * q^e) w)
    {v : Fin 18 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q^e ∣ speedProd v := by
  refine residueDvd (by decide : 3 ≤ 18) hell hq prev _ classify ?_ hi hp hg hc
  intro u hu t
  obtain ⟨Q, hd, hQ, hs⟩ := t
  simp only [Nat.mod_mod_of_dvd _ hd] at hs
  exact CompositeTightQ0.hasLR_tightLift18_ge325 hQ hu (isTightLiftMod_of_mod hs)

def leaf20 (M : ℕ) (w : Fin 19 → ℕ) : Prop :=
  ∃ Q, Q ∣ M ∧
    (((1901 ≤ Q ∨ Q ∈ k20ConcreteFullModuliAll) ∧ isTightLiftMod Q (fun i => w i % Q)) ∨
    (2081 ≤ Q ∧ IsTightLiftBase 19 Q u19Base (fun i => ((w i % Q : ℕ) : ℤ))))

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
    obtain ⟨b,b',ε,σ,hi,he,hm⟩ := hu
    refine ⟨b,b',ε,σ,hi,he,fun i => Int.ModEq.trans ?_ (hm i)⟩
    show (v i : ℤ) % (Q : ℤ) = ((v i % Q : ℕ) : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]

theorem gate20 {q e ell : ℕ} (hell : 0 < ell) (hq : 0 < q)
    (prev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m+1)))
    (classify : ∀ w : Fin 19 → ℕ, isExtPrimePowImproper ell q e w →
      leaf20 (ell * q^e) w)
    {v : Fin 19 → ℕ} (hi : Function.Injective v) (hp : ∀ i, 0 < v i)
    (hg : speedGcd v = 1) (hc : ¬ HasLR v) : q^e ∣ speedProd v :=
  residueDvd (by decide : 3 ≤ 19) hell hq prev _ classify (close20 _) hi hp hg hc

#print axioms pp19
#print axioms gate19
#print axioms gate20
end LonelyRunner.RoundTwo
