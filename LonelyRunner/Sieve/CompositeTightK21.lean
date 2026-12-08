module

public import LonelyRunner.Sieve.CompositeTightRUP
public import LonelyRunner.Sieve.CompositeTightK21.C00
public import LonelyRunner.Sieve.CompositeTightK21.C01
public import LonelyRunner.Sieve.CompositeTightK21.C02
public import LonelyRunner.Sieve.CompositeTightK21.C03
public import LonelyRunner.Sieve.CompositeTightK21.C04
public import LonelyRunner.Sieve.CompositeTightK21.C05
public import LonelyRunner.Sieve.CompositeTightK21.C06
public import LonelyRunner.Sieve.CompositeTightK21.C07
public import LonelyRunner.Sieve.CompositeTightK21.C08
public import LonelyRunner.Sieve.CompositeTightK21.C09
public import LonelyRunner.Sieve.CompositeTightK21.C10
public import LonelyRunner.Sieve.CompositeTightK21.C11
public import LonelyRunner.Sieve.CompositeTightK21.C12
public import LonelyRunner.Sieve.CompositeTightK21.C13
public import LonelyRunner.Sieve.CompositeTightK21.C14
public import LonelyRunner.Sieve.CompositeTightK21.C15

@[expose] public section

/-!
# Pure-Kernel `k = 21` (`K = 20, N = 21`) Composite Tight-Orbit Closure (`CompositeTightK21`)

Closes `HypTightH 20 Q` and `hasLR_tightLift20_ge7141` unconditionally for all `Q ≥ 7141`
via `d(d - 1) = 42×` symmetry reduction + parallel-chunked static `Trie8` pure-kernel RUP
verification (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

* `d = 3`: `diagLift_20_3_ge4000` (`CompositeTightOrbit.lean`, `Q₀ = 4000`).
* `d = 7`: `diagLift_20_7_ge7141` (1347 used boxes, 80312 active RUP steps across
  16 parallel chunks `CompositeTightK21.C00`..`C15`).
* Full closure: `hypTightH_20_ge7141` and `hasLR_tightLift20_ge7141`.
-/

namespace LonelyRunner.CompositeTight

private theorem factor_21 {p : ℕ} (hp : p.Prime) (hp21 : p ∣ 21) :
    (p = 3 ∧ (21 : ℕ).factorization p = 1) ∨ (p = 7 ∧ (21 : ℕ).factorization p = 1) := by
  have h21 : 3 ^ 1 * 7 ^ 1 = 21 := by decide
  have hp_mul : p ∣ 3 ^ 1 * 7 ^ 1 := h21.symm ▸ hp21
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 3 := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (7 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h21, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]
  · have hEq : p = 7 := ((by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (3 : ℕ).factorization 7 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h21, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [(by decide : Nat.Prime 7).factorization_self, h0]

/-- Pure-kernel `d = 7` diagonal-lift theorem for `k = 21` (`K = 20, N = 21, Q₀ = 7141`). -/
theorem diagLift_20_7_ge7141 {Q : ℕ} (hQ : 7141 ≤ Q) {m : Fin 20 → ℤ}
    (hm : WitnessFreeLift 20 Q 7 m) : DiagLift 20 7 m :=
  diagLift_of_staticRUP (nOrig := 1884) (nTotal := 82196) (emptyId := 82195)
    (by decide) (by decide : Nat.Prime 7) (by decide : 7 ∣ 21)
    K21.orig_K20_d7_7141_valid K21.nOrig_K20_d7_eq
    (fun m₀ h => by
      have h := K21.sound_C00 m₀ h
      have h := K21.sound_C01 m₀ h
      have h := K21.sound_C02 m₀ h
      have h := K21.sound_C03 m₀ h
      have h := K21.sound_C04 m₀ h
      have h := K21.sound_C05 m₀ h
      have h := K21.sound_C06 m₀ h
      have h := K21.sound_C07 m₀ h
      have h := K21.sound_C08 m₀ h
      have h := K21.sound_C09 m₀ h
      have h := K21.sound_C10 m₀ h
      have h := K21.sound_C11 m₀ h
      have h := K21.sound_C12 m₀ h
      have h := K21.sound_C13 m₀ h
      have h := K21.sound_C14 m₀ h
      have h := K21.sound_C15 m₀ h
      exact h)
    (by decide) K21.empty_K20_d7_get hQ hm

/-- Full unconditional `k = 21` (`K = 20, N = 21 = 3 · 7`) tight-orbit theorem for all `Q ≥ 7141`
via pure kernel `by decide +kernel` (zero `native_decide`, strictly standard axioms). -/
theorem hypTightH_20_ge7141 : ∀ Q ≥ 7141, HypTightH 20 Q := by
  intro Q hQ p hp hp21 m hm
  rcases factor_21 hp hp21 with ⟨rfl, h3⟩ | ⟨rfl, h7⟩
  · rw [h3] at hm ⊢
    exact diagLift_20_3_ge4000 (by omega) hm
  · rw [h7] at hm ⊢
    exact diagLift_20_7_ge7141 hQ hm

/-- Every primitive tight lift of `k = 21` (`K = 20, N = 21`) modulo any `Q ≥ 7141`
(coprime to `21` or not) satisfies `LonelyRunner.HasLR v`. -/
theorem hasLR_tightLift20_ge7141 {Q : ℕ} (hQ : 7141 ≤ Q) {v : Fin 20 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 20 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_20_ge7141 Q hQ) hgcd hlift

end LonelyRunner.CompositeTight
