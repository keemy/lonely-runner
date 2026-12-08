module

public import LonelyRunner.Sieve.CompositeTightLow
public import LonelyRunner.Sieve.CompositeTightRUP
public import LonelyRunner.Sieve.CompositeTightK14.C00
public import LonelyRunner.Sieve.CompositeTightK14.C01
public import LonelyRunner.Sieve.CompositeTightK14.C02
public import LonelyRunner.Sieve.CompositeTightK14.C03
public import LonelyRunner.Sieve.CompositeTightK14.C04
public import LonelyRunner.Sieve.CompositeTightK14.C05
public import LonelyRunner.Sieve.CompositeTightK14.C06
public import LonelyRunner.Sieve.CompositeTightK14.C07

@[expose] public section

/-!
# Sharp Exact-Minimal-`Q₀` Pure-Kernel `k = 14` (`K = 13, N = 14`) Tight-Orbit Closure

Closes `HypTightH 13 Q` and `hasLR_tightLift13_ge771` unconditionally at the **exact minimal
threshold `Q₀ = 771`** (both `d = 2` and `d = 7` are satisfiable at `Q₀ = 770`) via
`d(d - 1) = 42×` symmetry reduction + parallel-chunked static `Trie8` pure-kernel RUP
verification (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

* `d = 2`: `diagLift_13_2_ge771` (`CompositeTightLow.lean`, exact min `Q₀ = 771`).
* `d = 7`: `diagLift_13_7_ge771` (exact min `Q₀ = 771`, 457 used boxes,
  28893 active RUP steps, 429869 hints across 8 parallel chunks
  `CompositeTightK14.C00`..`C07`).
* Full closure: `hypTightH_13_ge771` and `hasLR_tightLift13_ge771`.
-/

namespace LonelyRunner.CompositeTight

private theorem factor_14 {p : ℕ} (hp : p.Prime) (hp14 : p ∣ 14) :
    (p = 2 ∧ (14 : ℕ).factorization p = 1) ∨ (p = 7 ∧ (14 : ℕ).factorization p = 1) := by
  have h14 : 2 ^ 1 * 7 ^ 1 = 14 := by decide
  have hp_mul : p ∣ 2 ^ 1 * 7 ^ 1 := h14.symm ▸ hp14
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 2 := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (7 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h14, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self, h0]
  · have hEq : p = 7 := ((by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (2 : ℕ).factorization 7 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h14, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [(by decide : Nat.Prime 7).factorization_self, h0]

/-- Exact minimal-`Q₀` `d = 7` diagonal-lift theorem for `k = 14` (`K = 13, N = 14, Q₀ = 771`). -/
theorem diagLift_13_7_ge771 {Q : ℕ} (hQ : 771 ≤ Q) {m : Fin 13 → ℤ}
    (hm : WitnessFreeLift 13 Q 7 m) : DiagLift 13 7 m :=
  diagLift_of_staticRUP (nOrig := 805) (nTotal := 29698) (emptyId := 29697)
    (by decide) (by decide : Nat.Prime 7) (by decide : 7 ∣ 14)
    K14.orig_K13_d7_771_valid K14.nOrig_K13_d7_eq
    (fun m₀ h => by
      have h := K14.sound_C00 m₀ h
      have h := K14.sound_C01 m₀ h
      have h := K14.sound_C02 m₀ h
      have h := K14.sound_C03 m₀ h
      have h := K14.sound_C04 m₀ h
      have h := K14.sound_C05 m₀ h
      have h := K14.sound_C06 m₀ h
      have h := K14.sound_C07 m₀ h
      exact h)
    (by decide) K14.empty_K13_d7_get hQ hm

/-- Full unconditional `k = 14` (`K = 13, N = 14 = 2 · 7`) tight-orbit theorem at exact minimal
`Q₀ = 771` via pure kernel `by decide +kernel` (zero `native_decide`, strictly standard axioms). -/
theorem hypTightH_13_ge771 : ∀ Q ≥ 771, HypTightH 13 Q := by
  intro Q hQ p hp hp14 m hm
  rcases factor_14 hp hp14 with ⟨rfl, h2⟩ | ⟨rfl, h7⟩
  · rw [h2] at hm ⊢
    exact diagLift_13_2_ge771 hQ hm
  · rw [h7] at hm ⊢
    exact diagLift_13_7_ge771 hQ hm

/-- Every primitive tight lift of `k = 14` (`K = 13, N = 14`) modulo any `Q ≥ 771`
(coprime to `14` or not) satisfies `LonelyRunner.HasLR v`. -/
theorem hasLR_tightLift13_ge771 {Q : ℕ} (hQ : 771 ≤ Q) {v : Fin 13 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 13 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_13_ge771 Q hQ) hgcd hlift

end LonelyRunner.CompositeTight
