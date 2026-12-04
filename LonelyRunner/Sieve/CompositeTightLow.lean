module

public import LonelyRunner.Sieve.CompositeTightOrbit

@[expose] public section

/-!
# Composite-`K` Tight-Orbit Certificates for Lower Composite `k` (`k = 8, 9, 10, 12, 14, 15, 16`)

Extends `LonelyRunner.CompositeTightOrbit` to all composite runner counts `k ∈ {8, 9, 10, 12, 14, 15, 16}`
(`K = k - 1 ∈ {7, 8, 9, 11, 13, 14, 15}`, `N = K + 1 ∈ {8, 9, 10, 12, 14, 15, 16}`) via pure-kernel
`by decide` certificates (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

## Summary of Certified Thresholds

* **`k = 8` (`K = 7, N = 8 = 2^3`):** Full closure `hypTightH_7_ge121` & `hasLR_tightLift7_ge121`
  for all `Q ≥ 121` via `2 → 4 → 8` step-lift chain (`273` total nodes).
* **`k = 9` (`K = 8, N = 9 = 3^2`):** Full closure `hypTightH_8_ge217` & `hasLR_tightLift8_ge217`
  for all `Q ≥ 217` via `TightMaskTree` `d = 3` + `3 → 9` step-lift (`2,982` total nodes).
* **`k = 10` (`K = 9, N = 10 = 2 · 5`):** Full closure `hypTightH_9_ge500` & `hasLR_tightLift9_ge500`
  for all `Q ≥ 500` via `d = 2` (`43` nodes) + `TightMaskTree` `d = 5` (`4,819` nodes), plus
  `diagLift_9_2_ge241` (`65` nodes) at exact minimal `Q₀ = 241`.
* **`k = 12` (`K = 11, N = 12 = 2^2 · 3`):** Full closure `hypTightH_11_ge505` & `hasLR_tightLift11_ge505`
  for all `Q ≥ 505` via `2 → 4` step-lift (`261` nodes) + `TightMaskTree` `d = 3` (`723` nodes).
* **`k = 14` (`K = 13, N = 14 = 2 · 7`):** Partial factor `diagLift_13_2_ge771` (`d = 2`, `59` nodes)
  plus general glue `hypTightH_13_of_trees` / `hypTightH_13_of_cert_and_mask`. (`d = 7` is structurally
  blocked: `min_fail = 13/13` across all `1,561` interval rules, raw tree depth lb `7^13`.)
* **`k = 15` (`K = 14, N = 15 = 3 · 5`):** Partial factor `diagLift_14_3_ge901` (`d = 3` `TightMaskTree`,
  `637` nodes) plus general glue `hypTightH_14_of_trees` / `hypTightH_14_of_masks`. (`d = 5` is structurally
  blocked: `min_fail = 7/14` across `1,305` interval rules, `30k`-node mask probe aborts at `Q₀ = 5000`.)
* **`k = 16` (`K = 15, N = 16 = 2^4`):** Full closure `hypTightH_15_ge881` & `hasLR_tightLift15_ge881`
  for all `Q ≥ 881` via `2 → 4 → 8 → 16` step-lift chain (`1,647` total nodes).

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`) and Toner Prop C.2 (Zenodo `23552885`).
-/

namespace LonelyRunner.CompositeTight

open scoped BigOperators

/-! ### §1  Multi-Stage Step-Lift & Prime-Power Combiners -/

/-- Lift a general `DiagLift K d_prev` property (proved via `TightCertTree`, `TightMaskTree`,
or prior step lifts) to `DiagLift K (d_prev * p)` via `d_prev` `TightStepTree` certificates. -/
theorem diagLift_step_of_diagPrev {K d_prev p Q0 : ℕ}
    (hQ0 : 0 < Q0) (hd : d_prev * p ∣ K + 1) (hd_prev : 0 < d_prev) (hp : 0 < p)
    (hprev : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin K → ℤ,
      WitnessFreeLift K Q d_prev m → DiagLift K d_prev m)
    (t_step : Fin d_prev → TightCertTree K)
    (ht_step : ∀ j0 : Fin d_prev, checkTightStepTree K d_prev p j0.1 Q0 (t_step j0) = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q (d_prev * p) m) :
    DiagLift K (d_prev * p) m := by
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdpos : 0 < d_prev * p := Nat.mul_pos hd_prev hp
  have hm_prev_wf : WitnessFreeLift K Q d_prev m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_right d_prev p) hm
  obtain ⟨j, hj⟩ := hprev hQ m hm_prev_wf
  have hdprevZ : (0 : ℤ) < (d_prev : ℤ) := by exact_mod_cast hd_prev
  let j0 : Fin d_prev :=
    ⟨(j % (d_prev : ℤ)).toNat, by
      have h0 : 0 ≤ j % (d_prev : ℤ) := Int.emod_nonneg _ hdprevZ.ne'
      have h1 : j % (d_prev : ℤ) < (d_prev : ℤ) := Int.emod_lt_of_pos _ hdprevZ
      omega⟩
  have hj0_mod : (j0.1 : ℤ) ≡ j [ZMOD (d_prev : ℤ)] := by
    have h0 : 0 ≤ j % (d_prev : ℤ) := Int.emod_nonneg _ hdprevZ.ne'
    show (j0.1 : ℤ) % (d_prev : ℤ) = j % (d_prev : ℤ)
    simp only [j0]
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hm_prev : ∀ i : Fin K, m i ≡ (j0.1 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d_prev : ℤ)] :=
    fun i => (hj i).trans (hj0_mod.symm.mul_right _)
  exact diagLift_step_of_checkTightStepTree hd hd_prev hp (ht_step j0) hQ hm hm_prev

/-- If `K + 1 = p₀ ^ e₀` is a prime power (`e₀ ≥ 1`) and `DiagLift K (p₀ ^ e₀)` holds for all
`Q ≥ Q₀`, then `HypTightH K Q` holds for all `Q ≥ Q₀`. -/
theorem hypTightH_of_primePower {K p₀ e₀ Q0 : ℕ}
    (hp₀ : p₀.Prime) (_he₀ : 1 ≤ e₀) (hprod : p₀ ^ e₀ = K + 1)
    (hdiag : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin K → ℤ,
      WitnessFreeLift K Q (p₀ ^ e₀) m → DiagLift K (p₀ ^ e₀) m) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  have hpp₀ : p = p₀ := by
    have hp_pow : p ∣ p₀ ^ e₀ := hprod.symm ▸ hp_dvd
    exact (hp₀.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_pow) |>.symm
  subst hpp₀
  have hfac : (K + 1).factorization p = e₀ := by
    rw [← hprod, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
  rw [hfac] at hm ⊢
  exact hdiag hQ m hm

/-- General two-prime-power combiner from arbitrary `DiagLift` handlers (e.g. mixing
`TightCertTree`, `TightStepTree`, and `TightMaskTree`). -/
theorem hypTightH_of_two_diagLifts {K p₁ e₁ p₂ e₂ Q0 : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = K + 1)
    (h1 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin K → ℤ,
      WitnessFreeLift K Q (p₁ ^ e₁) m → DiagLift K (p₁ ^ e₁) m)
    (h2 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin K → ℤ,
      WitnessFreeLift K Q (p₂ ^ e₂) m → DiagLift K (p₂ ^ e₂) m) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  have hp_mul : p ∣ p₁ ^ e₁ * p₂ ^ e₂ := hprod ▸ hp_dvd
  rcases hp.dvd_mul.mp hp_mul with hd₁ | hd₂
  · have hpp₁ : p = p₁ := (hp₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd₁) |>.symm
    subst hpp₁
    have hfac : (K + 1).factorization p = e₁ := by
      have h0 : p₂.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h =>
          hne ((hp₂.dvd_iff_eq hp.ne_one).mp h |>.symm)
      rw [← hprod, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp₂.ne_zero)]
      simp [hp.factorization_self, h0]
    rw [hfac] at hm ⊢
    exact h1 hQ m hm
  · have hpp₂ : p = p₂ := (hp₂.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd₂) |>.symm
    subst hpp₂
    have hfac : (K + 1).factorization p = e₂ := by
      have h0 : p₁.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h =>
          hne ((hp₁.dvd_iff_eq hp.ne_one).mp h)
      rw [← hprod, Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp.ne_zero)]
      simp [hp.factorization_self, h0]
    rw [hfac] at hm ⊢
    exact h2 hQ m hm

/-! ### §2  Explicit Glue Theorems (`k = 8, 9, 10, 12, 14, 15, 16`) -/

/-- `k = 8` (`K = 7, K + 1 = 8 = 2^3`): `d = 2`, `2 → 4`, `4 → 8` step trees close `HypTightH 7 Q`. -/
theorem hypTightH_7_of_stepTrees {Q0 : ℕ} (hQ0 : 0 < Q0)
    {t2 : TightCertTree 7} (t4step : Fin 2 → TightCertTree 7) (t8step : Fin 4 → TightCertTree 7)
    (ht2 : checkTightCertTree 7 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 7 2 2 j0.1 Q0 (t4step j0) = true)
    (ht8 : ∀ j0 : Fin 4, checkTightStepTree 7 4 2 j0.1 Q0 (t8step j0) = true) :
    ∀ Q ≥ Q0, HypTightH 7 Q := by
  have h2 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 7 → ℤ, WitnessFreeLift 7 Q 2 m → DiagLift 7 2 m :=
    fun hQ _ hm => diagLift_of_checkTightCertTree (by decide : 2 ∣ 8) ht2 hQ hm
  have h4 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 7 → ℤ, WitnessFreeLift 7 Q 4 m → DiagLift 7 4 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 2 * 2 ∣ 8) (by decide) (by decide)
      h2 t4step ht4 hQ hm
  have h8 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 7 → ℤ, WitnessFreeLift 7 Q 8 m → DiagLift 7 8 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 4 * 2 ∣ 8) (by decide) (by decide)
      h4 t8step ht8 hQ hm
  exact hypTightH_of_primePower (e₀ := 3) Nat.prime_two (by decide) (by decide) h8

theorem hasLR_tightLift7_of_stepTrees {Q0 Q : ℕ} (hQ0 : 0 < Q0)
    {t2 : TightCertTree 7} (t4step : Fin 2 → TightCertTree 7) (t8step : Fin 4 → TightCertTree 7)
    (ht2 : checkTightCertTree 7 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 7 2 2 j0.1 Q0 (t4step j0) = true)
    (ht8 : ∀ j0 : Fin 4, checkTightStepTree 7 4 2 j0.1 Q0 (t8step j0) = true)
    (hQ : Q0 ≤ Q) {v : Fin 7 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 7 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_7_of_stepTrees hQ0 t4step t8step ht2 ht4 ht8 Q hQ) hgcd hlift

/-- `k = 9` (`K = 8, K + 1 = 9 = 3^2`): `TightCertTree` `d = 3` and `3 → 9` step trees close `HypTightH 8 Q`. -/
theorem hypTightH_8_of_trees {Q0 : ℕ}
    {t3 : TightCertTree 8} (t9step : Fin 3 → TightCertTree 8)
    (ht3 : checkTightCertTree 8 3 Q0 t3 = true)
    (ht9 : ∀ j0 : Fin 3, checkTightStepTree 8 3 3 j0.1 Q0 (t9step j0) = true) :
    ∀ Q ≥ Q0, HypTightH 8 Q :=
  hypTightH_of_primePower (e₀ := 2) Nat.prime_three (by decide) (by decide)
    (fun hQ _ hm => diagLift_mul_of_stepTrees (by decide) (by decide : 3 * 3 ∣ 9)
      (by decide) (by decide) ht3 t9step ht9 hQ hm)

/-- `k = 9` (`K = 8, K + 1 = 9 = 3^2`): `TightMaskTree` `d = 3` and `3 → 9` step trees close `HypTightH 8 Q`. -/
theorem hypTightH_8_of_mask_and_stepTrees {Q0 : ℕ} (hQ0 : 0 < Q0)
    {t3 : TightMaskTree 8} (t9step : Fin 3 → TightCertTree 8)
    (ht3 : checkTightMaskTree 8 3 Q0 t3 = true)
    (ht9 : ∀ j0 : Fin 3, checkTightStepTree 8 3 3 j0.1 Q0 (t9step j0) = true) :
    ∀ Q ≥ Q0, HypTightH 8 Q := by
  have h3 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 8 → ℤ, WitnessFreeLift 8 Q 3 m → DiagLift 8 3 m :=
    fun hQ _ hm => diagLift_of_checkTightMaskTree (by decide : 3 ∣ 9) ht3 hQ hm
  have h9 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 8 → ℤ, WitnessFreeLift 8 Q 9 m → DiagLift 8 9 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 3 * 3 ∣ 9) (by decide) (by decide)
      h3 t9step ht9 hQ hm
  exact hypTightH_of_primePower (e₀ := 2) Nat.prime_three (by decide) (by decide) h9

theorem hasLR_tightLift8_of_trees {Q0 Q : ℕ}
    {t3 : TightCertTree 8} (t9step : Fin 3 → TightCertTree 8)
    (ht3 : checkTightCertTree 8 3 Q0 t3 = true)
    (ht9 : ∀ j0 : Fin 3, checkTightStepTree 8 3 3 j0.1 Q0 (t9step j0) = true)
    (hQ : Q0 ≤ Q) {v : Fin 8 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 8 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_8_of_trees t9step ht3 ht9 Q hQ) hgcd hlift

/-- `k = 10` (`K = 9, K + 1 = 10 = 2 · 5`): `TightCertTree` `d = 2, 5` close `HypTightH 9 Q`. -/
theorem hypTightH_9_of_trees {Q0 : ℕ} {t2 t5 : TightCertTree 9}
    (ht2 : checkTightCertTree 9 2 Q0 t2 = true)
    (ht5 : checkTightCertTree 9 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 9 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 1) Nat.prime_two (by decide : Nat.Prime 5) (by decide)
    (by decide) (by decide) (by decide) ht2 ht5

/-- `k = 10` (`K = 9, K + 1 = 10 = 2 · 5`): `TightCertTree` `d = 2` and `TightMaskTree` `d = 5`
close `HypTightH 9 Q`. -/
theorem hypTightH_9_of_cert_and_mask {Q0 : ℕ}
    {t2 : TightCertTree 9} {t5 : TightMaskTree 9}
    (ht2 : checkTightCertTree 9 2 Q0 t2 = true)
    (ht5 : checkTightMaskTree 9 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 9 Q :=
  hypTightH_of_two_diagLifts (e₁ := 1) (e₂ := 1) Nat.prime_two (by decide : Nat.Prime 5)
    (by decide) (by decide)
    (fun hQ _ hm => diagLift_of_checkTightCertTree (by decide : 2 ∣ 10) ht2 hQ hm)
    (fun hQ _ hm => diagLift_of_checkTightMaskTree (by decide : 5 ∣ 10) ht5 hQ hm)

theorem hasLR_tightLift9_of_trees {Q0 Q : ℕ} {t2 t5 : TightCertTree 9}
    (ht2 : checkTightCertTree 9 2 Q0 t2 = true)
    (ht5 : checkTightCertTree 9 5 Q0 t5 = true)
    (hQ : Q0 ≤ Q) {v : Fin 9 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 9 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_9_of_trees ht2 ht5 Q hQ) hgcd hlift

theorem hasLR_tightLift9_of_cert_and_mask {Q0 Q : ℕ}
    {t2 : TightCertTree 9} {t5 : TightMaskTree 9}
    (ht2 : checkTightCertTree 9 2 Q0 t2 = true)
    (ht5 : checkTightMaskTree 9 5 Q0 t5 = true)
    (hQ : Q0 ≤ Q) {v : Fin 9 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 9 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_9_of_cert_and_mask ht2 ht5 Q hQ) hgcd hlift

/-- `k = 12` (`K = 11, K + 1 = 12 = 2^2 · 3`): `TightCertTree` `d = 4, 3` close `HypTightH 11 Q`. -/
theorem hypTightH_11_of_trees {Q0 : ℕ} {t4 t3 : TightCertTree 11}
    (ht4 : checkTightCertTree 11 4 Q0 t4 = true)
    (ht3 : checkTightCertTree 11 3 Q0 t3 = true) :
    ∀ Q ≥ Q0, HypTightH 11 Q :=
  hypTightH_of_two_trees (e₁ := 2) (e₂ := 1) Nat.prime_two Nat.prime_three (by decide)
    (by decide) (by decide) (by decide) ht4 ht3

/-- `k = 12` (`K = 11, K + 1 = 12 = 2^2 · 3`): `d = 2`, `2 → 4` step trees, and `TightMaskTree`
`d = 3` close `HypTightH 11 Q`. -/
theorem hypTightH_11_of_step_and_mask {Q0 : ℕ}
    {t2 : TightCertTree 11} (t4step : Fin 2 → TightCertTree 11) {t3 : TightMaskTree 11}
    (ht2 : checkTightCertTree 11 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 11 2 2 j0.1 Q0 (t4step j0) = true)
    (ht3 : checkTightMaskTree 11 3 Q0 t3 = true) :
    ∀ Q ≥ Q0, HypTightH 11 Q :=
  hypTightH_of_two_diagLifts (e₁ := 2) (e₂ := 1) Nat.prime_two Nat.prime_three (by decide)
    (by decide)
    (fun hQ _ hm => diagLift_mul_of_stepTrees (by decide) (by decide : 2 * 2 ∣ 12)
      (by decide) (by decide) ht2 t4step ht4 hQ hm)
    (fun hQ _ hm => diagLift_of_checkTightMaskTree (by decide : 3 ∣ 12) ht3 hQ hm)

theorem hasLR_tightLift11_of_trees {Q0 Q : ℕ} {t4 t3 : TightCertTree 11}
    (ht4 : checkTightCertTree 11 4 Q0 t4 = true)
    (ht3 : checkTightCertTree 11 3 Q0 t3 = true)
    (hQ : Q0 ≤ Q) {v : Fin 11 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 11 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_11_of_trees ht4 ht3 Q hQ) hgcd hlift

theorem hasLR_tightLift11_of_step_and_mask {Q0 Q : ℕ}
    {t2 : TightCertTree 11} (t4step : Fin 2 → TightCertTree 11) {t3 : TightMaskTree 11}
    (ht2 : checkTightCertTree 11 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 11 2 2 j0.1 Q0 (t4step j0) = true)
    (ht3 : checkTightMaskTree 11 3 Q0 t3 = true)
    (hQ : Q0 ≤ Q) {v : Fin 11 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 11 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_11_of_step_and_mask t4step ht2 ht4 ht3 Q hQ) hgcd hlift

/-- `k = 14` (`K = 13, K + 1 = 14 = 2 · 7`): `TightCertTree` `d = 2, 7` close `HypTightH 13 Q`. -/
theorem hypTightH_13_of_trees {Q0 : ℕ} {t2 t7 : TightCertTree 13}
    (ht2 : checkTightCertTree 13 2 Q0 t2 = true)
    (ht7 : checkTightCertTree 13 7 Q0 t7 = true) :
    ∀ Q ≥ Q0, HypTightH 13 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 1) Nat.prime_two (by decide : Nat.Prime 7) (by decide)
    (by decide) (by decide) (by decide) ht2 ht7

/-- `k = 14` (`K = 13, K + 1 = 14 = 2 · 7`): `TightCertTree` `d = 2` and `TightMaskTree` `d = 7`
close `HypTightH 13 Q`. -/
theorem hypTightH_13_of_cert_and_mask {Q0 : ℕ}
    {t2 : TightCertTree 13} {t7 : TightMaskTree 13}
    (ht2 : checkTightCertTree 13 2 Q0 t2 = true)
    (ht7 : checkTightMaskTree 13 7 Q0 t7 = true) :
    ∀ Q ≥ Q0, HypTightH 13 Q :=
  hypTightH_of_two_diagLifts (e₁ := 1) (e₂ := 1) Nat.prime_two (by decide : Nat.Prime 7)
    (by decide) (by decide)
    (fun hQ _ hm => diagLift_of_checkTightCertTree (by decide : 2 ∣ 14) ht2 hQ hm)
    (fun hQ _ hm => diagLift_of_checkTightMaskTree (by decide : 7 ∣ 14) ht7 hQ hm)

theorem hasLR_tightLift13_of_trees {Q0 Q : ℕ} {t2 t7 : TightCertTree 13}
    (ht2 : checkTightCertTree 13 2 Q0 t2 = true)
    (ht7 : checkTightCertTree 13 7 Q0 t7 = true)
    (hQ : Q0 ≤ Q) {v : Fin 13 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 13 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_13_of_trees ht2 ht7 Q hQ) hgcd hlift

/-- `k = 15` (`K = 14, K + 1 = 15 = 3 · 5`): `TightCertTree` `d = 3, 5` close `HypTightH 14 Q`. -/
theorem hypTightH_14_of_trees {Q0 : ℕ} {t3 t5 : TightCertTree 14}
    (ht3 : checkTightCertTree 14 3 Q0 t3 = true)
    (ht5 : checkTightCertTree 14 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 14 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 1) Nat.prime_three (by decide : Nat.Prime 5) (by decide)
    (by decide) (by decide) (by decide) ht3 ht5

/-- `k = 15` (`K = 14, K + 1 = 15 = 3 · 5`): `TightMaskTree` `d = 3, 5` close `HypTightH 14 Q`. -/
theorem hypTightH_14_of_masks {Q0 : ℕ} {t3 t5 : TightMaskTree 14}
    (ht3 : checkTightMaskTree 14 3 Q0 t3 = true)
    (ht5 : checkTightMaskTree 14 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 14 Q :=
  hypTightH_of_two_maskTrees (e₁ := 1) (e₂ := 1) Nat.prime_three (by decide : Nat.Prime 5) (by decide)
    (by decide) (by decide) (by decide) ht3 ht5

theorem hasLR_tightLift14_of_trees {Q0 Q : ℕ} {t3 t5 : TightCertTree 14}
    (ht3 : checkTightCertTree 14 3 Q0 t3 = true)
    (ht5 : checkTightCertTree 14 5 Q0 t5 = true)
    (hQ : Q0 ≤ Q) {v : Fin 14 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 14 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_14_of_trees ht3 ht5 Q hQ) hgcd hlift

/-- `k = 16` (`K = 15, K + 1 = 16 = 2^4`): `2 → 4 → 8 → 16` step trees close `HypTightH 15 Q`. -/
theorem hypTightH_15_of_stepTrees {Q0 : ℕ} (hQ0 : 0 < Q0)
    {t2 : TightCertTree 15} (t4step : Fin 2 → TightCertTree 15)
    (t8step : Fin 4 → TightCertTree 15) (t16step : Fin 8 → TightCertTree 15)
    (ht2 : checkTightCertTree 15 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 15 2 2 j0.1 Q0 (t4step j0) = true)
    (ht8 : ∀ j0 : Fin 4, checkTightStepTree 15 4 2 j0.1 Q0 (t8step j0) = true)
    (ht16 : ∀ j0 : Fin 8, checkTightStepTree 15 8 2 j0.1 Q0 (t16step j0) = true) :
    ∀ Q ≥ Q0, HypTightH 15 Q := by
  have h2 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 15 → ℤ, WitnessFreeLift 15 Q 2 m → DiagLift 15 2 m :=
    fun hQ _ hm => diagLift_of_checkTightCertTree (by decide : 2 ∣ 16) ht2 hQ hm
  have h4 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 15 → ℤ, WitnessFreeLift 15 Q 4 m → DiagLift 15 4 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 2 * 2 ∣ 16) (by decide) (by decide)
      h2 t4step ht4 hQ hm
  have h8 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 15 → ℤ, WitnessFreeLift 15 Q 8 m → DiagLift 15 8 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 4 * 2 ∣ 16) (by decide) (by decide)
      h4 t8step ht8 hQ hm
  have h16 : ∀ {Q : ℕ}, Q0 ≤ Q → ∀ m : Fin 15 → ℤ, WitnessFreeLift 15 Q 16 m → DiagLift 15 16 m :=
    fun hQ _ hm => diagLift_step_of_diagPrev hQ0 (by decide : 8 * 2 ∣ 16) (by decide) (by decide)
      h8 t16step ht16 hQ hm
  exact hypTightH_of_primePower (e₀ := 4) Nat.prime_two (by decide) (by decide) h16

theorem hasLR_tightLift15_of_stepTrees {Q0 Q : ℕ} (hQ0 : 0 < Q0)
    {t2 : TightCertTree 15} (t4step : Fin 2 → TightCertTree 15)
    (t8step : Fin 4 → TightCertTree 15) (t16step : Fin 8 → TightCertTree 15)
    (ht2 : checkTightCertTree 15 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 15 2 2 j0.1 Q0 (t4step j0) = true)
    (ht8 : ∀ j0 : Fin 4, checkTightStepTree 15 4 2 j0.1 Q0 (t8step j0) = true)
    (ht16 : ∀ j0 : Fin 8, checkTightStepTree 15 8 2 j0.1 Q0 (t16step j0) = true)
    (hQ : Q0 ≤ Q) {v : Fin 15 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 15 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat
    (hypTightH_15_of_stepTrees hQ0 t4step t8step t16step ht2 ht4 ht8 ht16 Q hQ) hgcd hlift

/-! ### §3  Embedded Pure-Kernel `by decide` Certificates (Zero `native_decide`) -/

def certTree_K7_d2_121 : TightCertTree 7 :=
.split 0 [
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 3 8) (mkRat 11 28) 1
                          ],
                        .witness (mkRat 1 8) (mkRat 1 7) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 5 14) (mkRat 3 8) 1,
                        .witness (mkRat 3 7) (mkRat 7 16) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 9 20) (mkRat 11 24) 1
      ],
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .witness (mkRat 3 16) (mkRat 11 56) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .split 6 [
                            .witness (mkRat 5 14) (mkRat 3 8) 1,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 1
      ]
  ]

def stepTree_K7_2_4_j0_121 : TightCertTree 7 :=
.split 0 [
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 3 8) (mkRat 11 28) 1
                          ],
                        .witness (mkRat 1 8) (mkRat 1 7) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 5 14) (mkRat 3 8) 1,
                        .witness (mkRat 3 7) (mkRat 7 16) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 9 20) (mkRat 11 24) 1
      ],
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .witness (mkRat 3 16) (mkRat 11 56) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .split 6 [
                            .witness (mkRat 5 14) (mkRat 3 8) 1,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 1
      ]
  ]

def stepTree_K7_2_4_j1_121 : TightCertTree 7 :=
.split 2 [
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 1 8) (mkRat 1 7) 1
                          ],
                        .witness (mkRat 3 28) (mkRat 1 8) 3
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 1
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 5 28) (mkRat 3 16) 3,
                        .witness (mkRat 3 28) (mkRat 1 8) 3
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 3
              ]
          ],
        .witness (mkRat 3 40) (mkRat 1 12) 3
      ],
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .witness (mkRat 5 28) (mkRat 3 16) 1
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 1
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .split 4 [
                            .witness (mkRat 1 8) (mkRat 1 7) 3,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 3
              ]
          ],
        .witness (mkRat 3 40) (mkRat 1 12) 1
      ]
  ]

def stepTree_K7_4_8_j0_121 : TightCertTree 7 :=
.split 0 [
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 3 8) (mkRat 11 28) 1
                          ],
                        .witness (mkRat 1 8) (mkRat 1 7) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 5 14) (mkRat 3 8) 1,
                        .witness (mkRat 3 7) (mkRat 7 16) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 9 20) (mkRat 11 24) 1
      ],
    .split 1 [
        .split 2 [
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .witness (mkRat 3 16) (mkRat 11 56) 1
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 1 6) (mkRat 7 40) 1
              ],
            .split 5 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .split 6 [
                            .witness (mkRat 5 14) (mkRat 3 8) 1,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 13 56) (mkRat 1 4) 1
                  ],
                .witness (mkRat 13 40) (mkRat 1 3) 1
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 1
      ]
  ]

def stepTree_K7_4_8_j1_121 : TightCertTree 7 :=
.split 2 [
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 0 1) (mkRat 1 56) 3
                          ],
                        .witness (mkRat 0 1) (mkRat 1 56) 1
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 1
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 3
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 56) (mkRat 1 16) 7,
                        .witness (mkRat 0 1) (mkRat 1 56) 1
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 1
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 7
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 1
      ],
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 1 16) (mkRat 1 14) 5,
                        .witness (mkRat 0 1) (mkRat 1 56) 3
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 1
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 3
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 0 1) (mkRat 1 56) 5,
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 56) 7,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 1
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 7
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 5
      ]
  ]

def stepTree_K7_4_8_j2_121 : TightCertTree 7 :=
.split 2 [
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 6 [
                        .split 4 [
                            .diag 0,
                            .witness (mkRat 1 8) (mkRat 1 7) 1
                          ],
                        .witness (mkRat 3 28) (mkRat 1 8) 3
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 1
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 5 28) (mkRat 3 16) 3,
                        .witness (mkRat 3 28) (mkRat 1 8) 3
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 3
              ]
          ],
        .witness (mkRat 3 40) (mkRat 1 12) 3
      ],
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .witness (mkRat 5 28) (mkRat 3 16) 1
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 1
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 28) (mkRat 1 8) 1,
                        .split 4 [
                            .witness (mkRat 1 8) (mkRat 1 7) 3,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 0 1) (mkRat 1 56) 1
                  ],
                .witness (mkRat 1 5) (mkRat 5 24) 3
              ]
          ],
        .witness (mkRat 3 40) (mkRat 1 12) 1
      ]
  ]

def stepTree_K7_4_8_j3_121 : TightCertTree 7 :=
.split 2 [
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 4 [
                        .split 6 [
                            .diag 0,
                            .witness (mkRat 0 1) (mkRat 1 56) 3
                          ],
                        .witness (mkRat 0 1) (mkRat 1 56) 1
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 3
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 1
              ],
            .split 1 [
                .split 3 [
                    .split 6 [
                        .witness (mkRat 3 56) (mkRat 1 16) 5,
                        .witness (mkRat 0 1) (mkRat 1 56) 3
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 3
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 5
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 3
      ],
    .split 5 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 1 16) (mkRat 1 14) 7,
                        .witness (mkRat 0 1) (mkRat 1 56) 1
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 3
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 1
              ],
            .split 1 [
                .split 3 [
                    .split 4 [
                        .witness (mkRat 0 1) (mkRat 1 56) 5,
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 56) 7,
                            .diag 1
                          ]
                      ],
                    .witness (mkRat 3 28) (mkRat 1 8) 3
                  ],
                .witness (mkRat 3 40) (mkRat 1 12) 5
              ]
          ],
        .witness (mkRat 1 24) (mkRat 1 20) 7
      ]
  ]

def maskTree_K8_d3_217 : TightMaskTree 8 :=
.splitMask 1 3
  (.splitMask 3 5
    (.splitMask 5 6
      (.splitMask 7 3
        (.witness (mkRat 10 63) (mkRat 1 6) 1)
        (.splitMask 1 1
          (.splitMask 3 1
            (.witness (mkRat 10 63) (mkRat 1 6) 2)
            (.splitMask 0 5
              (.splitMask 2 6
                (.witness (mkRat 11 36) (mkRat 14 45) 2)
                (.splitMask 4 5
                  (.witness (mkRat 16 63) (mkRat 7 27) 2)
                  (.splitMask 5 2
                    (.witness (mkRat 1 9) (mkRat 1 8) 2)
                    (.splitMask 6 3
                      (.witness (mkRat 2 9) (mkRat 17 72) 2)
                      (.witness (mkRat 2 15) (mkRat 5 36) 2)))))
              (.splitMask 2 5
                (.splitMask 4 3
                  (.witness (mkRat 16 63) (mkRat 7 27) 1)
                  (.splitMask 5 2
                    (.witness (mkRat 5 24) (mkRat 2 9) 1)
                    (.splitMask 2 1
                      (.witness (mkRat 1 9) (mkRat 1 8) 1)
                      (.splitMask 6 5
                        (.witness (mkRat 1 18) (mkRat 4 63) 2)
                        (.witness (mkRat 7 36) (mkRat 1 5) 1)))))
                (.splitMask 6 5
                  (.witness (mkRat 23 63) (mkRat 10 27) 1)
                  (.splitMask 5 4
                    (.witness (mkRat 31 72) (mkRat 4 9) 1)
                    (.splitMask 4 5
                      (.witness (mkRat 2 15) (mkRat 5 36) 1)
                      (.witness (mkRat 13 72) (mkRat 5 27) 1)))))))
          (.splitMask 3 4
            (.witness (mkRat 31 63) (mkRat 1 2) 1)
            (.splitMask 0 5
              (.splitMask 2 6
                (.witness (mkRat 11 36) (mkRat 14 45) 2)
                (.splitMask 4 6
                  (.witness (mkRat 11 27) (mkRat 26 63) 2)
                  (.splitMask 5 4
                    (.witness (mkRat 1 9) (mkRat 1 8) 1)
                    (.splitMask 6 6
                      (.witness (mkRat 31 72) (mkRat 4 9) 2)
                      (.witness (mkRat 7 15) (mkRat 17 36) 1)))))
              (.splitMask 2 6
                (.splitMask 6 5
                  (.witness (mkRat 2 63) (mkRat 1 27) 2)
                  (.splitMask 4 5
                    (.witness (mkRat 4 27) (mkRat 11 72) 1)
                    (.witness (mkRat 13 72) (mkRat 5 27) 1)))
                (.splitMask 4 3
                  (.witness (mkRat 2 27) (mkRat 5 63) 1)
                  (.splitMask 5 4
                    (.witness (mkRat 1 9) (mkRat 1 8) 1)
                    (.witness (mkRat 5 24) (mkRat 2 9) 1))))))))
      (.splitMask 0 5
        (.splitMask 2 6
          (.witness (mkRat 11 36) (mkRat 14 45) 2)
          (.splitMask 6 3
            (.splitMask 0 4
              (.witness (mkRat 7 72) (mkRat 1 9) 2)
              (.splitMask 3 4
                (.witness (mkRat 2 9) (mkRat 17 72) 2)
                (.splitMask 6 2
                  (.witness (mkRat 31 72) (mkRat 4 9) 1)
                  (.splitMask 4 6
                    (.witness (mkRat 7 18) (mkRat 25 63) 1)
                    (.splitMask 7 6
                      (.witness (mkRat 1 9) (mkRat 1 8) 1)
                      (.splitMask 1 2
                        (.witness (mkRat 4 9) (mkRat 11 24) 1)
                        (.diag 0)))))))
            (.splitMask 0 1
              (.witness (mkRat 31 72) (mkRat 4 9) 1)
              (.splitMask 3 1
                (.witness (mkRat 7 72) (mkRat 1 9) 1)
                (.splitMask 4 5
                  (.witness (mkRat 1 18) (mkRat 4 63) 2)
                  (.splitMask 7 5
                    (.witness (mkRat 5 24) (mkRat 2 9) 1)
                    (.splitMask 1 1
                      (.witness (mkRat 1 9) (mkRat 1 8) 2)
                      (.diag 2))))))))
        (.splitMask 2 5
          (.splitMask 6 3
            (.witness (mkRat 7 72) (mkRat 1 9) 2)
            (.splitMask 3 4
              (.witness (mkRat 2 9) (mkRat 17 72) 1)
              (.splitMask 2 1
                (.witness (mkRat 7 72) (mkRat 1 9) 1)
                (.splitMask 1 1
                  (.witness (mkRat 11 36) (mkRat 14 45) 1)
                  (.splitMask 4 5
                    (.witness (mkRat 1 18) (mkRat 4 63) 2)
                    (.witness (mkRat 7 18) (mkRat 25 63) 1))))))
          (.splitMask 6 6
            (.witness (mkRat 31 72) (mkRat 4 9) 1)
            (.splitMask 3 1
              (.witness (mkRat 7 72) (mkRat 1 9) 1)
              (.splitMask 1 2
                (.witness (mkRat 1 45) (mkRat 1 36) 1)
                (.splitMask 4 5
                  (.witness (mkRat 1 18) (mkRat 4 63) 2)
                  (.witness (mkRat 7 18) (mkRat 25 63) 1))))))))
    (.splitMask 5 6
      (.splitMask 7 5
        (.splitMask 1 1
          (.witness (mkRat 10 63) (mkRat 1 6) 2)
          (.splitMask 7 4
            (.witness (mkRat 31 63) (mkRat 1 2) 1)
            (.splitMask 0 6
              (.splitMask 2 6
                (.witness (mkRat 1 45) (mkRat 1 36) 1)
                (.splitMask 4 3
                  (.witness (mkRat 2 27) (mkRat 5 63) 1)
                  (.splitMask 5 2
                    (.witness (mkRat 5 24) (mkRat 2 9) 1)
                    (.splitMask 6 5
                      (.witness (mkRat 7 72) (mkRat 1 9) 1)
                      (.witness (mkRat 7 36) (mkRat 1 5) 1)))))
              (.splitMask 2 6
                (.splitMask 6 6
                  (.witness (mkRat 8 27) (mkRat 19 63) 2)
                  (.splitMask 4 3
                    (.witness (mkRat 13 27) (mkRat 35 72) 1)
                    (.witness (mkRat 13 27) (mkRat 35 72) 2)))
                (.splitMask 4 6
                  (.witness (mkRat 11 27) (mkRat 26 63) 2)
                  (.splitMask 5 4
                    (.witness (mkRat 4 9) (mkRat 11 24) 1)
                    (.witness (mkRat 4 9) (mkRat 11 24) 2)))))))
        (.splitMask 1 2
          (.witness (mkRat 31 63) (mkRat 1 2) 1)
          (.splitMask 0 3
            (.splitMask 2 6
              (.witness (mkRat 11 36) (mkRat 14 45) 1)
              (.splitMask 4 3
                (.witness (mkRat 16 63) (mkRat 7 27) 1)
                (.splitMask 5 4
                  (.witness (mkRat 1 9) (mkRat 1 8) 1)
                  (.splitMask 6 5
                    (.witness (mkRat 2 9) (mkRat 17 72) 1)
                    (.witness (mkRat 2 15) (mkRat 5 36) 1)))))
            (.splitMask 2 3
              (.splitMask 4 5
                (.witness (mkRat 16 63) (mkRat 7 27) 2)
                (.splitMask 5 4
                  (.witness (mkRat 5 24) (mkRat 2 9) 2)
                  (.splitMask 2 1
                    (.witness (mkRat 1 9) (mkRat 1 8) 2)
                    (.splitMask 6 3
                      (.witness (mkRat 1 18) (mkRat 4 63) 1)
                      (.witness (mkRat 7 36) (mkRat 1 5) 2)))))
              (.splitMask 6 3
                (.witness (mkRat 23 63) (mkRat 10 27) 2)
                (.splitMask 5 2
                  (.witness (mkRat 31 72) (mkRat 4 9) 2)
                  (.splitMask 4 3
                    (.witness (mkRat 2 15) (mkRat 5 36) 2)
                    (.witness (mkRat 13 72) (mkRat 5 27) 2))))))))
      (.splitMask 0 6
        (.splitMask 2 6
          (.splitMask 1 2
            (.witness (mkRat 1 45) (mkRat 1 36) 1)
            (.splitMask 0 2
              (.witness (mkRat 11 36) (mkRat 14 45) 1)
              (.splitMask 6 5
                (.splitMask 2 2
                  (.witness (mkRat 7 72) (mkRat 1 9) 1)
                  (.splitMask 6 4
                    (.witness (mkRat 31 72) (mkRat 4 9) 2)
                    (.splitMask 4 3
                      (.witness (mkRat 1 18) (mkRat 4 63) 1)
                      (.witness (mkRat 7 18) (mkRat 25 63) 2))))
                (.splitMask 2 2
                  (.witness (mkRat 2 9) (mkRat 17 72) 2)
                  (.witness (mkRat 31 72) (mkRat 4 9) 2)))))
          (.splitMask 6 5
            (.witness (mkRat 7 72) (mkRat 1 9) 1)
            (.splitMask 0 4
              (.witness (mkRat 2 9) (mkRat 17 72) 2)
              (.splitMask 4 3
                (.witness (mkRat 1 18) (mkRat 4 63) 1)
                (.splitMask 7 6
                  (.witness (mkRat 1 9) (mkRat 1 8) 1)
                  (.witness (mkRat 5 24) (mkRat 2 9) 1))))))
        (.splitMask 2 6
          (.splitMask 1 1
            (.witness (mkRat 11 36) (mkRat 14 45) 1)
            (.splitMask 6 5
              (.splitMask 2 4
                (.witness (mkRat 2 9) (mkRat 17 72) 1)
                (.splitMask 6 1
                  (.witness (mkRat 2 9) (mkRat 17 72) 2)
                  (.splitMask 4 3
                    (.witness (mkRat 17 63) (mkRat 5 18) 1)
                    (.witness (mkRat 17 63) (mkRat 5 18) 2))))
              (.splitMask 2 2
                (.witness (mkRat 2 9) (mkRat 17 72) 2)
                (.witness (mkRat 31 72) (mkRat 4 9) 2))))
          (.splitMask 6 5
            (.witness (mkRat 2 9) (mkRat 17 72) 1)
            (.witness (mkRat 2 9) (mkRat 17 72) 2))))))
  (.splitMask 3 3
    (.splitMask 5 6
      (.splitMask 7 5
        (.witness (mkRat 10 63) (mkRat 1 6) 2)
        (.splitMask 3 2
          (.witness (mkRat 31 63) (mkRat 1 2) 1)
          (.splitMask 0 3
            (.splitMask 2 6
              (.witness (mkRat 11 36) (mkRat 14 45) 1)
              (.splitMask 4 6
                (.witness (mkRat 11 27) (mkRat 26 63) 1)
                (.splitMask 5 2
                  (.witness (mkRat 1 9) (mkRat 1 8) 2)
                  (.splitMask 6 6
                    (.witness (mkRat 31 72) (mkRat 4 9) 1)
                    (.witness (mkRat 7 15) (mkRat 17 36) 2)))))
            (.splitMask 2 6
              (.splitMask 6 3
                (.witness (mkRat 2 63) (mkRat 1 27) 1)
                (.splitMask 4 3
                  (.witness (mkRat 4 27) (mkRat 11 72) 2)
                  (.witness (mkRat 13 72) (mkRat 5 27) 2)))
              (.splitMask 4 5
                (.witness (mkRat 2 27) (mkRat 5 63) 2)
                (.splitMask 5 2
                  (.witness (mkRat 1 9) (mkRat 1 8) 2)
                  (.witness (mkRat 5 24) (mkRat 2 9) 2)))))))
      (.splitMask 0 3
        (.splitMask 2 6
          (.witness (mkRat 11 36) (mkRat 14 45) 1)
          (.splitMask 6 5
            (.splitMask 0 2
              (.witness (mkRat 7 72) (mkRat 1 9) 1)
              (.splitMask 3 2
                (.witness (mkRat 2 9) (mkRat 17 72) 1)
                (.splitMask 6 4
                  (.witness (mkRat 31 72) (mkRat 4 9) 1)
                  (.splitMask 4 6
                    (.witness (mkRat 7 18) (mkRat 25 63) 1)
                    (.splitMask 7 6
                      (.witness (mkRat 1 9) (mkRat 1 8) 2)
                      (.witness (mkRat 4 9) (mkRat 11 24) 1))))))
            (.splitMask 3 1
              (.witness (mkRat 31 72) (mkRat 4 9) 1)
              (.splitMask 0 1
                (.witness (mkRat 2 9) (mkRat 17 72) 2)
                (.splitMask 4 3
                  (.witness (mkRat 1 18) (mkRat 4 63) 1)
                  (.splitMask 7 3
                    (.witness (mkRat 5 24) (mkRat 2 9) 2)
                    (.diag 1)))))))
        (.splitMask 2 6
          (.splitMask 3 2
            (.witness (mkRat 1 45) (mkRat 1 36) 1)
            (.splitMask 6 5
              (.splitMask 2 2
                (.witness (mkRat 7 72) (mkRat 1 9) 1)
                (.splitMask 6 1
                  (.witness (mkRat 7 72) (mkRat 1 9) 2)
                  (.witness (mkRat 31 72) (mkRat 4 9) 2)))
              (.splitMask 2 4
                (.witness (mkRat 7 72) (mkRat 1 9) 2)
                (.splitMask 4 3
                  (.witness (mkRat 1 18) (mkRat 4 63) 1)
                  (.witness (mkRat 7 18) (mkRat 25 63) 2)))))
          (.splitMask 6 5
            (.witness (mkRat 7 72) (mkRat 1 9) 1)
            (.witness (mkRat 31 72) (mkRat 4 9) 2)))))
    (.splitMask 5 6
      (.splitMask 7 6
        (.witness (mkRat 31 63) (mkRat 1 2) 1)
        (.splitMask 0 6
          (.splitMask 2 6
            (.witness (mkRat 1 45) (mkRat 1 36) 1)
            (.splitMask 4 5
              (.witness (mkRat 2 27) (mkRat 5 63) 2)
              (.splitMask 5 4
                (.witness (mkRat 5 24) (mkRat 2 9) 2)
                (.splitMask 6 3
                  (.witness (mkRat 7 72) (mkRat 1 9) 2)
                  (.witness (mkRat 7 36) (mkRat 1 5) 2)))))
          (.splitMask 2 6
            (.splitMask 6 6
              (.witness (mkRat 8 27) (mkRat 19 63) 1)
              (.splitMask 4 3
                (.witness (mkRat 13 27) (mkRat 35 72) 1)
                (.witness (mkRat 13 27) (mkRat 35 72) 2)))
            (.splitMask 4 6
              (.witness (mkRat 11 27) (mkRat 26 63) 1)
              (.splitMask 5 4
                (.witness (mkRat 4 9) (mkRat 11 24) 1)
                (.witness (mkRat 4 9) (mkRat 11 24) 2))))))
      (.splitMask 0 6
        (.splitMask 2 6
          (.witness (mkRat 1 45) (mkRat 1 36) 1)
          (.splitMask 6 3
            (.witness (mkRat 7 72) (mkRat 1 9) 2)
            (.splitMask 0 2
              (.witness (mkRat 2 9) (mkRat 17 72) 1)
              (.splitMask 4 5
                (.witness (mkRat 1 18) (mkRat 4 63) 2)
                (.splitMask 7 6
                  (.witness (mkRat 1 9) (mkRat 1 8) 2)
                  (.witness (mkRat 5 24) (mkRat 2 9) 2))))))
        (.splitMask 2 5
          (.splitMask 6 5
            (.witness (mkRat 2 9) (mkRat 17 72) 1)
            (.splitMask 2 1
              (.witness (mkRat 2 9) (mkRat 17 72) 2)
              (.splitMask 4 3
                (.witness (mkRat 17 63) (mkRat 5 18) 1)
                (.witness (mkRat 17 63) (mkRat 5 18) 2))))
          (.splitMask 6 3
            (.witness (mkRat 2 9) (mkRat 17 72) 2)
            (.witness (mkRat 31 72) (mkRat 4 9) 1))))))

def stepTree_K8_3_9_j0_217 : TightCertTree 8 :=
.split 7 [
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .split 6 [
                                .diag 0,
                                .witness (mkRat 31 72) (mkRat 4 9) 1,
                                .witness (mkRat 31 72) (mkRat 4 9) 1
                              ],
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 4 9) (mkRat 11 24) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 6 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 4 9) (mkRat 11 24) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .witness (mkRat 5 24) (mkRat 2 9) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 6 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .split 6 [
                                .witness (mkRat 2 9) (mkRat 17 72) 1,
                                .witness (mkRat 2 9) (mkRat 17 72) 2,
                                .witness (mkRat 2 9) (mkRat 17 72) 1
                              ],
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 24) (mkRat 8 27) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 5 72) (mkRat 2 27) 1,
                        .witness (mkRat 5 72) (mkRat 2 27) 1,
                        .witness (mkRat 29 72) (mkRat 11 27) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ],
            .split 0 [
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .split 4 [
                                .witness (mkRat 7 15) (mkRat 17 36) 1,
                                .witness (mkRat 7 15) (mkRat 17 36) 1,
                                .witness (mkRat 13 27) (mkRat 35 72) 2
                              ],
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .split 4 [
                                .witness (mkRat 7 15) (mkRat 17 36) 2,
                                .witness (mkRat 7 18) (mkRat 25 63) 2,
                                .witness (mkRat 7 18) (mkRat 25 63) 2
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 31 72) (mkRat 4 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .witness (mkRat 8 27) (mkRat 19 63) 2,
                        .witness (mkRat 8 27) (mkRat 19 63) 2
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .split 4 [
                                .witness (mkRat 4 9) (mkRat 11 24) 1,
                                .witness (mkRat 4 9) (mkRat 11 24) 1,
                                .witness (mkRat 7 15) (mkRat 17 36) 2
                              ]
                          ],
                        .witness (mkRat 8 27) (mkRat 19 63) 2,
                        .witness (mkRat 8 27) (mkRat 19 63) 2
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .split 5 [
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .split 6 [
                                .witness (mkRat 7 72) (mkRat 1 9) 1,
                                .witness (mkRat 7 36) (mkRat 1 5) 1,
                                .witness (mkRat 7 72) (mkRat 1 9) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 1 45) (mkRat 1 36) 1,
                    .witness (mkRat 1 45) (mkRat 1 36) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 11 27) (mkRat 26 63) 2
                      ],
                    .witness (mkRat 1 45) (mkRat 1 36) 1,
                    .witness (mkRat 1 45) (mkRat 1 36) 1
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 4 9) (mkRat 11 24) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .witness (mkRat 5 24) (mkRat 2 9) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 1 27) (mkRat 1 24) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .split 6 [
                                .witness (mkRat 2 9) (mkRat 17 72) 1,
                                .witness (mkRat 2 9) (mkRat 17 72) 2,
                                .witness (mkRat 2 9) (mkRat 17 72) 1
                              ],
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 5 72) (mkRat 2 27) 2,
                        .witness (mkRat 29 72) (mkRat 11 27) 1,
                        .witness (mkRat 5 72) (mkRat 2 27) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 24) (mkRat 8 27) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 4 9) (mkRat 11 24) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 1 27) (mkRat 1 24) 2
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 0 [
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .split 4 [
                                .witness (mkRat 7 15) (mkRat 17 36) 1,
                                .witness (mkRat 7 18) (mkRat 25 63) 1,
                                .witness (mkRat 7 18) (mkRat 25 63) 1
                              ],
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .split 4 [
                                .witness (mkRat 7 15) (mkRat 17 36) 2,
                                .witness (mkRat 13 27) (mkRat 35 72) 1,
                                .witness (mkRat 7 15) (mkRat 17 36) 2
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .split 4 [
                                .witness (mkRat 4 9) (mkRat 11 24) 2,
                                .witness (mkRat 7 15) (mkRat 17 36) 1,
                                .witness (mkRat 4 9) (mkRat 11 24) 2
                              ],
                            .witness (mkRat 2 9) (mkRat 17 72) 2
                          ],
                        .witness (mkRat 8 27) (mkRat 19 63) 1,
                        .witness (mkRat 8 27) (mkRat 19 63) 1
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 1,
                            .witness (mkRat 31 72) (mkRat 4 9) 1
                          ],
                        .witness (mkRat 8 27) (mkRat 19 63) 1,
                        .witness (mkRat 8 27) (mkRat 19 63) 1
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 2,
                        .witness (mkRat 11 27) (mkRat 26 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 2
                      ],
                    .witness (mkRat 1 45) (mkRat 1 36) 1,
                    .witness (mkRat 1 45) (mkRat 1 36) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 2,
                        .split 5 [
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .split 6 [
                                .witness (mkRat 7 72) (mkRat 1 9) 2,
                                .witness (mkRat 7 72) (mkRat 1 9) 2,
                                .witness (mkRat 7 36) (mkRat 1 5) 2
                              ],
                            .witness (mkRat 5 24) (mkRat 2 9) 2
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 2
                      ],
                    .witness (mkRat 1 45) (mkRat 1 36) 1,
                    .witness (mkRat 1 45) (mkRat 1 36) 1
                  ]
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 11 27) (mkRat 26 63) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 6 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 4 9) (mkRat 11 24) 2,
                                .witness (mkRat 7 18) (mkRat 25 63) 1,
                                .witness (mkRat 4 9) (mkRat 11 24) 2
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 6 [
                                .witness (mkRat 7 15) (mkRat 17 36) 2,
                                .witness (mkRat 31 72) (mkRat 4 9) 1,
                                .witness (mkRat 31 72) (mkRat 4 9) 1
                              ]
                          ],
                        .witness (mkRat 11 27) (mkRat 26 63) 1,
                        .witness (mkRat 11 27) (mkRat 26 63) 1
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 1,
                    .witness (mkRat 11 36) (mkRat 14 45) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 2,
                        .witness (mkRat 11 27) (mkRat 26 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 1,
                    .witness (mkRat 11 36) (mkRat 14 45) 1
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 1
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 2 15) (mkRat 5 36) 2,
                                .witness (mkRat 5 24) (mkRat 2 9) 2,
                                .witness (mkRat 5 24) (mkRat 2 9) 2
                              ]
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 1
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 31 72) (mkRat 4 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 4 27) (mkRat 11 72) 2,
                                .witness (mkRat 7 36) (mkRat 1 5) 2,
                                .witness (mkRat 7 36) (mkRat 1 5) 2
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .split 5 [
                            .witness (mkRat 31 72) (mkRat 4 9) 2,
                            .witness (mkRat 31 72) (mkRat 4 9) 2,
                            .split 4 [
                                .witness (mkRat 1 18) (mkRat 4 63) 2,
                                .witness (mkRat 2 15) (mkRat 5 36) 2,
                                .witness (mkRat 1 18) (mkRat 4 63) 2
                              ]
                          ]
                      ]
                  ]
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .witness (mkRat 16 63) (mkRat 7 27) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 1,
                    .witness (mkRat 11 36) (mkRat 14 45) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 6 [
                                .witness (mkRat 2 9) (mkRat 17 72) 1,
                                .witness (mkRat 2 15) (mkRat 5 36) 1,
                                .witness (mkRat 2 9) (mkRat 17 72) 1
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ]
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 1,
                    .witness (mkRat 11 36) (mkRat 14 45) 1
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 16 63) (mkRat 7 27) 2,
                        .witness (mkRat 16 63) (mkRat 7 27) 2,
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 6 [
                                .witness (mkRat 23 63) (mkRat 10 27) 2,
                                .witness (mkRat 2 15) (mkRat 5 36) 2,
                                .witness (mkRat 2 15) (mkRat 5 36) 2
                              ]
                          ]
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .split 2 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 6 [
                                .witness (mkRat 1 18) (mkRat 4 63) 1,
                                .witness (mkRat 1 18) (mkRat 4 63) 1,
                                .witness (mkRat 7 36) (mkRat 1 5) 2
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .split 2 [
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .witness (mkRat 5 24) (mkRat 2 9) 2,
                            .split 6 [
                                .witness (mkRat 7 18) (mkRat 25 63) 2,
                                .witness (mkRat 7 18) (mkRat 25 63) 2,
                                .witness (mkRat 2 15) (mkRat 5 36) 2
                              ]
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 16 63) (mkRat 7 27) 2,
                        .witness (mkRat 16 63) (mkRat 7 27) 2,
                        .split 6 [
                            .witness (mkRat 23 63) (mkRat 10 27) 2,
                            .witness (mkRat 23 63) (mkRat 10 27) 2,
                            .split 5 [
                                .witness (mkRat 31 72) (mkRat 4 9) 2,
                                .witness (mkRat 31 72) (mkRat 4 9) 2,
                                .witness (mkRat 13 72) (mkRat 5 27) 2
                              ]
                          ]
                      ]
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 1 27) (mkRat 1 24) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 5 24) (mkRat 2 9) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 1 27) (mkRat 1 24) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 5 72) (mkRat 2 27) 2,
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 5 72) (mkRat 2 27) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 1
                              ]
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 16 63) (mkRat 7 27) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .diag 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 1
                              ]
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 1,
                .witness (mkRat 10 63) (mkRat 1 6) 1
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 5 24) (mkRat 2 9) 2
                              ]
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 6 [
                                .witness (mkRat 7 15) (mkRat 17 36) 1,
                                .witness (mkRat 31 72) (mkRat 4 9) 2,
                                .witness (mkRat 31 72) (mkRat 4 9) 2
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 27) (mkRat 26 63) 2,
                        .witness (mkRat 11 27) (mkRat 26 63) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 2,
                    .witness (mkRat 11 36) (mkRat 14 45) 2
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 2
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 31 72) (mkRat 4 9) 1
                          ],
                        .split 5 [
                            .witness (mkRat 31 72) (mkRat 4 9) 1,
                            .split 4 [
                                .witness (mkRat 1 18) (mkRat 4 63) 1,
                                .witness (mkRat 1 18) (mkRat 4 63) 1,
                                .witness (mkRat 2 15) (mkRat 5 36) 1
                              ],
                            .witness (mkRat 31 72) (mkRat 4 9) 1
                          ],
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 4 27) (mkRat 11 72) 1,
                                .witness (mkRat 7 36) (mkRat 1 5) 1,
                                .witness (mkRat 7 36) (mkRat 1 5) 1
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 2 15) (mkRat 5 36) 1,
                                .witness (mkRat 5 24) (mkRat 2 9) 1,
                                .witness (mkRat 5 24) (mkRat 2 9) 1
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 2
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 11 27) (mkRat 26 63) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 2,
                    .witness (mkRat 11 36) (mkRat 14 45) 2
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 11 27) (mkRat 26 63) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 6 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 4 [
                                .witness (mkRat 4 9) (mkRat 11 24) 1,
                                .witness (mkRat 4 9) (mkRat 11 24) 1,
                                .witness (mkRat 7 18) (mkRat 25 63) 2
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 2
                          ],
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 1
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 5 72) (mkRat 2 27) 1,
                        .witness (mkRat 5 72) (mkRat 2 27) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 2
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 5 24) (mkRat 2 9) 1,
                                .witness (mkRat 1 9) (mkRat 1 8) 1
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 16 63) (mkRat 7 27) 2
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 1,
                        .witness (mkRat 11 36) (mkRat 14 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 4 [
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .diag 1
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 2 9) (mkRat 17 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 10 63) (mkRat 1 6) 2,
                .witness (mkRat 10 63) (mkRat 1 6) 2
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .witness (mkRat 16 63) (mkRat 7 27) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 2,
                    .witness (mkRat 11 36) (mkRat 14 45) 2
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 6 [
                                .witness (mkRat 23 63) (mkRat 10 27) 1,
                                .witness (mkRat 2 15) (mkRat 5 36) 1,
                                .witness (mkRat 2 15) (mkRat 5 36) 1
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 16 63) (mkRat 7 27) 1
                      ],
                    .split 2 [
                        .witness (mkRat 16 63) (mkRat 7 27) 1,
                        .split 6 [
                            .witness (mkRat 23 63) (mkRat 10 27) 1,
                            .split 5 [
                                .witness (mkRat 31 72) (mkRat 4 9) 1,
                                .witness (mkRat 13 72) (mkRat 5 27) 1,
                                .witness (mkRat 31 72) (mkRat 4 9) 1
                              ],
                            .witness (mkRat 23 63) (mkRat 10 27) 1
                          ],
                        .witness (mkRat 16 63) (mkRat 7 27) 1
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .split 2 [
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .split 6 [
                                .witness (mkRat 7 18) (mkRat 25 63) 1,
                                .witness (mkRat 2 15) (mkRat 5 36) 1,
                                .witness (mkRat 7 18) (mkRat 25 63) 1
                              ],
                            .witness (mkRat 5 24) (mkRat 2 9) 1
                          ],
                        .split 2 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 6 [
                                .witness (mkRat 1 18) (mkRat 4 63) 2,
                                .witness (mkRat 7 36) (mkRat 1 5) 1,
                                .witness (mkRat 1 18) (mkRat 4 63) 2
                              ]
                          ]
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 16 63) (mkRat 7 27) 2,
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 6 [
                                .witness (mkRat 2 9) (mkRat 17 72) 2,
                                .witness (mkRat 2 9) (mkRat 17 72) 2,
                                .witness (mkRat 2 15) (mkRat 5 36) 2
                              ]
                          ],
                        .witness (mkRat 16 63) (mkRat 7 27) 2
                      ],
                    .witness (mkRat 11 36) (mkRat 14 45) 2,
                    .witness (mkRat 11 36) (mkRat 14 45) 2
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 5 24) (mkRat 2 9) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 11 36) (mkRat 14 45) 2,
                        .witness (mkRat 11 36) (mkRat 14 45) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 1 27) (mkRat 1 24) 2
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 1,
                        .witness (mkRat 7 27) (mkRat 19 72) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 2 9) (mkRat 17 72) 1
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 1 27) (mkRat 1 24) 2
                          ],
                        .witness (mkRat 1 45) (mkRat 1 36) 1,
                        .witness (mkRat 1 45) (mkRat 1 36) 1
                      ]
                  ],
                .witness (mkRat 31 63) (mkRat 1 2) 1,
                .witness (mkRat 31 63) (mkRat 1 2) 1
              ]
          ]
      ]
  ]

def stepTree_K8_3_9_j1_217 : TightCertTree 8 :=
.split 7 [
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .split 4 [
                                .diag 0,
                                .witness (mkRat 0 1) (mkRat 1 72) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 2 63) (mkRat 1 27) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 4 27) (mkRat 11 72) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 2 63) (mkRat 1 27) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 4 27) (mkRat 11 72) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ],
            .split 0 [
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 4 [
                                .witness (mkRat 1 45) (mkRat 1 36) 4,
                                .witness (mkRat 1 45) (mkRat 1 36) 4,
                                .witness (mkRat 5 72) (mkRat 2 27) 4
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 4 [
                                .witness (mkRat 1 12) (mkRat 4 45) 4,
                                .witness (mkRat 10 63) (mkRat 1 6) 4,
                                .witness (mkRat 10 63) (mkRat 1 6) 4
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 2,
                        .witness (mkRat 2 27) (mkRat 5 63) 2
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 1 12) (mkRat 4 45) 4
                              ]
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 2,
                        .witness (mkRat 2 27) (mkRat 5 63) 2
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 1 12) (mkRat 4 45) 1,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ]
                          ]
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 8,
                    .witness (mkRat 1 12) (mkRat 4 45) 8
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 1 7) (mkRat 4 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 8,
                    .witness (mkRat 1 12) (mkRat 4 45) 8
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 5 72) (mkRat 2 27) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 5 72) (mkRat 2 27) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 0 [
                .split 4 [
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 4
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .split 6 [
                                .witness (mkRat 1 45) (mkRat 1 36) 4,
                                .witness (mkRat 1 21) (mkRat 1 18) 2,
                                .witness (mkRat 1 21) (mkRat 1 18) 2
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 4
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 4,
                                .witness (mkRat 10 63) (mkRat 1 6) 1,
                                .witness (mkRat 10 63) (mkRat 1 6) 1
                              ]
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .split 6 [
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 1 27) (mkRat 1 24) 4
                              ],
                            .witness (mkRat 1 7) (mkRat 4 27) 5,
                            .witness (mkRat 1 7) (mkRat 4 27) 5
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 4,
                                .witness (mkRat 1 7) (mkRat 4 27) 5,
                                .witness (mkRat 1 12) (mkRat 4 45) 4
                              ]
                          ]
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 7,
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .witness (mkRat 2 63) (mkRat 1 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 8,
                    .witness (mkRat 1 12) (mkRat 4 45) 8
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 7,
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 7,
                                .witness (mkRat 1 9) (mkRat 1 8) 7,
                                .witness (mkRat 1 45) (mkRat 1 36) 7
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 4
                          ],
                        .witness (mkRat 1 7) (mkRat 4 27) 7
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 8,
                    .witness (mkRat 1 12) (mkRat 4 45) 8
                  ]
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 2 63) (mkRat 1 27) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 1 9) (mkRat 1 8) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5
                              ]
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .witness (mkRat 2 63) (mkRat 1 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 5,
                    .witness (mkRat 1 12) (mkRat 4 45) 5
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 7,
                        .witness (mkRat 2 63) (mkRat 1 27) 5,
                        .witness (mkRat 2 63) (mkRat 1 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 5,
                    .witness (mkRat 1 12) (mkRat 4 45) 5
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 1 9) (mkRat 1 8) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 8,
                        .witness (mkRat 2 27) (mkRat 5 63) 8
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .split 4 [
                                .witness (mkRat 1 12) (mkRat 4 45) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ]
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 8,
                        .witness (mkRat 2 27) (mkRat 5 63) 8
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .split 4 [
                                .witness (mkRat 5 72) (mkRat 2 27) 7,
                                .witness (mkRat 1 45) (mkRat 1 36) 7,
                                .witness (mkRat 1 45) (mkRat 1 36) 7
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 4,
                            .split 4 [
                                .witness (mkRat 10 63) (mkRat 1 6) 7,
                                .witness (mkRat 1 12) (mkRat 4 45) 7,
                                .witness (mkRat 10 63) (mkRat 1 6) 7
                              ]
                          ]
                      ]
                  ]
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 1 7) (mkRat 4 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 2
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 5,
                    .witness (mkRat 1 12) (mkRat 4 45) 5
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 1,
                        .witness (mkRat 1 7) (mkRat 4 27) 1,
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 1 45) (mkRat 1 36) 1,
                                .witness (mkRat 1 9) (mkRat 1 8) 1
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ]
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 5,
                    .witness (mkRat 1 12) (mkRat 4 45) 5
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 7,
                            .witness (mkRat 7 72) (mkRat 1 9) 7,
                            .split 6 [
                                .witness (mkRat 1 7) (mkRat 4 27) 2,
                                .witness (mkRat 1 12) (mkRat 4 45) 7,
                                .witness (mkRat 1 12) (mkRat 4 45) 7
                              ]
                          ]
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 7 72) (mkRat 1 9) 7
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 7,
                            .split 6 [
                                .witness (mkRat 1 21) (mkRat 1 18) 8,
                                .witness (mkRat 1 21) (mkRat 1 18) 8,
                                .witness (mkRat 1 45) (mkRat 1 36) 7
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 7
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .split 6 [
                                .witness (mkRat 10 63) (mkRat 1 6) 4,
                                .witness (mkRat 10 63) (mkRat 1 6) 4,
                                .witness (mkRat 1 12) (mkRat 4 45) 7
                              ]
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .split 6 [
                            .witness (mkRat 1 7) (mkRat 4 27) 2,
                            .witness (mkRat 1 7) (mkRat 4 27) 2,
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 4,
                                .witness (mkRat 1 9) (mkRat 1 8) 4,
                                .witness (mkRat 1 27) (mkRat 1 24) 7
                              ]
                          ]
                      ]
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .witness (mkRat 4 27) (mkRat 11 72) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 7) (mkRat 4 27) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 7 72) (mkRat 1 9) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 2 63) (mkRat 1 27) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 2 63) (mkRat 1 27) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .diag 2
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 1,
                .witness (mkRat 1 21) (mkRat 1 18) 1
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .witness (mkRat 1 27) (mkRat 1 24) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 4 [
                                .witness (mkRat 7 72) (mkRat 1 9) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ]
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 1 45) (mkRat 1 36) 4,
                                .witness (mkRat 1 9) (mkRat 1 8) 4,
                                .witness (mkRat 1 9) (mkRat 1 8) 4
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 7) (mkRat 4 27) 4,
                        .witness (mkRat 1 7) (mkRat 4 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 2,
                    .witness (mkRat 1 12) (mkRat 4 45) 2
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .split 6 [
                            .witness (mkRat 1 7) (mkRat 4 27) 8,
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 7,
                                .witness (mkRat 1 9) (mkRat 1 8) 7,
                                .witness (mkRat 1 27) (mkRat 1 24) 1
                              ],
                            .witness (mkRat 1 7) (mkRat 4 27) 8
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 1,
                                .witness (mkRat 1 12) (mkRat 4 45) 1,
                                .witness (mkRat 1 7) (mkRat 4 27) 8
                              ]
                          ]
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 6 [
                                .witness (mkRat 1 21) (mkRat 1 18) 5,
                                .witness (mkRat 1 45) (mkRat 1 36) 1,
                                .witness (mkRat 1 21) (mkRat 1 18) 5
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 1
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 6 [
                                .witness (mkRat 10 63) (mkRat 1 6) 7,
                                .witness (mkRat 1 12) (mkRat 4 45) 1,
                                .witness (mkRat 10 63) (mkRat 1 6) 7
                              ]
                          ]
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 8,
                        .witness (mkRat 1 7) (mkRat 4 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 2,
                    .witness (mkRat 1 12) (mkRat 4 45) 2
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 7) (mkRat 4 27) 4
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5
                              ]
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 4 27) (mkRat 11 72) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .witness (mkRat 1 27) (mkRat 1 24) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 7,
                .witness (mkRat 1 21) (mkRat 1 18) 7
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .witness (mkRat 4 27) (mkRat 11 72) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 9) (mkRat 1 8) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .diag 1,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ]
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 5,
                        .witness (mkRat 1 12) (mkRat 4 45) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .witness (mkRat 1 7) (mkRat 4 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 2
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 2,
                    .witness (mkRat 1 12) (mkRat 4 45) 2
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 1,
                                .witness (mkRat 1 12) (mkRat 4 45) 1,
                                .witness (mkRat 0 1) (mkRat 1 72) 1
                              ]
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 5,
                        .witness (mkRat 2 27) (mkRat 5 63) 5
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 1 9) (mkRat 1 8) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .split 4 [
                                .witness (mkRat 1 45) (mkRat 1 36) 1,
                                .witness (mkRat 5 72) (mkRat 2 27) 1,
                                .witness (mkRat 1 45) (mkRat 1 36) 1
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 7,
                            .witness (mkRat 1 9) (mkRat 1 8) 7,
                            .split 4 [
                                .witness (mkRat 10 63) (mkRat 1 6) 1,
                                .witness (mkRat 10 63) (mkRat 1 6) 1,
                                .witness (mkRat 1 12) (mkRat 4 45) 1
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 1 9) (mkRat 1 8) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 5,
                        .witness (mkRat 2 27) (mkRat 5 63) 5
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 2,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .witness (mkRat 7 72) (mkRat 1 9) 1,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 1 12) (mkRat 4 45) 7
                              ]
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 2
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 2,
                    .witness (mkRat 1 12) (mkRat 4 45) 2
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 2,
                        .witness (mkRat 1 12) (mkRat 4 45) 2
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 2,
                        .witness (mkRat 4 27) (mkRat 11 72) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 2
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 1,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5
                              ]
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 4 27) (mkRat 11 72) 8
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 8,
                        .witness (mkRat 1 12) (mkRat 4 45) 8
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 4,
                .witness (mkRat 1 21) (mkRat 1 18) 4
              ]
          ]
      ]
  ]

def stepTree_K8_3_9_j2_217 : TightCertTree 8 :=
.split 7 [
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .split 4 [
                                .diag 0,
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 4,
                        .witness (mkRat 4 27) (mkRat 11 72) 2,
                        .witness (mkRat 1 27) (mkRat 1 24) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 4,
                        .witness (mkRat 1 27) (mkRat 1 24) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 5 72) (mkRat 2 27) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ],
            .split 0 [
                .split 4 [
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 10 63) (mkRat 1 6) 5,
                                .witness (mkRat 10 63) (mkRat 1 6) 5
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 6 [
                                .witness (mkRat 1 45) (mkRat 1 36) 2,
                                .witness (mkRat 1 21) (mkRat 1 18) 1,
                                .witness (mkRat 1 21) (mkRat 1 18) 1
                              ]
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 7,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 1 7) (mkRat 4 27) 7
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 2
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 7
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 7,
                        .split 6 [
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 5,
                                .witness (mkRat 1 27) (mkRat 1 24) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 5
                              ],
                            .witness (mkRat 1 7) (mkRat 4 27) 7,
                            .witness (mkRat 1 7) (mkRat 4 27) 7
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 7
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 8,
                        .witness (mkRat 1 7) (mkRat 4 27) 8,
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 8,
                                .witness (mkRat 1 45) (mkRat 1 36) 8,
                                .witness (mkRat 1 9) (mkRat 1 8) 8
                              ]
                          ]
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 4,
                    .witness (mkRat 1 12) (mkRat 4 45) 4
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 7,
                        .witness (mkRat 2 63) (mkRat 1 27) 7
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 4,
                    .witness (mkRat 1 12) (mkRat 4 45) 4
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 5 72) (mkRat 2 27) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 4,
                        .witness (mkRat 4 27) (mkRat 11 72) 2,
                        .witness (mkRat 1 27) (mkRat 1 24) 4
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 4 27) (mkRat 11 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 0 [
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 5
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 5,
                            .split 4 [
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 10 63) (mkRat 1 6) 2,
                                .witness (mkRat 10 63) (mkRat 1 6) 2
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 5
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 4 [
                                .witness (mkRat 1 45) (mkRat 1 36) 2,
                                .witness (mkRat 5 72) (mkRat 2 27) 2,
                                .witness (mkRat 1 45) (mkRat 1 36) 2
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 2,
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 2
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 1
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 1,
                        .witness (mkRat 2 27) (mkRat 5 63) 1
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 4,
                        .witness (mkRat 1 7) (mkRat 4 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 4,
                    .witness (mkRat 1 12) (mkRat 4 45) 4
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 4,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 1 12) (mkRat 4 45) 5
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 2
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 4,
                    .witness (mkRat 1 12) (mkRat 4 45) 4
                  ]
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 7 72) (mkRat 1 9) 5
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 1 7) (mkRat 4 27) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 4,
                        .witness (mkRat 4 27) (mkRat 11 72) 2,
                        .witness (mkRat 1 27) (mkRat 1 24) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 1 45) (mkRat 1 36) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 9) (mkRat 1 8) 2
                              ]
                          ],
                        .witness (mkRat 1 7) (mkRat 4 27) 2,
                        .witness (mkRat 1 7) (mkRat 4 27) 2
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 1,
                    .witness (mkRat 1 12) (mkRat 4 45) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 4,
                        .witness (mkRat 1 7) (mkRat 4 27) 2,
                        .witness (mkRat 2 63) (mkRat 1 27) 4
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 1,
                    .witness (mkRat 1 12) (mkRat 4 45) 1
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 4,
                        .split 6 [
                            .witness (mkRat 1 7) (mkRat 4 27) 4,
                            .witness (mkRat 1 7) (mkRat 4 27) 4,
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 8,
                                .witness (mkRat 1 27) (mkRat 1 24) 5,
                                .witness (mkRat 1 9) (mkRat 1 8) 8
                              ]
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 4
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 7 72) (mkRat 1 9) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .split 6 [
                                .witness (mkRat 10 63) (mkRat 1 6) 8,
                                .witness (mkRat 10 63) (mkRat 1 6) 8,
                                .witness (mkRat 1 12) (mkRat 4 45) 5
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 5
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 5,
                            .witness (mkRat 7 72) (mkRat 1 9) 5,
                            .split 6 [
                                .witness (mkRat 1 21) (mkRat 1 18) 7,
                                .witness (mkRat 1 21) (mkRat 1 18) 7,
                                .witness (mkRat 1 45) (mkRat 1 36) 5
                              ]
                          ]
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 4,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 5,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 5,
                                .witness (mkRat 1 7) (mkRat 4 27) 4,
                                .witness (mkRat 1 12) (mkRat 4 45) 5
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 5
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 4
                      ]
                  ]
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 1 7) (mkRat 4 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 1,
                    .witness (mkRat 1 12) (mkRat 4 45) 1
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 5,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 1,
                                .witness (mkRat 1 12) (mkRat 4 45) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 1
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 5
                          ]
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 1,
                    .witness (mkRat 1 12) (mkRat 4 45) 1
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 5,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 1 12) (mkRat 4 45) 5
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 5
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 7,
                        .witness (mkRat 2 27) (mkRat 5 63) 7
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 1 9) (mkRat 1 8) 5
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 7,
                        .witness (mkRat 2 27) (mkRat 5 63) 7
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 1 9) (mkRat 1 8) 8
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 8,
                            .split 4 [
                                .witness (mkRat 10 63) (mkRat 1 6) 5,
                                .witness (mkRat 1 12) (mkRat 4 45) 5,
                                .witness (mkRat 10 63) (mkRat 1 6) 5
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 8
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .split 4 [
                                .witness (mkRat 1 45) (mkRat 1 36) 5,
                                .witness (mkRat 1 45) (mkRat 1 36) 5,
                                .witness (mkRat 5 72) (mkRat 2 27) 5
                              ]
                          ]
                      ]
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 4 27) (mkRat 11 72) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 4 27) (mkRat 11 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 5 72) (mkRat 2 27) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 4
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 7 72) (mkRat 1 9) 5
                              ]
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 8,
                .witness (mkRat 1 21) (mkRat 1 18) 8
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .split 6 [
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .witness (mkRat 0 1) (mkRat 1 72) 4,
                                .diag 2
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 4 27) (mkRat 11 72) 2
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ]
          ]
      ],
    .split 3 [
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ],
            .split 0 [
                .split 2 [
                    .split 4 [
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 2,
                            .split 6 [
                                .witness (mkRat 1 12) (mkRat 4 45) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 7,
                                .witness (mkRat 0 1) (mkRat 1 72) 7
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 2
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 7,
                        .witness (mkRat 2 63) (mkRat 1 27) 7
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 7,
                    .witness (mkRat 1 12) (mkRat 4 45) 7
                  ],
                .split 6 [
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 8
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 4,
                        .witness (mkRat 2 27) (mkRat 5 63) 4
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 4 [
                                .witness (mkRat 10 63) (mkRat 1 6) 8,
                                .witness (mkRat 10 63) (mkRat 1 6) 8,
                                .witness (mkRat 1 12) (mkRat 4 45) 8
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .split 4 [
                                .witness (mkRat 5 72) (mkRat 2 27) 8,
                                .witness (mkRat 1 45) (mkRat 1 36) 8,
                                .witness (mkRat 1 45) (mkRat 1 36) 8
                              ]
                          ]
                      ],
                    .split 2 [
                        .split 5 [
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .split 4 [
                                .witness (mkRat 1 12) (mkRat 4 45) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 2 27) (mkRat 5 63) 4,
                        .witness (mkRat 2 27) (mkRat 5 63) 4
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 8,
                        .witness (mkRat 2 63) (mkRat 1 27) 7,
                        .witness (mkRat 2 63) (mkRat 1 27) 7
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 7,
                    .witness (mkRat 1 12) (mkRat 4 45) 7
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 2 63) (mkRat 1 27) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 1 9) (mkRat 1 8) 2
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 8,
                        .witness (mkRat 1 27) (mkRat 1 24) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ]
          ],
        .split 1 [
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 4 [
                        .witness (mkRat 4 27) (mkRat 11 72) 5,
                        .witness (mkRat 1 27) (mkRat 1 24) 7,
                        .witness (mkRat 1 27) (mkRat 1 24) 7
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 5,
                .witness (mkRat 1 21) (mkRat 1 18) 5
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 7
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 4 [
                                .witness (mkRat 7 72) (mkRat 1 9) 2,
                                .witness (mkRat 0 1) (mkRat 1 72) 8,
                                .witness (mkRat 0 1) (mkRat 1 72) 8
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 1 9) (mkRat 1 8) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 7,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .split 4 [
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .witness (mkRat 0 1) (mkRat 1 72) 5,
                                .diag 1
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 1,
                        .witness (mkRat 1 12) (mkRat 4 45) 1
                      ],
                    .split 2 [
                        .split 4 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 2 63) (mkRat 1 27) 7
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ]
          ],
        .split 1 [
            .split 0 [
                .split 2 [
                    .split 4 [
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .witness (mkRat 1 7) (mkRat 4 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 7,
                    .witness (mkRat 1 12) (mkRat 4 45) 7
                  ],
                .split 4 [
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .split 5 [
                            .witness (mkRat 7 72) (mkRat 1 9) 8,
                            .split 6 [
                                .witness (mkRat 1 7) (mkRat 4 27) 1,
                                .witness (mkRat 1 12) (mkRat 4 45) 8,
                                .witness (mkRat 1 12) (mkRat 4 45) 8
                              ],
                            .witness (mkRat 7 72) (mkRat 1 9) 8
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 1
                      ],
                    .split 2 [
                        .witness (mkRat 2 63) (mkRat 1 27) 1,
                        .split 6 [
                            .witness (mkRat 1 7) (mkRat 4 27) 1,
                            .split 5 [
                                .witness (mkRat 1 9) (mkRat 1 8) 2,
                                .witness (mkRat 1 27) (mkRat 1 24) 8,
                                .witness (mkRat 1 9) (mkRat 1 8) 2
                              ],
                            .witness (mkRat 1 7) (mkRat 4 27) 1
                          ],
                        .witness (mkRat 2 63) (mkRat 1 27) 1
                      ],
                    .split 5 [
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .witness (mkRat 7 72) (mkRat 1 9) 8,
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .split 2 [
                            .witness (mkRat 0 1) (mkRat 1 72) 8,
                            .split 6 [
                                .witness (mkRat 10 63) (mkRat 1 6) 2,
                                .witness (mkRat 1 12) (mkRat 4 45) 8,
                                .witness (mkRat 10 63) (mkRat 1 6) 2
                              ],
                            .witness (mkRat 0 1) (mkRat 1 72) 8
                          ],
                        .split 2 [
                            .witness (mkRat 7 72) (mkRat 1 9) 8,
                            .witness (mkRat 7 72) (mkRat 1 9) 8,
                            .split 6 [
                                .witness (mkRat 1 21) (mkRat 1 18) 4,
                                .witness (mkRat 1 45) (mkRat 1 36) 8,
                                .witness (mkRat 1 21) (mkRat 1 18) 4
                              ]
                          ]
                      ]
                  ],
                .split 2 [
                    .split 4 [
                        .witness (mkRat 1 7) (mkRat 4 27) 5,
                        .split 5 [
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .witness (mkRat 0 1) (mkRat 1 72) 5,
                            .split 6 [
                                .witness (mkRat 1 9) (mkRat 1 8) 5,
                                .witness (mkRat 1 9) (mkRat 1 8) 5,
                                .witness (mkRat 1 45) (mkRat 1 36) 5
                              ]
                          ],
                        .witness (mkRat 1 7) (mkRat 4 27) 5
                      ],
                    .witness (mkRat 1 12) (mkRat 4 45) 7,
                    .witness (mkRat 1 12) (mkRat 4 45) 7
                  ]
              ],
            .split 5 [
                .split 0 [
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 1 9) (mkRat 1 8) 2,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 7,
                        .witness (mkRat 1 12) (mkRat 4 45) 7
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 5 72) (mkRat 2 27) 4
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ],
            .split 5 [
                .split 0 [
                    .split 4 [
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 1 27) (mkRat 1 24) 1,
                        .witness (mkRat 4 27) (mkRat 11 72) 5
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 1,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 1
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ],
                    .split 2 [
                        .split 6 [
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 0 1) (mkRat 1 72) 4,
                            .witness (mkRat 5 72) (mkRat 2 27) 4
                          ],
                        .witness (mkRat 1 12) (mkRat 4 45) 4,
                        .witness (mkRat 1 12) (mkRat 4 45) 4
                      ]
                  ],
                .witness (mkRat 1 21) (mkRat 1 18) 2,
                .witness (mkRat 1 21) (mkRat 1 18) 2
              ]
          ]
      ]
  ]

def certTree_K9_d2_241 : TightCertTree 9 :=
.split 0 [
    .split 1 [
        .split 6 [
            .split 4 [
                .split 3 [
                    .split 8 [
                        .split 2 [
                            .split 5 [
                                .split 7 [
                                    .diag 0,
                                    .witness (mkRat 11 30) (mkRat 13 35) 1
                                  ],
                                .witness (mkRat 1 6) (mkRat 6 35) 1
                              ],
                            .witness (mkRat 7 20) (mkRat 16 45) 1
                          ],
                        .witness (mkRat 1 10) (mkRat 1 9) 1
                      ],
                    .split 8 [
                        .witness (mkRat 4 15) (mkRat 19 70) 1,
                        .witness (mkRat 8 35) (mkRat 7 30) 1
                      ]
                  ],
                .witness (mkRat 1 5) (mkRat 19 90) 1
              ],
            .split 4 [
                .witness (mkRat 13 45) (mkRat 3 10) 1,
                .split 5 [
                    .witness (mkRat 2 5) (mkRat 37 90) 1,
                    .split 2 [
                        .witness (mkRat 3 20) (mkRat 7 45) 1,
                        .split 8 [
                            .split 3 [
                                .witness (mkRat 7 18) (mkRat 2 5) 1,
                                .witness (mkRat 4 15) (mkRat 19 70) 1
                              ],
                            .witness (mkRat 23 70) (mkRat 1 3) 1
                          ]
                      ]
                  ]
              ]
          ],
        .witness (mkRat 37 80) (mkRat 7 15) 1
      ],
    .split 1 [
        .split 5 [
            .split 4 [
                .witness (mkRat 4 45) (mkRat 1 10) 1,
                .split 6 [
                    .witness (mkRat 1 5) (mkRat 19 90) 1,
                    .split 3 [
                        .split 8 [
                            .witness (mkRat 7 18) (mkRat 2 5) 1,
                            .split 2 [
                                .witness (mkRat 13 90) (mkRat 3 20) 1,
                                .split 7 [
                                    .diag 1,
                                    .witness (mkRat 9 70) (mkRat 2 15) 1
                                  ]
                              ]
                          ],
                        .witness (mkRat 7 30) (mkRat 19 80) 1
                      ]
                  ]
              ],
            .split 6 [
                .split 4 [
                    .split 2 [
                        .split 8 [
                            .witness (mkRat 1 6) (mkRat 6 35) 1,
                            .split 3 [
                                .witness (mkRat 1 10) (mkRat 1 9) 1,
                                .witness (mkRat 8 35) (mkRat 7 30) 1
                              ]
                          ],
                        .witness (mkRat 31 90) (mkRat 7 20) 1
                      ],
                    .witness (mkRat 1 5) (mkRat 19 90) 1
                  ],
                .split 4 [
                    .witness (mkRat 13 45) (mkRat 3 10) 1,
                    .split 2 [
                        .witness (mkRat 3 20) (mkRat 7 45) 1,
                        .split 8 [
                            .split 3 [
                                .witness (mkRat 7 18) (mkRat 2 5) 1,
                                .witness (mkRat 4 15) (mkRat 19 70) 1
                              ],
                            .witness (mkRat 23 70) (mkRat 1 3) 1
                          ]
                      ]
                  ]
              ]
          ],
        .witness (mkRat 1 30) (mkRat 3 80) 1
      ]
  ]

def certTree_K9_d2_500 : TightCertTree 9 :=
.split 0 [
    .split 1 [
        .split 7 [
            .split 8 [
                .split 3 [
                    .split 4 [
                        .split 6 [
                            .split 2 [
                                .split 5 [
                                    .diag 0,
                                    .witness (mkRat 1 6) (mkRat 6 35) 1
                                  ],
                                .witness (mkRat 3 10) (mkRat 14 45) 1
                              ],
                            .witness (mkRat 13 45) (mkRat 3 10) 1
                          ],
                        .witness (mkRat 7 18) (mkRat 2 5) 1
                      ],
                    .witness (mkRat 4 15) (mkRat 19 70) 1
                  ],
                .witness (mkRat 4 9) (mkRat 9 20) 1
              ],
            .split 3 [
                .witness (mkRat 1 8) (mkRat 9 70) 1,
                .split 8 [
                    .witness (mkRat 4 15) (mkRat 19 70) 1,
                    .witness (mkRat 8 35) (mkRat 7 30) 1
                  ]
              ]
          ],
        .witness (mkRat 37 80) (mkRat 7 15) 1
      ],
    .split 1 [
        .split 7 [
            .split 8 [
                .witness (mkRat 1 20) (mkRat 1 18) 1,
                .split 3 [
                    .split 4 [
                        .witness (mkRat 1 10) (mkRat 1 9) 1,
                        .split 2 [
                            .witness (mkRat 17 90) (mkRat 1 5) 1,
                            .split 6 [
                                .witness (mkRat 1 5) (mkRat 19 90) 1,
                                .split 5 [
                                    .diag 1,
                                    .witness (mkRat 23 70) (mkRat 1 3) 1
                                  ]
                              ]
                          ]
                      ],
                    .witness (mkRat 8 35) (mkRat 7 30) 1
                  ]
              ],
            .split 3 [
                .witness (mkRat 1 8) (mkRat 9 70) 1,
                .split 8 [
                    .witness (mkRat 4 15) (mkRat 19 70) 1,
                    .witness (mkRat 8 35) (mkRat 7 30) 1
                  ]
              ]
          ],
        .witness (mkRat 1 30) (mkRat 3 80) 1
      ]
  ]

def maskTree_K9_d5_500 : TightMaskTree 9 :=
.splitMask 0 30
  (.splitMask 1 30
    (.splitMask 2 30
      (.splitMask 3 30
        (.splitMask 4 30
          (.splitMask 5 30
            (.splitMask 6 30
              (.splitMask 7 30
                (.splitMask 8 30
                  (.witness (mkRat 0 1) (mkRat 1 90) 1)
                  (.splitMask 6 14
                    (.splitMask 7 14
                      (.witness (mkRat 1 70) (mkRat 1 60) 1)
                      (.splitMask 6 10
                        (.witness (mkRat 1 70) (mkRat 1 60) 2)
                        (.witness (mkRat 1 70) (mkRat 1 60) 3)))
                    (.splitMask 7 26
                      (.witness (mkRat 1 70) (mkRat 1 60) 2)
                      (.witness (mkRat 1 70) (mkRat 1 60) 3))))
                (.splitMask 8 15
                  (.splitMask 6 14
                    (.witness (mkRat 1 70) (mkRat 1 60) 1)
                    (.splitMask 8 11
                      (.witness (mkRat 1 70) (mkRat 1 60) 2)
                      (.witness (mkRat 1 70) (mkRat 1 60) 3)))
                  (.splitMask 6 26
                    (.witness (mkRat 1 70) (mkRat 1 60) 2)
                    (.witness (mkRat 1 70) (mkRat 1 60) 3))))
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 70) (mkRat 1 60) 1)
                  (.splitMask 7 11
                    (.witness (mkRat 1 70) (mkRat 1 60) 2)
                    (.witness (mkRat 1 70) (mkRat 1 60) 3)))
                (.splitMask 8 27
                  (.witness (mkRat 1 70) (mkRat 1 60) 2)
                  (.witness (mkRat 1 70) (mkRat 1 60) 3))))
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 60) (mkRat 1 50) 1)
                  (.splitMask 6 11
                    (.splitMask 7 11
                      (.witness (mkRat 1 60) (mkRat 1 50) 2)
                      (.splitMask 6 3
                        (.witness (mkRat 1 60) (mkRat 1 50) 3)
                        (.witness (mkRat 1 60) (mkRat 1 50) 4)))
                    (.splitMask 7 7
                      (.witness (mkRat 1 60) (mkRat 1 50) 3)
                      (.witness (mkRat 1 60) (mkRat 1 50) 4))))
                (.splitMask 8 27
                  (.splitMask 6 11
                    (.witness (mkRat 1 60) (mkRat 1 50) 2)
                    (.splitMask 8 19
                      (.witness (mkRat 1 60) (mkRat 1 50) 3)
                      (.witness (mkRat 1 60) (mkRat 1 50) 4)))
                  (.splitMask 6 7
                    (.witness (mkRat 1 60) (mkRat 1 50) 3)
                    (.witness (mkRat 1 60) (mkRat 1 50) 4))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 60) (mkRat 1 50) 2)
                  (.splitMask 7 19
                    (.witness (mkRat 1 60) (mkRat 1 50) 3)
                    (.witness (mkRat 1 60) (mkRat 1 50) 4)))
                (.splitMask 8 23
                  (.witness (mkRat 1 60) (mkRat 1 50) 3)
                  (.witness (mkRat 1 60) (mkRat 1 50) 4)))))
          (.splitMask 5 15
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 45) (mkRat 1 40) 1)
                  (.splitMask 2 14
                    (.splitMask 3 14
                      (.witness (mkRat 1 30) (mkRat 3 80) 1)
                      (.splitMask 1 26
                        (.splitMask 2 10
                          (.witness (mkRat 2 35) (mkRat 3 50) 2)
                          (.splitMask 1 18
                            (.witness (mkRat 1 12) (mkRat 3 35) 3)
                            (.splitMask 0 28
                              (.splitMask 6 7
                                (.witness (mkRat 4 9) (mkRat 9 20) 3)
                                (.witness (mkRat 11 25) (mkRat 31 70) 3))
                              (.splitMask 5 7
                                (.splitMask 6 14
                                  (.witness (mkRat 13 45) (mkRat 3 10) 2)
                                  (.witness (mkRat 3 10) (mkRat 14 45) 2))
                                (.splitMask 6 14
                                  (.witness (mkRat 13 90) (mkRat 3 20) 1)
                                  (.witness (mkRat 7 20) (mkRat 16 45) 4))))))
                        (.splitMask 2 6
                          (.witness (mkRat 1 12) (mkRat 3 35) 3)
                          (.splitMask 0 28
                            (.splitMask 5 7
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.splitMask 6 7
                                (.witness (mkRat 9 20) (mkRat 41 90) 3)
                                (.witness (mkRat 23 70) (mkRat 1 3) 3)))
                            (.splitMask 6 11
                              (.witness (mkRat 12 25) (mkRat 29 60) 4)
                              (.splitMask 7 7
                                (.witness (mkRat 8 35) (mkRat 7 30) 2)
                                (.splitMask 5 13
                                  (.witness (mkRat 1 35) (mkRat 1 30) 4)
                                  (.diag 1))))))))
                    (.splitMask 0 26
                      (.splitMask 6 11
                        (.witness (mkRat 12 25) (mkRat 29 60) 4)
                        (.splitMask 3 14
                          (.witness (mkRat 7 15) (mkRat 33 70) 4)
                          (.splitMask 1 26
                            (.witness (mkRat 2 35) (mkRat 3 50) 2)
                            (.witness (mkRat 1 12) (mkRat 3 35) 3))))
                      (.splitMask 1 26
                        (.splitMask 3 26
                          (.witness (mkRat 2 35) (mkRat 3 50) 2)
                          (.splitMask 1 18
                            (.witness (mkRat 1 12) (mkRat 3 35) 3)
                            (.splitMask 7 14
                              (.witness (mkRat 1 8) (mkRat 9 70) 4)
                              (.splitMask 5 13
                                (.witness (mkRat 3 10) (mkRat 14 45) 1)
                                (.witness (mkRat 31 90) (mkRat 7 20) 2)))))
                        (.splitMask 3 28
                          (.witness (mkRat 1 12) (mkRat 3 35) 3)
                          (.splitMask 5 7
                            (.witness (mkRat 1 10) (mkRat 1 9) 4)
                            (.witness (mkRat 11 70) (mkRat 4 25) 1)))))))
                (.splitMask 8 23
                  (.splitMask 2 14
                    (.splitMask 3 14
                      (.witness (mkRat 1 25) (mkRat 3 70) 1)
                      (.splitMask 5 7
                        (.splitMask 6 7
                          (.witness (mkRat 1 35) (mkRat 1 30) 3)
                          (.splitMask 0 28
                            (.splitMask 1 22
                              (.witness (mkRat 13 45) (mkRat 3 10) 4)
                              (.witness (mkRat 7 20) (mkRat 16 45) 3))
                            (.splitMask 8 22
                              (.witness (mkRat 9 20) (mkRat 41 90) 2)
                              (.witness (mkRat 7 15) (mkRat 33 70) 2))))
                        (.splitMask 0 14
                          (.splitMask 8 7
                            (.witness (mkRat 22 45) (mkRat 1 2) 2)
                            (.splitMask 6 11
                              (.witness (mkRat 1 35) (mkRat 1 30) 2)
                              (.witness (mkRat 1 35) (mkRat 1 30) 4)))
                          (.splitMask 1 22
                            (.splitMask 6 14
                              (.witness (mkRat 13 45) (mkRat 3 10) 4)
                              (.splitMask 8 7
                                (.witness (mkRat 3 10) (mkRat 14 45) 4)
                                (.witness (mkRat 1 35) (mkRat 1 30) 2)))
                            (.splitMask 8 21
                              (.witness (mkRat 11 45) (mkRat 1 4) 4)
                              (.witness (mkRat 8 35) (mkRat 7 30) 3))))))
                    (.splitMask 5 7
                      (.splitMask 6 7
                        (.witness (mkRat 1 45) (mkRat 1 40) 3)
                        (.splitMask 3 22
                          (.splitMask 8 21
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.splitMask 5 3
                              (.witness (mkRat 1 45) (mkRat 1 40) 2)
                              (.splitMask 0 26
                                (.witness (mkRat 22 45) (mkRat 1 2) 4)
                                (.splitMask 3 20
                                  (.witness (mkRat 2 45) (mkRat 1 20) 4)
                                  (.splitMask 1 26
                                    (.witness (mkRat 4 45) (mkRat 1 10) 2)
                                    (.witness (mkRat 13 90) (mkRat 3 20) 4))))))
                          (.splitMask 1 26
                            (.witness (mkRat 2 25) (mkRat 1 12) 2)
                            (.splitMask 8 19
                              (.witness (mkRat 4 45) (mkRat 1 10) 3)
                              (.splitMask 0 22
                                (.witness (mkRat 1 10) (mkRat 1 9) 3)
                                (.witness (mkRat 3 10) (mkRat 14 45) 4))))))
                      (.splitMask 0 22
                        (.splitMask 6 7
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.splitMask 1 28
                            (.witness (mkRat 11 45) (mkRat 1 4) 3)
                            (.witness (mkRat 1 4) (mkRat 23 90) 3)))
                        (.splitMask 6 13
                          (.witness (mkRat 19 40) (mkRat 43 90) 3)
                          (.splitMask 8 19
                            (.witness (mkRat 22 45) (mkRat 1 2) 4)
                            (.splitMask 1 28
                              (.witness (mkRat 4 15) (mkRat 19 70) 2)
                              (.splitMask 3 26
                                (.witness (mkRat 1 15) (mkRat 1 14) 2)
                                (.diag 3))))))))
                  (.splitMask 5 11
                    (.splitMask 6 11
                      (.witness (mkRat 1 45) (mkRat 1 40) 2)
                      (.splitMask 5 9
                        (.witness (mkRat 1 45) (mkRat 1 40) 4)
                        (.splitMask 0 14
                          (.splitMask 2 14
                            (.witness (mkRat 22 45) (mkRat 1 2) 2)
                            (.splitMask 0 12
                              (.witness (mkRat 22 45) (mkRat 1 2) 3)
                              (.splitMask 3 22
                                (.witness (mkRat 2 45) (mkRat 1 20) 3)
                                (.witness (mkRat 9 20) (mkRat 41 90) 4))))
                          (.splitMask 2 28
                            (.witness (mkRat 22 45) (mkRat 1 2) 3)
                            (.splitMask 3 22
                              (.witness (mkRat 2 45) (mkRat 1 20) 3)
                              (.witness (mkRat 9 20) (mkRat 41 90) 4))))))
                    (.splitMask 6 13
                      (.witness (mkRat 1 45) (mkRat 1 40) 4)
                      (.splitMask 0 14
                        (.splitMask 2 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 2)
                          (.splitMask 0 10
                            (.witness (mkRat 22 45) (mkRat 1 2) 4)
                            (.witness (mkRat 19 40) (mkRat 43 90) 1)))
                        (.splitMask 2 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 19 40) (mkRat 43 90) 1)))))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 5 11
                    (.witness (mkRat 1 45) (mkRat 1 40) 2)
                    (.splitMask 2 28
                      (.splitMask 3 28
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 7 19
                          (.splitMask 8 19
                            (.witness (mkRat 1 35) (mkRat 1 30) 3)
                            (.splitMask 2 20
                              (.witness (mkRat 1 30) (mkRat 3 80) 3)
                              (.splitMask 0 26
                                (.witness (mkRat 9 20) (mkRat 41 90) 4)
                                (.witness (mkRat 7 15) (mkRat 33 70) 2))))
                          (.splitMask 8 25
                            (.witness (mkRat 1 45) (mkRat 1 40) 4)
                            (.splitMask 1 28
                              (.witness (mkRat 4 45) (mkRat 1 10) 4)
                              (.splitMask 0 14
                                (.witness (mkRat 11 45) (mkRat 1 4) 1)
                                (.witness (mkRat 31 90) (mkRat 7 20) 1))))))
                      (.splitMask 0 26
                        (.splitMask 7 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 12 25) (mkRat 29 60) 4))
                        (.splitMask 7 26
                          (.splitMask 8 19
                            (.witness (mkRat 22 45) (mkRat 1 2) 1)
                            (.splitMask 1 14
                              (.witness (mkRat 9 35) (mkRat 13 50) 3)
                              (.splitMask 3 22
                                (.witness (mkRat 9 70) (mkRat 2 15) 4)
                                (.splitMask 7 24
                                  (.witness (mkRat 1 35) (mkRat 1 30) 4)
                                  (.diag 2)))))
                          (.splitMask 3 22
                            (.witness (mkRat 7 15) (mkRat 33 70) 2)
                            (.splitMask 8 19
                              (.witness (mkRat 2 45) (mkRat 1 20) 1)
                              (.witness (mkRat 1 35) (mkRat 1 30) 4)))))))
                  (.splitMask 5 7
                    (.splitMask 7 19
                      (.witness (mkRat 1 45) (mkRat 1 40) 3)
                      (.splitMask 5 5
                        (.witness (mkRat 1 45) (mkRat 1 40) 4)
                        (.splitMask 0 22
                          (.splitMask 2 22
                            (.witness (mkRat 22 45) (mkRat 1 2) 1)
                            (.splitMask 0 20
                              (.witness (mkRat 22 45) (mkRat 1 2) 3)
                              (.witness (mkRat 19 40) (mkRat 43 90) 4)))
                          (.splitMask 2 28
                            (.witness (mkRat 22 45) (mkRat 1 2) 3)
                            (.witness (mkRat 19 40) (mkRat 43 90) 4)))))
                    (.splitMask 7 25
                      (.witness (mkRat 1 45) (mkRat 1 40) 4)
                      (.splitMask 0 22
                        (.splitMask 2 22
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.splitMask 0 20
                            (.witness (mkRat 22 45) (mkRat 1 2) 3)
                            (.witness (mkRat 19 40) (mkRat 43 90) 4)))
                        (.splitMask 2 28
                          (.witness (mkRat 22 45) (mkRat 1 2) 3)
                          (.witness (mkRat 19 40) (mkRat 43 90) 4))))))
                (.splitMask 8 23
                  (.splitMask 5 7
                    (.witness (mkRat 1 45) (mkRat 1 40) 3)
                    (.splitMask 8 21
                      (.witness (mkRat 1 45) (mkRat 1 40) 4)
                      (.splitMask 0 22
                        (.splitMask 2 22
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.splitMask 0 18
                            (.witness (mkRat 22 45) (mkRat 1 2) 4)
                            (.splitMask 3 14
                              (.witness (mkRat 2 45) (mkRat 1 20) 1)
                              (.witness (mkRat 9 20) (mkRat 41 90) 3))))
                        (.splitMask 2 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.splitMask 3 14
                            (.witness (mkRat 2 45) (mkRat 1 20) 1)
                            (.witness (mkRat 9 20) (mkRat 41 90) 3))))))
                  (.splitMask 5 13
                    (.witness (mkRat 1 45) (mkRat 1 40) 4)
                    (.splitMask 0 28
                      (.splitMask 2 28
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 0 24
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.splitMask 3 22
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 1 25) (mkRat 3 70) 2))))
                      (.splitMask 2 26
                        (.witness (mkRat 22 45) (mkRat 1 2) 4)
                        (.splitMask 3 22
                          (.witness (mkRat 2 45) (mkRat 1 20) 3)
                          (.splitMask 1 28
                            (.witness (mkRat 4 45) (mkRat 1 10) 4)
                            (.witness (mkRat 13 90) (mkRat 3 20) 3)))))))))
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 45) (mkRat 1 40) 2)
                  (.splitMask 2 26
                    (.splitMask 3 26
                      (.witness (mkRat 1 30) (mkRat 3 80) 2)
                      (.splitMask 6 19
                        (.splitMask 7 19
                          (.witness (mkRat 1 35) (mkRat 1 30) 3)
                          (.splitMask 6 17
                            (.witness (mkRat 1 35) (mkRat 1 30) 4)
                            (.splitMask 2 18
                              (.witness (mkRat 1 25) (mkRat 3 70) 3)
                              (.splitMask 1 14
                                (.witness (mkRat 4 45) (mkRat 1 10) 1)
                                (.witness (mkRat 2 35) (mkRat 3 50) 4)))))
                        (.splitMask 7 25
                          (.witness (mkRat 1 35) (mkRat 1 30) 4)
                          (.splitMask 1 26
                            (.witness (mkRat 4 45) (mkRat 1 10) 2)
                            (.splitMask 0 22
                              (.witness (mkRat 11 45) (mkRat 1 4) 3)
                              (.witness (mkRat 31 90) (mkRat 7 20) 3))))))
                    (.splitMask 1 14
                      (.splitMask 3 22
                        (.witness (mkRat 2 25) (mkRat 1 12) 1)
                        (.splitMask 1 12
                          (.witness (mkRat 2 35) (mkRat 3 50) 4)
                          (.splitMask 0 26
                            (.witness (mkRat 11 70) (mkRat 4 25) 2)
                            (.splitMask 6 25
                              (.witness (mkRat 31 90) (mkRat 7 20) 3)
                              (.witness (mkRat 9 20) (mkRat 41 90) 1)))))
                      (.splitMask 3 28
                        (.witness (mkRat 2 35) (mkRat 3 50) 4)
                        (.splitMask 6 19
                          (.splitMask 7 11
                            (.witness (mkRat 4 45) (mkRat 1 10) 4)
                            (.witness (mkRat 1 35) (mkRat 1 30) 3))
                          (.splitMask 7 25
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 1 15) (mkRat 1 14) 3)))))))
                (.splitMask 8 23
                  (.splitMask 6 19
                    (.witness (mkRat 1 45) (mkRat 1 40) 3)
                    (.splitMask 8 21
                      (.witness (mkRat 1 45) (mkRat 1 40) 4)
                      (.splitMask 0 14
                        (.splitMask 2 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 2)
                          (.splitMask 0 10
                            (.witness (mkRat 22 45) (mkRat 1 2) 4)
                            (.splitMask 3 26
                              (.witness (mkRat 2 45) (mkRat 1 20) 2)
                              (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                        (.splitMask 2 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.splitMask 1 22
                            (.witness (mkRat 4 15) (mkRat 19 70) 4)
                            (.splitMask 3 28
                              (.witness (mkRat 1 15) (mkRat 1 14) 4)
                              (.diag 4)))))))
                  (.splitMask 6 25
                    (.witness (mkRat 1 45) (mkRat 1 40) 4)
                    (.splitMask 0 14
                      (.splitMask 2 14
                        (.witness (mkRat 22 45) (mkRat 1 2) 2)
                        (.splitMask 0 10
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 19 40) (mkRat 43 90) 1)))
                      (.splitMask 2 26
                        (.witness (mkRat 22 45) (mkRat 1 2) 4)
                        (.witness (mkRat 19 40) (mkRat 43 90) 1))))))
              (.splitMask 7 23
                (.splitMask 8 23
                  (.witness (mkRat 1 45) (mkRat 1 40) 3)
                  (.splitMask 7 21
                    (.witness (mkRat 1 45) (mkRat 1 40) 4)
                    (.splitMask 0 14
                      (.splitMask 2 14
                        (.witness (mkRat 22 45) (mkRat 1 2) 2)
                        (.splitMask 0 12
                          (.witness (mkRat 22 45) (mkRat 1 2) 3)
                          (.splitMask 3 26
                            (.witness (mkRat 2 45) (mkRat 1 20) 2)
                            (.witness (mkRat 9 20) (mkRat 41 90) 1))))
                      (.splitMask 2 28
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 3 26
                          (.witness (mkRat 2 45) (mkRat 1 20) 2)
                          (.witness (mkRat 9 20) (mkRat 41 90) 1))))))
                (.splitMask 8 29
                  (.witness (mkRat 1 45) (mkRat 1 40) 4)
                  (.splitMask 0 22
                    (.splitMask 2 22
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.splitMask 0 6
                        (.witness (mkRat 22 45) (mkRat 1 2) 2)
                        (.witness (mkRat 19 40) (mkRat 43 90) 3)))
                    (.splitMask 2 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 2)
                      (.witness (mkRat 19 40) (mkRat 43 90) 3))))))))
        (.splitMask 4 15
          (.splitMask 5 15
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 35) (mkRat 1 30) 1)
                  (.splitMask 2 14
                    (.witness (mkRat 1 30) (mkRat 3 80) 1)
                    (.splitMask 1 26
                      (.witness (mkRat 3 50) (mkRat 1 16) 2)
                      (.splitMask 4 13
                        (.witness (mkRat 1 12) (mkRat 3 35) 3)
                        (.splitMask 0 28
                          (.splitMask 5 7
                            (.witness (mkRat 1 10) (mkRat 1 9) 4)
                            (.splitMask 6 7
                              (.witness (mkRat 9 20) (mkRat 41 90) 3)
                              (.witness (mkRat 23 70) (mkRat 1 3) 3)))
                          (.splitMask 6 13
                            (.witness (mkRat 7 15) (mkRat 33 70) 4)
                            (.witness (mkRat 33 70) (mkRat 19 40) 4)))))))
                (.splitMask 8 23
                  (.splitMask 2 14
                    (.witness (mkRat 1 25) (mkRat 3 70) 1)
                    (.splitMask 1 26
                      (.splitMask 8 21
                        (.witness (mkRat 1 15) (mkRat 1 14) 2)
                        (.splitMask 6 13
                          (.witness (mkRat 2 25) (mkRat 1 12) 2)
                          (.splitMask 4 13
                            (.splitMask 1 18
                              (.witness (mkRat 4 45) (mkRat 1 10) 3)
                              (.splitMask 5 13
                                (.witness (mkRat 2 45) (mkRat 1 20) 4)
                                (.witness (mkRat 1 20) (mkRat 1 18) 4)))
                            (.splitMask 5 11
                              (.witness (mkRat 1 35) (mkRat 1 30) 2)
                              (.witness (mkRat 1 35) (mkRat 1 30) 3)))))
                      (.splitMask 4 13
                        (.splitMask 8 19
                          (.witness (mkRat 4 45) (mkRat 1 10) 3)
                          (.splitMask 0 22
                            (.splitMask 6 11
                              (.witness (mkRat 1 10) (mkRat 1 9) 3)
                              (.witness (mkRat 7 20) (mkRat 16 45) 1))
                            (.splitMask 6 13
                              (.witness (mkRat 9 20) (mkRat 41 90) 4)
                              (.witness (mkRat 7 50) (mkRat 1 7) 4))))
                        (.splitMask 0 26
                          (.splitMask 5 11
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.splitMask 6 7
                              (.witness (mkRat 1 35) (mkRat 1 30) 3)
                              (.splitMask 8 7
                                (.witness (mkRat 3 10) (mkRat 14 45) 4)
                                (.witness (mkRat 2 45) (mkRat 1 20) 3))))
                          (.splitMask 8 21
                            (.witness (mkRat 1 8) (mkRat 9 70) 4)
                            (.witness (mkRat 7 60) (mkRat 3 25) 4))))))
                  (.splitMask 1 26
                    (.splitMask 2 26
                      (.witness (mkRat 1 15) (mkRat 1 14) 2)
                      (.splitMask 4 13
                        (.splitMask 1 18
                          (.witness (mkRat 4 45) (mkRat 1 10) 3)
                          (.splitMask 5 13
                            (.splitMask 6 11
                              (.witness (mkRat 2 45) (mkRat 1 20) 4)
                              (.witness (mkRat 1 35) (mkRat 1 30) 4))
                            (.splitMask 6 11
                              (.witness (mkRat 1 20) (mkRat 1 18) 4)
                              (.witness (mkRat 2 35) (mkRat 3 50) 1))))
                        (.splitMask 0 22
                          (.splitMask 5 13
                            (.witness (mkRat 3 10) (mkRat 14 45) 1)
                            (.witness (mkRat 13 40) (mkRat 23 70) 1))
                          (.splitMask 5 7
                            (.witness (mkRat 11 30) (mkRat 13 35) 3)
                            (.witness (mkRat 23 60) (mkRat 27 70) 3)))))
                    (.splitMask 2 22
                      (.splitMask 4 13
                        (.witness (mkRat 4 45) (mkRat 1 10) 3)
                        (.splitMask 0 26
                          (.splitMask 6 13
                            (.witness (mkRat 3 10) (mkRat 14 45) 4)
                            (.splitMask 5 11
                              (.witness (mkRat 1 35) (mkRat 1 30) 2)
                              (.witness (mkRat 23 70) (mkRat 1 3) 4)))
                          (.splitMask 5 14
                            (.witness (mkRat 31 90) (mkRat 7 20) 2)
                            (.witness (mkRat 7 20) (mkRat 16 45) 2))))
                      (.splitMask 0 22
                        (.splitMask 6 11
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.splitMask 0 20
                            (.witness (mkRat 13 90) (mkRat 3 20) 4)
                            (.splitMask 4 14
                              (.witness (mkRat 17 90) (mkRat 1 5) 1)
                              (.witness (mkRat 3 10) (mkRat 14 45) 4))))
                        (.splitMask 6 14
                          (.witness (mkRat 13 90) (mkRat 3 20) 4)
                          (.splitMask 4 14
                            (.witness (mkRat 17 90) (mkRat 1 5) 1)
                            (.witness (mkRat 3 10) (mkRat 14 45) 4))))))))
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 2 14
                    (.witness (mkRat 2 45) (mkRat 1 20) 1)
                    (.splitMask 1 26
                      (.splitMask 5 13
                        (.witness (mkRat 4 45) (mkRat 1 10) 2)
                        (.splitMask 4 7
                          (.witness (mkRat 1 35) (mkRat 1 30) 3)
                          (.splitMask 1 24
                            (.witness (mkRat 1 15) (mkRat 1 14) 4)
                            (.splitMask 7 21
                              (.witness (mkRat 2 25) (mkRat 1 12) 2)
                              (.splitMask 0 14
                                (.witness (mkRat 3 20) (mkRat 7 45) 1)
                                (.witness (mkRat 31 90) (mkRat 7 20) 3))))))
                      (.splitMask 4 7
                        (.splitMask 5 7
                          (.witness (mkRat 1 35) (mkRat 1 30) 3)
                          (.splitMask 4 3
                            (.witness (mkRat 1 15) (mkRat 1 14) 4)
                            (.splitMask 7 19
                              (.witness (mkRat 2 35) (mkRat 3 50) 4)
                              (.splitMask 8 21
                                (.witness (mkRat 1 20) (mkRat 1 18) 3)
                                (.witness (mkRat 1 15) (mkRat 1 14) 3)))))
                        (.splitMask 5 11
                          (.witness (mkRat 1 15) (mkRat 1 14) 4)
                          (.splitMask 8 7
                            (.witness (mkRat 1 12) (mkRat 3 35) 4)
                            (.splitMask 7 19
                              (.witness (mkRat 2 45) (mkRat 1 20) 4)
                              (.witness (mkRat 1 35) (mkRat 1 30) 4)))))))
                  (.splitMask 0 26
                    (.splitMask 2 26
                      (.splitMask 4 13
                        (.witness (mkRat 9 20) (mkRat 41 90) 4)
                        (.witness (mkRat 23 50) (mkRat 37 80) 4))
                      (.splitMask 5 7
                        (.splitMask 0 10
                          (.witness (mkRat 7 15) (mkRat 33 70) 2)
                          (.splitMask 4 7
                            (.witness (mkRat 1 30) (mkRat 3 80) 3)
                            (.splitMask 1 14
                              (.witness (mkRat 13 60) (mkRat 11 50) 2)
                              (.witness (mkRat 1 12) (mkRat 3 35) 4))))
                        (.splitMask 1 26
                          (.splitMask 4 13
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.splitMask 0 24
                              (.witness (mkRat 17 90) (mkRat 1 5) 4)
                              (.witness (mkRat 13 45) (mkRat 3 10) 1)))
                          (.splitMask 7 7
                            (.witness (mkRat 31 90) (mkRat 7 20) 4)
                            (.witness (mkRat 11 30) (mkRat 13 35) 4)))))
                    (.splitMask 2 14
                      (.splitMask 5 7
                        (.witness (mkRat 7 15) (mkRat 33 70) 2)
                        (.splitMask 1 28
                          (.witness (mkRat 3 7) (mkRat 13 30) 1)
                          (.splitMask 7 21
                            (.witness (mkRat 3 10) (mkRat 14 45) 3)
                            (.witness (mkRat 23 70) (mkRat 1 3) 3))))
                      (.splitMask 1 22
                        (.splitMask 7 19
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 4 35) (mkRat 7 60) 3))
                        (.splitMask 7 21
                          (.witness (mkRat 13 90) (mkRat 3 20) 4)
                          (.splitMask 4 7
                            (.witness (mkRat 4 9) (mkRat 9 20) 3)
                            (.witness (mkRat 29 80) (mkRat 11 30) 1)))))))
                (.splitMask 8 27
                  (.splitMask 4 11
                    (.splitMask 5 11
                      (.witness (mkRat 1 35) (mkRat 1 30) 2)
                      (.splitMask 2 28
                        (.splitMask 4 9
                          (.witness (mkRat 2 45) (mkRat 1 20) 4)
                          (.splitMask 1 28
                            (.splitMask 8 11
                              (.witness (mkRat 4 45) (mkRat 1 10) 4)
                              (.splitMask 2 20
                                (.witness (mkRat 2 45) (mkRat 1 20) 3)
                                (.splitMask 0 22
                                  (.witness (mkRat 17 90) (mkRat 1 5) 3)
                                  (.witness (mkRat 13 90) (mkRat 3 20) 4))))
                            (.splitMask 2 12
                              (.witness (mkRat 1 15) (mkRat 1 14) 1)
                              (.splitMask 8 25
                                (.witness (mkRat 2 45) (mkRat 1 20) 3)
                                (.witness (mkRat 2 25) (mkRat 1 12) 2)))))
                        (.splitMask 0 14
                          (.witness (mkRat 16 35) (mkRat 23 50) 2)
                          (.splitMask 1 28
                            (.witness (mkRat 13 90) (mkRat 3 20) 4)
                            (.witness (mkRat 3 20) (mkRat 7 45) 4)))))
                    (.splitMask 2 28
                      (.splitMask 5 13
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 1 28
                          (.witness (mkRat 1 20) (mkRat 1 18) 4)
                          (.splitMask 0 28
                            (.witness (mkRat 3 10) (mkRat 14 45) 3)
                            (.witness (mkRat 29 80) (mkRat 11 30) 2))))
                      (.splitMask 5 7
                        (.splitMask 8 25
                          (.witness (mkRat 2 45) (mkRat 1 20) 3)
                          (.splitMask 1 14
                            (.witness (mkRat 1 15) (mkRat 1 14) 1)
                            (.witness (mkRat 2 25) (mkRat 1 12) 2)))
                        (.splitMask 8 25
                          (.witness (mkRat 1 35) (mkRat 1 30) 4)
                          (.splitMask 1 22
                            (.witness (mkRat 1 15) (mkRat 1 14) 3)
                            (.witness (mkRat 2 25) (mkRat 1 12) 2))))))
                  (.splitMask 4 13
                    (.splitMask 5 13
                      (.witness (mkRat 1 35) (mkRat 1 30) 4)
                      (.splitMask 0 14
                        (.splitMask 1 28
                          (.witness (mkRat 3 10) (mkRat 14 45) 2)
                          (.splitMask 2 22
                            (.witness (mkRat 3 20) (mkRat 7 45) 1)
                            (.witness (mkRat 1 14) (mkRat 3 40) 2)))
                        (.splitMask 1 26
                          (.witness (mkRat 31 90) (mkRat 7 20) 1)
                          (.witness (mkRat 31 90) (mkRat 7 20) 4))))
                    (.splitMask 0 26
                      (.splitMask 1 22
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)
                        (.splitMask 5 13
                          (.witness (mkRat 7 20) (mkRat 16 45) 4)
                          (.splitMask 2 14
                            (.witness (mkRat 4 45) (mkRat 1 10) 1)
                            (.witness (mkRat 4 45) (mkRat 1 10) 4))))
                      (.splitMask 1 22
                        (.splitMask 2 28
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 17 90) (mkRat 1 5) 1))
                        (.splitMask 5 14
                          (.witness (mkRat 31 90) (mkRat 7 20) 3)
                          (.witness (mkRat 7 20) (mkRat 16 45) 3))))))))
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 4 11
                    (.witness (mkRat 1 35) (mkRat 1 30) 2)
                    (.splitMask 2 28
                      (.witness (mkRat 2 45) (mkRat 1 20) 4)
                      (.splitMask 1 14
                        (.witness (mkRat 1 14) (mkRat 3 40) 1)
                        (.splitMask 0 14
                          (.splitMask 7 19
                            (.witness (mkRat 7 15) (mkRat 33 70) 2)
                            (.witness (mkRat 23 50) (mkRat 37 80) 2))
                          (.splitMask 6 25
                            (.witness (mkRat 13 80) (mkRat 1 6) 4)
                            (.witness (mkRat 7 50) (mkRat 1 7) 2))))))
                  (.splitMask 2 26
                    (.splitMask 4 11
                      (.witness (mkRat 1 30) (mkRat 3 80) 2)
                      (.splitMask 6 19
                        (.splitMask 7 19
                          (.witness (mkRat 1 35) (mkRat 1 30) 3)
                          (.splitMask 6 17
                            (.witness (mkRat 1 35) (mkRat 1 30) 4)
                            (.splitMask 2 18
                              (.witness (mkRat 1 25) (mkRat 3 70) 3)
                              (.splitMask 1 14
                                (.witness (mkRat 4 45) (mkRat 1 10) 1)
                                (.witness (mkRat 2 35) (mkRat 3 50) 4)))))
                        (.splitMask 7 25
                          (.witness (mkRat 1 35) (mkRat 1 30) 4)
                          (.splitMask 1 26
                            (.witness (mkRat 4 45) (mkRat 1 10) 2)
                            (.splitMask 0 28
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.witness (mkRat 3 10) (mkRat 14 45) 2))))))
                    (.splitMask 0 22
                      (.splitMask 6 11
                        (.witness (mkRat 9 20) (mkRat 41 90) 1)
                        (.splitMask 1 28
                          (.witness (mkRat 11 25) (mkRat 31 70) 1)
                          (.splitMask 7 19
                            (.witness (mkRat 1 20) (mkRat 1 18) 1)
                            (.witness (mkRat 9 70) (mkRat 2 15) 3))))
                      (.splitMask 1 22
                        (.splitMask 7 11
                          (.witness (mkRat 31 90) (mkRat 7 20) 4)
                          (.splitMask 4 11
                            (.witness (mkRat 4 9) (mkRat 9 20) 2)
                            (.witness (mkRat 23 70) (mkRat 1 3) 4)))
                        (.splitMask 7 11
                          (.witness (mkRat 7 20) (mkRat 16 45) 4)
                          (.splitMask 4 7
                            (.witness (mkRat 4 45) (mkRat 1 10) 1)
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)))))))
                (.splitMask 8 29
                  (.splitMask 0 26
                    (.splitMask 1 22
                      (.witness (mkRat 31 90) (mkRat 7 20) 4)
                      (.witness (mkRat 7 20) (mkRat 16 45) 4))
                    (.splitMask 4 13
                      (.splitMask 6 25
                        (.witness (mkRat 1 35) (mkRat 1 30) 4)
                        (.splitMask 1 26
                          (.splitMask 4 9
                            (.witness (mkRat 3 10) (mkRat 14 45) 1)
                            (.splitMask 8 13
                              (.witness (mkRat 31 90) (mkRat 7 20) 1)
                              (.witness (mkRat 1 35) (mkRat 1 30) 3)))
                          (.splitMask 8 21
                            (.witness (mkRat 3 10) (mkRat 14 45) 2)
                            (.witness (mkRat 3 10) (mkRat 14 45) 3))))
                      (.splitMask 1 14
                        (.splitMask 2 14
                          (.witness (mkRat 4 45) (mkRat 1 10) 1)
                          (.splitMask 6 25
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 1 30) (mkRat 3 80) 3)))
                        (.splitMask 6 11
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.splitMask 2 22
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 13 90) (mkRat 3 20) 3))))))
                  (.splitMask 4 7
                    (.splitMask 6 19
                      (.witness (mkRat 1 35) (mkRat 1 30) 3)
                      (.splitMask 1 26
                        (.splitMask 2 26
                          (.witness (mkRat 4 45) (mkRat 1 10) 2)
                          (.splitMask 0 14
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)
                            (.witness (mkRat 7 15) (mkRat 33 70) 1)))
                        (.splitMask 0 14
                          (.witness (mkRat 31 90) (mkRat 7 20) 2)
                          (.witness (mkRat 23 70) (mkRat 1 3) 3))))
                    (.splitMask 2 26
                      (.witness (mkRat 1 25) (mkRat 3 70) 2)
                      (.splitMask 0 14
                        (.witness (mkRat 9 20) (mkRat 41 90) 2)
                        (.splitMask 1 26
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 1 15) (mkRat 1 14) 4)))))))
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 4 7
                    (.witness (mkRat 1 35) (mkRat 1 30) 3)
                    (.splitMask 1 26
                      (.splitMask 2 26
                        (.witness (mkRat 4 45) (mkRat 1 10) 2)
                        (.splitMask 1 10
                          (.witness (mkRat 1 20) (mkRat 1 18) 1)
                          (.witness (mkRat 1 14) (mkRat 3 40) 4)))
                      (.splitMask 2 14
                        (.witness (mkRat 1 20) (mkRat 1 18) 1)
                        (.witness (mkRat 1 14) (mkRat 3 40) 4))))
                  (.splitMask 4 13
                    (.splitMask 7 21
                      (.witness (mkRat 1 35) (mkRat 1 30) 4)
                      (.splitMask 2 28
                        (.witness (mkRat 1 25) (mkRat 3 70) 4)
                        (.splitMask 4 9
                          (.witness (mkRat 2 45) (mkRat 1 20) 2)
                          (.witness (mkRat 1 30) (mkRat 3 80) 3))))
                    (.splitMask 2 22
                      (.witness (mkRat 1 30) (mkRat 3 80) 3)
                      (.splitMask 7 7
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.splitMask 1 14
                          (.witness (mkRat 1 15) (mkRat 1 14) 1)
                          (.witness (mkRat 2 25) (mkRat 1 12) 4))))))
                (.splitMask 8 29
                  (.splitMask 4 13
                    (.witness (mkRat 1 35) (mkRat 1 30) 4)
                    (.splitMask 2 22
                      (.witness (mkRat 2 45) (mkRat 1 20) 3)
                      (.splitMask 8 13
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.splitMask 0 28
                          (.witness (mkRat 9 20) (mkRat 41 90) 3)
                          (.splitMask 1 14
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.witness (mkRat 17 90) (mkRat 1 5) 3))))))
                  (.splitMask 0 28
                    (.splitMask 1 14
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 2 26
                        (.witness (mkRat 3 20) (mkRat 7 45) 4)
                        (.witness (mkRat 1 6) (mkRat 6 35) 4)))
                    (.splitMask 2 22
                      (.witness (mkRat 9 20) (mkRat 41 90) 1)
                      (.splitMask 4 11
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.witness (mkRat 1 30) (mkRat 3 80) 4))))))))
          (.splitMask 5 27
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 35) (mkRat 1 30) 2)
                  (.splitMask 2 26
                    (.witness (mkRat 1 30) (mkRat 3 80) 2)
                    (.splitMask 1 28
                      (.witness (mkRat 2 35) (mkRat 3 50) 4)
                      (.witness (mkRat 1 12) (mkRat 3 35) 1))))
                (.splitMask 8 15
                  (.splitMask 2 26
                    (.witness (mkRat 1 25) (mkRat 3 70) 2)
                    (.splitMask 1 14
                      (.splitMask 8 13
                        (.witness (mkRat 4 45) (mkRat 1 10) 1)
                        (.splitMask 1 12
                          (.witness (mkRat 1 15) (mkRat 1 14) 4)
                          (.splitMask 0 14
                            (.splitMask 6 25
                              (.witness (mkRat 1 10) (mkRat 1 9) 1)
                              (.witness (mkRat 7 20) (mkRat 16 45) 2))
                            (.splitMask 6 11
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.witness (mkRat 9 20) (mkRat 41 90) 3)))))
                      (.splitMask 8 7
                        (.witness (mkRat 1 15) (mkRat 1 14) 4)
                        (.splitMask 6 19
                          (.witness (mkRat 2 25) (mkRat 1 12) 4)
                          (.splitMask 5 19
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 1 20) (mkRat 1 18) 3))))))
                  (.splitMask 1 14
                    (.splitMask 2 14
                      (.witness (mkRat 4 45) (mkRat 1 10) 1)
                      (.splitMask 1 12
                        (.witness (mkRat 1 15) (mkRat 1 14) 4)
                        (.splitMask 0 26
                          (.witness (mkRat 11 60) (mkRat 13 70) 2)
                          (.splitMask 6 25
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)
                            (.witness (mkRat 13 90) (mkRat 3 20) 3)))))
                    (.splitMask 2 28
                      (.witness (mkRat 1 15) (mkRat 1 14) 4)
                      (.splitMask 0 14
                        (.splitMask 5 19
                          (.witness (mkRat 3 10) (mkRat 14 45) 2)
                          (.witness (mkRat 4 9) (mkRat 9 20) 2))
                        (.splitMask 5 26
                          (.witness (mkRat 23 70) (mkRat 1 3) 4)
                          (.witness (mkRat 11 30) (mkRat 13 35) 1)))))))
              (.splitMask 7 15
                (.splitMask 8 15
                  (.splitMask 2 26
                    (.witness (mkRat 2 45) (mkRat 1 20) 2)
                    (.splitMask 1 28
                      (.splitMask 5 19
                        (.witness (mkRat 4 45) (mkRat 1 10) 4)
                        (.splitMask 1 20
                          (.witness (mkRat 1 15) (mkRat 1 14) 3)
                          (.splitMask 7 7
                            (.witness (mkRat 2 25) (mkRat 1 12) 4)
                            (.splitMask 0 26
                              (.witness (mkRat 3 20) (mkRat 7 45) 2)
                              (.witness (mkRat 31 90) (mkRat 7 20) 1)))))
                      (.splitMask 5 25
                        (.witness (mkRat 1 15) (mkRat 1 14) 3)
                        (.splitMask 8 11
                          (.witness (mkRat 1 12) (mkRat 3 35) 3)
                          (.splitMask 7 13
                            (.witness (mkRat 2 45) (mkRat 1 20) 3)
                            (.witness (mkRat 1 35) (mkRat 1 30) 3))))))
                  (.splitMask 0 28
                    (.splitMask 2 28
                      (.witness (mkRat 9 20) (mkRat 41 90) 3)
                      (.splitMask 1 26
                        (.witness (mkRat 13 60) (mkRat 11 50) 4)
                        (.splitMask 5 19
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 2 25) (mkRat 1 12) 3))))
                    (.splitMask 1 22
                      (.splitMask 7 7
                        (.witness (mkRat 7 20) (mkRat 16 45) 2)
                        (.witness (mkRat 29 80) (mkRat 11 30) 2))
                      (.splitMask 2 28
                        (.witness (mkRat 7 25) (mkRat 17 60) 1)
                        (.splitMask 7 13
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.witness (mkRat 5 12) (mkRat 21 50) 1))))))
                (.splitMask 8 23
                  (.splitMask 5 19
                    (.witness (mkRat 1 35) (mkRat 1 30) 3)
                    (.splitMask 8 21
                      (.witness (mkRat 1 35) (mkRat 1 30) 4)
                      (.splitMask 2 28
                        (.witness (mkRat 1 30) (mkRat 3 80) 4)
                        (.splitMask 1 22
                          (.witness (mkRat 4 45) (mkRat 1 10) 3)
                          (.splitMask 0 14
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)
                            (.witness (mkRat 1 10) (mkRat 1 9) 2))))))
                  (.splitMask 5 25
                    (.witness (mkRat 1 35) (mkRat 1 30) 4)
                    (.splitMask 2 22
                      (.witness (mkRat 2 45) (mkRat 1 20) 3)
                      (.splitMask 0 26
                        (.witness (mkRat 9 20) (mkRat 41 90) 4)
                        (.splitMask 1 22
                          (.witness (mkRat 17 90) (mkRat 1 5) 1)
                          (.witness (mkRat 13 45) (mkRat 3 10) 3))))))))
            (.splitMask 6 23
              (.splitMask 7 23
                (.splitMask 8 23
                  (.witness (mkRat 1 35) (mkRat 1 30) 3)
                  (.splitMask 2 22
                    (.witness (mkRat 1 30) (mkRat 3 80) 3)
                    (.splitMask 1 14
                      (.witness (mkRat 3 50) (mkRat 1 16) 1)
                      (.witness (mkRat 1 12) (mkRat 3 35) 4))))
                (.splitMask 8 29
                  (.splitMask 6 21
                    (.witness (mkRat 1 35) (mkRat 1 30) 4)
                    (.splitMask 2 22
                      (.witness (mkRat 1 25) (mkRat 3 70) 3)
                      (.splitMask 8 25
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 1 28
                          (.witness (mkRat 4 45) (mkRat 1 10) 4)
                          (.witness (mkRat 1 20) (mkRat 1 18) 2)))))
                  (.splitMask 1 28
                    (.splitMask 2 28
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.splitMask 0 22
                        (.witness (mkRat 7 20) (mkRat 16 45) 1)
                        (.splitMask 6 7
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 3 10) (mkRat 14 45) 2))))
                    (.splitMask 0 22
                      (.witness (mkRat 31 90) (mkRat 7 20) 1)
                      (.splitMask 6 21
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)
                        (.witness (mkRat 29 80) (mkRat 11 30) 3))))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.witness (mkRat 1 35) (mkRat 1 30) 4)
                  (.splitMask 2 28
                    (.witness (mkRat 1 30) (mkRat 3 80) 4)
                    (.splitMask 0 14
                      (.witness (mkRat 9 20) (mkRat 41 90) 2)
                      (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                (.splitMask 8 27
                  (.splitMask 2 28
                    (.witness (mkRat 2 45) (mkRat 1 20) 4)
                    (.splitMask 1 22
                      (.witness (mkRat 4 45) (mkRat 1 10) 3)
                      (.witness (mkRat 1 14) (mkRat 3 40) 1)))
                  (.splitMask 0 22
                    (.splitMask 1 26
                      (.witness (mkRat 3 10) (mkRat 14 45) 1)
                      (.witness (mkRat 29 80) (mkRat 11 30) 1))
                    (.splitMask 1 28
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)))))))))
      (.splitMask 3 15
        (.splitMask 4 15
          (.splitMask 5 15
            (.splitMask 6 23
              (.splitMask 7 23
                (.splitMask 8 23
                  (.witness (mkRat 2 45) (mkRat 1 20) 1)
                  (.splitMask 1 14
                    (.splitMask 5 7
                      (.witness (mkRat 2 35) (mkRat 3 50) 1)
                      (.splitMask 0 26
                        (.splitMask 4 13
                          (.splitMask 1 10
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.splitMask 6 21
                              (.witness (mkRat 9 20) (mkRat 41 90) 4)
                              (.splitMask 3 13
                                (.splitMask 7 19
                                  (.witness (mkRat 4 45) (mkRat 1 10) 3)
                                  (.witness (mkRat 2 25) (mkRat 1 12) 3))
                                (.splitMask 0 10
                                  (.witness (mkRat 1 6) (mkRat 6 35) 1)
                                  (.witness (mkRat 4 15) (mkRat 19 70) 3)))))
                          (.splitMask 6 21
                            (.witness (mkRat 23 50) (mkRat 37 80) 4)
                            (.splitMask 7 7
                              (.witness (mkRat 33 70) (mkRat 19 40) 4)
                              (.splitMask 3 7
                                (.witness (mkRat 4 45) (mkRat 1 10) 1)
                                (.witness (mkRat 22 45) (mkRat 1 2) 4)))))
                        (.splitMask 4 11
                          (.splitMask 1 12
                            (.witness (mkRat 11 70) (mkRat 4 25) 3)
                            (.splitMask 6 22
                              (.witness (mkRat 13 90) (mkRat 3 20) 3)
                              (.splitMask 4 10
                                (.witness (mkRat 17 90) (mkRat 1 5) 4)
                                (.splitMask 3 11
                                  (.witness (mkRat 1 6) (mkRat 6 35) 1)
                                  (.witness (mkRat 4 15) (mkRat 19 70) 3)))))
                          (.splitMask 6 19
                            (.splitMask 1 10
                              (.witness (mkRat 17 90) (mkRat 1 5) 4)
                              (.splitMask 3 14
                                (.witness (mkRat 4 15) (mkRat 19 70) 3)
                                (.splitMask 7 21
                                  (.witness (mkRat 4 45) (mkRat 1 10) 1)
                                  (.witness (mkRat 1 10) (mkRat 1 9) 3))))
                            (.splitMask 1 10
                              (.witness (mkRat 13 45) (mkRat 3 10) 1)
                              (.splitMask 3 11
                                (.witness (mkRat 1 6) (mkRat 6 35) 1)
                                (.witness (mkRat 3 7) (mkRat 13 30) 1)))))))
                    (.splitMask 6 21
                      (.splitMask 7 21
                        (.witness (mkRat 3 40) (mkRat 7 90) 2)
                        (.splitMask 0 26
                          (.splitMask 4 13
                            (.witness (mkRat 9 20) (mkRat 41 90) 4)
                            (.witness (mkRat 7 15) (mkRat 33 70) 4))
                          (.splitMask 3 13
                            (.splitMask 6 17
                              (.witness (mkRat 1 10) (mkRat 1 9) 3)
                              (.splitMask 4 13
                                (.witness (mkRat 4 45) (mkRat 1 10) 3)
                                (.witness (mkRat 17 90) (mkRat 1 5) 1)))
                            (.splitMask 5 7
                              (.witness (mkRat 11 45) (mkRat 1 4) 1)
                              (.witness (mkRat 1 4) (mkRat 23 90) 1)))))
                      (.splitMask 3 11
                        (.splitMask 7 21
                          (.witness (mkRat 1 15) (mkRat 1 14) 2)
                          (.witness (mkRat 3 50) (mkRat 1 16) 2))
                        (.splitMask 4 13
                          (.splitMask 7 19
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.witness (mkRat 1 12) (mkRat 3 35) 3))
                          (.splitMask 5 7
                            (.witness (mkRat 1 30) (mkRat 3 80) 3)
                            (.splitMask 0 28
                              (.witness (mkRat 17 90) (mkRat 1 5) 4)
                              (.witness (mkRat 13 45) (mkRat 3 10) 1))))))))
                (.splitMask 8 23
                  (.splitMask 6 7
                    (.witness (mkRat 1 30) (mkRat 3 80) 1)
                    (.splitMask 1 26
                      (.witness (mkRat 2 25) (mkRat 1 12) 2)
                      (.splitMask 0 22
                        (.splitMask 5 11
                          (.witness (mkRat 9 70) (mkRat 2 15) 3)
                          (.splitMask 3 13
                            (.splitMask 8 22
                              (.witness (mkRat 1 10) (mkRat 1 9) 3)
                              (.splitMask 4 13
                                (.witness (mkRat 2 45) (mkRat 1 20) 4)
                                (.witness (mkRat 1 15) (mkRat 1 14) 1)))
                            (.splitMask 4 7
                              (.witness (mkRat 22 45) (mkRat 1 2) 1)
                              (.witness (mkRat 11 30) (mkRat 13 35) 1))))
                        (.splitMask 3 13
                          (.splitMask 4 11
                            (.witness (mkRat 13 45) (mkRat 3 10) 4)
                            (.witness (mkRat 29 70) (mkRat 5 12) 2))
                          (.splitMask 8 19
                            (.witness (mkRat 13 90) (mkRat 3 20) 4)
                            (.witness (mkRat 7 50) (mkRat 1 7) 4))))))
                  (.splitMask 1 26
                    (.splitMask 6 21
                      (.witness (mkRat 3 40) (mkRat 7 90) 2)
                      (.splitMask 3 11
                        (.witness (mkRat 1 15) (mkRat 1 14) 2)
                        (.splitMask 4 13
                          (.splitMask 1 18
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.splitMask 5 13
                              (.witness (mkRat 2 45) (mkRat 1 20) 4)
                              (.witness (mkRat 1 20) (mkRat 1 18) 4)))
                          (.splitMask 0 26
                            (.witness (mkRat 33 70) (mkRat 19 40) 4)
                            (.witness (mkRat 5 12) (mkRat 21 50) 3)))))
                    (.splitMask 4 7
                      (.splitMask 5 7
                        (.witness (mkRat 1 15) (mkRat 1 14) 1)
                        (.splitMask 3 7
                          (.splitMask 6 19
                            (.witness (mkRat 4 45) (mkRat 1 10) 1)
                            (.witness (mkRat 1 20) (mkRat 1 18) 3))
                          (.splitMask 0 28
                            (.witness (mkRat 9 20) (mkRat 41 90) 3)
                            (.witness (mkRat 4 15) (mkRat 19 70) 2))))
                      (.splitMask 3 13
                        (.splitMask 6 7
                          (.witness (mkRat 4 45) (mkRat 1 10) 3)
                          (.splitMask 0 22
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 17 90) (mkRat 1 5) 1)))
                        (.splitMask 5 7
                          (.witness (mkRat 4 45) (mkRat 1 10) 4)
                          (.splitMask 6 7
                            (.witness (mkRat 2 45) (mkRat 1 20) 2)
                            (.witness (mkRat 1 15) (mkRat 1 14) 3))))))))
              (.splitMask 7 15
                (.splitMask 8 23
                  (.witness (mkRat 1 30) (mkRat 3 80) 1)
                  (.splitMask 0 26
                    (.splitMask 4 11
                      (.witness (mkRat 7 15) (mkRat 33 70) 4)
                      (.splitMask 7 7
                        (.witness (mkRat 9 20) (mkRat 41 90) 4)
                        (.splitMask 1 26
                          (.witness (mkRat 3 40) (mkRat 7 90) 2)
                          (.splitMask 3 13
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.splitMask 5 11
                              (.witness (mkRat 4 45) (mkRat 1 10) 1)
                              (.witness (mkRat 13 45) (mkRat 3 10) 2))))))
                    (.splitMask 1 26
                      (.splitMask 7 13
                        (.witness (mkRat 3 40) (mkRat 7 90) 2)
                        (.splitMask 3 11
                          (.witness (mkRat 3 50) (mkRat 1 16) 2)
                          (.splitMask 1 18
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.splitMask 5 14
                              (.witness (mkRat 22 45) (mkRat 1 2) 2)
                              (.witness (mkRat 1 4) (mkRat 23 90) 1)))))
                      (.splitMask 3 13
                        (.splitMask 7 11
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 4 35) (mkRat 7 60) 3))
                        (.splitMask 7 13
                          (.witness (mkRat 13 90) (mkRat 3 20) 4)
                          (.splitMask 5 14
                            (.witness (mkRat 22 45) (mkRat 1 2) 2)
                            (.witness (mkRat 11 45) (mkRat 1 4) 1)))))))
                (.splitMask 8 23
                  (.witness (mkRat 1 25) (mkRat 3 70) 1)
                  (.splitMask 1 26
                    (.witness (mkRat 3 40) (mkRat 7 90) 2)
                    (.splitMask 3 13
                      (.splitMask 4 13
                        (.witness (mkRat 4 45) (mkRat 1 10) 3)
                        (.splitMask 0 22
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 23 50) (mkRat 37 80) 4)))
                      (.splitMask 0 28
                        (.witness (mkRat 13 90) (mkRat 3 20) 4)
                        (.splitMask 5 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 2)
                          (.witness (mkRat 11 45) (mkRat 1 4) 1))))))))
            (.splitMask 6 29
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 1 26
                    (.witness (mkRat 4 45) (mkRat 1 10) 2)
                    (.splitMask 6 21
                      (.witness (mkRat 1 20) (mkRat 1 18) 1)
                      (.splitMask 0 22
                        (.witness (mkRat 11 80) (mkRat 7 50) 3)
                        (.splitMask 4 13
                          (.splitMask 8 22
                            (.witness (mkRat 4 9) (mkRat 9 20) 4)
                            (.splitMask 3 11
                              (.witness (mkRat 1 6) (mkRat 6 35) 1)
                              (.witness (mkRat 7 15) (mkRat 33 70) 2)))
                          (.splitMask 3 13
                            (.witness (mkRat 1 15) (mkRat 1 14) 4)
                            (.splitMask 7 21
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.witness (mkRat 3 7) (mkRat 13 30) 2)))))))
                  (.splitMask 1 14
                    (.splitMask 6 21
                      (.witness (mkRat 2 35) (mkRat 3 50) 1)
                      (.splitMask 0 26
                        (.splitMask 4 13
                          (.witness (mkRat 4 9) (mkRat 9 20) 4)
                          (.splitMask 7 19
                            (.witness (mkRat 1 14) (mkRat 3 40) 1)
                            (.splitMask 3 7
                              (.witness (mkRat 4 45) (mkRat 1 10) 1)
                              (.witness (mkRat 22 45) (mkRat 1 2) 4))))
                        (.splitMask 3 7
                          (.witness (mkRat 7 15) (mkRat 33 70) 2)
                          (.witness (mkRat 12 25) (mkRat 29 60) 2))))
                    (.splitMask 0 26
                      (.splitMask 4 13
                        (.splitMask 6 21
                          (.witness (mkRat 1 10) (mkRat 1 9) 2)
                          (.splitMask 0 24
                            (.splitMask 4 12
                              (.witness (mkRat 17 90) (mkRat 1 5) 4)
                              (.splitMask 0 8
                                (.witness (mkRat 13 45) (mkRat 3 10) 1)
                                (.witness (mkRat 13 90) (mkRat 3 20) 3)))
                            (.splitMask 4 5
                              (.witness (mkRat 13 45) (mkRat 3 10) 1)
                              (.witness (mkRat 13 90) (mkRat 3 20) 3))))
                        (.splitMask 6 25
                          (.splitMask 0 24
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)
                            (.splitMask 6 24
                              (.witness (mkRat 13 45) (mkRat 3 10) 1)
                              (.witness (mkRat 11 70) (mkRat 4 25) 3)))
                          (.splitMask 0 10
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)
                            (.witness (mkRat 13 90) (mkRat 3 20) 3))))
                      (.splitMask 4 14
                        (.splitMask 6 25
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.splitMask 4 6
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)
                            (.witness (mkRat 13 90) (mkRat 3 20) 3)))
                        (.splitMask 6 28
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.witness (mkRat 11 70) (mkRat 4 25) 3))))))
                (.splitMask 8 23
                  (.splitMask 1 26
                    (.witness (mkRat 1 12) (mkRat 3 35) 2)
                    (.splitMask 0 22
                      (.splitMask 6 28
                        (.witness (mkRat 9 70) (mkRat 2 15) 3)
                        (.witness (mkRat 1 8) (mkRat 9 70) 3))
                      (.splitMask 3 14
                        (.splitMask 8 7
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.splitMask 4 13
                            (.witness (mkRat 22 45) (mkRat 1 2) 3)
                            (.splitMask 3 6
                              (.witness (mkRat 1 10) (mkRat 1 9) 1)
                              (.splitMask 6 13
                                (.witness (mkRat 1 10) (mkRat 1 9) 4)
                                (.witness (mkRat 13 45) (mkRat 3 10) 2)))))
                        (.splitMask 4 13
                          (.witness (mkRat 33 70) (mkRat 19 40) 3)
                          (.splitMask 8 22
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)
                            (.witness (mkRat 2 45) (mkRat 1 20) 3))))))
                  (.splitMask 3 7
                    (.splitMask 4 7
                      (.witness (mkRat 2 45) (mkRat 1 20) 3)
                      (.splitMask 1 22
                        (.witness (mkRat 1 15) (mkRat 1 14) 3)
                        (.splitMask 0 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.witness (mkRat 13 80) (mkRat 1 6) 4))))
                    (.splitMask 4 13
                      (.witness (mkRat 1 30) (mkRat 3 80) 4)
                      (.splitMask 6 13
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.witness (mkRat 1 30) (mkRat 3 80) 2))))))
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 1 14
                    (.witness (mkRat 1 20) (mkRat 1 18) 1)
                    (.splitMask 0 22
                      (.witness (mkRat 11 80) (mkRat 7 50) 3)
                      (.splitMask 4 13
                        (.splitMask 8 22
                          (.witness (mkRat 1 10) (mkRat 1 9) 2)
                          (.splitMask 4 12
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)))
                        (.splitMask 8 7
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)))))
                  (.splitMask 1 14
                    (.witness (mkRat 2 35) (mkRat 3 50) 1)
                    (.splitMask 0 26
                      (.splitMask 4 13
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.splitMask 0 24
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)))
                      (.splitMask 4 14
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)))))
                (.splitMask 8 15
                  (.splitMask 0 14
                    (.splitMask 3 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 2)
                      (.splitMask 4 11
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.splitMask 8 11
                          (.witness (mkRat 2 45) (mkRat 1 20) 4)
                          (.witness (mkRat 1 25) (mkRat 3 70) 3))))
                    (.splitMask 3 13
                      (.witness (mkRat 16 35) (mkRat 23 50) 1)
                      (.splitMask 4 11
                        (.witness (mkRat 2 45) (mkRat 1 20) 2)
                        (.witness (mkRat 19 40) (mkRat 43 90) 1))))
                  (.splitMask 3 13
                    (.splitMask 4 13
                      (.witness (mkRat 2 45) (mkRat 1 20) 4)
                      (.splitMask 0 22
                        (.witness (mkRat 9 20) (mkRat 41 90) 1)
                        (.splitMask 3 12
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 9 20) (mkRat 41 90) 2))))
                    (.splitMask 4 7
                      (.witness (mkRat 1 25) (mkRat 3 70) 3)
                      (.splitMask 0 26
                        (.witness (mkRat 22 45) (mkRat 1 2) 4)
                        (.witness (mkRat 9 20) (mkRat 41 90) 2))))))))
          (.splitMask 5 27
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.witness (mkRat 2 45) (mkRat 1 20) 2)
                    (.splitMask 1 22
                      (.splitMask 5 25
                        (.witness (mkRat 1 14) (mkRat 3 40) 3)
                        (.splitMask 8 11
                          (.witness (mkRat 1 12) (mkRat 3 35) 3)
                          (.splitMask 6 13
                            (.splitMask 7 13
                              (.witness (mkRat 2 45) (mkRat 1 20) 3)
                              (.splitMask 0 28
                                (.witness (mkRat 22 45) (mkRat 1 2) 3)
                                (.witness (mkRat 9 20) (mkRat 41 90) 4)))
                            (.splitMask 7 7
                              (.witness (mkRat 1 30) (mkRat 3 80) 3)
                              (.witness (mkRat 1 25) (mkRat 3 70) 3)))))
                      (.splitMask 6 11
                        (.splitMask 7 13
                          (.splitMask 8 13
                            (.witness (mkRat 4 45) (mkRat 1 10) 1)
                            (.splitMask 0 26
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.splitMask 6 9
                                (.witness (mkRat 1 10) (mkRat 1 9) 1)
                                (.witness (mkRat 13 45) (mkRat 3 10) 3))))
                          (.splitMask 8 11
                            (.witness (mkRat 1 20) (mkRat 1 18) 4)
                            (.witness (mkRat 1 15) (mkRat 1 14) 4)))
                        (.splitMask 0 22
                          (.splitMask 7 13
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.witness (mkRat 17 60) (mkRat 2 7) 3))
                          (.splitMask 8 14
                            (.witness (mkRat 8 35) (mkRat 7 30) 4)
                            (.witness (mkRat 4 15) (mkRat 19 70) 1))))))
                  (.splitMask 0 28
                    (.splitMask 3 11
                      (.splitMask 6 7
                        (.witness (mkRat 9 20) (mkRat 41 90) 3)
                        (.splitMask 7 11
                          (.witness (mkRat 33 70) (mkRat 19 40) 3)
                          (.splitMask 1 14
                            (.splitMask 3 3
                              (.witness (mkRat 4 45) (mkRat 1 10) 1)
                              (.splitMask 5 26
                                (.witness (mkRat 22 45) (mkRat 1 2) 3)
                                (.witness (mkRat 1 30) (mkRat 3 80) 4)))
                            (.splitMask 5 19
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.witness (mkRat 3 7) (mkRat 13 30) 3)))))
                      (.splitMask 1 26
                        (.splitMask 7 14
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.splitMask 6 7
                            (.witness (mkRat 8 35) (mkRat 7 30) 4)
                            (.witness (mkRat 12 25) (mkRat 29 60) 3)))
                        (.splitMask 5 25
                          (.witness (mkRat 2 25) (mkRat 1 12) 3)
                          (.witness (mkRat 1 12) (mkRat 3 35) 3))))
                    (.splitMask 5 11
                      (.splitMask 6 13
                        (.witness (mkRat 7 15) (mkRat 33 70) 4)
                        (.witness (mkRat 33 70) (mkRat 19 40) 4))
                      (.splitMask 1 22
                        (.splitMask 3 13
                          (.witness (mkRat 2 25) (mkRat 1 12) 3)
                          (.witness (mkRat 11 70) (mkRat 4 25) 1))
                        (.splitMask 6 14
                          (.witness (mkRat 7 25) (mkRat 17 60) 1)
                          (.splitMask 7 7
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.witness (mkRat 1 15) (mkRat 1 14) 1)))))))
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.splitMask 6 11
                      (.witness (mkRat 1 30) (mkRat 3 80) 2)
                      (.splitMask 1 28
                        (.witness (mkRat 2 25) (mkRat 1 12) 4)
                        (.splitMask 0 14
                          (.witness (mkRat 11 30) (mkRat 13 35) 2)
                          (.splitMask 3 3
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.splitMask 5 19
                              (.witness (mkRat 13 90) (mkRat 3 20) 2)
                              (.witness (mkRat 3 20) (mkRat 7 45) 2))))))
                    (.splitMask 0 22
                      (.splitMask 5 25
                        (.witness (mkRat 7 15) (mkRat 33 70) 1)
                        (.splitMask 1 22
                          (.splitMask 8 11
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.splitMask 6 7
                              (.witness (mkRat 22 45) (mkRat 1 2) 1)
                              (.witness (mkRat 2 45) (mkRat 1 20) 3)))
                          (.splitMask 6 14
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.witness (mkRat 1 6) (mkRat 6 35) 3))))
                      (.splitMask 1 14
                        (.splitMask 8 7
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)
                          (.splitMask 6 11
                            (.witness (mkRat 4 45) (mkRat 1 10) 1)
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)))
                        (.splitMask 8 13
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.splitMask 5 11
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.witness (mkRat 4 15) (mkRat 19 70) 4))))))
                  (.splitMask 1 14
                    (.splitMask 3 7
                      (.splitMask 6 11
                        (.witness (mkRat 4 45) (mkRat 1 10) 1)
                        (.splitMask 0 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)))
                      (.splitMask 5 11
                        (.splitMask 1 6
                          (.witness (mkRat 4 45) (mkRat 1 10) 3)
                          (.splitMask 6 11
                            (.witness (mkRat 1 20) (mkRat 1 18) 4)
                            (.witness (mkRat 1 14) (mkRat 3 40) 4)))
                        (.splitMask 6 11
                          (.witness (mkRat 2 45) (mkRat 1 20) 4)
                          (.witness (mkRat 1 15) (mkRat 1 14) 1))))
                    (.splitMask 3 13
                      (.splitMask 5 11
                        (.witness (mkRat 4 45) (mkRat 1 10) 3)
                        (.splitMask 6 11
                          (.witness (mkRat 2 45) (mkRat 1 20) 4)
                          (.witness (mkRat 1 30) (mkRat 3 80) 4)))
                      (.splitMask 0 28
                        (.witness (mkRat 11 45) (mkRat 1 4) 4)
                        (.splitMask 6 14
                          (.witness (mkRat 13 90) (mkRat 3 20) 3)
                          (.witness (mkRat 3 40) (mkRat 7 90) 4)))))))
              (.splitMask 7 27
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.witness (mkRat 1 30) (mkRat 3 80) 2)
                    (.splitMask 5 25
                      (.splitMask 8 11
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 0 28
                          (.witness (mkRat 12 25) (mkRat 29 60) 3)
                          (.splitMask 7 25
                            (.witness (mkRat 33 70) (mkRat 19 40) 1)
                            (.splitMask 1 26
                              (.witness (mkRat 1 10) (mkRat 1 9) 2)
                              (.witness (mkRat 13 90) (mkRat 3 20) 3)))))
                      (.splitMask 7 25
                        (.splitMask 8 13
                          (.witness (mkRat 2 45) (mkRat 1 20) 3)
                          (.splitMask 1 28
                            (.witness (mkRat 1 20) (mkRat 1 18) 4)
                            (.witness (mkRat 1 15) (mkRat 1 14) 1)))
                        (.splitMask 8 13
                          (.witness (mkRat 1 30) (mkRat 3 80) 3)
                          (.splitMask 0 22
                            (.witness (mkRat 22 45) (mkRat 1 2) 1)
                            (.witness (mkRat 22 45) (mkRat 1 2) 4))))))
                  (.splitMask 3 13
                    (.splitMask 5 25
                      (.witness (mkRat 2 45) (mkRat 1 20) 4)
                      (.splitMask 1 28
                        (.witness (mkRat 1 20) (mkRat 1 18) 4)
                        (.witness (mkRat 1 15) (mkRat 1 14) 1)))
                    (.splitMask 0 28
                      (.witness (mkRat 7 15) (mkRat 33 70) 3)
                      (.splitMask 1 14
                        (.witness (mkRat 1 12) (mkRat 3 35) 1)
                        (.splitMask 7 19
                          (.witness (mkRat 13 90) (mkRat 3 20) 3)
                          (.witness (mkRat 4 15) (mkRat 19 70) 1))))))
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.witness (mkRat 1 25) (mkRat 3 70) 2)
                    (.splitMask 1 14
                      (.splitMask 8 13
                        (.witness (mkRat 4 45) (mkRat 1 10) 1)
                        (.splitMask 0 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)))
                      (.splitMask 5 25
                        (.witness (mkRat 1 15) (mkRat 1 14) 3)
                        (.splitMask 8 13
                          (.witness (mkRat 2 45) (mkRat 1 20) 3)
                          (.witness (mkRat 1 15) (mkRat 1 14) 4)))))
                  (.splitMask 1 14
                    (.splitMask 3 7
                      (.witness (mkRat 4 45) (mkRat 1 10) 1)
                      (.splitMask 0 28
                        (.witness (mkRat 9 20) (mkRat 41 90) 3)
                        (.splitMask 5 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.witness (mkRat 13 90) (mkRat 3 20) 1))))
                    (.splitMask 0 22
                      (.witness (mkRat 13 90) (mkRat 3 20) 3)
                      (.witness (mkRat 13 60) (mkRat 11 50) 4))))))
            (.splitMask 6 29
              (.splitMask 7 29
                (.splitMask 8 29
                  (.splitMask 3 7
                    (.witness (mkRat 2 45) (mkRat 1 20) 3)
                    (.splitMask 8 25
                      (.witness (mkRat 1 30) (mkRat 3 80) 4)
                      (.splitMask 0 28
                        (.splitMask 7 28
                          (.witness (mkRat 22 45) (mkRat 1 2) 3)
                          (.witness (mkRat 29 60) (mkRat 17 35) 3))
                        (.splitMask 7 21
                          (.witness (mkRat 9 20) (mkRat 41 90) 4)
                          (.witness (mkRat 7 15) (mkRat 33 70) 4)))))
                  (.splitMask 3 13
                    (.witness (mkRat 1 30) (mkRat 3 80) 4)
                    (.splitMask 1 22
                      (.witness (mkRat 2 35) (mkRat 3 50) 3)
                      (.splitMask 6 21
                        (.splitMask 7 13
                          (.witness (mkRat 4 45) (mkRat 1 10) 4)
                          (.witness (mkRat 1 15) (mkRat 1 14) 1))
                        (.splitMask 7 13
                          (.witness (mkRat 1 20) (mkRat 1 18) 2)
                          (.witness (mkRat 1 14) (mkRat 3 40) 1))))))
                (.splitMask 8 30
                  (.splitMask 0 26
                    (.witness (mkRat 9 20) (mkRat 41 90) 4)
                    (.splitMask 3 14
                      (.splitMask 8 28
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 6 21
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.splitMask 1 26
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)
                            (.witness (mkRat 11 45) (mkRat 1 4) 3))))
                      (.splitMask 1 14
                        (.witness (mkRat 7 60) (mkRat 3 25) 1)
                        (.splitMask 6 13
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 4 9) (mkRat 9 20) 3)))))
                  (.splitMask 0 26
                    (.witness (mkRat 7 15) (mkRat 33 70) 4)
                    (.splitMask 3 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 3)
                      (.witness (mkRat 1 25) (mkRat 3 70) 4)))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 3 13
                    (.witness (mkRat 2 45) (mkRat 1 20) 4)
                    (.splitMask 1 14
                      (.witness (mkRat 1 15) (mkRat 1 14) 1)
                      (.splitMask 7 11
                        (.splitMask 8 11
                          (.witness (mkRat 4 45) (mkRat 1 10) 4)
                          (.witness (mkRat 2 35) (mkRat 3 50) 2))
                        (.splitMask 0 14
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)))))
                  (.splitMask 0 26
                    (.splitMask 1 14
                      (.witness (mkRat 3 7) (mkRat 13 30) 4)
                      (.splitMask 7 19
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.witness (mkRat 33 70) (mkRat 19 40) 4)))
                    (.splitMask 3 13
                      (.witness (mkRat 23 50) (mkRat 37 80) 1)
                      (.splitMask 7 26
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.witness (mkRat 9 20) (mkRat 41 90) 2)))))
                (.splitMask 8 29
                  (.splitMask 3 7
                    (.witness (mkRat 1 30) (mkRat 3 80) 3)
                    (.splitMask 0 26
                      (.witness (mkRat 33 70) (mkRat 19 40) 4)
                      (.splitMask 8 21
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                  (.splitMask 1 14
                    (.witness (mkRat 3 50) (mkRat 1 16) 1)
                    (.splitMask 3 11
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.witness (mkRat 1 14) (mkRat 3 40) 3))))))))
        (.splitMask 4 27
          (.splitMask 5 27
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 2 45) (mkRat 1 20) 2)
                  (.splitMask 1 26
                    (.splitMask 5 11
                      (.witness (mkRat 2 35) (mkRat 3 50) 2)
                      (.splitMask 0 28
                        (.splitMask 7 14
                          (.witness (mkRat 11 30) (mkRat 13 35) 3)
                          (.splitMask 1 18
                            (.witness (mkRat 4 15) (mkRat 19 70) 4)
                            (.splitMask 4 19
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.splitMask 0 24
                                (.witness (mkRat 17 90) (mkRat 1 5) 2)
                                (.witness (mkRat 4 9) (mkRat 9 20) 1)))))
                        (.splitMask 6 11
                          (.witness (mkRat 29 60) (mkRat 17 35) 4)
                          (.splitMask 4 19
                            (.witness (mkRat 4 15) (mkRat 19 70) 1)
                            (.splitMask 1 24
                              (.witness (mkRat 17 90) (mkRat 1 5) 3)
                              (.witness (mkRat 13 90) (mkRat 3 20) 1))))))
                    (.splitMask 6 11
                      (.splitMask 7 7
                        (.witness (mkRat 1 15) (mkRat 1 14) 4)
                        (.witness (mkRat 3 50) (mkRat 1 16) 4))
                      (.splitMask 7 7
                        (.witness (mkRat 1 14) (mkRat 3 40) 4)
                        (.splitMask 0 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.splitMask 4 26
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.witness (mkRat 4 9) (mkRat 9 20) 1)))))))
                (.splitMask 8 15
                  (.splitMask 6 11
                    (.witness (mkRat 1 30) (mkRat 3 80) 2)
                    (.splitMask 1 28
                      (.witness (mkRat 2 25) (mkRat 1 12) 4)
                      (.splitMask 0 14
                        (.splitMask 8 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.splitMask 4 11
                            (.witness (mkRat 1 4) (mkRat 23 90) 1)
                            (.witness (mkRat 19 50) (mkRat 23 60) 2)))
                        (.splitMask 4 25
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.witness (mkRat 29 70) (mkRat 5 12) 4)))))
                  (.splitMask 1 28
                    (.splitMask 6 11
                      (.witness (mkRat 1 15) (mkRat 1 14) 4)
                      (.witness (mkRat 1 14) (mkRat 3 40) 4))
                    (.splitMask 4 19
                      (.splitMask 6 11
                        (.witness (mkRat 4 45) (mkRat 1 10) 1)
                        (.splitMask 0 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.splitMask 4 18
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.witness (mkRat 11 45) (mkRat 1 4) 4))))
                      (.splitMask 5 11
                        (.witness (mkRat 4 45) (mkRat 1 10) 3)
                        (.splitMask 0 26
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)))))))
              (.splitMask 7 27
                (.splitMask 8 15
                  (.witness (mkRat 1 30) (mkRat 3 80) 2)
                  (.splitMask 1 28
                    (.witness (mkRat 3 50) (mkRat 1 16) 4)
                    (.splitMask 4 19
                      (.witness (mkRat 1 12) (mkRat 3 35) 1)
                      (.splitMask 5 25
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 0 22
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 17 90) (mkRat 1 5) 1))))))
                (.splitMask 8 15
                  (.witness (mkRat 1 25) (mkRat 3 70) 2)
                  (.splitMask 1 28
                    (.witness (mkRat 1 15) (mkRat 1 14) 4)
                    (.splitMask 4 19
                      (.witness (mkRat 4 45) (mkRat 1 10) 1)
                      (.splitMask 0 14
                        (.witness (mkRat 1 10) (mkRat 1 9) 1)
                        (.witness (mkRat 8 35) (mkRat 7 30) 4)))))))
            (.splitMask 6 23
              (.splitMask 7 15
                (.splitMask 8 15
                  (.splitMask 1 28
                    (.witness (mkRat 4 45) (mkRat 1 10) 4)
                    (.splitMask 6 7
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.splitMask 4 25
                        (.witness (mkRat 1 15) (mkRat 1 14) 3)
                        (.splitMask 0 26
                          (.witness (mkRat 13 80) (mkRat 1 6) 2)
                          (.witness (mkRat 11 80) (mkRat 7 50) 1)))))
                  (.splitMask 4 19
                    (.splitMask 7 7
                      (.witness (mkRat 1 30) (mkRat 3 80) 3)
                      (.witness (mkRat 1 25) (mkRat 3 70) 3))
                    (.splitMask 6 19
                      (.splitMask 7 11
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.splitMask 0 26
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 9 20) (mkRat 41 90) 2)))
                      (.splitMask 7 13
                        (.witness (mkRat 1 30) (mkRat 3 80) 4)
                        (.witness (mkRat 1 25) (mkRat 3 70) 4)))))
                (.splitMask 8 29
                  (.splitMask 4 19
                    (.witness (mkRat 1 30) (mkRat 3 80) 3)
                    (.splitMask 0 14
                      (.splitMask 1 22
                        (.witness (mkRat 17 90) (mkRat 1 5) 1)
                        (.splitMask 6 7
                          (.witness (mkRat 1 15) (mkRat 1 14) 2)
                          (.witness (mkRat 1 14) (mkRat 3 40) 2)))
                      (.splitMask 6 21
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 8 25
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 9 20) (mkRat 41 90) 1)))))
                  (.splitMask 1 28
                    (.witness (mkRat 1 12) (mkRat 3 35) 4)
                    (.splitMask 0 26
                      (.witness (mkRat 11 45) (mkRat 1 4) 2)
                      (.splitMask 6 22
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.witness (mkRat 4 9) (mkRat 9 20) 2))))))
              (.splitMask 7 30
                (.splitMask 8 27
                  (.splitMask 0 26
                    (.witness (mkRat 22 45) (mkRat 1 2) 4)
                    (.splitMask 7 28
                      (.witness (mkRat 16 35) (mkRat 23 50) 2)
                      (.splitMask 4 25
                        (.witness (mkRat 2 45) (mkRat 1 20) 4)
                        (.witness (mkRat 7 15) (mkRat 33 70) 2))))
                  (.splitMask 0 14
                    (.splitMask 4 11
                      (.witness (mkRat 22 45) (mkRat 1 2) 2)
                      (.splitMask 0 12
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 7 28
                          (.witness (mkRat 2 45) (mkRat 1 20) 3)
                          (.witness (mkRat 19 40) (mkRat 43 90) 4))))
                    (.splitMask 4 25
                      (.witness (mkRat 22 45) (mkRat 1 2) 3)
                      (.splitMask 7 28
                        (.witness (mkRat 2 45) (mkRat 1 20) 3)
                        (.witness (mkRat 9 20) (mkRat 41 90) 1)))))
                (.splitMask 8 29
                  (.splitMask 4 19
                    (.witness (mkRat 2 45) (mkRat 1 20) 3)
                    (.splitMask 8 25
                      (.witness (mkRat 2 45) (mkRat 1 20) 4)
                      (.splitMask 1 26
                        (.witness (mkRat 1 20) (mkRat 1 18) 2)
                        (.witness (mkRat 1 15) (mkRat 1 14) 3))))
                  (.splitMask 4 25
                    (.witness (mkRat 2 45) (mkRat 1 20) 4)
                    (.splitMask 1 26
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.witness (mkRat 2 35) (mkRat 3 50) 3)))))))
          (.splitMask 5 23
            (.splitMask 6 29
              (.splitMask 7 29
                (.splitMask 8 29
                  (.witness (mkRat 2 45) (mkRat 1 20) 3)
                  (.splitMask 5 21
                    (.witness (mkRat 1 30) (mkRat 3 80) 4)
                    (.splitMask 0 28
                      (.splitMask 7 25
                        (.witness (mkRat 33 70) (mkRat 19 40) 3)
                        (.splitMask 6 21
                          (.witness (mkRat 9 20) (mkRat 41 90) 3)
                          (.splitMask 1 28
                            (.witness (mkRat 1 10) (mkRat 1 9) 4)
                            (.witness (mkRat 3 20) (mkRat 7 45) 4))))
                      (.splitMask 6 25
                        (.witness (mkRat 23 50) (mkRat 37 80) 2)
                        (.witness (mkRat 29 60) (mkRat 17 35) 1)))))
                (.splitMask 8 29
                  (.splitMask 6 21
                    (.witness (mkRat 1 30) (mkRat 3 80) 3)
                    (.splitMask 1 14
                      (.witness (mkRat 2 25) (mkRat 1 12) 1)
                      (.splitMask 0 26
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.witness (mkRat 1 4) (mkRat 23 90) 4))))
                  (.splitMask 5 21
                    (.witness (mkRat 1 25) (mkRat 3 70) 4)
                    (.splitMask 0 28
                      (.witness (mkRat 33 70) (mkRat 19 40) 3)
                      (.splitMask 1 28
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.witness (mkRat 11 45) (mkRat 1 4) 1))))))
              (.splitMask 7 23
                (.splitMask 8 29
                  (.witness (mkRat 1 30) (mkRat 3 80) 3)
                  (.splitMask 0 14
                    (.witness (mkRat 7 15) (mkRat 33 70) 2)
                    (.splitMask 1 28
                      (.splitMask 7 7
                        (.witness (mkRat 1 10) (mkRat 1 9) 4)
                        (.witness (mkRat 4 35) (mkRat 7 60) 4))
                      (.splitMask 7 19
                        (.witness (mkRat 13 90) (mkRat 3 20) 2)
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)))))
                (.splitMask 8 29
                  (.witness (mkRat 1 25) (mkRat 3 70) 3)
                  (.splitMask 5 21
                    (.witness (mkRat 2 45) (mkRat 1 20) 4)
                    (.splitMask 1 22
                      (.witness (mkRat 4 45) (mkRat 1 10) 3)
                      (.witness (mkRat 1 20) (mkRat 1 18) 4))))))
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 2 45) (mkRat 1 20) 4)
                  (.splitMask 1 28
                    (.witness (mkRat 2 35) (mkRat 3 50) 4)
                    (.witness (mkRat 1 12) (mkRat 3 35) 1)))
                (.splitMask 8 29
                  (.splitMask 1 14
                    (.witness (mkRat 4 45) (mkRat 1 10) 1)
                    (.splitMask 6 25
                      (.witness (mkRat 1 20) (mkRat 1 18) 3)
                      (.witness (mkRat 1 15) (mkRat 1 14) 2)))
                  (.splitMask 6 25
                    (.witness (mkRat 1 30) (mkRat 3 80) 4)
                    (.splitMask 0 22
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.witness (mkRat 22 45) (mkRat 1 2) 2)))))
              (.splitMask 7 29
                (.splitMask 8 27
                  (.witness (mkRat 1 30) (mkRat 3 80) 4)
                  (.splitMask 1 22
                    (.witness (mkRat 1 20) (mkRat 1 18) 3)
                    (.witness (mkRat 1 15) (mkRat 1 14) 2)))
                (.splitMask 8 27
                  (.witness (mkRat 1 25) (mkRat 3 70) 4)
                  (.splitMask 0 22
                    (.witness (mkRat 22 45) (mkRat 1 2) 1)
                    (.witness (mkRat 22 45) (mkRat 1 2) 2)))))))))
    (.splitMask 2 15
      (.splitMask 3 23
        (.splitMask 4 23
          (.splitMask 5 27
            (.splitMask 6 27
              (.splitMask 7 29
                (.splitMask 8 29
                  (.witness (mkRat 4 45) (mkRat 1 10) 1)
                  (.splitMask 5 19
                    (.splitMask 7 25
                      (.witness (mkRat 3 40) (mkRat 7 90) 1)
                      (.splitMask 3 7
                        (.splitMask 6 19
                          (.witness (mkRat 3 50) (mkRat 1 16) 1)
                          (.splitMask 0 14
                            (.splitMask 2 14
                              (.witness (mkRat 7 20) (mkRat 16 45) 2)
                              (.witness (mkRat 11 30) (mkRat 13 35) 2))
                            (.splitMask 2 11
                              (.splitMask 3 3
                                (.witness (mkRat 1 10) (mkRat 1 9) 4)
                                (.splitMask 4 21
                                  (.witness (mkRat 13 45) (mkRat 3 10) 3)
                                  (.witness (mkRat 4 15) (mkRat 19 70) 4)))
                              (.splitMask 4 22
                                (.witness (mkRat 17 90) (mkRat 1 5) 2)
                                (.witness (mkRat 9 70) (mkRat 2 15) 3)))))
                        (.splitMask 2 13
                          (.splitMask 4 19
                            (.witness (mkRat 1 15) (mkRat 1 14) 4)
                            (.splitMask 0 14
                              (.witness (mkRat 7 30) (mkRat 19 80) 1)
                              (.witness (mkRat 7 60) (mkRat 3 25) 3)))
                          (.splitMask 0 28
                            (.splitMask 6 11
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.splitMask 4 7
                                (.witness (mkRat 3 10) (mkRat 14 45) 3)
                                (.witness (mkRat 8 35) (mkRat 7 30) 4)))
                            (.splitMask 4 21
                              (.witness (mkRat 3 10) (mkRat 14 45) 2)
                              (.witness (mkRat 8 35) (mkRat 7 30) 1))))))
                    (.splitMask 0 14
                      (.splitMask 4 19
                        (.witness (mkRat 4 9) (mkRat 9 20) 2)
                        (.splitMask 7 28
                          (.splitMask 0 6
                            (.witness (mkRat 11 30) (mkRat 13 35) 1)
                            (.splitMask 2 13
                              (.splitMask 6 11
                                (.witness (mkRat 17 90) (mkRat 1 5) 2)
                                (.witness (mkRat 19 50) (mkRat 23 60) 4))
                              (.splitMask 6 19
                                (.witness (mkRat 3 10) (mkRat 14 45) 3)
                                (.witness (mkRat 13 90) (mkRat 3 20) 4))))
                          (.splitMask 2 13
                            (.splitMask 3 21
                              (.witness (mkRat 1 20) (mkRat 1 18) 4)
                              (.splitMask 6 26
                                (.witness (mkRat 13 45) (mkRat 3 10) 1)
                                (.witness (mkRat 4 15) (mkRat 19 70) 1)))
                            (.splitMask 6 25
                              (.witness (mkRat 1 15) (mkRat 1 14) 3)
                              (.witness (mkRat 1 14) (mkRat 3 40) 3)))))
                      (.splitMask 4 21
                        (.splitMask 7 28
                          (.witness (mkRat 11 30) (mkRat 13 35) 1)
                          (.splitMask 3 21
                            (.witness (mkRat 13 80) (mkRat 1 6) 2)
                            (.splitMask 6 19
                              (.witness (mkRat 1 10) (mkRat 1 9) 2)
                              (.witness (mkRat 8 35) (mkRat 7 30) 3))))
                        (.splitMask 2 13
                          (.splitMask 6 11
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.splitMask 2 12
                              (.witness (mkRat 3 10) (mkRat 14 45) 3)
                              (.witness (mkRat 13 90) (mkRat 3 20) 4)))
                          (.splitMask 6 19
                            (.witness (mkRat 3 10) (mkRat 14 45) 3)
                            (.witness (mkRat 13 90) (mkRat 3 20) 4)))))))
                (.splitMask 8 29
                  (.witness (mkRat 1 12) (mkRat 3 35) 1)
                  (.splitMask 5 19
                    (.witness (mkRat 3 40) (mkRat 7 90) 1)
                    (.splitMask 0 22
                      (.splitMask 4 21
                        (.witness (mkRat 11 30) (mkRat 13 35) 1)
                        (.splitMask 3 19
                          (.witness (mkRat 19 50) (mkRat 23 60) 1)
                          (.splitMask 2 13
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 11 45) (mkRat 1 4) 3))))
                      (.splitMask 3 21
                        (.witness (mkRat 13 80) (mkRat 1 6) 2)
                        (.splitMask 2 14
                          (.witness (mkRat 23 70) (mkRat 1 3) 4)
                          (.splitMask 4 22
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)
                            (.splitMask 6 25
                              (.witness (mkRat 4 45) (mkRat 1 10) 2)
                              (.witness (mkRat 1 10) (mkRat 1 9) 2)))))))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.splitMask 2 7
                    (.splitMask 5 25
                      (.witness (mkRat 1 20) (mkRat 1 18) 3)
                      (.splitMask 0 28
                        (.splitMask 2 3
                          (.witness (mkRat 11 80) (mkRat 7 50) 4)
                          (.splitMask 4 7
                            (.splitMask 8 25
                              (.witness (mkRat 3 10) (mkRat 14 45) 3)
                              (.splitMask 7 25
                                (.witness (mkRat 1 6) (mkRat 6 35) 4)
                                (.witness (mkRat 29 90) (mkRat 13 40) 3)))
                            (.splitMask 8 28
                              (.splitMask 0 12
                                (.witness (mkRat 1 10) (mkRat 1 9) 1)
                                (.witness (mkRat 17 50) (mkRat 12 35) 1))
                              (.splitMask 0 24
                                (.witness (mkRat 17 90) (mkRat 1 5) 2)
                                (.witness (mkRat 31 90) (mkRat 7 20) 1)))))
                        (.splitMask 4 19
                          (.splitMask 8 28
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)
                            (.splitMask 3 7
                              (.witness (mkRat 1 6) (mkRat 6 35) 3)
                              (.witness (mkRat 7 40) (mkRat 8 45) 3)))
                          (.splitMask 8 21
                            (.splitMask 2 5
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.splitMask 8 5
                                (.witness (mkRat 13 45) (mkRat 3 10) 3)
                                (.witness (mkRat 17 50) (mkRat 12 35) 1)))
                            (.splitMask 2 3
                              (.witness (mkRat 13 45) (mkRat 3 10) 3)
                              (.witness (mkRat 31 90) (mkRat 7 20) 1))))))
                    (.splitMask 0 28
                      (.splitMask 5 11
                        (.witness (mkRat 11 80) (mkRat 7 50) 4)
                        (.splitMask 4 7
                          (.splitMask 8 25
                            (.witness (mkRat 3 10) (mkRat 14 45) 3)
                            (.splitMask 7 13
                              (.witness (mkRat 29 90) (mkRat 13 40) 3)
                              (.splitMask 3 7
                                (.witness (mkRat 4 45) (mkRat 1 10) 2)
                                (.witness (mkRat 27 80) (mkRat 17 50) 3))))
                          (.splitMask 8 21
                            (.splitMask 0 24
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.splitMask 8 5
                                (.witness (mkRat 13 45) (mkRat 3 10) 3)
                                (.witness (mkRat 17 50) (mkRat 12 35) 1)))
                            (.splitMask 0 20
                              (.witness (mkRat 13 45) (mkRat 3 10) 3)
                              (.witness (mkRat 11 25) (mkRat 31 70) 2)))))
                      (.splitMask 4 22
                        (.splitMask 8 21
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)
                          (.splitMask 4 20
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.splitMask 5 25
                              (.witness (mkRat 11 25) (mkRat 31 70) 2)
                              (.witness (mkRat 27 80) (mkRat 17 50) 1))))
                        (.splitMask 8 13
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.splitMask 5 26
                            (.witness (mkRat 17 50) (mkRat 12 35) 1)
                            (.witness (mkRat 11 25) (mkRat 31 70) 2))))))
                  (.splitMask 2 7
                    (.splitMask 5 25
                      (.witness (mkRat 2 35) (mkRat 3 50) 3)
                      (.splitMask 0 14
                        (.splitMask 4 19
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.splitMask 3 21
                            (.splitMask 7 25
                              (.witness (mkRat 4 45) (mkRat 1 10) 3)
                              (.witness (mkRat 1 12) (mkRat 3 35) 3))
                            (.splitMask 7 21
                              (.witness (mkRat 1 20) (mkRat 1 18) 1)
                              (.witness (mkRat 3 20) (mkRat 7 45) 1))))
                        (.splitMask 3 19
                          (.witness (mkRat 3 7) (mkRat 13 30) 3)
                          (.witness (mkRat 19 45) (mkRat 17 40) 3))))
                    (.splitMask 0 26
                      (.splitMask 4 22
                        (.witness (mkRat 17 90) (mkRat 1 5) 2)
                        (.splitMask 0 18
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)))
                      (.splitMask 4 21
                        (.witness (mkRat 13 45) (mkRat 3 10) 3)
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)))))
                (.splitMask 8 27
                  (.splitMask 3 7
                    (.splitMask 5 19
                      (.witness (mkRat 1 15) (mkRat 1 14) 1)
                      (.splitMask 0 14
                        (.splitMask 2 13
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.witness (mkRat 31 90) (mkRat 7 20) 2))
                        (.splitMask 4 21
                          (.splitMask 8 26
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.splitMask 3 5
                              (.witness (mkRat 3 20) (mkRat 7 45) 2)
                              (.witness (mkRat 11 45) (mkRat 1 4) 4)))
                          (.splitMask 2 11
                            (.witness (mkRat 13 80) (mkRat 1 6) 4)
                            (.witness (mkRat 19 60) (mkRat 8 25) 3)))))
                    (.splitMask 0 26
                      (.splitMask 5 19
                        (.witness (mkRat 7 50) (mkRat 1 7) 2)
                        (.splitMask 8 11
                          (.witness (mkRat 3 20) (mkRat 7 45) 2)
                          (.splitMask 0 18
                            (.witness (mkRat 8 35) (mkRat 7 30) 3)
                            (.splitMask 4 19
                              (.witness (mkRat 13 45) (mkRat 3 10) 4)
                              (.witness (mkRat 11 45) (mkRat 1 4) 4)))))
                      (.splitMask 4 22
                        (.splitMask 5 19
                          (.witness (mkRat 17 90) (mkRat 1 5) 3)
                          (.splitMask 8 26
                            (.witness (mkRat 8 35) (mkRat 7 30) 3)
                            (.witness (mkRat 5 12) (mkRat 21 50) 1)))
                        (.splitMask 8 25
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.splitMask 5 11
                            (.witness (mkRat 13 45) (mkRat 3 10) 4)
                            (.witness (mkRat 8 35) (mkRat 7 30) 3))))))
                  (.splitMask 3 7
                    (.splitMask 4 7
                      (.splitMask 5 19
                        (.witness (mkRat 1 20) (mkRat 1 18) 1)
                        (.splitMask 2 11
                          (.witness (mkRat 4 45) (mkRat 1 10) 2)
                          (.splitMask 4 5
                            (.witness (mkRat 1 15) (mkRat 1 14) 3)
                            (.splitMask 0 22
                              (.witness (mkRat 3 10) (mkRat 14 45) 1)
                              (.witness (mkRat 1 6) (mkRat 6 35) 4)))))
                      (.splitMask 0 26
                        (.splitMask 5 25
                          (.witness (mkRat 1 10) (mkRat 1 9) 2)
                          (.witness (mkRat 7 60) (mkRat 3 25) 2))
                        (.splitMask 2 13
                          (.witness (mkRat 13 90) (mkRat 3 20) 3)
                          (.witness (mkRat 11 30) (mkRat 13 35) 2))))
                    (.splitMask 0 26
                      (.splitMask 5 19
                        (.witness (mkRat 13 90) (mkRat 3 20) 2)
                        (.witness (mkRat 3 20) (mkRat 7 45) 2))
                      (.splitMask 4 21
                        (.witness (mkRat 11 45) (mkRat 1 4) 4)
                        (.witness (mkRat 3 7) (mkRat 13 30) 1)))))))
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 29
                  (.witness (mkRat 2 25) (mkRat 1 12) 1)
                  (.witness (mkRat 3 40) (mkRat 7 90) 1))
                (.splitMask 8 29
                  (.splitMask 2 7
                    (.splitMask 6 25
                      (.witness (mkRat 1 20) (mkRat 1 18) 3)
                      (.splitMask 0 28
                        (.splitMask 2 3
                          (.witness (mkRat 9 70) (mkRat 2 15) 4)
                          (.splitMask 0 24
                            (.witness (mkRat 7 40) (mkRat 8 45) 2)
                            (.splitMask 3 7
                              (.splitMask 8 25
                                (.witness (mkRat 13 45) (mkRat 3 10) 1)
                                (.witness (mkRat 17 50) (mkRat 12 35) 2))
                              (.splitMask 4 21
                                (.witness (mkRat 1 4) (mkRat 23 90) 4)
                                (.witness (mkRat 11 30) (mkRat 13 35) 3)))))
                        (.splitMask 2 5
                          (.witness (mkRat 7 40) (mkRat 8 45) 2)
                          (.splitMask 3 22
                            (.witness (mkRat 9 35) (mkRat 13 50) 3)
                            (.splitMask 4 7
                              (.witness (mkRat 13 45) (mkRat 3 10) 2)
                              (.witness (mkRat 3 10) (mkRat 14 45) 1))))))
                    (.splitMask 0 26
                      (.witness (mkRat 7 40) (mkRat 8 45) 2)
                      (.splitMask 6 26
                        (.witness (mkRat 9 70) (mkRat 2 15) 4)
                        (.witness (mkRat 1 8) (mkRat 9 70) 4))))
                  (.splitMask 0 14
                    (.splitMask 4 19
                      (.witness (mkRat 4 9) (mkRat 9 20) 2)
                      (.splitMask 0 6
                        (.witness (mkRat 11 30) (mkRat 13 35) 1)
                        (.splitMask 3 21
                          (.witness (mkRat 13 80) (mkRat 1 6) 2)
                          (.splitMask 6 19
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.witness (mkRat 9 35) (mkRat 13 50) 4)))))
                    (.splitMask 4 21
                      (.witness (mkRat 11 30) (mkRat 13 35) 1)
                      (.splitMask 3 21
                        (.witness (mkRat 13 80) (mkRat 1 6) 2)
                        (.witness (mkRat 19 50) (mkRat 23 60) 1))))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.splitMask 2 7
                    (.witness (mkRat 1 20) (mkRat 1 18) 3)
                    (.splitMask 0 28
                      (.witness (mkRat 11 80) (mkRat 7 50) 4)
                      (.splitMask 4 21
                        (.splitMask 8 13
                          (.witness (mkRat 31 90) (mkRat 7 20) 1)
                          (.witness (mkRat 17 50) (mkRat 12 35) 1))
                        (.splitMask 3 19
                          (.witness (mkRat 1 15) (mkRat 1 14) 2)
                          (.witness (mkRat 13 80) (mkRat 1 6) 3)))))
                  (.splitMask 2 7
                    (.witness (mkRat 2 35) (mkRat 3 50) 3)
                    (.splitMask 0 28
                      (.splitMask 4 7
                        (.witness (mkRat 13 90) (mkRat 3 20) 4)
                        (.splitMask 0 20
                          (.witness (mkRat 31 90) (mkRat 7 20) 1)
                          (.witness (mkRat 11 25) (mkRat 31 70) 2)))
                      (.splitMask 4 21
                        (.witness (mkRat 31 90) (mkRat 7 20) 1)
                        (.witness (mkRat 11 25) (mkRat 31 70) 2)))))
                (.splitMask 8 27
                  (.splitMask 3 7
                    (.witness (mkRat 1 15) (mkRat 1 14) 1)
                    (.splitMask 0 26
                      (.witness (mkRat 7 50) (mkRat 1 7) 2)
                      (.splitMask 4 22
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.witness (mkRat 9 35) (mkRat 13 50) 4))))
                  (.splitMask 3 7
                    (.splitMask 4 7
                      (.witness (mkRat 1 20) (mkRat 1 18) 1)
                      (.splitMask 0 26
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.witness (mkRat 13 30) (mkRat 7 16) 2)))
                    (.splitMask 0 26
                      (.witness (mkRat 13 90) (mkRat 3 20) 2)
                      (.witness (mkRat 8 35) (mkRat 7 30) 3)))))))
          (.splitMask 5 23
            (.splitMask 6 23
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 3 7
                    (.witness (mkRat 1 20) (mkRat 1 18) 1)
                    (.splitMask 2 13
                      (.splitMask 5 19
                        (.witness (mkRat 1 14) (mkRat 3 40) 4)
                        (.splitMask 8 7
                          (.witness (mkRat 1 12) (mkRat 3 35) 4)
                          (.splitMask 0 26
                            (.splitMask 6 21
                              (.witness (mkRat 8 35) (mkRat 7 30) 2)
                              (.splitMask 7 22
                                (.witness (mkRat 9 70) (mkRat 2 15) 2)
                                (.witness (mkRat 9 50) (mkRat 11 60) 2)))
                            (.splitMask 6 22
                              (.witness (mkRat 29 70) (mkRat 5 12) 1)
                              (.splitMask 7 19
                                (.witness (mkRat 1 10) (mkRat 1 9) 3)
                                (.witness (mkRat 17 90) (mkRat 1 5) 3))))))
                      (.splitMask 0 14
                        (.splitMask 6 19
                          (.splitMask 7 7
                            (.witness (mkRat 3 10) (mkRat 14 45) 2)
                            (.witness (mkRat 11 35) (mkRat 19 60) 2))
                          (.splitMask 5 22
                            (.witness (mkRat 13 80) (mkRat 1 6) 1)
                            (.splitMask 7 7
                              (.witness (mkRat 13 90) (mkRat 3 20) 1)
                              (.splitMask 8 19
                                (.witness (mkRat 4 45) (mkRat 1 10) 3)
                                (.witness (mkRat 1 10) (mkRat 1 9) 1)))))
                        (.splitMask 6 21
                          (.splitMask 7 19
                            (.witness (mkRat 7 20) (mkRat 16 45) 3)
                            (.splitMask 8 19
                              (.witness (mkRat 17 90) (mkRat 1 5) 3)
                              (.witness (mkRat 11 60) (mkRat 13 70) 3)))
                          (.splitMask 7 22
                            (.witness (mkRat 29 80) (mkRat 11 30) 3)
                            (.witness (mkRat 7 25) (mkRat 17 60) 4))))))
                  (.splitMask 3 7
                    (.witness (mkRat 2 35) (mkRat 3 50) 1)
                    (.splitMask 2 13
                      (.witness (mkRat 1 12) (mkRat 3 35) 4)
                      (.splitMask 0 26
                        (.splitMask 7 22
                          (.witness (mkRat 1 8) (mkRat 9 70) 2)
                          (.splitMask 6 22
                            (.witness (mkRat 13 45) (mkRat 3 10) 2)
                            (.splitMask 5 7
                              (.witness (mkRat 4 45) (mkRat 1 10) 3)
                              (.witness (mkRat 31 90) (mkRat 7 20) 4))))
                        (.splitMask 7 21
                          (.witness (mkRat 11 60) (mkRat 13 70) 3)
                          (.splitMask 5 7
                            (.witness (mkRat 17 90) (mkRat 1 5) 1)
                            (.witness (mkRat 8 35) (mkRat 7 30) 4)))))))
                (.splitMask 8 15
                  (.splitMask 2 13
                    (.splitMask 3 19
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.splitMask 0 14
                        (.splitMask 6 21
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.witness (mkRat 7 30) (mkRat 19 80) 1))
                        (.splitMask 5 22
                          (.witness (mkRat 1 6) (mkRat 6 35) 3)
                          (.splitMask 2 12
                            (.witness (mkRat 7 20) (mkRat 16 45) 1)
                            (.witness (mkRat 4 15) (mkRat 19 70) 2)))))
                    (.splitMask 0 22
                      (.splitMask 5 22
                        (.witness (mkRat 31 90) (mkRat 7 20) 1)
                        (.witness (mkRat 7 20) (mkRat 16 45) 1))
                      (.splitMask 5 19
                        (.splitMask 8 11
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)
                          (.splitMask 6 21
                            (.witness (mkRat 1 10) (mkRat 1 9) 1)
                            (.splitMask 3 19
                              (.witness (mkRat 13 45) (mkRat 3 10) 2)
                              (.witness (mkRat 11 45) (mkRat 1 4) 4))))
                        (.splitMask 6 21
                          (.witness (mkRat 1 15) (mkRat 1 14) 3)
                          (.witness (mkRat 1 14) (mkRat 3 40) 3)))))
                  (.splitMask 0 26
                    (.splitMask 3 21
                      (.witness (mkRat 1 8) (mkRat 9 70) 2)
                      (.witness (mkRat 7 60) (mkRat 3 25) 2))
                    (.splitMask 3 19
                      (.splitMask 6 21
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.witness (mkRat 3 14) (mkRat 13 60) 3))
                      (.splitMask 6 7
                        (.witness (mkRat 1 4) (mkRat 23 90) 4)
                        (.witness (mkRat 19 70) (mkRat 11 40) 4))))))
              (.splitMask 7 15
                (.splitMask 8 27
                  (.splitMask 0 22
                    (.splitMask 3 19
                      (.witness (mkRat 17 90) (mkRat 1 5) 3)
                      (.splitMask 7 14
                        (.splitMask 0 18
                          (.witness (mkRat 9 70) (mkRat 2 15) 2)
                          (.witness (mkRat 9 35) (mkRat 13 50) 4))
                        (.splitMask 0 20
                          (.witness (mkRat 4 15) (mkRat 19 70) 4)
                          (.witness (mkRat 11 80) (mkRat 7 50) 2))))
                    (.splitMask 3 21
                      (.splitMask 7 14
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)
                        (.witness (mkRat 11 40) (mkRat 5 18) 4))
                      (.splitMask 7 13
                        (.witness (mkRat 4 15) (mkRat 19 70) 4)
                        (.witness (mkRat 9 35) (mkRat 13 50) 4))))
                  (.splitMask 2 7
                    (.splitMask 5 21
                      (.witness (mkRat 1 15) (mkRat 1 14) 3)
                      (.splitMask 0 14
                        (.splitMask 7 13
                          (.witness (mkRat 1 10) (mkRat 1 9) 1)
                          (.witness (mkRat 4 35) (mkRat 7 60) 1))
                        (.splitMask 3 19
                          (.witness (mkRat 13 45) (mkRat 3 10) 2)
                          (.splitMask 7 11
                            (.witness (mkRat 13 45) (mkRat 3 10) 4)
                            (.witness (mkRat 11 45) (mkRat 1 4) 4)))))
                    (.splitMask 0 14
                      (.splitMask 3 19
                        (.witness (mkRat 3 10) (mkRat 14 45) 2)
                        (.splitMask 7 14
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.witness (mkRat 8 35) (mkRat 7 30) 1)))
                      (.splitMask 5 22
                        (.witness (mkRat 9 50) (mkRat 11 60) 2)
                        (.witness (mkRat 11 60) (mkRat 13 70) 2)))))
                (.splitMask 8 29
                  (.splitMask 0 28
                    (.splitMask 3 22
                      (.witness (mkRat 1 4) (mkRat 23 90) 4)
                      (.splitMask 2 7
                        (.witness (mkRat 11 30) (mkRat 13 35) 3)
                        (.splitMask 8 21
                          (.witness (mkRat 7 20) (mkRat 16 45) 3)
                          (.witness (mkRat 11 40) (mkRat 5 18) 4))))
                    (.splitMask 3 19
                      (.witness (mkRat 29 70) (mkRat 5 12) 1)
                      (.splitMask 8 25
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)
                        (.splitMask 2 13
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.witness (mkRat 4 9) (mkRat 9 20) 4)))))
                  (.splitMask 0 14
                    (.splitMask 5 21
                      (.witness (mkRat 4 9) (mkRat 9 20) 2)
                      (.splitMask 2 7
                        (.witness (mkRat 1 10) (mkRat 1 9) 1)
                        (.splitMask 0 10
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)
                          (.witness (mkRat 13 45) (mkRat 3 10) 3))))
                    (.splitMask 3 21
                      (.witness (mkRat 9 70) (mkRat 2 15) 2)
                      (.witness (mkRat 4 15) (mkRat 19 70) 4))))))
            (.splitMask 6 27
              (.splitMask 7 29
                (.splitMask 8 30
                  (.splitMask 0 14
                    (.witness (mkRat 4 9) (mkRat 9 20) 2)
                    (.splitMask 7 28
                      (.splitMask 8 22
                        (.witness (mkRat 11 30) (mkRat 13 35) 1)
                        (.splitMask 2 14
                          (.witness (mkRat 29 80) (mkRat 11 30) 1)
                          (.splitMask 6 26
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.witness (mkRat 19 50) (mkRat 23 60) 4))))
                      (.splitMask 3 7
                        (.splitMask 6 19
                          (.witness (mkRat 1 10) (mkRat 1 9) 2)
                          (.splitMask 2 14
                            (.witness (mkRat 13 40) (mkRat 23 70) 1)
                            (.witness (mkRat 13 60) (mkRat 11 50) 2)))
                        (.splitMask 2 13
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 17 50) (mkRat 12 35) 4)))))
                  (.splitMask 0 22
                    (.splitMask 7 28
                      (.witness (mkRat 11 30) (mkRat 13 35) 1)
                      (.splitMask 2 14
                        (.witness (mkRat 5 14) (mkRat 9 25) 1)
                        (.splitMask 6 26
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.witness (mkRat 1 15) (mkRat 1 14) 3))))
                    (.splitMask 2 13
                      (.splitMask 6 11
                        (.witness (mkRat 17 90) (mkRat 1 5) 2)
                        (.splitMask 2 12
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)
                          (.witness (mkRat 13 90) (mkRat 3 20) 4)))
                      (.splitMask 6 19
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.witness (mkRat 13 90) (mkRat 3 20) 4)))))
                (.splitMask 8 23
                  (.splitMask 0 22
                    (.witness (mkRat 11 30) (mkRat 13 35) 1)
                    (.splitMask 3 21
                      (.splitMask 6 26
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.splitMask 2 14
                          (.witness (mkRat 31 90) (mkRat 7 20) 3)
                          (.witness (mkRat 1 15) (mkRat 1 14) 4)))
                      (.splitMask 2 11
                        (.splitMask 6 25
                          (.witness (mkRat 4 45) (mkRat 1 10) 2)
                          (.witness (mkRat 3 7) (mkRat 13 30) 2))
                        (.splitMask 8 7
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 31 90) (mkRat 7 20) 4)))))
                  (.splitMask 2 13
                    (.splitMask 3 21
                      (.witness (mkRat 1 20) (mkRat 1 18) 4)
                      (.splitMask 6 19
                        (.witness (mkRat 2 25) (mkRat 1 12) 4)
                        (.splitMask 2 9
                          (.witness (mkRat 1 20) (mkRat 1 18) 2)
                          (.witness (mkRat 1 15) (mkRat 1 14) 3))))
                    (.splitMask 6 25
                      (.witness (mkRat 1 15) (mkRat 1 14) 3)
                      (.witness (mkRat 1 14) (mkRat 3 40) 3)))))
              (.splitMask 7 15
                (.splitMask 8 15
                  (.splitMask 2 7
                    (.witness (mkRat 1 15) (mkRat 1 14) 3)
                    (.splitMask 3 19
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.splitMask 7 7
                        (.splitMask 8 7
                          (.witness (mkRat 4 45) (mkRat 1 10) 2)
                          (.splitMask 0 26
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                        (.splitMask 0 22
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.witness (mkRat 1 4) (mkRat 23 90) 1)))))
                  (.splitMask 0 14
                    (.witness (mkRat 13 30) (mkRat 7 16) 2)
                    (.splitMask 3 22
                      (.witness (mkRat 7 30) (mkRat 19 80) 4)
                      (.splitMask 7 7
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)))))
                (.splitMask 8 30
                  (.splitMask 0 14
                    (.witness (mkRat 11 25) (mkRat 31 70) 2)
                    (.splitMask 3 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 2)
                      (.witness (mkRat 13 60) (mkRat 11 50) 3)))
                  (.splitMask 2 7
                    (.witness (mkRat 3 50) (mkRat 1 16) 3)
                    (.splitMask 3 7
                      (.witness (mkRat 4 45) (mkRat 1 10) 2)
                      (.witness (mkRat 1 15) (mkRat 1 14) 2))))))))
        (.splitMask 4 15
          (.splitMask 5 23
            (.splitMask 6 23
              (.splitMask 7 23
                (.splitMask 8 23
                  (.witness (mkRat 1 20) (mkRat 1 18) 1)
                  (.witness (mkRat 2 35) (mkRat 3 50) 1))
                (.splitMask 8 27
                  (.splitMask 4 7
                    (.witness (mkRat 1 15) (mkRat 1 14) 1)
                    (.splitMask 0 26
                      (.witness (mkRat 1 8) (mkRat 9 70) 2)
                      (.splitMask 6 21
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.witness (mkRat 4 15) (mkRat 19 70) 4))))
                  (.splitMask 2 13
                    (.splitMask 4 11
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.splitMask 0 26
                        (.witness (mkRat 7 60) (mkRat 3 25) 2)
                        (.witness (mkRat 11 60) (mkRat 13 70) 3)))
                    (.splitMask 0 26
                      (.splitMask 6 22
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.splitMask 5 22
                          (.witness (mkRat 31 90) (mkRat 7 20) 4)
                          (.witness (mkRat 7 20) (mkRat 16 45) 4)))
                      (.splitMask 6 19
                        (.witness (mkRat 8 35) (mkRat 7 30) 1)
                        (.splitMask 4 7
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 1 4) (mkRat 23 90) 4)))))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 4 7
                    (.witness (mkRat 1 14) (mkRat 3 40) 1)
                    (.splitMask 0 26
                      (.witness (mkRat 11 80) (mkRat 7 50) 2)
                      (.splitMask 7 11
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.witness (mkRat 4 15) (mkRat 19 70) 4))))
                  (.splitMask 0 26
                    (.splitMask 4 7
                      (.witness (mkRat 13 90) (mkRat 3 20) 2)
                      (.splitMask 2 13
                        (.witness (mkRat 3 7) (mkRat 13 30) 4)
                        (.witness (mkRat 13 30) (mkRat 7 16) 4)))
                    (.splitMask 4 14
                      (.witness (mkRat 3 14) (mkRat 13 60) 3)
                      (.splitMask 5 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.witness (mkRat 8 35) (mkRat 7 30) 3)))))
                (.splitMask 8 23
                  (.splitMask 2 11
                    (.splitMask 5 21
                      (.witness (mkRat 4 45) (mkRat 1 10) 2)
                      (.witness (mkRat 2 25) (mkRat 1 12) 2))
                    (.splitMask 0 26
                      (.splitMask 8 21
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.splitMask 0 10
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.splitMask 4 14
                            (.witness (mkRat 17 90) (mkRat 1 5) 3)
                            (.witness (mkRat 9 70) (mkRat 2 15) 2))))
                      (.splitMask 4 13
                        (.witness (mkRat 3 10) (mkRat 14 45) 2)
                        (.witness (mkRat 29 80) (mkRat 11 30) 3))))
                  (.splitMask 0 22
                    (.splitMask 4 14
                      (.witness (mkRat 17 90) (mkRat 1 5) 3)
                      (.splitMask 0 20
                        (.witness (mkRat 1 4) (mkRat 23 90) 4)
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)))
                    (.splitMask 2 7
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.witness (mkRat 11 45) (mkRat 1 4) 1))))))
            (.splitMask 6 29
              (.splitMask 7 23
                (.splitMask 8 23
                  (.splitMask 2 11
                    (.witness (mkRat 4 45) (mkRat 1 10) 2)
                    (.splitMask 4 11
                      (.splitMask 6 25
                        (.witness (mkRat 1 15) (mkRat 1 14) 4)
                        (.witness (mkRat 1 14) (mkRat 3 40) 4))
                      (.splitMask 0 14
                        (.splitMask 7 7
                          (.witness (mkRat 4 15) (mkRat 19 70) 1)
                          (.witness (mkRat 9 35) (mkRat 13 50) 1))
                        (.splitMask 8 22
                          (.witness (mkRat 13 40) (mkRat 23 70) 4)
                          (.witness (mkRat 19 60) (mkRat 8 25) 4)))))
                  (.splitMask 0 22
                    (.splitMask 6 28
                      (.witness (mkRat 3 7) (mkRat 13 30) 1)
                      (.splitMask 4 13
                        (.splitMask 0 18
                          (.witness (mkRat 1 10) (mkRat 1 9) 2)
                          (.splitMask 7 22
                            (.witness (mkRat 11 45) (mkRat 1 4) 4)
                            (.witness (mkRat 7 30) (mkRat 19 80) 4)))
                        (.splitMask 2 14
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.witness (mkRat 2 25) (mkRat 1 12) 4))))
                    (.splitMask 4 13
                      (.splitMask 6 21
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.splitMask 7 22
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.splitMask 2 7
                            (.witness (mkRat 4 45) (mkRat 1 10) 3)
                            (.witness (mkRat 1 20) (mkRat 1 18) 4))))
                      (.splitMask 2 13
                        (.witness (mkRat 8 35) (mkRat 7 30) 2)
                        (.witness (mkRat 7 30) (mkRat 19 80) 2)))))
                (.splitMask 8 29
                  (.splitMask 2 11
                    (.witness (mkRat 1 14) (mkRat 3 40) 2)
                    (.splitMask 0 14
                      (.splitMask 8 13
                        (.witness (mkRat 1 4) (mkRat 23 90) 1)
                        (.witness (mkRat 9 35) (mkRat 13 50) 1))
                      (.splitMask 6 25
                        (.witness (mkRat 31 90) (mkRat 7 20) 4)
                        (.witness (mkRat 29 80) (mkRat 11 30) 4))))
                  (.splitMask 2 11
                    (.witness (mkRat 2 25) (mkRat 1 12) 2)
                    (.splitMask 0 14
                      (.witness (mkRat 1 4) (mkRat 23 90) 1)
                      (.witness (mkRat 23 70) (mkRat 1 3) 3)))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.splitMask 2 11
                    (.witness (mkRat 1 15) (mkRat 1 14) 2)
                    (.splitMask 0 26
                      (.splitMask 7 13
                        (.witness (mkRat 31 90) (mkRat 7 20) 4)
                        (.witness (mkRat 29 80) (mkRat 11 30) 4))
                      (.splitMask 7 21
                        (.witness (mkRat 3 7) (mkRat 13 30) 1)
                        (.splitMask 8 28
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 9 70) (mkRat 2 15) 3)))))
                  (.splitMask 0 22
                    (.splitMask 4 11
                      (.witness (mkRat 1 6) (mkRat 6 35) 3)
                      (.witness (mkRat 9 50) (mkRat 11 60) 3))
                    (.splitMask 4 11
                      (.witness (mkRat 17 60) (mkRat 2 7) 4)
                      (.splitMask 7 21
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.witness (mkRat 3 20) (mkRat 7 45) 2)))))
                (.splitMask 8 29
                  (.splitMask 0 22
                    (.witness (mkRat 3 7) (mkRat 13 30) 1)
                    (.splitMask 4 13
                      (.witness (mkRat 11 45) (mkRat 1 4) 4)
                      (.splitMask 2 11
                        (.witness (mkRat 17 90) (mkRat 1 5) 1)
                        (.witness (mkRat 31 90) (mkRat 7 20) 4))))
                  (.splitMask 2 7
                    (.splitMask 4 13
                      (.witness (mkRat 4 45) (mkRat 1 10) 3)
                      (.splitMask 0 28
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 3 20) (mkRat 7 45) 2)))
                    (.splitMask 0 22
                      (.witness (mkRat 1 10) (mkRat 1 9) 3)
                      (.witness (mkRat 11 30) (mkRat 13 35) 4)))))))
          (.splitMask 5 23
            (.splitMask 6 23
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 15) (mkRat 1 14) 1)
                  (.splitMask 2 13
                    (.splitMask 7 11
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.witness (mkRat 1 12) (mkRat 3 35) 4))
                    (.splitMask 0 14
                      (.splitMask 5 7
                        (.witness (mkRat 17 90) (mkRat 1 5) 1)
                        (.splitMask 7 19
                          (.splitMask 0 10
                            (.witness (mkRat 1 10) (mkRat 1 9) 2)
                            (.splitMask 6 19
                              (.witness (mkRat 17 90) (mkRat 1 5) 4)
                              (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                          (.splitMask 6 19
                            (.witness (mkRat 3 10) (mkRat 14 45) 2)
                            (.witness (mkRat 13 90) (mkRat 3 20) 1))))
                      (.splitMask 6 22
                        (.witness (mkRat 13 90) (mkRat 3 20) 2)
                        (.witness (mkRat 7 20) (mkRat 16 45) 3)))))
                (.splitMask 8 27
                  (.witness (mkRat 3 50) (mkRat 1 16) 1)
                  (.splitMask 2 13
                    (.witness (mkRat 4 45) (mkRat 1 10) 4)
                    (.splitMask 0 26
                      (.witness (mkRat 7 60) (mkRat 3 25) 2)
                      (.witness (mkRat 11 60) (mkRat 13 70) 3)))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 14) (mkRat 3 40) 1)
                  (.splitMask 0 26
                    (.witness (mkRat 13 90) (mkRat 3 20) 2)
                    (.witness (mkRat 3 14) (mkRat 13 60) 3)))
                (.splitMask 8 27
                  (.splitMask 0 22
                    (.witness (mkRat 17 90) (mkRat 1 5) 3)
                    (.witness (mkRat 9 70) (mkRat 2 15) 2))
                  (.splitMask 0 28
                    (.witness (mkRat 1 4) (mkRat 23 90) 4)
                    (.witness (mkRat 23 60) (mkRat 27 70) 1)))))
            (.splitMask 6 15
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 2 7
                    (.witness (mkRat 4 45) (mkRat 1 10) 3)
                    (.splitMask 6 11
                      (.witness (mkRat 1 20) (mkRat 1 18) 4)
                      (.splitMask 0 14
                        (.splitMask 8 25
                          (.witness (mkRat 17 90) (mkRat 1 5) 1)
                          (.splitMask 7 19
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)
                            (.witness (mkRat 1 20) (mkRat 1 18) 2)))
                        (.splitMask 8 19
                          (.witness (mkRat 13 45) (mkRat 3 10) 4)
                          (.witness (mkRat 3 10) (mkRat 14 45) 4)))))
                  (.splitMask 0 22
                    (.witness (mkRat 8 35) (mkRat 7 30) 3)
                    (.splitMask 6 14
                      (.witness (mkRat 13 45) (mkRat 3 10) 4)
                      (.witness (mkRat 11 70) (mkRat 4 25) 2))))
                (.splitMask 8 15
                  (.splitMask 2 11
                    (.witness (mkRat 1 20) (mkRat 1 18) 2)
                    (.witness (mkRat 3 40) (mkRat 7 90) 3))
                  (.splitMask 0 28
                    (.witness (mkRat 11 45) (mkRat 1 4) 4)
                    (.splitMask 6 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 2)
                      (.witness (mkRat 19 50) (mkRat 23 60) 1)))))
              (.splitMask 7 23
                (.splitMask 8 30
                  (.splitMask 0 26
                    (.witness (mkRat 1 10) (mkRat 1 9) 2)
                    (.splitMask 8 28
                      (.witness (mkRat 5 12) (mkRat 21 50) 1)
                      (.splitMask 2 7
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 13 45) (mkRat 3 10) 1))))
                  (.splitMask 2 13
                    (.witness (mkRat 1 15) (mkRat 1 14) 4)
                    (.splitMask 0 28
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.witness (mkRat 4 15) (mkRat 19 70) 3))))
                (.splitMask 8 23
                  (.splitMask 0 28
                    (.witness (mkRat 13 45) (mkRat 3 10) 4)
                    (.witness (mkRat 19 50) (mkRat 23 60) 1))
                  (.splitMask 2 13
                    (.witness (mkRat 1 20) (mkRat 1 18) 4)
                    (.splitMask 0 14
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)))))))))
      (.splitMask 3 15
        (.splitMask 4 15
          (.splitMask 5 29
            (.splitMask 6 29
              (.splitMask 7 23
                (.splitMask 8 23
                  (.witness (mkRat 4 45) (mkRat 1 10) 2)
                  (.splitMask 5 13
                    (.splitMask 7 21
                      (.witness (mkRat 3 40) (mkRat 7 90) 2)
                      (.splitMask 3 7
                        (.splitMask 4 13
                          (.witness (mkRat 1 15) (mkRat 1 14) 3)
                          (.splitMask 0 14
                            (.witness (mkRat 7 60) (mkRat 3 25) 1)
                            (.witness (mkRat 13 60) (mkRat 11 50) 2)))
                        (.splitMask 6 13
                          (.witness (mkRat 3 50) (mkRat 1 16) 2)
                          (.splitMask 0 22
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 7 20) (mkRat 16 45) 4)))))
                    (.splitMask 0 26
                      (.splitMask 4 13
                        (.witness (mkRat 4 9) (mkRat 9 20) 4)
                        (.splitMask 3 11
                          (.witness (mkRat 13 40) (mkRat 23 70) 4)
                          (.witness (mkRat 19 60) (mkRat 8 25) 4)))
                      (.splitMask 4 7
                        (.witness (mkRat 5 14) (mkRat 9 25) 2)
                        (.splitMask 6 25
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 3 10) (mkRat 14 45) 1))))))
                (.splitMask 8 23
                  (.witness (mkRat 1 12) (mkRat 3 35) 2)
                  (.splitMask 5 13
                    (.witness (mkRat 3 40) (mkRat 7 90) 2)
                    (.splitMask 3 7
                      (.splitMask 4 7
                        (.witness (mkRat 1 20) (mkRat 1 18) 3)
                        (.witness (mkRat 1 15) (mkRat 1 14) 3))
                      (.splitMask 0 14
                        (.witness (mkRat 11 45) (mkRat 1 4) 1)
                        (.witness (mkRat 23 70) (mkRat 1 3) 3))))))
              (.splitMask 7 23
                (.splitMask 8 15
                  (.splitMask 0 28
                    (.splitMask 4 14
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.splitMask 8 11
                        (.splitMask 0 12
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.splitMask 8 9
                            (.witness (mkRat 3 10) (mkRat 14 45) 1)
                            (.splitMask 5 25
                              (.witness (mkRat 7 50) (mkRat 1 7) 3)
                              (.witness (mkRat 11 25) (mkRat 31 70) 4))))
                        (.splitMask 0 20
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.splitMask 5 28
                            (.witness (mkRat 17 50) (mkRat 12 35) 2)
                            (.witness (mkRat 11 25) (mkRat 31 70) 4)))))
                    (.splitMask 4 7
                      (.splitMask 8 11
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.splitMask 5 28
                            (.witness (mkRat 17 50) (mkRat 12 35) 2)
                            (.witness (mkRat 11 25) (mkRat 31 70) 4))))
                      (.splitMask 8 13
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.splitMask 5 25
                          (.witness (mkRat 7 50) (mkRat 1 7) 3)
                          (.witness (mkRat 11 25) (mkRat 31 70) 4)))))
                  (.splitMask 0 14
                    (.splitMask 4 7
                      (.witness (mkRat 13 45) (mkRat 3 10) 1)
                      (.splitMask 0 6
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.splitMask 5 21
                          (.witness (mkRat 11 25) (mkRat 31 70) 4)
                          (.witness (mkRat 27 80) (mkRat 17 50) 2))))
                    (.splitMask 4 11
                      (.witness (mkRat 3 10) (mkRat 14 45) 1)
                      (.splitMask 5 21
                        (.witness (mkRat 11 25) (mkRat 31 70) 4)
                        (.witness (mkRat 11 80) (mkRat 7 50) 3)))))
                (.splitMask 8 29
                  (.splitMask 0 26
                    (.splitMask 3 11
                      (.witness (mkRat 7 20) (mkRat 16 45) 4)
                      (.splitMask 8 13
                        (.witness (mkRat 4 15) (mkRat 19 70) 2)
                        (.witness (mkRat 3 8) (mkRat 17 45) 4)))
                    (.splitMask 4 11
                      (.witness (mkRat 11 35) (mkRat 19 60) 1)
                      (.witness (mkRat 23 60) (mkRat 27 70) 3)))
                  (.splitMask 0 22
                    (.splitMask 5 25
                      (.witness (mkRat 9 70) (mkRat 2 15) 3)
                      (.splitMask 3 13
                        (.witness (mkRat 1 10) (mkRat 1 9) 3)
                        (.splitMask 4 11
                          (.witness (mkRat 4 45) (mkRat 1 10) 4)
                          (.witness (mkRat 11 45) (mkRat 1 4) 3))))
                    (.splitMask 3 14
                      (.witness (mkRat 4 15) (mkRat 19 70) 2)
                      (.witness (mkRat 11 30) (mkRat 13 35) 4))))))
            (.splitMask 6 29
              (.splitMask 7 29
                (.splitMask 8 23
                  (.witness (mkRat 2 25) (mkRat 1 12) 2)
                  (.witness (mkRat 3 40) (mkRat 7 90) 2))
                (.splitMask 8 23
                  (.splitMask 0 28
                    (.witness (mkRat 7 40) (mkRat 8 45) 4)
                    (.splitMask 6 28
                      (.witness (mkRat 9 70) (mkRat 2 15) 3)
                      (.witness (mkRat 1 8) (mkRat 9 70) 3)))
                  (.splitMask 0 14
                    (.splitMask 3 14
                      (.witness (mkRat 11 45) (mkRat 1 4) 1)
                      (.splitMask 0 12
                        (.witness (mkRat 23 70) (mkRat 1 3) 3)
                        (.splitMask 6 25
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 13 45) (mkRat 3 10) 2))))
                    (.splitMask 4 13
                      (.witness (mkRat 4 9) (mkRat 9 20) 4)
                      (.splitMask 3 13
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)
                        (.witness (mkRat 8 35) (mkRat 7 30) 2))))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.splitMask 3 11
                    (.witness (mkRat 1 15) (mkRat 1 14) 2)
                    (.splitMask 0 28
                      (.witness (mkRat 7 50) (mkRat 1 7) 4)
                      (.splitMask 8 28
                        (.witness (mkRat 8 35) (mkRat 7 30) 1)
                        (.witness (mkRat 7 30) (mkRat 19 80) 1))))
                  (.splitMask 0 28
                    (.splitMask 3 7
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 0 12
                        (.witness (mkRat 8 35) (mkRat 7 30) 1)
                        (.splitMask 7 25
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 9 70) (mkRat 2 15) 3))))
                    (.splitMask 7 28
                      (.witness (mkRat 9 70) (mkRat 2 15) 3)
                      (.witness (mkRat 11 80) (mkRat 7 50) 3))))
                (.splitMask 8 23
                  (.splitMask 0 22
                    (.witness (mkRat 9 70) (mkRat 2 15) 3)
                    (.splitMask 4 7
                      (.witness (mkRat 11 40) (mkRat 5 18) 1)
                      (.splitMask 3 11
                        (.witness (mkRat 3 10) (mkRat 14 45) 2)
                        (.witness (mkRat 1 15) (mkRat 1 14) 4))))
                  (.splitMask 3 11
                    (.witness (mkRat 3 50) (mkRat 1 16) 2)
                    (.splitMask 4 13
                      (.witness (mkRat 4 45) (mkRat 1 10) 3)
                      (.splitMask 0 22
                        (.witness (mkRat 1 10) (mkRat 1 9) 3)
                        (.witness (mkRat 17 90) (mkRat 1 5) 1))))))))
          (.splitMask 5 15
            (.splitMask 6 15
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 3 13
                    (.witness (mkRat 4 45) (mkRat 1 10) 3)
                    (.splitMask 7 11
                      (.splitMask 8 11
                        (.witness (mkRat 1 20) (mkRat 1 18) 2)
                        (.witness (mkRat 2 35) (mkRat 3 50) 2))
                      (.splitMask 0 26
                        (.splitMask 6 7
                          (.witness (mkRat 11 45) (mkRat 1 4) 2)
                          (.witness (mkRat 7 30) (mkRat 19 80) 2))
                        (.splitMask 5 14
                          (.witness (mkRat 31 90) (mkRat 7 20) 2)
                          (.witness (mkRat 7 20) (mkRat 16 45) 2)))))
                  (.splitMask 3 11
                    (.splitMask 7 11
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.splitMask 0 28
                        (.witness (mkRat 7 60) (mkRat 3 25) 4)
                        (.splitMask 5 13
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.witness (mkRat 23 70) (mkRat 1 3) 2))))
                    (.splitMask 0 14
                      (.splitMask 6 7
                        (.witness (mkRat 17 90) (mkRat 1 5) 1)
                        (.splitMask 0 10
                          (.witness (mkRat 3 10) (mkRat 14 45) 4)
                          (.splitMask 7 26
                            (.witness (mkRat 1 4) (mkRat 23 90) 3)
                            (.witness (mkRat 4 15) (mkRat 19 70) 3))))
                      (.splitMask 6 13
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)
                        (.splitMask 7 26
                          (.witness (mkRat 1 4) (mkRat 23 90) 3)
                          (.witness (mkRat 7 20) (mkRat 16 45) 1))))))
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.witness (mkRat 1 20) (mkRat 1 18) 2)
                    (.splitMask 5 13
                      (.witness (mkRat 1 14) (mkRat 3 40) 3)
                      (.splitMask 8 11
                        (.witness (mkRat 1 12) (mkRat 3 35) 3)
                        (.splitMask 0 26
                          (.witness (mkRat 17 90) (mkRat 1 5) 2)
                          (.witness (mkRat 23 70) (mkRat 1 3) 2)))))
                  (.splitMask 3 11
                    (.witness (mkRat 2 35) (mkRat 3 50) 2)
                    (.witness (mkRat 1 12) (mkRat 3 35) 3))))
              (.splitMask 7 29
                (.splitMask 8 27
                  (.splitMask 0 28
                    (.witness (mkRat 5 12) (mkRat 21 50) 3)
                    (.splitMask 5 13
                      (.splitMask 7 21
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 17 60) (mkRat 2 7) 1))
                      (.splitMask 8 25
                        (.witness (mkRat 13 80) (mkRat 1 6) 3)
                        (.witness (mkRat 13 40) (mkRat 23 70) 2))))
                  (.splitMask 3 7
                    (.splitMask 5 13
                      (.witness (mkRat 1 20) (mkRat 1 18) 3)
                      (.splitMask 0 14
                        (.witness (mkRat 1 10) (mkRat 1 9) 1)
                        (.witness (mkRat 13 45) (mkRat 3 10) 3)))
                    (.splitMask 0 28
                      (.witness (mkRat 13 30) (mkRat 7 16) 3)
                      (.witness (mkRat 3 14) (mkRat 13 60) 1))))
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.splitMask 5 7
                      (.witness (mkRat 4 45) (mkRat 1 10) 4)
                      (.witness (mkRat 2 25) (mkRat 1 12) 4))
                    (.splitMask 0 26
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)
                      (.witness (mkRat 29 80) (mkRat 11 30) 1)))
                  (.splitMask 0 14
                    (.splitMask 3 13
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.splitMask 5 13
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 3 10) (mkRat 14 45) 2)))
                    (.splitMask 5 11
                      (.witness (mkRat 13 90) (mkRat 3 20) 3)
                      (.witness (mkRat 3 20) (mkRat 7 45) 3))))))
            (.splitMask 6 23
              (.splitMask 7 15
                (.splitMask 8 15
                  (.splitMask 3 11
                    (.witness (mkRat 4 45) (mkRat 1 10) 4)
                    (.splitMask 6 21
                      (.witness (mkRat 1 15) (mkRat 1 14) 3)
                      (.witness (mkRat 1 14) (mkRat 3 40) 3)))
                  (.splitMask 0 28
                    (.witness (mkRat 13 60) (mkRat 11 50) 4)
                    (.splitMask 7 13
                      (.witness (mkRat 13 80) (mkRat 1 6) 3)
                      (.witness (mkRat 11 70) (mkRat 4 25) 3))))
                (.splitMask 8 29
                  (.splitMask 0 22
                    (.witness (mkRat 13 80) (mkRat 1 6) 3)
                    (.splitMask 6 7
                      (.witness (mkRat 19 50) (mkRat 23 60) 3)
                      (.splitMask 8 13
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 13 45) (mkRat 3 10) 1))))
                  (.splitMask 3 13
                    (.witness (mkRat 1 14) (mkRat 3 40) 4)
                    (.witness (mkRat 2 25) (mkRat 1 12) 4))))
              (.splitMask 7 23
                (.splitMask 8 15
                  (.splitMask 0 28
                    (.witness (mkRat 17 90) (mkRat 1 5) 4)
                    (.splitMask 8 11
                      (.witness (mkRat 13 45) (mkRat 3 10) 1)
                      (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                  (.splitMask 0 14
                    (.witness (mkRat 13 45) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                (.splitMask 8 29
                  (.splitMask 3 7
                    (.witness (mkRat 1 20) (mkRat 1 18) 3)
                    (.splitMask 8 25
                      (.witness (mkRat 1 20) (mkRat 1 18) 4)
                      (.witness (mkRat 2 35) (mkRat 3 50) 4)))
                  (.splitMask 3 13
                    (.witness (mkRat 1 20) (mkRat 1 18) 4)
                    (.witness (mkRat 1 15) (mkRat 1 14) 3)))))))
        (.splitMask 4 29
          (.splitMask 5 15
            (.splitMask 6 15
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 4 45) (mkRat 1 10) 3)
                  (.splitMask 4 25
                    (.splitMask 7 11
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.splitMask 4 9
                        (.witness (mkRat 1 15) (mkRat 1 14) 2)
                        (.splitMask 0 28
                          (.witness (mkRat 1 8) (mkRat 9 70) 4)
                          (.splitMask 6 7
                            (.witness (mkRat 17 90) (mkRat 1 5) 1)
                            (.witness (mkRat 3 10) (mkRat 14 45) 4)))))
                    (.splitMask 7 25
                      (.witness (mkRat 1 15) (mkRat 1 14) 2)
                      (.witness (mkRat 3 50) (mkRat 1 16) 2))))
                (.splitMask 8 27
                  (.witness (mkRat 1 12) (mkRat 3 35) 3)
                  (.splitMask 4 25
                    (.witness (mkRat 1 20) (mkRat 1 18) 2)
                    (.witness (mkRat 1 15) (mkRat 1 14) 2))))
              (.splitMask 7 27
                (.splitMask 8 27
                  (.splitMask 5 11
                    (.witness (mkRat 1 20) (mkRat 1 18) 4)
                    (.splitMask 7 11
                      (.splitMask 8 11
                        (.witness (mkRat 1 15) (mkRat 1 14) 3)
                        (.splitMask 0 14
                          (.witness (mkRat 3 10) (mkRat 14 45) 2)
                          (.splitMask 4 13
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 31 90) (mkRat 7 20) 3))))
                      (.splitMask 8 11
                        (.witness (mkRat 3 50) (mkRat 1 16) 3)
                        (.splitMask 4 21
                          (.witness (mkRat 1 20) (mkRat 1 18) 3)
                          (.witness (mkRat 1 14) (mkRat 3 40) 2)))))
                  (.splitMask 5 11
                    (.witness (mkRat 2 35) (mkRat 3 50) 4)
                    (.splitMask 7 11
                      (.witness (mkRat 1 15) (mkRat 1 14) 3)
                      (.witness (mkRat 3 50) (mkRat 1 16) 3))))
                (.splitMask 8 15
                  (.splitMask 0 22
                    (.witness (mkRat 7 20) (mkRat 16 45) 1)
                    (.splitMask 5 13
                      (.witness (mkRat 1 15) (mkRat 1 14) 3)
                      (.splitMask 4 25
                        (.witness (mkRat 4 45) (mkRat 1 10) 4)
                        (.witness (mkRat 11 45) (mkRat 1 4) 1))))
                  (.splitMask 0 22
                    (.witness (mkRat 4 15) (mkRat 19 70) 3)
                    (.splitMask 5 7
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.witness (mkRat 13 90) (mkRat 3 20) 1))))))
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 27
                  (.witness (mkRat 1 20) (mkRat 1 18) 4)
                  (.witness (mkRat 2 35) (mkRat 3 50) 4))
                (.splitMask 8 23
                  (.splitMask 0 14
                    (.witness (mkRat 3 10) (mkRat 14 45) 2)
                    (.splitMask 4 21
                      (.witness (mkRat 11 45) (mkRat 1 4) 3)
                      (.witness (mkRat 1 15) (mkRat 1 14) 4)))
                  (.splitMask 6 25
                    (.witness (mkRat 1 15) (mkRat 1 14) 3)
                    (.witness (mkRat 1 14) (mkRat 3 40) 3))))
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 15) (mkRat 1 14) 3)
                  (.witness (mkRat 2 25) (mkRat 1 12) 3))
                (.splitMask 8 15
                  (.witness (mkRat 3 50) (mkRat 1 16) 3)
                  (.splitMask 4 21
                    (.witness (mkRat 1 20) (mkRat 1 18) 3)
                    (.witness (mkRat 1 14) (mkRat 3 40) 4))))))
          (.splitMask 5 23
            (.splitMask 6 23
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 4 45) (mkRat 1 10) 4)
                  (.splitMask 0 28
                    (.splitMask 6 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 4)
                      (.splitMask 0 24
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.splitMask 7 11
                          (.witness (mkRat 7 20) (mkRat 16 45) 3)
                          (.witness (mkRat 8 35) (mkRat 7 30) 1))))
                    (.splitMask 6 22
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.splitMask 5 22
                        (.witness (mkRat 31 90) (mkRat 7 20) 4)
                        (.witness (mkRat 7 20) (mkRat 16 45) 4)))))
                (.splitMask 8 15
                  (.witness (mkRat 1 12) (mkRat 3 35) 4)
                  (.splitMask 5 19
                    (.witness (mkRat 1 14) (mkRat 3 40) 4)
                    (.splitMask 0 14
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.witness (mkRat 11 45) (mkRat 1 4) 2)))))
              (.splitMask 7 15
                (.splitMask 8 30
                  (.splitMask 0 28
                    (.witness (mkRat 1 10) (mkRat 1 9) 4)
                    (.splitMask 8 28
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.splitMask 5 7
                        (.witness (mkRat 1 20) (mkRat 1 18) 2)
                        (.witness (mkRat 4 15) (mkRat 19 70) 1))))
                  (.splitMask 0 26
                    (.witness (mkRat 13 45) (mkRat 3 10) 2)
                    (.splitMask 5 7
                      (.witness (mkRat 1 20) (mkRat 1 18) 2)
                      (.witness (mkRat 4 15) (mkRat 19 70) 1))))
                (.splitMask 8 29
                  (.splitMask 5 21
                    (.witness (mkRat 1 20) (mkRat 1 18) 3)
                    (.witness (mkRat 1 15) (mkRat 1 14) 2))
                  (.splitMask 0 14
                    (.witness (mkRat 11 45) (mkRat 1 4) 1)
                    (.witness (mkRat 7 20) (mkRat 16 45) 3)))))
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 15
                  (.witness (mkRat 1 20) (mkRat 1 18) 2)
                  (.witness (mkRat 2 35) (mkRat 3 50) 2))
                (.splitMask 8 29
                  (.witness (mkRat 1 15) (mkRat 1 14) 2)
                  (.splitMask 0 26
                    (.witness (mkRat 17 90) (mkRat 1 5) 2)
                    (.witness (mkRat 4 9) (mkRat 9 20) 1))))
              (.splitMask 7 29
                (.splitMask 8 29
                  (.witness (mkRat 1 20) (mkRat 1 18) 3)
                  (.witness (mkRat 2 35) (mkRat 3 50) 3))
                (.splitMask 8 23
                  (.witness (mkRat 1 15) (mkRat 1 14) 4)
                  (.witness (mkRat 2 25) (mkRat 1 12) 4)))))))))
  (.splitMask 1 15
    (.splitMask 2 23
      (.splitMask 3 23
        (.splitMask 4 27
          (.splitMask 5 27
            (.splitMask 6 29
              (.splitMask 7 29
                (.splitMask 8 30
                  (.witness (mkRat 1 10) (mkRat 1 9) 1)
                  (.splitMask 5 25
                    (.splitMask 7 28
                      (.witness (mkRat 11 90) (mkRat 1 8) 1)
                      (.splitMask 3 22
                        (.splitMask 5 9
                          (.witness (mkRat 7 30) (mkRat 19 80) 2)
                          (.splitMask 2 22
                            (.splitMask 3 20
                              (.witness (mkRat 31 90) (mkRat 7 20) 3)
                              (.splitMask 6 28
                                (.witness (mkRat 11 80) (mkRat 7 50) 1)
                                (.splitMask 1 11
                                  (.witness (mkRat 3 10) (mkRat 14 45) 1)
                                  (.splitMask 4 25
                                    (.witness (mkRat 3 10) (mkRat 14 45) 2)
                                    (.witness (mkRat 3 10) (mkRat 14 45) 3)))))
                            (.splitMask 4 26
                              (.splitMask 6 13
                                (.witness (mkRat 17 90) (mkRat 1 5) 2)
                                (.witness (mkRat 9 50) (mkRat 11 60) 2))
                              (.splitMask 6 28
                                (.witness (mkRat 13 45) (mkRat 3 10) 3)
                                (.witness (mkRat 7 40) (mkRat 8 45) 2)))))
                        (.splitMask 6 28
                          (.witness (mkRat 11 80) (mkRat 7 50) 1)
                          (.splitMask 2 21
                            (.splitMask 4 26
                              (.witness (mkRat 17 90) (mkRat 1 5) 2)
                              (.splitMask 2 20
                                (.witness (mkRat 3 10) (mkRat 14 45) 3)
                                (.splitMask 5 24
                                  (.witness (mkRat 1 6) (mkRat 6 35) 2)
                                  (.splitMask 1 14
                                    (.witness (mkRat 7 15) (mkRat 33 70) 1)
                                    (.diag 0)))))
                            (.splitMask 1 11
                              (.witness (mkRat 3 10) (mkRat 14 45) 1)
                              (.splitMask 4 11
                                (.witness (mkRat 3 10) (mkRat 14 45) 3)
                                (.witness (mkRat 7 20) (mkRat 16 45) 2)))))))
                    (.splitMask 3 22
                      (.splitMask 7 21
                        (.witness (mkRat 7 30) (mkRat 19 80) 2)
                        (.witness (mkRat 6 25) (mkRat 17 70) 2))
                      (.splitMask 2 22
                        (.splitMask 7 25
                          (.witness (mkRat 31 90) (mkRat 7 20) 3)
                          (.splitMask 4 11
                            (.splitMask 6 21
                              (.witness (mkRat 3 10) (mkRat 14 45) 3)
                              (.splitMask 1 13
                                (.witness (mkRat 13 45) (mkRat 3 10) 2)
                                (.witness (mkRat 31 90) (mkRat 7 20) 4)))
                            (.splitMask 1 7
                              (.witness (mkRat 29 80) (mkRat 11 30) 2)
                              (.splitMask 2 6
                                (.witness (mkRat 17 90) (mkRat 1 5) 3)
                                (.witness (mkRat 7 15) (mkRat 33 70) 4)))))
                        (.splitMask 4 26
                          (.splitMask 6 13
                            (.witness (mkRat 17 90) (mkRat 1 5) 2)
                            (.splitMask 4 24
                              (.witness (mkRat 13 45) (mkRat 3 10) 3)
                              (.splitMask 1 13
                                (.witness (mkRat 13 90) (mkRat 3 20) 4)
                                (.witness (mkRat 3 20) (mkRat 7 45) 4))))
                          (.splitMask 6 28
                            (.witness (mkRat 13 45) (mkRat 3 10) 3)
                            (.splitMask 7 13
                              (.witness (mkRat 1 6) (mkRat 6 35) 2)
                              (.witness (mkRat 11 70) (mkRat 4 25) 2))))))))
                (.splitMask 8 30
                  (.witness (mkRat 4 35) (mkRat 7 60) 1)
                  (.splitMask 5 25
                    (.witness (mkRat 11 90) (mkRat 1 8) 1)
                    (.splitMask 3 22
                      (.witness (mkRat 7 30) (mkRat 19 80) 2)
                      (.splitMask 2 22
                        (.witness (mkRat 31 90) (mkRat 7 20) 3)
                        (.splitMask 1 14
                          (.witness (mkRat 7 15) (mkRat 33 70) 4)
                          (.splitMask 4 26
                            (.witness (mkRat 17 90) (mkRat 1 5) 3)
                            (.witness (mkRat 1 6) (mkRat 6 35) 4))))))))
              (.splitMask 7 29
                (.splitMask 8 23
                  (.splitMask 2 21
                    (.splitMask 4 26
                      (.witness (mkRat 17 90) (mkRat 1 5) 2)
                      (.splitMask 8 7
                        (.splitMask 2 17
                          (.witness (mkRat 13 45) (mkRat 3 10) 3)
                          (.splitMask 8 3
                            (.witness (mkRat 3 10) (mkRat 14 45) 3)
                            (.splitMask 1 11
                              (.splitMask 5 26
                                (.witness (mkRat 31 90) (mkRat 7 20) 1)
                                (.splitMask 1 9
                                  (.witness (mkRat 7 20) (mkRat 16 45) 1)
                                  (.witness (mkRat 4 9) (mkRat 9 20) 2)))
                              (.splitMask 5 11
                                (.witness (mkRat 7 20) (mkRat 16 45) 1)
                                (.witness (mkRat 4 9) (mkRat 9 20) 2)))))
                        (.splitMask 2 20
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)
                          (.splitMask 1 13
                            (.splitMask 5 11
                              (.witness (mkRat 13 90) (mkRat 3 20) 4)
                              (.splitMask 1 9
                                (.witness (mkRat 3 20) (mkRat 7 45) 4)
                                (.witness (mkRat 4 9) (mkRat 9 20) 2)))
                            (.splitMask 5 26
                              (.witness (mkRat 3 20) (mkRat 7 45) 4)
                              (.witness (mkRat 4 9) (mkRat 9 20) 2))))))
                    (.splitMask 4 25
                      (.splitMask 8 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 3)
                        (.splitMask 4 9
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)
                          (.splitMask 1 7
                            (.splitMask 5 25
                              (.witness (mkRat 4 9) (mkRat 9 20) 2)
                              (.splitMask 1 6
                                (.witness (mkRat 9 20) (mkRat 41 90) 2)
                                (.witness (mkRat 17 50) (mkRat 12 35) 1)))
                            (.splitMask 5 19
                              (.witness (mkRat 9 20) (mkRat 41 90) 2)
                              (.witness (mkRat 17 50) (mkRat 12 35) 1)))))
                      (.splitMask 8 19
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.splitMask 1 7
                          (.splitMask 5 25
                            (.witness (mkRat 4 9) (mkRat 9 20) 2)
                            (.splitMask 1 6
                              (.witness (mkRat 9 20) (mkRat 41 90) 2)
                              (.witness (mkRat 7 50) (mkRat 1 7) 4)))
                          (.splitMask 5 19
                            (.witness (mkRat 9 20) (mkRat 41 90) 2)
                            (.witness (mkRat 7 50) (mkRat 1 7) 4))))))
                  (.splitMask 2 19
                    (.splitMask 4 25
                      (.witness (mkRat 13 45) (mkRat 3 10) 3)
                      (.splitMask 2 18
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.splitMask 7 13
                          (.witness (mkRat 11 60) (mkRat 13 70) 2)
                          (.witness (mkRat 23 60) (mkRat 27 70) 4))))
                    (.splitMask 4 11
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 7 13
                        (.witness (mkRat 11 60) (mkRat 13 70) 2)
                        (.witness (mkRat 23 60) (mkRat 27 70) 4)))))
                (.splitMask 8 27
                  (.splitMask 3 22
                    (.splitMask 5 11
                      (.witness (mkRat 11 45) (mkRat 1 4) 2)
                      (.splitMask 1 13
                        (.witness (mkRat 1 4) (mkRat 23 90) 2)
                        (.splitMask 2 19
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 13 50) (mkRat 21 80) 4))))
                    (.splitMask 5 25
                      (.splitMask 8 11
                        (.witness (mkRat 9 70) (mkRat 2 15) 1)
                        (.splitMask 4 25
                          (.witness (mkRat 13 90) (mkRat 3 20) 1)
                          (.splitMask 2 22
                            (.witness (mkRat 7 20) (mkRat 16 45) 4)
                            (.witness (mkRat 11 30) (mkRat 13 35) 4))))
                      (.splitMask 1 11
                        (.splitMask 8 25
                          (.witness (mkRat 11 30) (mkRat 13 35) 3)
                          (.splitMask 2 22
                            (.witness (mkRat 23 70) (mkRat 1 3) 1)
                            (.splitMask 1 3
                              (.witness (mkRat 13 45) (mkRat 3 10) 4)
                              (.splitMask 4 19
                                (.witness (mkRat 1 10) (mkRat 1 9) 4)
                                (.witness (mkRat 4 9) (mkRat 9 20) 1)))))
                        (.splitMask 4 11
                          (.splitMask 8 25
                            (.witness (mkRat 13 45) (mkRat 3 10) 2)
                            (.witness (mkRat 4 9) (mkRat 9 20) 1))
                          (.splitMask 8 19
                            (.witness (mkRat 3 20) (mkRat 7 45) 1)
                            (.splitMask 2 19
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.witness (mkRat 13 90) (mkRat 3 20) 3)))))))
                  (.splitMask 3 19
                    (.splitMask 5 25
                      (.witness (mkRat 9 70) (mkRat 2 15) 1)
                      (.splitMask 1 13
                        (.splitMask 4 11
                          (.witness (mkRat 13 45) (mkRat 3 10) 2)
                          (.splitMask 2 19
                            (.witness (mkRat 1 10) (mkRat 1 9) 4)
                            (.witness (mkRat 3 10) (mkRat 14 45) 2)))
                        (.splitMask 4 25
                          (.witness (mkRat 3 20) (mkRat 7 45) 1)
                          (.splitMask 3 18
                            (.witness (mkRat 22 45) (mkRat 1 2) 1)
                            (.witness (mkRat 11 30) (mkRat 13 35) 3)))))
                    (.splitMask 1 7
                      (.splitMask 2 21
                        (.witness (mkRat 13 90) (mkRat 3 20) 3)
                        (.splitMask 5 11
                          (.witness (mkRat 13 45) (mkRat 3 10) 4)
                          (.witness (mkRat 3 7) (mkRat 13 30) 2)))
                      (.splitMask 4 11
                        (.witness (mkRat 4 9) (mkRat 9 20) 1)
                        (.witness (mkRat 8 35) (mkRat 7 30) 4)))))))
            (.splitMask 6 29
              (.splitMask 7 30
                (.splitMask 8 30
                  (.witness (mkRat 7 60) (mkRat 3 25) 1)
                  (.witness (mkRat 11 90) (mkRat 1 8) 1))
                (.splitMask 8 27
                  (.splitMask 3 22
                    (.witness (mkRat 7 30) (mkRat 19 80) 2)
                    (.splitMask 2 22
                      (.splitMask 8 19
                        (.witness (mkRat 31 90) (mkRat 7 20) 3)
                        (.witness (mkRat 17 50) (mkRat 12 35) 3))
                      (.splitMask 8 26
                        (.witness (mkRat 2 9) (mkRat 9 40) 2)
                        (.splitMask 1 14
                          (.witness (mkRat 7 15) (mkRat 33 70) 4)
                          (.splitMask 4 26
                            (.witness (mkRat 17 90) (mkRat 1 5) 3)
                            (.witness (mkRat 1 6) (mkRat 6 35) 4))))))
                  (.splitMask 2 21
                    (.witness (mkRat 2 9) (mkRat 9 40) 2)
                    (.splitMask 3 21
                      (.witness (mkRat 31 90) (mkRat 7 20) 3)
                      (.splitMask 4 25
                        (.witness (mkRat 4 9) (mkRat 9 20) 4)
                        (.splitMask 6 25
                          (.witness (mkRat 7 20) (mkRat 16 45) 4)
                          (.witness (mkRat 5 14) (mkRat 9 25) 4)))))))
              (.splitMask 7 30
                (.splitMask 8 27
                  (.splitMask 3 22
                    (.witness (mkRat 11 45) (mkRat 1 4) 2)
                    (.splitMask 8 11
                      (.witness (mkRat 9 70) (mkRat 2 15) 1)
                      (.splitMask 1 11
                        (.witness (mkRat 11 30) (mkRat 13 35) 3)
                        (.splitMask 4 11
                          (.splitMask 7 14
                            (.witness (mkRat 13 45) (mkRat 3 10) 2)
                            (.witness (mkRat 9 20) (mkRat 41 90) 1))
                          (.splitMask 7 14
                            (.witness (mkRat 13 90) (mkRat 3 20) 1)
                            (.witness (mkRat 13 80) (mkRat 1 6) 1))))))
                  (.splitMask 3 19
                    (.witness (mkRat 9 70) (mkRat 2 15) 1)
                    (.splitMask 1 11
                      (.witness (mkRat 11 30) (mkRat 13 35) 3)
                      (.witness (mkRat 9 35) (mkRat 13 50) 2))))
                (.splitMask 8 15
                  (.splitMask 3 19
                    (.witness (mkRat 11 80) (mkRat 7 50) 1)
                    (.splitMask 1 11
                      (.splitMask 4 26
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.splitMask 2 7
                          (.witness (mkRat 13 90) (mkRat 3 20) 2)
                          (.witness (mkRat 31 90) (mkRat 7 20) 1)))
                      (.splitMask 2 7
                        (.witness (mkRat 1 6) (mkRat 6 35) 3)
                        (.splitMask 8 13
                          (.witness (mkRat 3 20) (mkRat 7 45) 3)
                          (.witness (mkRat 3 7) (mkRat 13 30) 2)))))
                  (.splitMask 3 19
                    (.splitMask 4 25
                      (.witness (mkRat 13 90) (mkRat 3 20) 1)
                      (.splitMask 1 13
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.witness (mkRat 3 7) (mkRat 13 30) 3)))
                    (.splitMask 1 7
                      (.splitMask 2 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.witness (mkRat 3 7) (mkRat 13 30) 2))
                      (.splitMask 2 22
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.witness (mkRat 3 20) (mkRat 7 45) 3))))))))
          (.splitMask 5 27
            (.splitMask 6 15
              (.splitMask 7 29
                (.splitMask 8 23
                  (.splitMask 2 21
                    (.witness (mkRat 17 90) (mkRat 1 5) 2)
                    (.splitMask 6 14
                      (.splitMask 8 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 3)
                        (.splitMask 6 6
                          (.witness (mkRat 3 10) (mkRat 14 45) 3)
                          (.splitMask 1 13
                            (.splitMask 5 11
                              (.witness (mkRat 13 90) (mkRat 3 20) 4)
                              (.splitMask 1 9
                                (.witness (mkRat 3 20) (mkRat 7 45) 4)
                                (.witness (mkRat 23 50) (mkRat 37 80) 2)))
                            (.splitMask 5 26
                              (.witness (mkRat 3 20) (mkRat 7 45) 4)
                              (.witness (mkRat 23 50) (mkRat 37 80) 2)))))
                      (.splitMask 8 19
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.splitMask 1 11
                          (.splitMask 5 26
                            (.witness (mkRat 31 90) (mkRat 7 20) 1)
                            (.splitMask 1 9
                              (.witness (mkRat 7 20) (mkRat 16 45) 1)
                              (.splitMask 3 22
                                (.witness (mkRat 8 35) (mkRat 7 30) 1)
                                (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                          (.splitMask 5 11
                            (.witness (mkRat 7 20) (mkRat 16 45) 1)
                            (.splitMask 3 22
                              (.witness (mkRat 8 35) (mkRat 7 30) 1)
                              (.witness (mkRat 23 70) (mkRat 1 3) 2)))))))
                  (.splitMask 2 19
                    (.splitMask 6 14
                      (.witness (mkRat 13 45) (mkRat 3 10) 3)
                      (.splitMask 2 18
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.splitMask 7 13
                          (.witness (mkRat 11 60) (mkRat 13 70) 2)
                          (.witness (mkRat 3 14) (mkRat 13 60) 2))))
                    (.splitMask 6 7
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 7 13
                        (.witness (mkRat 11 60) (mkRat 13 70) 2)
                        (.witness (mkRat 3 14) (mkRat 13 60) 2)))))
                (.splitMask 8 30
                  (.splitMask 1 13
                    (.splitMask 3 21
                      (.witness (mkRat 4 9) (mkRat 9 20) 1)
                      (.splitMask 2 19
                        (.splitMask 5 19
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 7 60) (mkRat 3 25) 4))
                        (.splitMask 5 25
                          (.witness (mkRat 8 35) (mkRat 7 30) 3)
                          (.witness (mkRat 17 50) (mkRat 12 35) 2))))
                    (.splitMask 3 21
                      (.splitMask 5 25
                        (.witness (mkRat 9 20) (mkRat 41 90) 1)
                        (.splitMask 2 21
                          (.splitMask 6 11
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 13 60) (mkRat 11 50) 2))
                          (.splitMask 6 13
                            (.witness (mkRat 23 70) (mkRat 1 3) 3)
                            (.witness (mkRat 13 40) (mkRat 23 70) 3))))
                      (.splitMask 6 7
                        (.witness (mkRat 8 35) (mkRat 7 30) 4)
                        (.splitMask 2 21
                          (.witness (mkRat 3 14) (mkRat 13 60) 2)
                          (.splitMask 8 28
                            (.witness (mkRat 11 45) (mkRat 1 4) 4)
                            (.witness (mkRat 7 20) (mkRat 16 45) 2))))))
                  (.splitMask 2 21
                    (.splitMask 6 11
                      (.witness (mkRat 11 60) (mkRat 13 70) 2)
                      (.witness (mkRat 23 60) (mkRat 27 70) 4))
                    (.splitMask 6 14
                      (.witness (mkRat 17 60) (mkRat 2 7) 3)
                      (.witness (mkRat 11 35) (mkRat 19 60) 3)))))
              (.splitMask 7 29
                (.splitMask 8 15
                  (.splitMask 2 19
                    (.witness (mkRat 13 45) (mkRat 3 10) 3)
                    (.splitMask 8 11
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 7 13
                        (.witness (mkRat 11 60) (mkRat 13 70) 2)
                        (.witness (mkRat 3 14) (mkRat 13 60) 2))))
                  (.splitMask 2 22
                    (.witness (mkRat 3 10) (mkRat 14 45) 3)
                    (.splitMask 7 13
                      (.witness (mkRat 11 60) (mkRat 13 70) 2)
                      (.witness (mkRat 3 14) (mkRat 13 60) 2))))
                (.splitMask 8 29
                  (.splitMask 2 21
                    (.witness (mkRat 11 60) (mkRat 13 70) 2)
                    (.splitMask 5 11
                      (.witness (mkRat 11 40) (mkRat 5 18) 3)
                      (.splitMask 3 19
                        (.witness (mkRat 7 20) (mkRat 16 45) 4)
                        (.splitMask 8 13
                          (.witness (mkRat 3 20) (mkRat 7 45) 2)
                          (.witness (mkRat 4 9) (mkRat 9 20) 4)))))
                  (.splitMask 2 21
                    (.witness (mkRat 3 14) (mkRat 13 60) 2)
                    (.witness (mkRat 17 60) (mkRat 2 7) 3)))))
            (.splitMask 6 30
              (.splitMask 7 15
                (.splitMask 8 23
                  (.splitMask 3 19
                    (.witness (mkRat 13 90) (mkRat 3 20) 1)
                    (.splitMask 1 7
                      (.splitMask 2 19
                        (.witness (mkRat 5 12) (mkRat 21 50) 2)
                        (.splitMask 7 11
                          (.splitMask 8 7
                            (.witness (mkRat 3 20) (mkRat 7 45) 2)
                            (.splitMask 6 26
                              (.witness (mkRat 1 10) (mkRat 1 9) 3)
                              (.witness (mkRat 23 70) (mkRat 1 3) 3)))
                          (.splitMask 8 19
                            (.splitMask 1 3
                              (.witness (mkRat 13 45) (mkRat 3 10) 1)
                              (.splitMask 6 22
                                (.witness (mkRat 22 45) (mkRat 1 2) 1)
                                (.witness (mkRat 31 90) (mkRat 7 20) 2)))
                            (.splitMask 6 28
                              (.witness (mkRat 11 45) (mkRat 1 4) 1)
                              (.witness (mkRat 1 4) (mkRat 23 90) 4)))))
                      (.splitMask 6 22
                        (.splitMask 7 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.witness (mkRat 12 25) (mkRat 29 60) 1))
                        (.splitMask 7 11
                          (.witness (mkRat 1 6) (mkRat 6 35) 4)
                          (.splitMask 8 7
                            (.witness (mkRat 17 90) (mkRat 1 5) 4)
                            (.witness (mkRat 19 50) (mkRat 23 60) 3))))))
                  (.splitMask 3 19
                    (.witness (mkRat 7 50) (mkRat 1 7) 1)
                    (.splitMask 2 7
                      (.splitMask 7 11
                        (.witness (mkRat 3 20) (mkRat 7 45) 2)
                        (.splitMask 1 11
                          (.witness (mkRat 9 70) (mkRat 2 15) 2)
                          (.splitMask 6 14
                            (.witness (mkRat 22 45) (mkRat 1 2) 2)
                            (.witness (mkRat 7 15) (mkRat 33 70) 2))))
                      (.splitMask 6 26
                        (.witness (mkRat 1 6) (mkRat 6 35) 2)
                        (.witness (mkRat 23 70) (mkRat 1 3) 3)))))
                (.splitMask 8 15
                  (.splitMask 2 19
                    (.witness (mkRat 7 25) (mkRat 17 60) 3)
                    (.witness (mkRat 5 12) (mkRat 21 50) 4))
                  (.splitMask 2 19
                    (.witness (mkRat 11 40) (mkRat 5 18) 3)
                    (.splitMask 6 28
                      (.witness (mkRat 13 60) (mkRat 11 50) 2)
                      (.witness (mkRat 19 50) (mkRat 23 60) 4)))))
              (.splitMask 7 27
                (.splitMask 8 23
                  (.splitMask 1 11
                    (.witness (mkRat 1 6) (mkRat 6 35) 4)
                    (.splitMask 3 22
                      (.splitMask 7 26
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.witness (mkRat 12 25) (mkRat 29 60) 1))
                      (.splitMask 8 22
                        (.witness (mkRat 9 20) (mkRat 41 90) 1)
                        (.witness (mkRat 16 35) (mkRat 23 50) 1))))
                  (.splitMask 1 14
                    (.splitMask 3 21
                      (.witness (mkRat 9 20) (mkRat 41 90) 1)
                      (.splitMask 1 12
                        (.witness (mkRat 4 15) (mkRat 19 70) 2)
                        (.splitMask 7 19
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 19 50) (mkRat 23 60) 3))))
                    (.splitMask 3 22
                      (.witness (mkRat 4 15) (mkRat 19 70) 2)
                      (.splitMask 2 21
                        (.witness (mkRat 1 10) (mkRat 1 9) 3)
                        (.witness (mkRat 17 90) (mkRat 1 5) 1)))))
                (.splitMask 8 29
                  (.splitMask 2 21
                    (.witness (mkRat 9 50) (mkRat 11 60) 2)
                    (.splitMask 3 19
                      (.witness (mkRat 7 20) (mkRat 16 45) 4)
                      (.witness (mkRat 4 15) (mkRat 19 70) 3)))
                  (.splitMask 2 21
                    (.witness (mkRat 13 60) (mkRat 11 50) 2)
                    (.witness (mkRat 19 60) (mkRat 8 25) 3)))))))
        (.splitMask 4 29
          (.splitMask 5 29
            (.splitMask 6 30
              (.splitMask 7 15
                (.splitMask 8 23
                  (.witness (mkRat 13 90) (mkRat 3 20) 1)
                  (.witness (mkRat 7 50) (mkRat 1 7) 1))
                (.splitMask 8 15
                  (.splitMask 4 25
                    (.witness (mkRat 9 70) (mkRat 2 15) 1)
                    (.splitMask 1 13
                      (.witness (mkRat 19 70) (mkRat 11 40) 2)
                      (.splitMask 6 26
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                  (.splitMask 2 19
                    (.splitMask 5 21
                      (.witness (mkRat 13 30) (mkRat 7 16) 4)
                      (.witness (mkRat 19 70) (mkRat 11 40) 3))
                    (.splitMask 1 11
                      (.splitMask 6 22
                        (.witness (mkRat 1 10) (mkRat 1 9) 2)
                        (.splitMask 4 21
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                      (.splitMask 4 13
                        (.witness (mkRat 7 25) (mkRat 17 60) 2)
                        (.splitMask 5 13
                          (.witness (mkRat 13 45) (mkRat 3 10) 4)
                          (.witness (mkRat 13 90) (mkRat 3 20) 3)))))))
              (.splitMask 7 30
                (.splitMask 8 15
                  (.splitMask 4 25
                    (.witness (mkRat 1 8) (mkRat 9 70) 1)
                    (.splitMask 1 13
                      (.witness (mkRat 13 50) (mkRat 21 80) 2)
                      (.splitMask 7 22
                        (.witness (mkRat 17 90) (mkRat 1 5) 4)
                        (.witness (mkRat 7 15) (mkRat 33 70) 1))))
                  (.splitMask 4 25
                    (.splitMask 5 13
                      (.witness (mkRat 11 45) (mkRat 1 4) 2)
                      (.splitMask 1 13
                        (.witness (mkRat 1 4) (mkRat 23 90) 2)
                        (.witness (mkRat 11 30) (mkRat 13 35) 3)))
                    (.splitMask 2 21
                      (.witness (mkRat 11 30) (mkRat 13 35) 4)
                      (.witness (mkRat 29 80) (mkRat 11 30) 4))))
                (.splitMask 8 30
                  (.splitMask 1 11
                    (.splitMask 2 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 2)
                      (.splitMask 5 21
                        (.witness (mkRat 4 9) (mkRat 9 20) 4)
                        (.witness (mkRat 8 35) (mkRat 7 30) 4)))
                    (.splitMask 4 13
                      (.witness (mkRat 9 20) (mkRat 41 90) 1)
                      (.splitMask 2 7
                        (.witness (mkRat 8 35) (mkRat 7 30) 3)
                        (.splitMask 5 21
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 9 20) (mkRat 41 90) 3)))))
                  (.splitMask 1 11
                    (.splitMask 4 28
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.splitMask 2 22
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.splitMask 5 28
                          (.witness (mkRat 1 6) (mkRat 6 35) 2)
                          (.witness (mkRat 4 15) (mkRat 19 70) 1))))
                    (.splitMask 4 13
                      (.witness (mkRat 4 15) (mkRat 19 70) 2)
                      (.witness (mkRat 7 15) (mkRat 33 70) 1))))))
            (.splitMask 6 30
              (.splitMask 7 15
                (.splitMask 8 23
                  (.splitMask 1 7
                    (.witness (mkRat 3 20) (mkRat 7 45) 1)
                    (.splitMask 4 13
                      (.splitMask 8 21
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.splitMask 6 22
                          (.witness (mkRat 8 35) (mkRat 7 30) 4)
                          (.splitMask 2 22
                            (.witness (mkRat 3 10) (mkRat 14 45) 2)
                            (.splitMask 4 5
                              (.witness (mkRat 1 10) (mkRat 1 9) 4)
                              (.witness (mkRat 17 90) (mkRat 1 5) 3)))))
                      (.splitMask 2 21
                        (.witness (mkRat 19 70) (mkRat 11 40) 1)
                        (.splitMask 6 26
                          (.witness (mkRat 3 10) (mkRat 14 45) 2)
                          (.splitMask 8 22
                            (.witness (mkRat 1 10) (mkRat 1 9) 4)
                            (.witness (mkRat 17 90) (mkRat 1 5) 3))))))
                  (.splitMask 1 13
                    (.splitMask 4 13
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.splitMask 2 19
                        (.splitMask 6 14
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.splitMask 2 3
                            (.witness (mkRat 17 90) (mkRat 1 5) 3)
                            (.witness (mkRat 1 6) (mkRat 6 35) 2)))
                        (.splitMask 6 28
                          (.witness (mkRat 17 90) (mkRat 1 5) 3)
                          (.witness (mkRat 1 6) (mkRat 6 35) 2))))
                    (.splitMask 6 22
                      (.witness (mkRat 8 35) (mkRat 7 30) 4)
                      (.splitMask 2 21
                        (.splitMask 7 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 3)
                          (.witness (mkRat 3 7) (mkRat 13 30) 4))
                        (.splitMask 7 14
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.witness (mkRat 4 9) (mkRat 9 20) 4))))))
                (.splitMask 8 15
                  (.splitMask 2 21
                    (.witness (mkRat 3 7) (mkRat 13 30) 4)
                    (.splitMask 4 21
                      (.witness (mkRat 3 20) (mkRat 7 45) 2)
                      (.splitMask 8 14
                        (.witness (mkRat 13 30) (mkRat 7 16) 4)
                        (.witness (mkRat 19 70) (mkRat 11 40) 3))))
                  (.splitMask 2 19
                    (.witness (mkRat 13 30) (mkRat 7 16) 4)
                    (.splitMask 1 11
                      (.witness (mkRat 9 70) (mkRat 2 15) 2)
                      (.splitMask 4 25
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.witness (mkRat 9 70) (mkRat 2 15) 3))))))
              (.splitMask 7 30
                (.splitMask 8 27
                  (.splitMask 4 25
                    (.witness (mkRat 11 45) (mkRat 1 4) 2)
                    (.splitMask 1 14
                      (.splitMask 8 19
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.splitMask 2 7
                          (.witness (mkRat 22 45) (mkRat 1 2) 2)
                          (.witness (mkRat 22 45) (mkRat 1 2) 3)))
                      (.splitMask 2 22
                        (.witness (mkRat 29 80) (mkRat 11 30) 2)
                        (.witness (mkRat 1 8) (mkRat 9 70) 2))))
                  (.splitMask 2 19
                    (.witness (mkRat 13 50) (mkRat 21 80) 3)
                    (.splitMask 1 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 3)
                      (.witness (mkRat 11 45) (mkRat 1 4) 4))))
                (.splitMask 8 30
                  (.splitMask 2 19
                    (.witness (mkRat 4 9) (mkRat 9 20) 4)
                    (.splitMask 4 25
                      (.witness (mkRat 8 35) (mkRat 7 30) 2)
                      (.witness (mkRat 23 70) (mkRat 1 3) 3)))
                  (.splitMask 2 19
                    (.witness (mkRat 4 15) (mkRat 19 70) 3)
                    (.splitMask 1 13
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.witness (mkRat 7 15) (mkRat 33 70) 3)))))))
          (.splitMask 5 15
            (.splitMask 6 23
              (.splitMask 7 30
                (.splitMask 8 27
                  (.witness (mkRat 11 45) (mkRat 1 4) 2)
                  (.splitMask 1 14
                    (.splitMask 5 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.splitMask 6 22
                        (.witness (mkRat 9 70) (mkRat 2 15) 1)
                        (.witness (mkRat 1 8) (mkRat 9 70) 1)))
                    (.splitMask 5 13
                      (.witness (mkRat 9 35) (mkRat 13 50) 2)
                      (.splitMask 6 7
                        (.witness (mkRat 11 30) (mkRat 13 35) 3)
                        (.splitMask 7 14
                          (.witness (mkRat 13 45) (mkRat 3 10) 2)
                          (.witness (mkRat 13 30) (mkRat 7 16) 1))))))
                (.splitMask 8 27
                  (.splitMask 6 21
                    (.witness (mkRat 7 30) (mkRat 19 80) 2)
                    (.splitMask 1 11
                      (.witness (mkRat 3 7) (mkRat 13 30) 3)
                      (.splitMask 2 19
                        (.witness (mkRat 12 25) (mkRat 29 60) 4)
                        (.splitMask 8 26
                          (.witness (mkRat 1 10) (mkRat 1 9) 3)
                          (.witness (mkRat 13 45) (mkRat 3 10) 4)))))
                  (.splitMask 1 7
                    (.splitMask 2 19
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.splitMask 6 19
                        (.witness (mkRat 1 10) (mkRat 1 9) 3)
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)))
                    (.splitMask 2 21
                      (.witness (mkRat 4 9) (mkRat 9 20) 3)
                      (.splitMask 5 14
                        (.witness (mkRat 1 6) (mkRat 6 35) 3)
                        (.witness (mkRat 4 15) (mkRat 19 70) 2))))))
              (.splitMask 7 23
                (.splitMask 8 27
                  (.witness (mkRat 7 30) (mkRat 19 80) 2)
                  (.splitMask 2 21
                    (.witness (mkRat 8 35) (mkRat 7 30) 2)
                    (.splitMask 7 22
                      (.witness (mkRat 1 4) (mkRat 23 90) 3)
                      (.splitMask 1 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 4)
                        (.witness (mkRat 7 15) (mkRat 33 70) 4)))))
                (.splitMask 8 27
                  (.witness (mkRat 6 25) (mkRat 17 70) 2)
                  (.splitMask 2 19
                    (.witness (mkRat 1 4) (mkRat 23 90) 3)
                    (.splitMask 1 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 3)
                      (.witness (mkRat 13 30) (mkRat 7 16) 3))))))
            (.splitMask 6 30
              (.splitMask 7 30
                (.splitMask 8 15
                  (.witness (mkRat 9 70) (mkRat 2 15) 1)
                  (.splitMask 1 13
                    (.splitMask 7 14
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.witness (mkRat 13 30) (mkRat 7 16) 1))
                    (.splitMask 6 22
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.witness (mkRat 11 30) (mkRat 13 35) 3))))
                (.splitMask 8 15
                  (.witness (mkRat 11 80) (mkRat 7 50) 1)
                  (.splitMask 1 13
                    (.witness (mkRat 13 45) (mkRat 3 10) 2)
                    (.witness (mkRat 29 70) (mkRat 5 12) 3))))
              (.splitMask 7 30
                (.splitMask 8 15
                  (.witness (mkRat 1 8) (mkRat 9 70) 1)
                  (.splitMask 1 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 1)
                    (.witness (mkRat 1 4) (mkRat 23 90) 2)))
                (.splitMask 8 15
                  (.splitMask 1 11
                    (.witness (mkRat 17 90) (mkRat 1 5) 4)
                    (.witness (mkRat 4 15) (mkRat 19 70) 2))
                  (.splitMask 2 22
                    (.witness (mkRat 31 90) (mkRat 7 20) 3)
                    (.witness (mkRat 1 6) (mkRat 6 35) 2))))))))
      (.splitMask 3 23
        (.splitMask 4 30
          (.splitMask 5 27
            (.splitMask 6 15
              (.splitMask 7 29
                (.splitMask 8 23
                  (.witness (mkRat 17 90) (mkRat 1 5) 2)
                  (.splitMask 4 28
                    (.splitMask 6 14
                      (.witness (mkRat 13 45) (mkRat 3 10) 3)
                      (.splitMask 4 12
                        (.witness (mkRat 3 10) (mkRat 14 45) 3)
                        (.splitMask 7 13
                          (.witness (mkRat 11 60) (mkRat 13 70) 2)
                          (.witness (mkRat 3 14) (mkRat 13 60) 2))))
                    (.splitMask 6 7
                      (.witness (mkRat 3 10) (mkRat 14 45) 3)
                      (.splitMask 7 13
                        (.witness (mkRat 11 60) (mkRat 13 70) 2)
                        (.witness (mkRat 3 14) (mkRat 13 60) 2)))))
                (.splitMask 8 29
                  (.splitMask 6 11
                    (.witness (mkRat 11 60) (mkRat 13 70) 2)
                    (.splitMask 8 28
                      (.witness (mkRat 3 14) (mkRat 13 60) 2)
                      (.witness (mkRat 23 60) (mkRat 27 70) 4)))
                  (.splitMask 6 13
                    (.witness (mkRat 3 14) (mkRat 13 60) 2)
                    (.witness (mkRat 23 60) (mkRat 27 70) 4))))
              (.splitMask 7 15
                (.splitMask 8 29
                  (.witness (mkRat 11 60) (mkRat 13 70) 2)
                  (.splitMask 7 7
                    (.witness (mkRat 3 14) (mkRat 13 60) 2)
                    (.witness (mkRat 23 60) (mkRat 27 70) 4)))
                (.splitMask 8 30
                  (.witness (mkRat 3 14) (mkRat 13 60) 2)
                  (.witness (mkRat 23 60) (mkRat 27 70) 4))))
            (.splitMask 6 27
              (.splitMask 7 15
                (.splitMask 8 29
                  (.witness (mkRat 9 50) (mkRat 11 60) 2)
                  (.splitMask 3 21
                    (.splitMask 4 22
                      (.witness (mkRat 13 80) (mkRat 1 6) 2)
                      (.splitMask 6 25
                        (.witness (mkRat 23 70) (mkRat 1 3) 3)
                        (.witness (mkRat 13 40) (mkRat 23 70) 3)))
                    (.splitMask 1 13
                      (.splitMask 6 25
                        (.witness (mkRat 17 90) (mkRat 1 5) 3)
                        (.splitMask 4 22
                          (.witness (mkRat 1 10) (mkRat 1 9) 4)
                          (.witness (mkRat 3 10) (mkRat 14 45) 2)))
                      (.splitMask 4 26
                        (.witness (mkRat 12 25) (mkRat 29 60) 4)
                        (.witness (mkRat 17 50) (mkRat 12 35) 4)))))
                (.splitMask 8 30
                  (.splitMask 6 25
                    (.witness (mkRat 13 60) (mkRat 11 50) 2)
                    (.splitMask 8 26
                      (.witness (mkRat 19 50) (mkRat 23 60) 4)
                      (.witness (mkRat 5 12) (mkRat 21 50) 4)))
                  (.splitMask 6 19
                    (.witness (mkRat 19 50) (mkRat 23 60) 4)
                    (.witness (mkRat 5 12) (mkRat 21 50) 4))))
              (.splitMask 7 23
                (.splitMask 8 30
                  (.witness (mkRat 13 60) (mkRat 11 50) 2)
                  (.splitMask 4 28
                    (.witness (mkRat 7 25) (mkRat 17 60) 3)
                    (.splitMask 1 14
                      (.witness (mkRat 33 70) (mkRat 19 40) 2)
                      (.splitMask 3 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 9 50) (mkRat 11 60) 1)))))
                (.splitMask 8 27
                  (.witness (mkRat 19 50) (mkRat 23 60) 4)
                  (.witness (mkRat 5 12) (mkRat 21 50) 4)))))
          (.splitMask 5 27
            (.splitMask 6 30
              (.splitMask 7 29
                (.splitMask 8 15
                  (.witness (mkRat 13 45) (mkRat 3 10) 3)
                  (.splitMask 6 22
                    (.witness (mkRat 3 10) (mkRat 14 45) 3)
                    (.splitMask 1 13
                      (.splitMask 5 11
                        (.witness (mkRat 13 90) (mkRat 3 20) 4)
                        (.splitMask 1 9
                          (.witness (mkRat 3 20) (mkRat 7 45) 4)
                          (.witness (mkRat 4 9) (mkRat 9 20) 2)))
                      (.splitMask 5 26
                        (.witness (mkRat 3 20) (mkRat 7 45) 4)
                        (.witness (mkRat 4 9) (mkRat 9 20) 2)))))
                (.splitMask 8 15
                  (.witness (mkRat 17 60) (mkRat 2 7) 3)
                  (.splitMask 5 11
                    (.witness (mkRat 11 40) (mkRat 5 18) 3)
                    (.splitMask 1 7
                      (.witness (mkRat 3 7) (mkRat 13 30) 2)
                      (.splitMask 3 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 9 70) (mkRat 2 15) 2))))))
              (.splitMask 7 29
                (.splitMask 8 27
                  (.witness (mkRat 3 10) (mkRat 14 45) 3)
                  (.splitMask 1 11
                    (.splitMask 5 26
                      (.witness (mkRat 31 90) (mkRat 7 20) 1)
                      (.splitMask 1 9
                        (.witness (mkRat 7 20) (mkRat 16 45) 1)
                        (.witness (mkRat 4 9) (mkRat 9 20) 2)))
                    (.splitMask 5 11
                      (.witness (mkRat 7 20) (mkRat 16 45) 1)
                      (.witness (mkRat 4 9) (mkRat 9 20) 2))))
                (.splitMask 8 27
                  (.witness (mkRat 11 35) (mkRat 19 60) 3)
                  (.splitMask 5 26
                    (.witness (mkRat 7 40) (mkRat 8 45) 2)
                    (.witness (mkRat 2 9) (mkRat 9 40) 2)))))
            (.splitMask 6 30
              (.splitMask 7 23
                (.splitMask 8 15
                  (.witness (mkRat 7 25) (mkRat 17 60) 3)
                  (.witness (mkRat 11 40) (mkRat 5 18) 3))
                (.splitMask 8 15
                  (.witness (mkRat 19 45) (mkRat 17 40) 4)
                  (.splitMask 1 13
                    (.witness (mkRat 13 90) (mkRat 3 20) 4)
                    (.witness (mkRat 3 20) (mkRat 7 45) 4))))
              (.splitMask 7 15
                (.splitMask 8 27
                  (.witness (mkRat 19 60) (mkRat 8 25) 3)
                  (.witness (mkRat 7 40) (mkRat 8 45) 2))
                (.splitMask 8 30
                  (.witness (mkRat 2 9) (mkRat 9 40) 2)
                  (.witness (mkRat 3 8) (mkRat 17 45) 4))))))
        (.splitMask 4 23
          (.splitMask 5 30
            (.splitMask 6 30
              (.splitMask 7 27
                (.splitMask 8 15
                  (.witness (mkRat 3 20) (mkRat 7 45) 2)
                  (.splitMask 4 19
                    (.splitMask 6 28
                      (.witness (mkRat 31 90) (mkRat 7 20) 3)
                      (.splitMask 7 11
                        (.witness (mkRat 1 6) (mkRat 6 35) 2)
                        (.splitMask 1 14
                          (.witness (mkRat 22 45) (mkRat 1 2) 4)
                          (.witness (mkRat 3 20) (mkRat 7 45) 3))))
                    (.splitMask 5 22
                      (.witness (mkRat 13 30) (mkRat 7 16) 4)
                      (.splitMask 7 19
                        (.witness (mkRat 19 70) (mkRat 11 40) 3)
                        (.splitMask 6 26
                          (.witness (mkRat 1 4) (mkRat 23 90) 3)
                          (.witness (mkRat 23 70) (mkRat 1 3) 3))))))
                (.splitMask 8 29
                  (.splitMask 6 26
                    (.witness (mkRat 1 6) (mkRat 6 35) 2)
                    (.splitMask 1 14
                      (.splitMask 4 21
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.splitMask 8 13
                          (.witness (mkRat 22 45) (mkRat 1 2) 2)
                          (.witness (mkRat 23 70) (mkRat 1 3) 3)))
                      (.splitMask 4 19
                        (.witness (mkRat 3 20) (mkRat 7 45) 3)
                        (.splitMask 5 26
                          (.witness (mkRat 11 45) (mkRat 1 4) 4)
                          (.witness (mkRat 1 4) (mkRat 23 90) 4)))))
                  (.splitMask 6 26
                    (.witness (mkRat 13 80) (mkRat 1 6) 2)
                    (.splitMask 1 13
                      (.witness (mkRat 31 90) (mkRat 7 20) 2)
                      (.witness (mkRat 13 40) (mkRat 23 70) 4)))))
              (.splitMask 7 15
                (.splitMask 8 29
                  (.witness (mkRat 1 6) (mkRat 6 35) 2)
                  (.witness (mkRat 13 80) (mkRat 1 6) 2))
                (.splitMask 8 15
                  (.witness (mkRat 11 70) (mkRat 4 25) 2)
                  (.splitMask 5 14
                    (.witness (mkRat 1 4) (mkRat 23 90) 3)
                    (.splitMask 1 13
                      (.witness (mkRat 11 45) (mkRat 1 4) 3)
                      (.witness (mkRat 7 20) (mkRat 16 45) 2))))))
            (.splitMask 6 27
              (.splitMask 7 30
                (.splitMask 8 23
                  (.witness (mkRat 1 4) (mkRat 23 90) 3)
                  (.witness (mkRat 9 35) (mkRat 13 50) 3))
                (.splitMask 8 29
                  (.splitMask 4 7
                    (.witness (mkRat 7 20) (mkRat 16 45) 4)
                    (.witness (mkRat 4 15) (mkRat 19 70) 3))
                  (.splitMask 1 7
                    (.splitMask 4 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 3)
                      (.witness (mkRat 13 60) (mkRat 11 50) 1))
                    (.splitMask 6 11
                      (.witness (mkRat 1 10) (mkRat 1 9) 4)
                      (.witness (mkRat 13 45) (mkRat 3 10) 1)))))
              (.splitMask 7 15
                (.splitMask 8 30
                  (.splitMask 1 13
                    (.witness (mkRat 1 10) (mkRat 1 9) 4)
                    (.witness (mkRat 4 9) (mkRat 9 20) 3))
                  (.splitMask 1 11
                    (.witness (mkRat 4 15) (mkRat 19 70) 1)
                    (.witness (mkRat 16 35) (mkRat 23 50) 3)))
                (.splitMask 8 27
                  (.splitMask 1 11
                    (.witness (mkRat 13 45) (mkRat 3 10) 1)
                    (.witness (mkRat 7 20) (mkRat 16 45) 2))
                  (.splitMask 1 7
                    (.witness (mkRat 3 10) (mkRat 14 45) 4)
                    (.witness (mkRat 13 90) (mkRat 3 20) 2))))))
          (.splitMask 5 30
            (.splitMask 6 29
              (.splitMask 7 27
                (.splitMask 8 23
                  (.witness (mkRat 31 90) (mkRat 7 20) 3)
                  (.witness (mkRat 17 50) (mkRat 12 35) 3))
                (.splitMask 8 30
                  (.witness (mkRat 23 70) (mkRat 1 3) 3)
                  (.splitMask 1 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 3)
                    (.splitMask 5 22
                      (.witness (mkRat 17 90) (mkRat 1 5) 3)
                      (.witness (mkRat 1 4) (mkRat 23 90) 1)))))
              (.splitMask 7 15
                (.splitMask 8 30
                  (.witness (mkRat 13 40) (mkRat 23 70) 3)
                  (.splitMask 1 7
                    (.witness (mkRat 31 90) (mkRat 7 20) 4)
                    (.witness (mkRat 29 60) (mkRat 17 35) 4)))
                (.splitMask 8 15
                  (.splitMask 1 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 2)
                    (.witness (mkRat 1 6) (mkRat 6 35) 3))
                  (.splitMask 1 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 4)
                    (.witness (mkRat 3 20) (mkRat 7 45) 3)))))
            (.splitMask 6 27
              (.splitMask 7 15
                (.splitMask 8 29
                  (.witness (mkRat 7 20) (mkRat 16 45) 4)
                  (.splitMask 1 13
                    (.witness (mkRat 3 10) (mkRat 14 45) 2)
                    (.witness (mkRat 12 25) (mkRat 29 60) 4)))
                (.splitMask 8 29
                  (.witness (mkRat 4 15) (mkRat 19 70) 3)
                  (.splitMask 1 7
                    (.witness (mkRat 1 10) (mkRat 1 9) 3)
                    (.witness (mkRat 19 50) (mkRat 23 60) 1))))
              (.splitMask 7 23
                (.splitMask 8 30
                  (.witness (mkRat 4 9) (mkRat 9 20) 4)
                  (.witness (mkRat 19 70) (mkRat 11 40) 3))
                (.splitMask 8 27
                  (.witness (mkRat 11 30) (mkRat 13 35) 4)
                  (.witness (mkRat 3 7) (mkRat 13 30) 4))))))))
    (.splitMask 2 15
      (.splitMask 3 15
        (.splitMask 4 29
          (.splitMask 5 29
            (.splitMask 6 23
              (.splitMask 7 23
                (.splitMask 8 30
                  (.witness (mkRat 1 10) (mkRat 1 9) 2)
                  (.splitMask 5 21
                    (.splitMask 7 22
                      (.witness (mkRat 11 90) (mkRat 1 8) 2)
                      (.splitMask 4 25
                        (.splitMask 5 20
                          (.witness (mkRat 1 6) (mkRat 6 35) 3)
                          (.splitMask 3 14
                            (.witness (mkRat 7 30) (mkRat 19 80) 4)
                            (.splitMask 6 22
                              (.witness (mkRat 13 45) (mkRat 3 10) 4)
                              (.witness (mkRat 16 35) (mkRat 23 50) 2))))
                        (.splitMask 3 11
                          (.witness (mkRat 11 60) (mkRat 13 70) 3)
                          (.splitMask 6 22
                            (.witness (mkRat 13 90) (mkRat 3 20) 2)
                            (.witness (mkRat 7 15) (mkRat 33 70) 2)))))
                    (.splitMask 4 25
                      (.splitMask 7 21
                        (.witness (mkRat 1 6) (mkRat 6 35) 3)
                        (.splitMask 3 14
                          (.witness (mkRat 7 30) (mkRat 19 80) 4)
                          (.splitMask 6 22
                            (.witness (mkRat 13 45) (mkRat 3 10) 4)
                            (.witness (mkRat 11 30) (mkRat 13 35) 1))))
                      (.splitMask 2 7
                        (.splitMask 6 19
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.splitMask 2 5
                            (.witness (mkRat 13 45) (mkRat 3 10) 1)
                            (.witness (mkRat 31 90) (mkRat 7 20) 2)))
                        (.splitMask 6 22
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.witness (mkRat 31 90) (mkRat 7 20) 2))))))
                (.splitMask 8 30
                  (.witness (mkRat 4 35) (mkRat 7 60) 2)
                  (.splitMask 5 21
                    (.witness (mkRat 11 90) (mkRat 1 8) 2)
                    (.splitMask 4 25
                      (.witness (mkRat 1 6) (mkRat 6 35) 3)
                      (.splitMask 3 14
                        (.witness (mkRat 7 30) (mkRat 19 80) 4)
                        (.witness (mkRat 9 50) (mkRat 11 60) 3))))))
              (.splitMask 7 23
                (.splitMask 8 15
                  (.splitMask 2 7
                    (.splitMask 4 28
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.splitMask 8 11
                        (.splitMask 2 5
                          (.witness (mkRat 13 45) (mkRat 3 10) 1)
                          (.splitMask 8 9
                            (.witness (mkRat 3 10) (mkRat 14 45) 1)
                            (.splitMask 5 28
                              (.witness (mkRat 31 90) (mkRat 7 20) 2)
                              (.witness (mkRat 7 20) (mkRat 16 45) 2))))
                        (.splitMask 2 6
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.splitMask 5 25
                            (.witness (mkRat 13 90) (mkRat 3 20) 3)
                            (.witness (mkRat 3 20) (mkRat 7 45) 3)))))
                    (.splitMask 4 21
                      (.splitMask 8 11
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.splitMask 4 17
                          (.witness (mkRat 3 10) (mkRat 14 45) 1)
                          (.splitMask 5 13
                            (.witness (mkRat 9 20) (mkRat 41 90) 4)
                            (.witness (mkRat 17 50) (mkRat 12 35) 2))))
                      (.splitMask 8 13
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.splitMask 5 13
                          (.witness (mkRat 9 20) (mkRat 41 90) 4)
                          (.witness (mkRat 7 50) (mkRat 1 7) 3)))))
                  (.splitMask 2 13
                    (.splitMask 4 21
                      (.witness (mkRat 13 45) (mkRat 3 10) 1)
                      (.splitMask 2 12
                        (.witness (mkRat 3 10) (mkRat 14 45) 1)
                        (.splitMask 5 25
                          (.witness (mkRat 13 90) (mkRat 3 20) 3)
                          (.witness (mkRat 3 20) (mkRat 7 45) 3))))
                    (.splitMask 4 25
                      (.witness (mkRat 3 10) (mkRat 14 45) 1)
                      (.splitMask 5 28
                        (.witness (mkRat 31 90) (mkRat 7 20) 2)
                        (.witness (mkRat 7 20) (mkRat 16 45) 2)))))
                (.splitMask 8 29
                  (.splitMask 3 14
                    (.splitMask 5 25
                      (.witness (mkRat 11 45) (mkRat 1 4) 4)
                      (.witness (mkRat 1 4) (mkRat 23 90) 4))
                    (.splitMask 4 25
                      (.splitMask 8 28
                        (.witness (mkRat 4 9) (mkRat 9 20) 2)
                        (.splitMask 5 13
                          (.witness (mkRat 13 45) (mkRat 3 10) 4)
                          (.witness (mkRat 9 70) (mkRat 2 15) 2)))
                      (.splitMask 8 28
                        (.witness (mkRat 13 60) (mkRat 11 50) 3)
                        (.splitMask 5 21
                          (.witness (mkRat 17 90) (mkRat 1 5) 3)
                          (.witness (mkRat 11 30) (mkRat 13 35) 1)))))
                  (.splitMask 3 7
                    (.splitMask 4 25
                      (.witness (mkRat 4 9) (mkRat 9 20) 2)
                      (.splitMask 3 6
                        (.witness (mkRat 8 35) (mkRat 7 30) 3)
                        (.witness (mkRat 13 60) (mkRat 11 50) 3)))
                    (.splitMask 5 21
                      (.witness (mkRat 9 70) (mkRat 2 15) 2)
                      (.witness (mkRat 3 8) (mkRat 17 45) 1))))))
            (.splitMask 6 23
              (.splitMask 7 30
                (.splitMask 8 30
                  (.witness (mkRat 7 60) (mkRat 3 25) 2)
                  (.witness (mkRat 11 90) (mkRat 1 8) 2))
                (.splitMask 8 15
                  (.splitMask 4 25
                    (.witness (mkRat 1 6) (mkRat 6 35) 3)
                    (.splitMask 3 11
                      (.witness (mkRat 9 50) (mkRat 11 60) 3)
                      (.splitMask 6 22
                        (.witness (mkRat 13 90) (mkRat 3 20) 2)
                        (.witness (mkRat 12 25) (mkRat 29 60) 2))))
                  (.splitMask 3 14
                    (.witness (mkRat 7 30) (mkRat 19 80) 4)
                    (.splitMask 2 13
                      (.witness (mkRat 7 15) (mkRat 33 70) 3)
                      (.witness (mkRat 17 50) (mkRat 12 35) 1)))))
              (.splitMask 7 30
                (.splitMask 8 29
                  (.splitMask 3 14
                    (.witness (mkRat 11 45) (mkRat 1 4) 4)
                    (.splitMask 8 25
                      (.witness (mkRat 9 70) (mkRat 2 15) 2)
                      (.witness (mkRat 11 30) (mkRat 13 35) 1)))
                  (.splitMask 3 13
                    (.witness (mkRat 9 70) (mkRat 2 15) 2)
                    (.witness (mkRat 11 30) (mkRat 13 35) 1)))
                (.splitMask 8 30
                  (.splitMask 2 11
                    (.witness (mkRat 9 20) (mkRat 41 90) 4)
                    (.witness (mkRat 23 70) (mkRat 1 3) 2))
                  (.splitMask 2 11
                    (.witness (mkRat 16 35) (mkRat 23 50) 4)
                    (.splitMask 3 11
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.witness (mkRat 12 25) (mkRat 29 60) 3)))))))
          (.splitMask 5 30
            (.splitMask 6 23
              (.splitMask 7 29
                (.splitMask 8 15
                  (.witness (mkRat 1 6) (mkRat 6 35) 3)
                  (.splitMask 2 13
                    (.witness (mkRat 13 80) (mkRat 1 6) 3)
                    (.splitMask 3 7
                      (.witness (mkRat 27 80) (mkRat 17 50) 1)
                      (.witness (mkRat 29 60) (mkRat 17 35) 1))))
                (.splitMask 8 29
                  (.splitMask 2 13
                    (.witness (mkRat 11 70) (mkRat 4 25) 3)
                    (.splitMask 6 7
                      (.witness (mkRat 19 60) (mkRat 8 25) 1)
                      (.splitMask 3 11
                        (.witness (mkRat 31 90) (mkRat 7 20) 4)
                        (.splitMask 5 14
                          (.witness (mkRat 17 90) (mkRat 1 5) 1)
                          (.witness (mkRat 3 7) (mkRat 13 30) 1)))))
                  (.splitMask 2 7
                    (.splitMask 3 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.splitMask 6 21
                        (.witness (mkRat 1 6) (mkRat 6 35) 4)
                        (.splitMask 5 28
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 13 45) (mkRat 3 10) 4))))
                    (.splitMask 6 7
                      (.witness (mkRat 31 90) (mkRat 7 20) 2)
                      (.splitMask 5 28
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 9 70) (mkRat 2 15) 3))))))
              (.splitMask 7 30
                (.splitMask 8 15
                  (.splitMask 3 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 2)
                    (.splitMask 5 22
                      (.splitMask 7 26
                        (.witness (mkRat 13 90) (mkRat 3 20) 2)
                        (.splitMask 8 11
                          (.witness (mkRat 17 90) (mkRat 1 5) 3)
                          (.witness (mkRat 9 20) (mkRat 41 90) 2)))
                      (.splitMask 2 11
                        (.witness (mkRat 11 30) (mkRat 13 35) 2)
                        (.splitMask 7 22
                          (.witness (mkRat 17 90) (mkRat 1 5) 4)
                          (.witness (mkRat 3 10) (mkRat 14 45) 4)))))
                  (.splitMask 2 11
                    (.splitMask 3 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 4)
                      (.splitMask 7 28
                        (.witness (mkRat 3 20) (mkRat 7 45) 4)
                        (.witness (mkRat 13 80) (mkRat 1 6) 4)))
                    (.splitMask 7 22
                      (.witness (mkRat 3 20) (mkRat 7 45) 3)
                      (.witness (mkRat 9 50) (mkRat 11 60) 4))))
                (.splitMask 8 29
                  (.splitMask 2 13
                    (.witness (mkRat 3 20) (mkRat 7 45) 3)
                    (.witness (mkRat 19 60) (mkRat 8 25) 1))
                  (.splitMask 2 14
                    (.witness (mkRat 31 90) (mkRat 7 20) 2)
                    (.witness (mkRat 9 50) (mkRat 11 60) 4)))))
            (.splitMask 6 29
              (.splitMask 7 15
                (.splitMask 8 27
                  (.splitMask 3 11
                    (.witness (mkRat 17 90) (mkRat 1 5) 3)
                    (.splitMask 2 13
                      (.splitMask 8 19
                        (.witness (mkRat 4 15) (mkRat 19 70) 1)
                        (.splitMask 7 14
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.splitMask 6 25
                            (.witness (mkRat 1 10) (mkRat 1 9) 3)
                            (.witness (mkRat 13 45) (mkRat 3 10) 1))))
                      (.splitMask 8 25
                        (.witness (mkRat 7 15) (mkRat 33 70) 4)
                        (.splitMask 7 11
                          (.witness (mkRat 3 10) (mkRat 14 45) 4)
                          (.witness (mkRat 11 30) (mkRat 13 35) 2)))))
                  (.splitMask 2 11
                    (.witness (mkRat 7 15) (mkRat 33 70) 4)
                    (.splitMask 3 14
                      (.witness (mkRat 4 15) (mkRat 19 70) 1)
                      (.splitMask 6 28
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.witness (mkRat 4 9) (mkRat 9 20) 3)))))
                (.splitMask 8 15
                  (.splitMask 2 11
                    (.witness (mkRat 11 30) (mkRat 13 35) 2)
                    (.splitMask 6 25
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.splitMask 8 11
                        (.witness (mkRat 13 45) (mkRat 3 10) 1)
                        (.witness (mkRat 3 10) (mkRat 14 45) 1))))
                  (.splitMask 2 14
                    (.witness (mkRat 29 80) (mkRat 11 30) 2)
                    (.witness (mkRat 23 50) (mkRat 37 80) 4))))
              (.splitMask 7 23
                (.splitMask 8 15
                  (.splitMask 2 7
                    (.witness (mkRat 17 90) (mkRat 1 5) 4)
                    (.splitMask 8 11
                      (.witness (mkRat 13 45) (mkRat 3 10) 1)
                      (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                  (.splitMask 2 13
                    (.witness (mkRat 13 45) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 14 45) 1)))
                (.splitMask 8 23
                  (.splitMask 3 13
                    (.witness (mkRat 13 45) (mkRat 3 10) 4)
                    (.witness (mkRat 19 50) (mkRat 23 60) 1))
                  (.splitMask 3 13
                    (.witness (mkRat 13 90) (mkRat 3 20) 2)
                    (.witness (mkRat 4 9) (mkRat 9 20) 2)))))))
        (.splitMask 4 30
          (.splitMask 5 23
            (.splitMask 6 29
              (.splitMask 7 15
                (.splitMask 8 27
                  (.witness (mkRat 17 90) (mkRat 1 5) 3)
                  (.splitMask 6 21
                    (.splitMask 7 13
                      (.witness (mkRat 11 60) (mkRat 13 70) 3)
                      (.splitMask 6 5
                        (.witness (mkRat 3 14) (mkRat 13 60) 3)
                        (.witness (mkRat 23 60) (mkRat 27 70) 1)))
                    (.splitMask 7 11
                      (.witness (mkRat 3 14) (mkRat 13 60) 3)
                      (.witness (mkRat 23 60) (mkRat 27 70) 1))))
                (.splitMask 8 15
                  (.splitMask 6 21
                    (.witness (mkRat 11 60) (mkRat 13 70) 3)
                    (.splitMask 4 22
                      (.witness (mkRat 13 90) (mkRat 3 20) 2)
                      (.witness (mkRat 12 25) (mkRat 29 60) 2)))
                  (.splitMask 6 13
                    (.witness (mkRat 3 14) (mkRat 13 60) 3)
                    (.witness (mkRat 23 60) (mkRat 27 70) 1))))
              (.splitMask 7 29
                (.splitMask 8 15
                  (.witness (mkRat 11 60) (mkRat 13 70) 3)
                  (.splitMask 4 26
                    (.witness (mkRat 9 20) (mkRat 41 90) 2)
                    (.witness (mkRat 23 50) (mkRat 37 80) 2)))
                (.splitMask 8 30
                  (.witness (mkRat 3 14) (mkRat 13 60) 3)
                  (.witness (mkRat 23 60) (mkRat 27 70) 1))))
            (.splitMask 6 23
              (.splitMask 7 29
                (.splitMask 8 15
                  (.witness (mkRat 9 50) (mkRat 11 60) 3)
                  (.splitMask 2 11
                    (.splitMask 7 25
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.splitMask 4 28
                        (.witness (mkRat 7 30) (mkRat 19 80) 4)
                        (.splitMask 2 3
                          (.witness (mkRat 22 45) (mkRat 1 2) 1)
                          (.witness (mkRat 4 9) (mkRat 9 20) 3))))
                    (.splitMask 4 22
                      (.witness (mkRat 12 25) (mkRat 29 60) 1)
                      (.witness (mkRat 17 50) (mkRat 12 35) 1))))
                (.splitMask 8 29
                  (.splitMask 2 11
                    (.witness (mkRat 17 90) (mkRat 1 5) 1)
                    (.splitMask 4 28
                      (.witness (mkRat 7 30) (mkRat 19 80) 4)
                      (.splitMask 8 21
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.witness (mkRat 1 4) (mkRat 23 90) 2))))
                  (.splitMask 6 7
                    (.witness (mkRat 13 60) (mkRat 11 50) 3)
                    (.witness (mkRat 19 50) (mkRat 23 60) 1))))
              (.splitMask 7 27
                (.splitMask 8 30
                  (.witness (mkRat 13 60) (mkRat 11 50) 3)
                  (.splitMask 4 26
                    (.witness (mkRat 13 45) (mkRat 3 10) 4)
                    (.splitMask 2 14
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)
                      (.witness (mkRat 1 6) (mkRat 6 35) 4))))
                (.splitMask 8 23
                  (.witness (mkRat 19 50) (mkRat 23 60) 1)
                  (.witness (mkRat 5 12) (mkRat 21 50) 1)))))
          (.splitMask 5 15
            (.splitMask 6 30
              (.splitMask 7 27
                (.splitMask 8 23
                  (.witness (mkRat 13 45) (mkRat 3 10) 4)
                  (.splitMask 5 7
                    (.witness (mkRat 13 90) (mkRat 3 20) 2)
                    (.splitMask 6 14
                      (.witness (mkRat 8 35) (mkRat 7 30) 3)
                      (.splitMask 2 13
                        (.witness (mkRat 1 10) (mkRat 1 9) 3)
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)))))
                (.splitMask 8 23
                  (.witness (mkRat 17 60) (mkRat 2 7) 4)
                  (.splitMask 2 11
                    (.witness (mkRat 13 90) (mkRat 3 20) 4)
                    (.witness (mkRat 3 7) (mkRat 13 30) 3))))
              (.splitMask 7 30
                (.splitMask 8 23
                  (.witness (mkRat 11 30) (mkRat 13 35) 1)
                  (.splitMask 5 14
                    (.witness (mkRat 22 45) (mkRat 1 2) 2)
                    (.witness (mkRat 11 45) (mkRat 1 4) 4)))
                (.splitMask 8 30
                  (.splitMask 2 13
                    (.witness (mkRat 1 10) (mkRat 1 9) 3)
                    (.splitMask 5 7
                      (.witness (mkRat 1 10) (mkRat 1 9) 4)
                      (.witness (mkRat 4 9) (mkRat 9 20) 1)))
                  (.splitMask 2 14
                    (.witness (mkRat 3 10) (mkRat 14 45) 4)
                    (.witness (mkRat 12 25) (mkRat 29 60) 4)))))
            (.splitMask 6 15
              (.splitMask 7 30
                (.splitMask 8 15
                  (.witness (mkRat 22 45) (mkRat 1 2) 2)
                  (.witness (mkRat 11 45) (mkRat 1 4) 4))
                (.splitMask 8 30
                  (.witness (mkRat 8 35) (mkRat 7 30) 3)
                  (.witness (mkRat 4 15) (mkRat 19 70) 4)))
              (.splitMask 7 27
                (.splitMask 8 15
                  (.witness (mkRat 13 90) (mkRat 3 20) 2)
                  (.witness (mkRat 7 50) (mkRat 1 7) 2))
                (.splitMask 8 30
                  (.witness (mkRat 4 9) (mkRat 9 20) 2)
                  (.witness (mkRat 9 70) (mkRat 2 15) 2)))))))
      (.splitMask 3 29
        (.splitMask 4 15
          (.splitMask 5 15
            (.splitMask 6 27
              (.splitMask 7 27
                (.splitMask 8 30
                  (.witness (mkRat 1 10) (mkRat 1 9) 3)
                  (.splitMask 4 14
                    (.splitMask 6 19
                      (.witness (mkRat 17 90) (mkRat 1 5) 1)
                      (.splitMask 4 6
                        (.witness (mkRat 3 10) (mkRat 14 45) 4)
                        (.splitMask 5 7
                          (.witness (mkRat 7 20) (mkRat 16 45) 3)
                          (.witness (mkRat 16 35) (mkRat 23 50) 1))))
                    (.splitMask 6 25
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)
                      (.splitMask 5 7
                        (.witness (mkRat 5 14) (mkRat 9 25) 3)
                        (.witness (mkRat 16 35) (mkRat 23 50) 1)))))
                (.splitMask 8 30
                  (.witness (mkRat 4 35) (mkRat 7 60) 3)
                  (.splitMask 5 11
                    (.witness (mkRat 11 90) (mkRat 1 8) 3)
                    (.splitMask 3 25
                      (.witness (mkRat 31 90) (mkRat 7 20) 4)
                      (.witness (mkRat 7 30) (mkRat 19 80) 1)))))
              (.splitMask 7 27
                (.splitMask 8 29
                  (.splitMask 4 14
                    (.witness (mkRat 17 90) (mkRat 1 5) 1)
                    (.splitMask 8 13
                      (.witness (mkRat 3 10) (mkRat 14 45) 4)
                      (.splitMask 5 7
                        (.witness (mkRat 7 20) (mkRat 16 45) 3)
                        (.witness (mkRat 4 9) (mkRat 9 20) 1))))
                  (.splitMask 4 7
                    (.witness (mkRat 3 10) (mkRat 14 45) 4)
                    (.splitMask 5 7
                      (.witness (mkRat 7 20) (mkRat 16 45) 3)
                      (.witness (mkRat 4 9) (mkRat 9 20) 1))))
                (.splitMask 8 27
                  (.splitMask 3 21
                    (.witness (mkRat 13 90) (mkRat 3 20) 4)
                    (.splitMask 4 7
                      (.witness (mkRat 3 7) (mkRat 13 30) 3)
                      (.witness (mkRat 5 12) (mkRat 21 50) 3)))
                  (.splitMask 5 11
                    (.witness (mkRat 13 30) (mkRat 7 16) 1)
                    (.splitMask 3 25
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.witness (mkRat 11 45) (mkRat 1 4) 1))))))
            (.splitMask 6 15
              (.splitMask 7 27
                (.splitMask 8 30
                  (.witness (mkRat 4 9) (mkRat 9 20) 1)
                  (.witness (mkRat 16 35) (mkRat 23 50) 1))
                (.splitMask 8 29
                  (.splitMask 4 11
                    (.witness (mkRat 11 30) (mkRat 13 35) 3)
                    (.splitMask 8 13
                      (.witness (mkRat 7 15) (mkRat 33 70) 1)
                      (.witness (mkRat 9 50) (mkRat 11 60) 1)))
                  (.splitMask 4 7
                    (.witness (mkRat 7 15) (mkRat 33 70) 1)
                    (.witness (mkRat 29 80) (mkRat 11 30) 3))))
              (.splitMask 7 23
                (.splitMask 8 30
                  (.witness (mkRat 13 30) (mkRat 7 16) 1)
                  (.splitMask 4 7
                    (.witness (mkRat 19 60) (mkRat 8 25) 4)
                    (.splitMask 3 13
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.splitMask 7 7
                        (.witness (mkRat 13 45) (mkRat 3 10) 2)
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)))))
                (.splitMask 8 30
                  (.witness (mkRat 7 60) (mkRat 3 25) 3)
                  (.witness (mkRat 11 90) (mkRat 1 8) 3)))))
          (.splitMask 5 15
            (.splitMask 6 23
              (.splitMask 7 27
                (.splitMask 8 29
                  (.witness (mkRat 17 90) (mkRat 1 5) 1)
                  (.splitMask 6 21
                    (.witness (mkRat 3 10) (mkRat 14 45) 4)
                    (.splitMask 5 7
                      (.witness (mkRat 5 14) (mkRat 9 25) 3)
                      (.witness (mkRat 23 50) (mkRat 37 80) 1))))
                (.splitMask 8 15
                  (.splitMask 3 21
                    (.witness (mkRat 7 20) (mkRat 16 45) 1)
                    (.splitMask 8 14
                      (.witness (mkRat 4 9) (mkRat 9 20) 3)
                      (.splitMask 5 14
                        (.witness (mkRat 22 45) (mkRat 1 2) 1)
                        (.witness (mkRat 1 4) (mkRat 23 90) 2))))
                  (.splitMask 3 25
                    (.witness (mkRat 4 9) (mkRat 9 20) 3)
                    (.splitMask 5 14
                      (.witness (mkRat 22 45) (mkRat 1 2) 1)
                      (.witness (mkRat 1 4) (mkRat 23 90) 2)))))
              (.splitMask 7 27
                (.splitMask 8 15
                  (.witness (mkRat 3 10) (mkRat 14 45) 4)
                  (.splitMask 5 7
                    (.witness (mkRat 7 20) (mkRat 16 45) 3)
                    (.splitMask 3 28
                      (.witness (mkRat 7 30) (mkRat 19 80) 3)
                      (.witness (mkRat 13 40) (mkRat 23 70) 1))))
                (.splitMask 8 27
                  (.witness (mkRat 11 60) (mkRat 13 70) 1)
                  (.witness (mkRat 3 14) (mkRat 13 60) 1))))
            (.splitMask 6 29
              (.splitMask 7 27
                (.splitMask 8 23
                  (.witness (mkRat 7 20) (mkRat 16 45) 3)
                  (.splitMask 7 19
                    (.witness (mkRat 19 60) (mkRat 8 25) 4)
                    (.witness (mkRat 19 50) (mkRat 23 60) 2)))
                (.splitMask 8 15
                  (.witness (mkRat 19 60) (mkRat 8 25) 4)
                  (.witness (mkRat 29 90) (mkRat 13 40) 4)))
              (.splitMask 7 30
                (.splitMask 8 29
                  (.witness (mkRat 11 30) (mkRat 13 35) 3)
                  (.witness (mkRat 29 80) (mkRat 11 30) 3))
                (.splitMask 8 15
                  (.witness (mkRat 7 15) (mkRat 33 70) 1)
                  (.witness (mkRat 9 50) (mkRat 11 60) 1))))))
        (.splitMask 4 23
          (.splitMask 5 23
            (.splitMask 6 15
              (.splitMask 7 15
                (.splitMask 8 30
                  (.witness (mkRat 1 10) (mkRat 1 9) 4)
                  (.splitMask 4 7
                    (.splitMask 6 14
                      (.witness (mkRat 13 45) (mkRat 3 10) 2)
                      (.splitMask 4 5
                        (.witness (mkRat 3 10) (mkRat 14 45) 2)
                        (.splitMask 7 14
                          (.witness (mkRat 11 45) (mkRat 1 4) 1)
                          (.witness (mkRat 7 30) (mkRat 19 80) 1))))
                    (.splitMask 6 11
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.splitMask 5 22
                        (.witness (mkRat 3 20) (mkRat 7 45) 1)
                        (.witness (mkRat 4 15) (mkRat 19 70) 1)))))
                (.splitMask 8 30
                  (.witness (mkRat 4 35) (mkRat 7 60) 4)
                  (.splitMask 5 22
                    (.witness (mkRat 31 90) (mkRat 7 20) 2)
                    (.witness (mkRat 7 20) (mkRat 16 45) 2))))
              (.splitMask 7 23
                (.splitMask 8 27
                  (.splitMask 5 21
                    (.witness (mkRat 13 45) (mkRat 3 10) 1)
                    (.witness (mkRat 5 14) (mkRat 9 25) 2))
                  (.splitMask 5 22
                    (.witness (mkRat 23 70) (mkRat 1 3) 4)
                    (.splitMask 4 22
                      (.witness (mkRat 17 90) (mkRat 1 5) 4)
                      (.witness (mkRat 13 90) (mkRat 3 20) 3))))
                (.splitMask 8 29
                  (.splitMask 4 7
                    (.witness (mkRat 13 45) (mkRat 3 10) 2)
                    (.splitMask 8 21
                      (.witness (mkRat 3 10) (mkRat 14 45) 2)
                      (.splitMask 5 22
                        (.witness (mkRat 22 45) (mkRat 1 2) 3)
                        (.witness (mkRat 1 4) (mkRat 23 90) 2))))
                  (.splitMask 4 21
                    (.witness (mkRat 3 10) (mkRat 14 45) 2)
                    (.witness (mkRat 11 45) (mkRat 1 4) 1)))))
            (.splitMask 6 30
              (.splitMask 7 23
                (.splitMask 8 27
                  (.witness (mkRat 13 45) (mkRat 3 10) 1)
                  (.splitMask 4 19
                    (.witness (mkRat 13 90) (mkRat 3 20) 3)
                    (.witness (mkRat 11 80) (mkRat 7 50) 3)))
                (.splitMask 8 29
                  (.witness (mkRat 9 70) (mkRat 2 15) 4)
                  (.witness (mkRat 3 7) (mkRat 13 30) 3)))
              (.splitMask 7 30
                (.splitMask 8 23
                  (.witness (mkRat 22 45) (mkRat 1 2) 1)
                  (.witness (mkRat 11 30) (mkRat 13 35) 2))
                (.splitMask 8 27
                  (.witness (mkRat 31 90) (mkRat 7 20) 2)
                  (.witness (mkRat 4 9) (mkRat 9 20) 3)))))
          (.splitMask 5 29
            (.splitMask 6 27
              (.splitMask 7 23
                (.splitMask 8 15
                  (.witness (mkRat 17 90) (mkRat 1 5) 4)
                  (.splitMask 6 11
                    (.witness (mkRat 3 10) (mkRat 14 45) 1)
                    (.splitMask 5 25
                      (.witness (mkRat 13 90) (mkRat 3 20) 3)
                      (.witness (mkRat 3 20) (mkRat 7 45) 3))))
                (.splitMask 8 23
                  (.splitMask 5 21
                    (.witness (mkRat 3 10) (mkRat 14 45) 2)
                    (.witness (mkRat 1 8) (mkRat 9 70) 3))
                  (.splitMask 5 28
                    (.witness (mkRat 22 45) (mkRat 1 2) 4)
                    (.witness (mkRat 8 35) (mkRat 7 30) 1))))
              (.splitMask 7 23
                (.splitMask 8 29
                  (.witness (mkRat 3 10) (mkRat 14 45) 1)
                  (.splitMask 7 22
                    (.witness (mkRat 1 4) (mkRat 23 90) 2)
                    (.witness (mkRat 4 15) (mkRat 19 70) 2)))
                (.splitMask 8 27
                  (.witness (mkRat 1 4) (mkRat 23 90) 2)
                  (.witness (mkRat 4 15) (mkRat 19 70) 2))))
            (.splitMask 6 30
              (.splitMask 7 15
                (.splitMask 8 29
                  (.witness (mkRat 13 45) (mkRat 3 10) 2)
                  (.witness (mkRat 3 20) (mkRat 7 45) 1))
                (.splitMask 8 29
                  (.witness (mkRat 13 90) (mkRat 3 20) 3)
                  (.witness (mkRat 13 90) (mkRat 3 20) 4)))
              (.splitMask 7 15
                (.splitMask 8 23
                  (.witness (mkRat 3 10) (mkRat 14 45) 2)
                  (.witness (mkRat 31 90) (mkRat 7 20) 4))
                (.splitMask 8 29
                  (.witness (mkRat 22 45) (mkRat 1 2) 3)
                  (.witness (mkRat 22 45) (mkRat 1 2) 4)))))))))

def certTree_K11_d2_505 : TightCertTree 11 :=
.split 7 [
    .split 0 [
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 6 [
                        .split 10 [
                            .split 2 [
                                .split 8 [
                                    .split 5 [
                                        .split 3 [
                                            .diag 0,
                                            .witness (mkRat 17 72) (mkRat 5 21) 1
                                          ],
                                        .witness (mkRat 7 44) (mkRat 1 6) 1
                                      ],
                                    .witness (mkRat 13 60) (mkRat 7 32) 1
                                  ],
                                .witness (mkRat 19 54) (mkRat 17 48) 1
                              ],
                            .witness (mkRat 5 11) (mkRat 11 24) 1
                          ],
                        .witness (mkRat 19 66) (mkRat 7 24) 1
                      ],
                    .witness (mkRat 25 84) (mkRat 3 10) 1
                  ],
                .split 9 [
                    .split 6 [
                        .witness (mkRat 5 24) (mkRat 7 33) 1,
                        .split 5 [
                            .witness (mkRat 5 12) (mkRat 14 33) 1,
                            .split 10 [
                                .split 3 [
                                    .witness (mkRat 3 22) (mkRat 5 36) 1,
                                    .split 2 [
                                        .witness (mkRat 7 48) (mkRat 4 27) 1,
                                        .witness (mkRat 23 72) (mkRat 9 28) 1
                                      ]
                                  ],
                                .witness (mkRat 5 11) (mkRat 11 24) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 1 5) (mkRat 17 84) 1
                  ]
              ],
            .witness (mkRat 31 66) (mkRat 17 36) 1
          ],
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 10 [
                        .witness (mkRat 1 24) (mkRat 1 22) 1,
                        .split 5 [
                            .witness (mkRat 1 12) (mkRat 1 11) 1,
                            .split 6 [
                                .split 3 [
                                    .witness (mkRat 13 36) (mkRat 4 11) 1,
                                    .split 2 [
                                        .witness (mkRat 5 28) (mkRat 13 72) 1,
                                        .witness (mkRat 19 54) (mkRat 17 48) 1
                                      ]
                                  ],
                                .witness (mkRat 19 66) (mkRat 7 24) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 25 84) (mkRat 3 10) 1
                  ],
                .split 9 [
                    .split 10 [
                        .witness (mkRat 1 24) (mkRat 1 22) 1,
                        .split 6 [
                            .witness (mkRat 5 24) (mkRat 7 33) 1,
                            .split 2 [
                                .witness (mkRat 7 48) (mkRat 4 27) 1,
                                .split 8 [
                                    .witness (mkRat 9 32) (mkRat 17 60) 1,
                                    .split 5 [
                                        .split 3 [
                                            .diag 1,
                                            .witness (mkRat 17 72) (mkRat 5 21) 1
                                          ],
                                        .witness (mkRat 43 132) (mkRat 1 3) 1
                                      ]
                                  ]
                              ]
                          ]
                      ],
                    .witness (mkRat 1 5) (mkRat 17 84) 1
                  ]
              ],
            .witness (mkRat 1 36) (mkRat 1 33) 1
          ]
      ],
    .split 3 [
        .witness (mkRat 4 33) (mkRat 1 8) 1,
        .split 1 [
            .split 5 [
                .witness (mkRat 17 72) (mkRat 5 21) 1,
                .split 9 [
                    .split 8 [
                        .split 2 [
                            .witness (mkRat 7 44) (mkRat 1 6) 1,
                            .split 6 [
                                .witness (mkRat 19 54) (mkRat 17 48) 1,
                                .witness (mkRat 9 32) (mkRat 17 60) 1
                              ]
                          ],
                        .split 2 [
                            .split 6 [
                                .witness (mkRat 13 60) (mkRat 7 32) 1,
                                .witness (mkRat 7 48) (mkRat 4 27) 1
                              ],
                            .witness (mkRat 43 132) (mkRat 1 3) 1
                          ]
                      ],
                    .split 4 [
                        .witness (mkRat 25 84) (mkRat 3 10) 1,
                        .witness (mkRat 1 5) (mkRat 17 84) 1
                      ]
                  ]
              ],
            .split 0 [
                .witness (mkRat 31 66) (mkRat 17 36) 1,
                .witness (mkRat 1 36) (mkRat 1 33) 1
              ]
          ]
      ]
  ]

def stepTree_K11_2_4_j0_505 : TightCertTree 11 :=
.split 7 [
    .split 0 [
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 6 [
                        .split 10 [
                            .split 2 [
                                .split 8 [
                                    .split 5 [
                                        .split 3 [
                                            .diag 0,
                                            .witness (mkRat 17 72) (mkRat 5 21) 1
                                          ],
                                        .witness (mkRat 7 44) (mkRat 1 6) 1
                                      ],
                                    .witness (mkRat 13 60) (mkRat 7 32) 1
                                  ],
                                .witness (mkRat 19 54) (mkRat 17 48) 1
                              ],
                            .witness (mkRat 5 11) (mkRat 11 24) 1
                          ],
                        .witness (mkRat 19 66) (mkRat 7 24) 1
                      ],
                    .witness (mkRat 25 84) (mkRat 3 10) 1
                  ],
                .split 9 [
                    .split 6 [
                        .witness (mkRat 5 24) (mkRat 7 33) 1,
                        .split 5 [
                            .witness (mkRat 5 12) (mkRat 14 33) 1,
                            .split 10 [
                                .split 3 [
                                    .witness (mkRat 3 22) (mkRat 5 36) 1,
                                    .split 2 [
                                        .witness (mkRat 7 48) (mkRat 4 27) 1,
                                        .witness (mkRat 23 72) (mkRat 9 28) 1
                                      ]
                                  ],
                                .witness (mkRat 5 11) (mkRat 11 24) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 1 5) (mkRat 17 84) 1
                  ]
              ],
            .witness (mkRat 31 66) (mkRat 17 36) 1
          ],
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 10 [
                        .witness (mkRat 1 24) (mkRat 1 22) 1,
                        .split 5 [
                            .witness (mkRat 1 12) (mkRat 1 11) 1,
                            .split 6 [
                                .split 3 [
                                    .witness (mkRat 13 36) (mkRat 4 11) 1,
                                    .split 2 [
                                        .witness (mkRat 5 28) (mkRat 13 72) 1,
                                        .witness (mkRat 19 54) (mkRat 17 48) 1
                                      ]
                                  ],
                                .witness (mkRat 19 66) (mkRat 7 24) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 25 84) (mkRat 3 10) 1
                  ],
                .split 9 [
                    .split 10 [
                        .witness (mkRat 1 24) (mkRat 1 22) 1,
                        .split 6 [
                            .witness (mkRat 5 24) (mkRat 7 33) 1,
                            .split 2 [
                                .witness (mkRat 7 48) (mkRat 4 27) 1,
                                .split 8 [
                                    .witness (mkRat 9 32) (mkRat 17 60) 1,
                                    .split 5 [
                                        .split 3 [
                                            .diag 1,
                                            .witness (mkRat 17 72) (mkRat 5 21) 1
                                          ],
                                        .witness (mkRat 43 132) (mkRat 1 3) 1
                                      ]
                                  ]
                              ]
                          ]
                      ],
                    .witness (mkRat 1 5) (mkRat 17 84) 1
                  ]
              ],
            .witness (mkRat 1 36) (mkRat 1 33) 1
          ]
      ],
    .split 3 [
        .witness (mkRat 4 33) (mkRat 1 8) 1,
        .split 1 [
            .split 5 [
                .witness (mkRat 17 72) (mkRat 5 21) 1,
                .split 9 [
                    .split 8 [
                        .split 2 [
                            .witness (mkRat 7 44) (mkRat 1 6) 1,
                            .split 6 [
                                .witness (mkRat 19 54) (mkRat 17 48) 1,
                                .witness (mkRat 9 32) (mkRat 17 60) 1
                              ]
                          ],
                        .split 2 [
                            .split 6 [
                                .witness (mkRat 13 60) (mkRat 7 32) 1,
                                .witness (mkRat 7 48) (mkRat 4 27) 1
                              ],
                            .witness (mkRat 43 132) (mkRat 1 3) 1
                          ]
                      ],
                    .split 4 [
                        .witness (mkRat 25 84) (mkRat 3 10) 1,
                        .witness (mkRat 1 5) (mkRat 17 84) 1
                      ]
                  ]
              ],
            .split 0 [
                .witness (mkRat 31 66) (mkRat 17 36) 1,
                .witness (mkRat 1 36) (mkRat 1 33) 1
              ]
          ]
      ]
  ]

def stepTree_K11_2_4_j1_505 : TightCertTree 11 :=
.split 7 [
    .split 0 [
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 6 [
                        .split 10 [
                            .split 2 [
                                .split 8 [
                                    .split 5 [
                                        .split 3 [
                                            .diag 0,
                                            .witness (mkRat 1 84) (mkRat 1 72) 1
                                          ],
                                        .witness (mkRat 5 66) (mkRat 1 12) 3
                                      ],
                                    .witness (mkRat 1 32) (mkRat 1 30) 3
                                  ],
                                .witness (mkRat 11 108) (mkRat 5 48) 1
                              ],
                            .witness (mkRat 9 44) (mkRat 5 24) 1
                          ],
                        .witness (mkRat 5 132) (mkRat 1 24) 1
                      ],
                    .witness (mkRat 1 21) (mkRat 1 20) 1
                  ],
                .split 9 [
                    .split 6 [
                        .witness (mkRat 5 132) (mkRat 1 24) 3,
                        .split 5 [
                            .witness (mkRat 1 6) (mkRat 23 132) 1,
                            .split 10 [
                                .split 3 [
                                    .witness (mkRat 1 9) (mkRat 5 44) 3,
                                    .split 2 [
                                        .witness (mkRat 11 108) (mkRat 5 48) 3,
                                        .witness (mkRat 5 72) (mkRat 1 14) 1
                                      ]
                                  ],
                                .witness (mkRat 9 44) (mkRat 5 24) 1
                              ]
                          ]
                      ],
                    .witness (mkRat 1 21) (mkRat 1 20) 3
                  ]
              ],
            .witness (mkRat 29 132) (mkRat 2 9) 1
          ],
        .split 1 [
            .split 4 [
                .split 9 [
                    .split 6 [
                        .split 5 [
                            .witness (mkRat 1 6) (mkRat 23 132) 3,
                            .split 10 [
                                .witness (mkRat 9 44) (mkRat 5 24) 3,
                                .split 3 [
                                    .witness (mkRat 1 9) (mkRat 5 44) 1,
                                    .split 2 [
                                        .witness (mkRat 5 72) (mkRat 1 14) 3,
                                        .witness (mkRat 11 108) (mkRat 5 48) 1
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 5 132) (mkRat 1 24) 1
                      ],
                    .witness (mkRat 1 21) (mkRat 1 20) 1
                  ],
                .split 9 [
                    .split 6 [
                        .witness (mkRat 5 132) (mkRat 1 24) 3,
                        .split 10 [
                            .witness (mkRat 9 44) (mkRat 5 24) 3,
                            .split 2 [
                                .witness (mkRat 11 108) (mkRat 5 48) 3,
                                .split 8 [
                                    .witness (mkRat 1 32) (mkRat 1 30) 1,
                                    .split 5 [
                                        .split 3 [
                                            .diag 1,
                                            .witness (mkRat 1 84) (mkRat 1 72) 1
                                          ],
                                        .witness (mkRat 5 66) (mkRat 1 12) 1
                                      ]
                                  ]
                              ]
                          ]
                      ],
                    .witness (mkRat 1 21) (mkRat 1 20) 3
                  ]
              ],
            .witness (mkRat 29 132) (mkRat 2 9) 3
          ]
      ],
    .split 3 [
        .witness (mkRat 4 33) (mkRat 1 8) 1,
        .split 1 [
            .split 5 [
                .witness (mkRat 1 84) (mkRat 1 72) 1,
                .split 9 [
                    .split 8 [
                        .split 2 [
                            .witness (mkRat 5 66) (mkRat 1 12) 3,
                            .split 6 [
                                .witness (mkRat 11 108) (mkRat 5 48) 1,
                                .witness (mkRat 1 32) (mkRat 1 30) 1
                              ]
                          ],
                        .split 2 [
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 3,
                                .witness (mkRat 11 108) (mkRat 5 48) 3
                              ],
                            .witness (mkRat 5 66) (mkRat 1 12) 1
                          ]
                      ],
                    .split 4 [
                        .witness (mkRat 1 21) (mkRat 1 20) 1,
                        .witness (mkRat 1 21) (mkRat 1 20) 3
                      ]
                  ]
              ],
            .split 0 [
                .witness (mkRat 29 132) (mkRat 2 9) 1,
                .witness (mkRat 29 132) (mkRat 2 9) 3
              ]
          ]
      ]
  ]

def maskTree_K11_d3_505 : TightMaskTree 11 :=
.splitMask 2 3
  (.splitMask 5 5
    (.splitMask 8 6
      (.witness (mkRat 13 120) (mkRat 1 9) 1)
      (.splitMask 0 6
        (.splitMask 6 5
          (.splitMask 7 5
            (.witness (mkRat 1 21) (mkRat 1 20) 2)
            (.splitMask 5 1
              (.splitMask 6 1
                (.witness (mkRat 1 21) (mkRat 1 20) 1)
                (.splitMask 0 2
                  (.witness (mkRat 17 60) (mkRat 2 7) 1)
                  (.splitMask 3 5
                    (.splitMask 4 5
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 12) (mkRat 14 33) 1)
                        (.splitMask 1 3
                          (.splitMask 2 2
                            (.witness (mkRat 5 16) (mkRat 17 54) 2)
                            (.splitMask 9 3
                              (.witness (mkRat 13 36) (mkRat 4 11) 2)
                              (.splitMask 1 1
                                (.witness (mkRat 5 36) (mkRat 17 120) 2)
                                (.splitMask 3 1
                                  (.witness (mkRat 5 72) (mkRat 1 14) 1)
                                  (.diag 2)))))
                          (.splitMask 9 5
                            (.witness (mkRat 5 36) (mkRat 17 120) 2)
                            (.witness (mkRat 23 120) (mkRat 7 36) 2)))))
                    (.splitMask 4 5
                      (.witness (mkRat 1 4) (mkRat 17 66) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 24) (mkRat 7 33) 2)
                        (.splitMask 9 5
                          (.witness (mkRat 5 72) (mkRat 1 14) 1)
                          (.witness (mkRat 2 21) (mkRat 7 72) 1)))))))
              (.splitMask 0 2
                (.splitMask 6 4
                  (.witness (mkRat 17 60) (mkRat 2 7) 1)
                  (.splitMask 3 5
                    (.splitMask 4 5
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.witness (mkRat 9 22) (mkRat 5 12) 1))
                    (.splitMask 10 3
                      (.witness (mkRat 8 33) (mkRat 1 4) 2)
                      (.splitMask 2 1
                        (.witness (mkRat 8 33) (mkRat 1 4) 1)
                        (.splitMask 1 6
                          (.witness (mkRat 1 54) (mkRat 1 48) 1)
                          (.witness (mkRat 5 16) (mkRat 17 54) 1))))))
                (.splitMask 6 1
                  (.witness (mkRat 8 21) (mkRat 23 60) 2)
                  (.splitMask 3 5
                    (.splitMask 4 5
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 12) (mkRat 14 33) 1)
                        (.splitMask 1 3
                          (.splitMask 2 2
                            (.witness (mkRat 5 16) (mkRat 17 54) 2)
                            (.splitMask 9 5
                              (.witness (mkRat 7 44) (mkRat 1 6) 1)
                              (.witness (mkRat 13 36) (mkRat 4 11) 2)))
                          (.splitMask 9 5
                            (.witness (mkRat 5 36) (mkRat 17 120) 2)
                            (.witness (mkRat 23 120) (mkRat 7 36) 2)))))
                    (.splitMask 4 5
                      (.witness (mkRat 1 4) (mkRat 17 66) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 24) (mkRat 7 33) 2)
                        (.splitMask 9 5
                          (.witness (mkRat 5 72) (mkRat 1 14) 1)
                          (.witness (mkRat 2 21) (mkRat 7 72) 1)))))))))
          (.splitMask 7 3
            (.splitMask 5 1
              (.witness (mkRat 1 21) (mkRat 1 20) 1)
              (.splitMask 0 2
                (.witness (mkRat 17 60) (mkRat 2 7) 1)
                (.splitMask 7 2
                  (.witness (mkRat 8 21) (mkRat 23 60) 2)
                  (.splitMask 3 3
                    (.splitMask 4 3
                      (.witness (mkRat 5 66) (mkRat 1 12) 1)
                      (.witness (mkRat 9 22) (mkRat 5 12) 2))
                    (.splitMask 4 5
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 12) (mkRat 14 33) 1)
                        (.witness (mkRat 5 11) (mkRat 11 24) 1)))))))
            (.splitMask 0 4
              (.witness (mkRat 8 21) (mkRat 23 60) 2)
              (.splitMask 3 3
                (.splitMask 4 3
                  (.witness (mkRat 5 66) (mkRat 1 12) 1)
                  (.splitMask 10 3
                    (.witness (mkRat 4 33) (mkRat 1 8) 1)
                    (.splitMask 1 5
                      (.splitMask 2 2
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 9 5
                          (.witness (mkRat 13 36) (mkRat 4 11) 1)
                          (.splitMask 5 4
                            (.witness (mkRat 7 44) (mkRat 1 6) 2)
                            (.splitMask 1 1
                              (.witness (mkRat 5 36) (mkRat 17 120) 1)
                              (.splitMask 3 1
                                (.witness (mkRat 5 72) (mkRat 1 14) 2)
                                (.diag 1))))))
                      (.splitMask 9 3
                        (.witness (mkRat 5 36) (mkRat 17 120) 1)
                        (.witness (mkRat 23 120) (mkRat 7 36) 1)))))
                (.splitMask 10 3
                  (.witness (mkRat 8 33) (mkRat 1 4) 2)
                  (.splitMask 4 3
                    (.witness (mkRat 1 4) (mkRat 17 66) 1)
                    (.splitMask 9 3
                      (.witness (mkRat 5 72) (mkRat 1 14) 2)
                      (.witness (mkRat 29 72) (mkRat 17 42) 1))))))))
        (.splitMask 6 6
          (.splitMask 7 3
            (.witness (mkRat 17 60) (mkRat 2 7) 1)
            (.splitMask 5 1
              (.witness (mkRat 17 60) (mkRat 2 7) 2)
              (.splitMask 6 2
                (.witness (mkRat 8 21) (mkRat 23 60) 2)
                (.splitMask 3 3
                  (.splitMask 10 6
                    (.witness (mkRat 1 12) (mkRat 1 11) 1)
                    (.splitMask 4 6
                      (.witness (mkRat 9 22) (mkRat 5 12) 2)
                      (.witness (mkRat 4 33) (mkRat 1 8) 1)))
                  (.splitMask 4 3
                    (.witness (mkRat 1 4) (mkRat 17 66) 1)
                    (.witness (mkRat 1 4) (mkRat 17 66) 2))))))
          (.splitMask 7 6
            (.witness (mkRat 8 21) (mkRat 23 60) 2)
            (.splitMask 3 3
              (.splitMask 10 6
                (.witness (mkRat 1 12) (mkRat 1 11) 1)
                (.splitMask 4 6
                  (.witness (mkRat 9 22) (mkRat 5 12) 2)
                  (.splitMask 1 5
                    (.splitMask 2 2
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 9 6
                        (.witness (mkRat 10 33) (mkRat 11 36) 1)
                        (.splitMask 5 4
                          (.witness (mkRat 7 44) (mkRat 1 6) 2)
                          (.splitMask 1 4
                            (.witness (mkRat 17 36) (mkRat 19 40) 1)
                            (.splitMask 3 2
                              (.witness (mkRat 17 72) (mkRat 5 21) 1)
                              (.diag 0))))))
                    (.splitMask 9 5
                      (.witness (mkRat 17 36) (mkRat 19 40) 1)
                      (.witness (mkRat 17 36) (mkRat 19 40) 2)))))
              (.splitMask 4 6
                (.witness (mkRat 9 22) (mkRat 5 12) 1)
                (.splitMask 10 6
                  (.witness (mkRat 5 11) (mkRat 11 24) 1)
                  (.splitMask 9 5
                    (.witness (mkRat 17 72) (mkRat 5 21) 2)
                    (.witness (mkRat 11 42) (mkRat 19 72) 2)))))))))
    (.splitMask 8 6
      (.splitMask 2 1
        (.witness (mkRat 13 120) (mkRat 1 9) 2)
        (.splitMask 0 6
          (.splitMask 6 3
            (.splitMask 7 3
              (.witness (mkRat 1 21) (mkRat 1 20) 1)
              (.splitMask 0 4
                (.splitMask 6 2
                  (.witness (mkRat 17 60) (mkRat 2 7) 2)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 2
                        (.witness (mkRat 5 16) (mkRat 17 54) 2)
                        (.splitMask 10 6
                          (.witness (mkRat 1 12) (mkRat 1 11) 1)
                          (.splitMask 9 3
                            (.witness (mkRat 7 44) (mkRat 1 6) 2)
                            (.witness (mkRat 1 40) (mkRat 1 36) 2)))))
                    (.splitMask 3 5
                      (.witness (mkRat 5 16) (mkRat 17 54) 2)
                      (.splitMask 10 6
                        (.witness (mkRat 1 12) (mkRat 1 11) 1)
                        (.witness (mkRat 8 33) (mkRat 1 4) 2)))))
                (.splitMask 6 1
                  (.witness (mkRat 8 21) (mkRat 23 60) 1)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 4
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 4 3
                          (.splitMask 8 4
                            (.witness (mkRat 5 66) (mkRat 1 12) 1)
                            (.splitMask 10 5
                              (.witness (mkRat 1 18) (mkRat 7 120) 1)
                              (.splitMask 9 3
                                (.witness (mkRat 1 40) (mkRat 1 36) 1)
                                (.witness (mkRat 17 36) (mkRat 19 40) 1))))
                          (.splitMask 9 3
                            (.witness (mkRat 3 22) (mkRat 5 36) 1)
                            (.splitMask 10 5
                              (.witness (mkRat 1 40) (mkRat 1 36) 2)
                              (.witness (mkRat 19 48) (mkRat 43 108) 1))))))
                    (.splitMask 3 3
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 10 3
                        (.witness (mkRat 8 33) (mkRat 1 4) 2)
                        (.splitMask 4 3
                          (.witness (mkRat 1 18) (mkRat 7 120) 1)
                          (.splitMask 9 5
                            (.witness (mkRat 43 120) (mkRat 13 36) 1)
                            (.witness (mkRat 3 22) (mkRat 5 36) 1)))))))))
            (.splitMask 7 5
              (.splitMask 0 4
                (.witness (mkRat 17 60) (mkRat 2 7) 2)
                (.splitMask 7 4
                  (.witness (mkRat 8 21) (mkRat 23 60) 1)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 4
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 10 6
                          (.witness (mkRat 1 12) (mkRat 1 11) 1)
                          (.witness (mkRat 5 12) (mkRat 14 33) 1))))
                    (.splitMask 3 3
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 9 5
                        (.witness (mkRat 7 44) (mkRat 1 6) 1)
                        (.splitMask 10 5
                          (.witness (mkRat 5 12) (mkRat 14 33) 1)
                          (.witness (mkRat 11 36) (mkRat 37 120) 1)))))))
              (.splitMask 0 2
                (.witness (mkRat 8 21) (mkRat 23 60) 1)
                (.splitMask 1 6
                  (.splitMask 3 6
                    (.witness (mkRat 1 54) (mkRat 1 48) 1)
                    (.splitMask 1 2
                      (.witness (mkRat 5 16) (mkRat 17 54) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 5 12) (mkRat 14 33) 1)
                        (.splitMask 9 3
                          (.witness (mkRat 1 40) (mkRat 1 36) 1)
                          (.witness (mkRat 2 21) (mkRat 7 72) 1)))))
                  (.splitMask 3 5
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 4 5
                      (.splitMask 8 4
                        (.witness (mkRat 1 4) (mkRat 17 66) 2)
                        (.splitMask 9 3
                          (.witness (mkRat 5 36) (mkRat 17 120) 1)
                          (.splitMask 4 4
                            (.witness (mkRat 23 120) (mkRat 7 36) 2)
                            (.splitMask 10 6
                              (.witness (mkRat 11 40) (mkRat 5 18) 2)
                              (.witness (mkRat 11 36) (mkRat 37 120) 2)))))
                      (.splitMask 9 6
                        (.witness (mkRat 7 36) (mkRat 13 66) 2)
                        (.splitMask 8 4
                          (.witness (mkRat 5 36) (mkRat 17 120) 2)
                          (.splitMask 10 6
                            (.witness (mkRat 43 120) (mkRat 13 36) 2)
                            (.witness (mkRat 1 16) (mkRat 7 108) 1))))))))))
          (.splitMask 6 6
            (.splitMask 7 5
              (.witness (mkRat 17 60) (mkRat 2 7) 2)
              (.splitMask 6 4
                (.witness (mkRat 8 21) (mkRat 23 60) 1)
                (.splitMask 1 5
                  (.splitMask 3 3
                    (.witness (mkRat 5 16) (mkRat 17 54) 1)
                    (.splitMask 1 1
                      (.witness (mkRat 5 16) (mkRat 17 54) 2)
                      (.splitMask 10 3
                        (.witness (mkRat 8 33) (mkRat 1 4) 2)
                        (.witness (mkRat 5 12) (mkRat 14 33) 1))))
                  (.splitMask 3 5
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 10 3
                      (.witness (mkRat 8 33) (mkRat 1 4) 2)
                      (.splitMask 9 6
                        (.witness (mkRat 65 132) (mkRat 1 2) 1)
                        (.witness (mkRat 43 120) (mkRat 13 36) 2)))))))
            (.splitMask 7 6
              (.witness (mkRat 8 21) (mkRat 23 60) 1)
              (.splitMask 1 5
                (.splitMask 3 3
                  (.witness (mkRat 5 16) (mkRat 17 54) 1)
                  (.splitMask 1 1
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 4 6
                      (.splitMask 8 4
                        (.witness (mkRat 9 22) (mkRat 5 12) 1)
                        (.splitMask 9 6
                          (.witness (mkRat 23 120) (mkRat 7 36) 2)
                          (.splitMask 10 6
                            (.witness (mkRat 43 120) (mkRat 13 36) 1)
                            (.witness (mkRat 7 18) (mkRat 47 120) 1))))
                      (.splitMask 9 5
                        (.witness (mkRat 31 66) (mkRat 17 36) 1)
                        (.splitMask 10 3
                          (.witness (mkRat 11 36) (mkRat 37 120) 1)
                          (.witness (mkRat 29 108) (mkRat 13 48) 2))))))
                (.splitMask 3 5
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 10 6
                    (.witness (mkRat 1 12) (mkRat 1 11) 1)
                    (.splitMask 9 6
                      (.witness (mkRat 11 36) (mkRat 37 120) 2)
                      (.witness (mkRat 17 72) (mkRat 5 21) 2)))))))))
      (.splitMask 0 6
        (.splitMask 6 3
          (.splitMask 7 3
            (.witness (mkRat 1 21) (mkRat 1 20) 1)
            (.splitMask 0 4
              (.splitMask 6 2
                (.witness (mkRat 17 60) (mkRat 2 7) 2)
                (.splitMask 3 3
                  (.splitMask 4 3
                    (.witness (mkRat 5 66) (mkRat 1 12) 1)
                    (.witness (mkRat 9 22) (mkRat 5 12) 2))
                  (.splitMask 10 3
                    (.witness (mkRat 8 33) (mkRat 1 4) 2)
                    (.splitMask 2 1
                      (.witness (mkRat 8 33) (mkRat 1 4) 1)
                      (.splitMask 1 6
                        (.witness (mkRat 1 54) (mkRat 1 48) 1)
                        (.witness (mkRat 5 16) (mkRat 17 54) 2))))))
              (.splitMask 6 1
                (.witness (mkRat 8 21) (mkRat 23 60) 1)
                (.splitMask 3 3
                  (.splitMask 4 3
                    (.witness (mkRat 5 66) (mkRat 1 12) 1)
                    (.splitMask 1 5
                      (.splitMask 2 2
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 9 3
                          (.witness (mkRat 7 44) (mkRat 1 6) 2)
                          (.splitMask 10 3
                            (.witness (mkRat 5 12) (mkRat 14 33) 2)
                            (.witness (mkRat 13 36) (mkRat 4 11) 1))))
                      (.splitMask 9 3
                        (.witness (mkRat 5 36) (mkRat 17 120) 1)
                        (.witness (mkRat 23 120) (mkRat 7 36) 1))))
                  (.splitMask 10 3
                    (.witness (mkRat 8 33) (mkRat 1 4) 2)
                    (.splitMask 4 3
                      (.witness (mkRat 1 4) (mkRat 17 66) 1)
                      (.splitMask 9 3
                        (.witness (mkRat 5 72) (mkRat 1 14) 2)
                        (.witness (mkRat 29 72) (mkRat 17 42) 1))))))))
          (.splitMask 7 5
            (.splitMask 0 4
              (.witness (mkRat 17 60) (mkRat 2 7) 2)
              (.splitMask 7 4
                (.witness (mkRat 8 21) (mkRat 23 60) 1)
                (.splitMask 3 3
                  (.splitMask 4 3
                    (.witness (mkRat 5 66) (mkRat 1 12) 1)
                    (.splitMask 3 1
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.splitMask 10 6
                        (.witness (mkRat 1 12) (mkRat 1 11) 1)
                        (.witness (mkRat 7 18) (mkRat 47 120) 1))))
                  (.splitMask 4 5
                    (.witness (mkRat 5 66) (mkRat 1 12) 2)
                    (.witness (mkRat 9 22) (mkRat 5 12) 1)))))
            (.splitMask 0 2
              (.witness (mkRat 8 21) (mkRat 23 60) 1)
              (.splitMask 3 5
                (.splitMask 4 5
                  (.witness (mkRat 5 66) (mkRat 1 12) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 5 12) (mkRat 14 33) 1)
                    (.splitMask 1 3
                      (.splitMask 2 2
                        (.witness (mkRat 5 16) (mkRat 17 54) 2)
                        (.splitMask 9 5
                          (.witness (mkRat 7 44) (mkRat 1 6) 1)
                          (.witness (mkRat 13 36) (mkRat 4 11) 2)))
                      (.splitMask 9 5
                        (.witness (mkRat 5 36) (mkRat 17 120) 2)
                        (.witness (mkRat 23 120) (mkRat 7 36) 2)))))
                (.splitMask 4 5
                  (.witness (mkRat 1 4) (mkRat 17 66) 2)
                  (.splitMask 9 5
                    (.witness (mkRat 5 72) (mkRat 1 14) 1)
                    (.witness (mkRat 29 72) (mkRat 17 42) 2)))))))
        (.splitMask 6 6
          (.splitMask 7 5
            (.witness (mkRat 17 60) (mkRat 2 7) 2)
            (.splitMask 6 4
              (.witness (mkRat 8 21) (mkRat 23 60) 1)
              (.splitMask 3 6
                (.splitMask 10 3
                  (.witness (mkRat 8 33) (mkRat 1 4) 2)
                  (.splitMask 4 3
                    (.witness (mkRat 1 4) (mkRat 17 66) 1)
                    (.witness (mkRat 1 4) (mkRat 17 66) 2)))
                (.splitMask 4 6
                  (.witness (mkRat 9 22) (mkRat 5 12) 1)
                  (.splitMask 10 5
                    (.witness (mkRat 5 12) (mkRat 14 33) 1)
                    (.witness (mkRat 11 40) (mkRat 5 18) 2))))))
          (.splitMask 7 6
            (.witness (mkRat 8 21) (mkRat 23 60) 1)
            (.splitMask 3 3
              (.splitMask 10 6
                (.witness (mkRat 1 12) (mkRat 1 11) 1)
                (.splitMask 4 6
                  (.witness (mkRat 9 22) (mkRat 5 12) 2)
                  (.splitMask 1 5
                    (.splitMask 2 2
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 9 3
                        (.witness (mkRat 7 44) (mkRat 1 6) 2)
                        (.witness (mkRat 10 33) (mkRat 11 36) 1)))
                    (.splitMask 9 5
                      (.witness (mkRat 17 36) (mkRat 19 40) 1)
                      (.witness (mkRat 17 36) (mkRat 19 40) 2)))))
              (.splitMask 4 6
                (.witness (mkRat 9 22) (mkRat 5 12) 1)
                (.splitMask 9 5
                  (.witness (mkRat 11 42) (mkRat 19 72) 1)
                  (.witness (mkRat 11 42) (mkRat 19 72) 2)))))))))
  (.splitMask 5 3
    (.splitMask 8 6
      (.witness (mkRat 13 120) (mkRat 1 9) 2)
      (.splitMask 0 6
        (.splitMask 6 3
          (.splitMask 7 3
            (.witness (mkRat 1 21) (mkRat 1 20) 1)
            (.splitMask 5 1
              (.splitMask 6 1
                (.witness (mkRat 1 21) (mkRat 1 20) 2)
                (.splitMask 0 4
                  (.witness (mkRat 17 60) (mkRat 2 7) 2)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 4
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 5 66) (mkRat 1 12) 1)
                          (.splitMask 10 3
                            (.witness (mkRat 5 12) (mkRat 14 33) 2)
                            (.witness (mkRat 7 48) (mkRat 4 27) 1)))))
                    (.splitMask 3 3
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 4 3
                        (.witness (mkRat 1 4) (mkRat 17 66) 1)
                        (.splitMask 10 3
                          (.witness (mkRat 5 24) (mkRat 7 33) 1)
                          (.witness (mkRat 7 48) (mkRat 4 27) 1)))))))
              (.splitMask 0 4
                (.splitMask 6 2
                  (.witness (mkRat 17 60) (mkRat 2 7) 2)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 2
                        (.witness (mkRat 5 16) (mkRat 17 54) 2)
                        (.splitMask 4 3
                          (.witness (mkRat 5 66) (mkRat 1 12) 1)
                          (.witness (mkRat 9 22) (mkRat 5 12) 2))))
                    (.splitMask 3 5
                      (.witness (mkRat 5 16) (mkRat 17 54) 2)
                      (.splitMask 4 3
                        (.witness (mkRat 5 66) (mkRat 1 12) 1)
                        (.witness (mkRat 1 4) (mkRat 17 66) 2)))))
                (.splitMask 6 1
                  (.witness (mkRat 8 21) (mkRat 23 60) 1)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 4
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 5 66) (mkRat 1 12) 1)
                          (.splitMask 10 3
                            (.witness (mkRat 5 12) (mkRat 14 33) 2)
                            (.witness (mkRat 7 48) (mkRat 4 27) 1)))))
                    (.splitMask 3 3
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 4 3
                        (.witness (mkRat 1 4) (mkRat 17 66) 1)
                        (.splitMask 10 3
                          (.witness (mkRat 5 24) (mkRat 7 33) 1)
                          (.witness (mkRat 7 48) (mkRat 4 27) 1)))))))))
          (.splitMask 7 5
            (.splitMask 5 1
              (.witness (mkRat 1 21) (mkRat 1 20) 2)
              (.splitMask 0 4
                (.witness (mkRat 17 60) (mkRat 2 7) 2)
                (.splitMask 7 4
                  (.witness (mkRat 8 21) (mkRat 23 60) 1)
                  (.splitMask 1 6
                    (.splitMask 3 6
                      (.witness (mkRat 1 54) (mkRat 1 48) 1)
                      (.splitMask 1 4
                        (.witness (mkRat 5 16) (mkRat 17 54) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 5 66) (mkRat 1 12) 1)
                          (.witness (mkRat 5 66) (mkRat 1 12) 2))))
                    (.splitMask 3 3
                      (.witness (mkRat 5 16) (mkRat 17 54) 1)
                      (.splitMask 4 5
                        (.witness (mkRat 5 66) (mkRat 1 12) 2)
                        (.witness (mkRat 9 22) (mkRat 5 12) 1)))))))
            (.splitMask 0 2
              (.witness (mkRat 8 21) (mkRat 23 60) 1)
              (.splitMask 1 6
                (.splitMask 3 6
                  (.witness (mkRat 1 54) (mkRat 1 48) 1)
                  (.splitMask 1 2
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 4 5
                      (.witness (mkRat 5 66) (mkRat 1 12) 2)
                      (.splitMask 10 5
                        (.witness (mkRat 4 33) (mkRat 1 8) 2)
                        (.witness (mkRat 7 48) (mkRat 4 27) 2)))))
                (.splitMask 3 5
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 8 33) (mkRat 1 4) 1)
                    (.splitMask 4 5
                      (.witness (mkRat 1 4) (mkRat 17 66) 2)
                      (.witness (mkRat 7 48) (mkRat 4 27) 2))))))))
        (.splitMask 6 6
          (.splitMask 7 5
            (.witness (mkRat 17 60) (mkRat 2 7) 2)
            (.splitMask 5 1
              (.witness (mkRat 17 60) (mkRat 2 7) 1)
              (.splitMask 6 4
                (.witness (mkRat 8 21) (mkRat 23 60) 1)
                (.splitMask 1 5
                  (.splitMask 3 3
                    (.witness (mkRat 5 16) (mkRat 17 54) 1)
                    (.splitMask 1 1
                      (.witness (mkRat 5 16) (mkRat 17 54) 2)
                      (.splitMask 10 6
                        (.witness (mkRat 1 12) (mkRat 1 11) 2)
                        (.witness (mkRat 35 72) (mkRat 41 84) 1))))
                  (.splitMask 3 5
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 4 3
                      (.witness (mkRat 1 4) (mkRat 17 66) 1)
                      (.witness (mkRat 1 4) (mkRat 17 66) 2)))))))
          (.splitMask 7 6
            (.witness (mkRat 8 21) (mkRat 23 60) 1)
            (.splitMask 1 5
              (.splitMask 3 3
                (.witness (mkRat 5 16) (mkRat 17 54) 1)
                (.splitMask 1 1
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 10 6
                    (.witness (mkRat 1 12) (mkRat 1 11) 2)
                    (.splitMask 4 6
                      (.witness (mkRat 9 22) (mkRat 5 12) 1)
                      (.witness (mkRat 23 48) (mkRat 13 27) 1)))))
              (.splitMask 3 5
                (.witness (mkRat 5 16) (mkRat 17 54) 2)
                (.splitMask 4 6
                  (.witness (mkRat 9 22) (mkRat 5 12) 2)
                  (.splitMask 10 6
                    (.witness (mkRat 5 11) (mkRat 11 24) 2)
                    (.witness (mkRat 23 48) (mkRat 13 27) 1)))))))))
    (.splitMask 0 6
      (.splitMask 6 5
        (.splitMask 7 5
          (.witness (mkRat 1 21) (mkRat 1 20) 2)
          (.splitMask 0 2
            (.splitMask 6 4
              (.witness (mkRat 17 60) (mkRat 2 7) 1)
              (.splitMask 1 6
                (.splitMask 3 6
                  (.witness (mkRat 1 54) (mkRat 1 48) 1)
                  (.splitMask 1 4
                    (.witness (mkRat 5 16) (mkRat 17 54) 1)
                    (.splitMask 10 6
                      (.witness (mkRat 1 12) (mkRat 1 11) 2)
                      (.splitMask 9 5
                        (.witness (mkRat 7 44) (mkRat 1 6) 1)
                        (.witness (mkRat 1 40) (mkRat 1 36) 1)))))
                (.splitMask 3 3
                  (.witness (mkRat 5 16) (mkRat 17 54) 1)
                  (.splitMask 10 6
                    (.witness (mkRat 1 12) (mkRat 1 11) 2)
                    (.witness (mkRat 8 33) (mkRat 1 4) 1)))))
            (.splitMask 6 1
              (.witness (mkRat 8 21) (mkRat 23 60) 2)
              (.splitMask 1 6
                (.splitMask 3 6
                  (.witness (mkRat 1 54) (mkRat 1 48) 1)
                  (.splitMask 1 2
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 4 5
                      (.splitMask 8 3
                        (.witness (mkRat 5 66) (mkRat 1 12) 2)
                        (.splitMask 10 3
                          (.witness (mkRat 1 18) (mkRat 7 120) 2)
                          (.splitMask 9 5
                            (.witness (mkRat 1 40) (mkRat 1 36) 2)
                            (.witness (mkRat 17 36) (mkRat 19 40) 2))))
                      (.splitMask 9 5
                        (.witness (mkRat 3 22) (mkRat 5 36) 2)
                        (.splitMask 10 3
                          (.witness (mkRat 1 40) (mkRat 1 36) 1)
                          (.witness (mkRat 19 48) (mkRat 43 108) 2))))))
                (.splitMask 3 5
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 8 33) (mkRat 1 4) 1)
                    (.splitMask 4 5
                      (.witness (mkRat 1 18) (mkRat 7 120) 2)
                      (.splitMask 9 3
                        (.witness (mkRat 43 120) (mkRat 13 36) 2)
                        (.witness (mkRat 3 22) (mkRat 5 36) 2)))))))))
        (.splitMask 7 3
          (.splitMask 0 2
            (.witness (mkRat 17 60) (mkRat 2 7) 1)
            (.splitMask 7 2
              (.witness (mkRat 8 21) (mkRat 23 60) 2)
              (.splitMask 1 6
                (.splitMask 3 6
                  (.witness (mkRat 1 54) (mkRat 1 48) 1)
                  (.splitMask 1 2
                    (.witness (mkRat 5 16) (mkRat 17 54) 2)
                    (.splitMask 10 6
                      (.witness (mkRat 1 12) (mkRat 1 11) 2)
                      (.witness (mkRat 5 12) (mkRat 14 33) 2))))
                (.splitMask 3 5
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 9 3
                    (.witness (mkRat 7 44) (mkRat 1 6) 2)
                    (.splitMask 10 3
                      (.witness (mkRat 5 12) (mkRat 14 33) 2)
                      (.witness (mkRat 11 36) (mkRat 37 120) 2)))))))
          (.splitMask 0 4
            (.witness (mkRat 8 21) (mkRat 23 60) 2)
            (.splitMask 1 6
              (.splitMask 3 6
                (.witness (mkRat 1 54) (mkRat 1 48) 1)
                (.splitMask 1 4
                  (.witness (mkRat 5 16) (mkRat 17 54) 1)
                  (.splitMask 10 3
                    (.witness (mkRat 5 12) (mkRat 14 33) 2)
                    (.splitMask 9 5
                      (.witness (mkRat 1 40) (mkRat 1 36) 2)
                      (.witness (mkRat 2 21) (mkRat 7 72) 2)))))
              (.splitMask 3 3
                (.witness (mkRat 5 16) (mkRat 17 54) 1)
                (.splitMask 4 3
                  (.splitMask 8 3
                    (.witness (mkRat 1 4) (mkRat 17 66) 1)
                    (.splitMask 9 5
                      (.witness (mkRat 5 36) (mkRat 17 120) 2)
                      (.splitMask 4 2
                        (.witness (mkRat 23 120) (mkRat 7 36) 1)
                        (.splitMask 10 6
                          (.witness (mkRat 11 40) (mkRat 5 18) 1)
                          (.witness (mkRat 11 36) (mkRat 37 120) 1)))))
                  (.splitMask 9 6
                    (.witness (mkRat 7 36) (mkRat 13 66) 1)
                    (.splitMask 8 3
                      (.witness (mkRat 5 36) (mkRat 17 120) 1)
                      (.splitMask 10 6
                        (.witness (mkRat 43 120) (mkRat 13 36) 1)
                        (.witness (mkRat 1 16) (mkRat 7 108) 2))))))))))
      (.splitMask 6 6
        (.splitMask 7 3
          (.witness (mkRat 17 60) (mkRat 2 7) 1)
          (.splitMask 6 2
            (.witness (mkRat 8 21) (mkRat 23 60) 2)
            (.splitMask 1 5
              (.splitMask 3 3
                (.witness (mkRat 5 16) (mkRat 17 54) 1)
                (.splitMask 1 1
                  (.witness (mkRat 5 16) (mkRat 17 54) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 8 33) (mkRat 1 4) 1)
                    (.splitMask 9 6
                      (.witness (mkRat 65 132) (mkRat 1 2) 1)
                      (.witness (mkRat 43 120) (mkRat 13 36) 1)))))
              (.splitMask 3 5
                (.witness (mkRat 5 16) (mkRat 17 54) 2)
                (.splitMask 10 5
                  (.witness (mkRat 8 33) (mkRat 1 4) 1)
                  (.witness (mkRat 5 12) (mkRat 14 33) 2))))))
        (.splitMask 7 6
          (.witness (mkRat 8 21) (mkRat 23 60) 2)
          (.splitMask 1 5
            (.splitMask 3 3
              (.witness (mkRat 5 16) (mkRat 17 54) 1)
              (.splitMask 1 1
                (.witness (mkRat 5 16) (mkRat 17 54) 2)
                (.splitMask 10 6
                  (.witness (mkRat 1 12) (mkRat 1 11) 2)
                  (.splitMask 9 6
                    (.witness (mkRat 11 36) (mkRat 37 120) 1)
                    (.witness (mkRat 17 72) (mkRat 5 21) 1)))))
            (.splitMask 3 5
              (.witness (mkRat 5 16) (mkRat 17 54) 2)
              (.splitMask 4 6
                (.splitMask 8 3
                  (.witness (mkRat 9 22) (mkRat 5 12) 2)
                  (.splitMask 9 6
                    (.witness (mkRat 23 120) (mkRat 7 36) 1)
                    (.splitMask 10 6
                      (.witness (mkRat 43 120) (mkRat 13 36) 2)
                      (.witness (mkRat 7 18) (mkRat 47 120) 2))))
                (.splitMask 9 3
                  (.witness (mkRat 31 66) (mkRat 17 36) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 11 36) (mkRat 37 120) 2)
                    (.witness (mkRat 29 108) (mkRat 13 48) 1))))))))))

def certTree_K13_d2_771 : TightCertTree 13 :=
.split 0 [
    .split 1 [
        .split 3 [
            .split 4 [
                .split 9 [
                    .split 8 [
                        .split 6 [
                            .split 2 [
                                .split 10 [
                                    .split 5 [
                                        .split 12 [
                                            .split 11 [
                                                .split 7 [
                                                    .diag 0,
                                                    .witness (mkRat 19 154) (mkRat 1 8) 1
                                                  ],
                                                .witness (mkRat 29 70) (mkRat 32 77) 1
                                              ],
                                            .witness (mkRat 1 14) (mkRat 1 13) 1
                                          ],
                                        .witness (mkRat 29 182) (mkRat 9 56) 1
                                      ],
                                    .witness (mkRat 5 14) (mkRat 33 91) 1
                                  ],
                                .witness (mkRat 32 91) (mkRat 5 14) 1
                              ],
                            .witness (mkRat 51 182) (mkRat 2 7) 1
                          ],
                        .witness (mkRat 3 28) (mkRat 10 91) 1
                      ],
                    .witness (mkRat 3 10) (mkRat 19 63) 1
                  ],
                .split 9 [
                    .split 8 [
                        .witness (mkRat 71 182) (mkRat 11 28) 1,
                        .witness (mkRat 25 56) (mkRat 69 154) 1
                      ],
                    .witness (mkRat 25 126) (mkRat 1 5) 1
                  ]
              ],
            .witness (mkRat 43 182) (mkRat 5 21) 1
          ],
        .witness (mkRat 73 154) (mkRat 10 21) 1
      ],
    .split 1 [
        .split 3 [
            .split 4 [
                .split 9 [
                    .split 8 [
                        .witness (mkRat 4 77) (mkRat 3 56) 1,
                        .witness (mkRat 3 28) (mkRat 10 91) 1
                      ],
                    .witness (mkRat 3 10) (mkRat 19 63) 1
                  ],
                .split 9 [
                    .split 8 [
                        .witness (mkRat 71 182) (mkRat 11 28) 1,
                        .split 6 [
                            .witness (mkRat 3 14) (mkRat 20 91) 1,
                            .split 10 [
                                .witness (mkRat 25 182) (mkRat 1 7) 1,
                                .split 2 [
                                    .witness (mkRat 1 7) (mkRat 27 182) 1,
                                    .split 12 [
                                        .witness (mkRat 15 56) (mkRat 7 26) 1,
                                        .split 5 [
                                            .split 11 [
                                                .split 7 [
                                                    .diag 1,
                                                    .witness (mkRat 19 154) (mkRat 1 8) 1
                                                  ],
                                                .witness (mkRat 13 154) (mkRat 3 35) 1
                                              ],
                                            .witness (mkRat 19 56) (mkRat 31 91) 1
                                          ]
                                      ]
                                  ]
                              ]
                          ]
                      ],
                    .witness (mkRat 25 126) (mkRat 1 5) 1
                  ]
              ],
            .witness (mkRat 43 182) (mkRat 5 21) 1
          ],
        .witness (mkRat 1 42) (mkRat 2 77) 1
      ]
  ]

def maskTree_K14_d3_901 : TightMaskTree 14 :=
.splitMask 0 6
  (.splitMask 1 6
    (.splitMask 2 6
      (.witness (mkRat 1 60) (mkRat 1 55) 1)
      (.splitMask 3 3
        (.splitMask 7 5
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 6 5
                      (.witness (mkRat 4 45) (mkRat 19 210) 1)
                      (.witness (mkRat 19 45) (mkRat 89 210) 2)))
                  (.splitMask 10 3
                    (.witness (mkRat 2 65) (mkRat 1 30) 1)
                    (.splitMask 0 4
                      (.witness (mkRat 58 195) (mkRat 3 10) 2)
                      (.splitMask 6 5
                        (.witness (mkRat 4 45) (mkRat 19 210) 1)
                        (.splitMask 12 5
                          (.witness (mkRat 13 30) (mkRat 17 39) 1)
                          (.splitMask 13 3
                            (.witness (mkRat 1 45) (mkRat 1 42) 1)
                            (.splitMask 7 1
                              (.witness (mkRat 56 195) (mkRat 13 45) 1)
                              (.splitMask 1 2
                                (.witness (mkRat 29 195) (mkRat 3 20) 1)
                                (.splitMask 4 3
                                  (.witness (mkRat 13 105) (mkRat 1 8) 2)
                                  (.splitMask 3 1
                                    (.witness (mkRat 1 15) (mkRat 1 14) 2)
                                    (.splitMask 5 4
                                      (.witness (mkRat 4 25) (mkRat 29 180) 2)
                                      (.diag 1)))))))))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 6 5
                      (.witness (mkRat 4 45) (mkRat 19 210) 1)
                      (.witness (mkRat 19 45) (mkRat 89 210) 2)))
                  (.splitMask 1 4
                    (.witness (mkRat 4 25) (mkRat 29 180) 2)
                    (.splitMask 10 3
                      (.witness (mkRat 2 65) (mkRat 1 30) 1)
                      (.splitMask 0 4
                        (.witness (mkRat 58 195) (mkRat 3 10) 2)
                        (.splitMask 6 5
                          (.witness (mkRat 4 45) (mkRat 19 210) 1)
                          (.splitMask 4 5
                            (.witness (mkRat 2 15) (mkRat 29 210) 1)
                            (.witness (mkRat 41 210) (mkRat 1 5) 1))))))))))
          (.splitMask 11 6
            (.splitMask 3 1
              (.witness (mkRat 1 12) (mkRat 14 165) 2)
              (.witness (mkRat 41 165) (mkRat 1 4) 1))
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 0 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 11 40) (mkRat 29 105) 1)
                          (.splitMask 12 5
                            (.witness (mkRat 9 70) (mkRat 2 15) 1)
                            (.witness (mkRat 1 5) (mkRat 43 210) 2))))))
                  (.splitMask 10 5
                    (.witness (mkRat 2 65) (mkRat 1 30) 2)
                    (.splitMask 0 2
                      (.witness (mkRat 58 195) (mkRat 3 10) 1)
                      (.splitMask 4 5
                        (.witness (mkRat 2 35) (mkRat 7 120) 2)
                        (.splitMask 13 6
                          (.witness (mkRat 1 15) (mkRat 1 14) 1)
                          (.witness (mkRat 2 5) (mkRat 17 42) 2)))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 0 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.splitMask 4 3
                          (.witness (mkRat 2 35) (mkRat 7 120) 1)
                          (.splitMask 12 5
                            (.witness (mkRat 9 70) (mkRat 2 15) 1)
                            (.witness (mkRat 1 5) (mkRat 43 210) 2))))))
                  (.splitMask 3 2
                    (.witness (mkRat 37 75) (mkRat 89 180) 1)
                    (.splitMask 1 2
                      (.witness (mkRat 4 25) (mkRat 29 180) 1)
                      (.splitMask 10 5
                        (.witness (mkRat 2 65) (mkRat 1 30) 2)
                        (.splitMask 0 2
                          (.witness (mkRat 58 195) (mkRat 3 10) 1)
                          (.splitMask 12 6
                            (.witness (mkRat 2 13) (mkRat 7 45) 2)
                            (.witness (mkRat 8 45) (mkRat 7 39) 2)))))))))))
        (.splitMask 7 3
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 2)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 12 5
                      (.witness (mkRat 19 39) (mkRat 22 45) 2)
                      (.splitMask 4 5
                        (.witness (mkRat 97 210) (mkRat 7 15) 2)
                        (.witness (mkRat 5 24) (mkRat 22 105) 2))))
                  (.splitMask 10 5
                    (.witness (mkRat 2 65) (mkRat 1 30) 2)
                    (.splitMask 0 2
                      (.witness (mkRat 58 195) (mkRat 3 10) 1)
                      (.splitMask 12 3
                        (.witness (mkRat 19 39) (mkRat 22 45) 1)
                        (.splitMask 6 3
                          (.witness (mkRat 3 13) (mkRat 7 30) 2)
                          (.splitMask 13 5
                            (.witness (mkRat 1 45) (mkRat 1 42) 2)
                            (.splitMask 7 1
                              (.witness (mkRat 2 45) (mkRat 3 65) 2)
                              (.splitMask 1 4
                                (.witness (mkRat 29 195) (mkRat 3 20) 2)
                                (.splitMask 4 5
                                  (.witness (mkRat 2 35) (mkRat 7 120) 2)
                                  (.splitMask 5 4
                                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                                    (.diag 2))))))))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 12 5
                      (.witness (mkRat 19 39) (mkRat 22 45) 2)
                      (.splitMask 4 5
                        (.witness (mkRat 97 210) (mkRat 7 15) 2)
                        (.witness (mkRat 2 35) (mkRat 7 120) 1))))
                  (.splitMask 1 2
                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                    (.splitMask 7 2
                      (.witness (mkRat 37 75) (mkRat 89 180) 1)
                      (.splitMask 10 5
                        (.witness (mkRat 1 30) (mkRat 7 195) 2)
                        (.splitMask 0 2
                          (.witness (mkRat 58 195) (mkRat 3 10) 1)
                          (.splitMask 12 3
                            (.witness (mkRat 19 39) (mkRat 22 45) 1)
                            (.splitMask 4 6
                              (.witness (mkRat 1 5) (mkRat 43 210) 1)
                              (.witness (mkRat 97 210) (mkRat 7 15) 1)))))))))))
          (.splitMask 11 6
            (.witness (mkRat 41 165) (mkRat 1 4) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 0 2
                      (.witness (mkRat 11 30) (mkRat 24 65) 1)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 2)
                        (.splitMask 12 3
                          (.witness (mkRat 19 39) (mkRat 22 45) 1)
                          (.splitMask 4 6
                            (.witness (mkRat 1 5) (mkRat 43 210) 1)
                            (.witness (mkRat 97 210) (mkRat 7 15) 1))))))
                  (.splitMask 5 4
                    (.witness (mkRat 37 75) (mkRat 89 180) 1)
                    (.splitMask 10 3
                      (.witness (mkRat 2 65) (mkRat 1 30) 1)
                      (.splitMask 0 4
                        (.witness (mkRat 58 195) (mkRat 3 10) 2)
                        (.splitMask 12 5
                          (.witness (mkRat 19 39) (mkRat 22 45) 2)
                          (.splitMask 6 5
                            (.witness (mkRat 1 10) (mkRat 4 39) 1)
                            (.splitMask 1 2
                              (.witness (mkRat 2 13) (mkRat 7 45) 1)
                              (.splitMask 13 3
                                (.witness (mkRat 1 45) (mkRat 1 42) 1)
                                (.witness (mkRat 7 75) (mkRat 17 180) 2))))))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.witness (mkRat 37 75) (mkRat 89 180) 1)
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.witness (mkRat 2 65) (mkRat 1 30) 1)))))))))
    (.splitMask 2 6
      (.splitMask 0 2
        (.witness (mkRat 52 165) (mkRat 19 60) 1)
        (.witness (mkRat 52 165) (mkRat 19 60) 2))
      (.splitMask 3 3
        (.splitMask 7 5
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 2)
                      (.witness (mkRat 8 45) (mkRat 7 39) 2)))
                  (.splitMask 5 4
                    (.witness (mkRat 4 25) (mkRat 29 180) 2)
                    (.splitMask 4 5
                      (.splitMask 10 3
                        (.witness (mkRat 13 210) (mkRat 1 15) 2)
                        (.splitMask 6 6
                          (.witness (mkRat 2 15) (mkRat 29 210) 1)
                          (.witness (mkRat 4 45) (mkRat 19 210) 1)))
                      (.splitMask 6 3
                        (.witness (mkRat 41 210) (mkRat 1 5) 1)
                        (.witness (mkRat 41 210) (mkRat 1 5) 2))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 3
                  (.witness (mkRat 4 25) (mkRat 29 180) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 2)
                      (.witness (mkRat 8 45) (mkRat 7 39) 2)))))))
          (.splitMask 11 6
            (.splitMask 3 1
              (.witness (mkRat 1 12) (mkRat 14 165) 2)
              (.witness (mkRat 41 165) (mkRat 1 4) 1))
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 0 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.splitMask 12 5
                          (.witness (mkRat 8 45) (mkRat 7 39) 2)
                          (.splitMask 4 6
                            (.witness (mkRat 1 5) (mkRat 43 210) 2)
                            (.witness (mkRat 97 210) (mkRat 7 15) 2))))))
                  (.splitMask 4 3
                    (.splitMask 13 6
                      (.witness (mkRat 1 15) (mkRat 1 14) 1)
                      (.splitMask 12 3
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)
                        (.splitMask 6 6
                          (.witness (mkRat 2 15) (mkRat 29 210) 2)
                          (.witness (mkRat 3 13) (mkRat 7 30) 2))))
                    (.splitMask 6 3
                      (.witness (mkRat 41 210) (mkRat 1 5) 1)
                      (.witness (mkRat 41 210) (mkRat 1 5) 2)))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 0 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.splitMask 12 5
                          (.witness (mkRat 8 45) (mkRat 7 39) 2)
                          (.splitMask 4 6
                            (.witness (mkRat 1 5) (mkRat 43 210) 2)
                            (.witness (mkRat 97 210) (mkRat 7 15) 2))))))
                  (.splitMask 3 1
                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                    (.splitMask 4 3
                      (.splitMask 10 5
                        (.witness (mkRat 13 210) (mkRat 1 15) 1)
                        (.splitMask 13 6
                          (.witness (mkRat 1 15) (mkRat 1 14) 1)
                          (.witness (mkRat 11 42) (mkRat 4 15) 1)))
                      (.splitMask 6 3
                        (.witness (mkRat 41 210) (mkRat 1 5) 1)
                        (.witness (mkRat 41 210) (mkRat 1 5) 2)))))))))
        (.splitMask 7 3
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 2)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 3
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 1)
                      (.witness (mkRat 8 45) (mkRat 7 39) 1)))
                  (.splitMask 5 4
                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                    (.splitMask 4 3
                      (.splitMask 10 5
                        (.witness (mkRat 13 210) (mkRat 1 15) 1)
                        (.splitMask 6 6
                          (.witness (mkRat 2 15) (mkRat 29 210) 2)
                          (.witness (mkRat 4 45) (mkRat 19 210) 2)))
                      (.splitMask 6 3
                        (.witness (mkRat 41 210) (mkRat 1 5) 1)
                        (.witness (mkRat 41 210) (mkRat 1 5) 2))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 5
                  (.witness (mkRat 4 25) (mkRat 29 180) 1)
                  (.splitMask 10 3
                    (.witness (mkRat 1 30) (mkRat 7 195) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 1)
                      (.witness (mkRat 8 45) (mkRat 7 39) 1)))))))
          (.splitMask 11 6
            (.witness (mkRat 41 165) (mkRat 1 4) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 0 2
                      (.witness (mkRat 11 30) (mkRat 24 65) 1)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 2)
                        (.splitMask 12 3
                          (.witness (mkRat 8 45) (mkRat 7 39) 1)
                          (.splitMask 4 6
                            (.witness (mkRat 1 5) (mkRat 43 210) 1)
                            (.witness (mkRat 97 210) (mkRat 7 15) 1))))))
                  (.splitMask 4 5
                    (.splitMask 10 3
                      (.witness (mkRat 13 210) (mkRat 1 15) 2)
                      (.splitMask 13 6
                        (.witness (mkRat 1 15) (mkRat 1 14) 2)
                        (.witness (mkRat 11 42) (mkRat 4 15) 2)))
                    (.splitMask 6 3
                      (.witness (mkRat 41 210) (mkRat 1 5) 1)
                      (.witness (mkRat 41 210) (mkRat 1 5) 2)))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 5
                  (.splitMask 10 5
                    (.witness (mkRat 1 30) (mkRat 7 195) 2)
                    (.splitMask 0 2
                      (.witness (mkRat 11 30) (mkRat 24 65) 1)
                      (.splitMask 9 1
                        (.witness (mkRat 11 30) (mkRat 24 65) 2)
                        (.splitMask 12 3
                          (.witness (mkRat 8 45) (mkRat 7 39) 1)
                          (.splitMask 4 6
                            (.witness (mkRat 1 5) (mkRat 43 210) 1)
                            (.witness (mkRat 97 210) (mkRat 7 15) 1))))))
                  (.splitMask 4 5
                    (.splitMask 13 6
                      (.witness (mkRat 1 15) (mkRat 1 14) 2)
                      (.witness (mkRat 11 42) (mkRat 4 15) 2))
                    (.splitMask 6 3
                      (.witness (mkRat 41 210) (mkRat 1 5) 1)
                      (.witness (mkRat 41 210) (mkRat 1 5) 2)))))))))))
  (.splitMask 1 5
    (.splitMask 2 6
      (.witness (mkRat 52 165) (mkRat 19 60) 1)
      (.splitMask 3 3
        (.splitMask 7 5
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.witness (mkRat 3 10) (mkRat 59 195) 1))
                  (.splitMask 5 4
                    (.witness (mkRat 4 25) (mkRat 29 180) 2)
                    (.splitMask 10 6
                      (.witness (mkRat 71 195) (mkRat 11 30) 1)
                      (.splitMask 12 6
                        (.witness (mkRat 2 13) (mkRat 7 45) 2)
                        (.splitMask 6 6
                          (.witness (mkRat 13 30) (mkRat 17 39) 1)
                          (.splitMask 13 6
                            (.witness (mkRat 16 45) (mkRat 5 14) 1)
                            (.splitMask 7 4
                              (.witness (mkRat 17 45) (mkRat 74 195) 1)
                              (.splitMask 1 4
                                (.witness (mkRat 94 195) (mkRat 29 60) 1)
                                (.splitMask 4 6
                                  (.witness (mkRat 5 24) (mkRat 22 105) 1)
                                  (.splitMask 3 2
                                    (.witness (mkRat 11 42) (mkRat 4 15) 1)
                                    (.diag 0))))))))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 3
                  (.witness (mkRat 4 25) (mkRat 29 180) 2)
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.witness (mkRat 3 10) (mkRat 59 195) 1))))))
          (.splitMask 11 6
            (.splitMask 3 1
              (.witness (mkRat 1 12) (mkRat 14 165) 2)
              (.witness (mkRat 41 165) (mkRat 1 4) 1))
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.splitMask 4 6
                      (.witness (mkRat 83 210) (mkRat 2 5) 2)
                      (.witness (mkRat 11 40) (mkRat 29 105) 1)))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 2)
                      (.splitMask 4 5
                        (.witness (mkRat 9 70) (mkRat 2 15) 1)
                        (.witness (mkRat 9 70) (mkRat 2 15) 2))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.splitMask 9 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 1)
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 2)
                      (.splitMask 4 5
                        (.witness (mkRat 9 70) (mkRat 2 15) 1)
                        (.witness (mkRat 9 70) (mkRat 2 15) 2)))))))))
        (.splitMask 7 3
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 2)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.splitMask 4 6
                      (.witness (mkRat 83 210) (mkRat 2 5) 2)
                      (.witness (mkRat 11 40) (mkRat 29 105) 1)))
                  (.splitMask 10 6
                    (.witness (mkRat 71 195) (mkRat 11 30) 1)
                    (.splitMask 6 6
                      (.witness (mkRat 19 45) (mkRat 89 210) 1)
                      (.splitMask 12 6
                        (.witness (mkRat 3 13) (mkRat 7 30) 2)
                        (.splitMask 1 4
                          (.witness (mkRat 19 39) (mkRat 22 45) 1)
                          (.splitMask 7 2
                            (.witness (mkRat 17 70) (mkRat 11 45) 1)
                            (.splitMask 13 6
                              (.witness (mkRat 16 45) (mkRat 5 14) 1)
                              (.witness (mkRat 43 180) (mkRat 6 25) 1)))))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.splitMask 7 1
                      (.witness (mkRat 58 195) (mkRat 3 10) 2)
                      (.splitMask 9 4
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.witness (mkRat 11 30) (mkRat 24 65) 2))))
                  (.splitMask 1 1
                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                    (.splitMask 10 6
                      (.witness (mkRat 71 195) (mkRat 11 30) 1)
                      (.splitMask 12 3
                        (.witness (mkRat 19 39) (mkRat 22 45) 1)
                        (.witness (mkRat 19 39) (mkRat 22 45) 2))))))))
          (.splitMask 11 6
            (.witness (mkRat 41 165) (mkRat 1 4) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.witness (mkRat 3 10) (mkRat 59 195) 1))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 6 5
                      (.witness (mkRat 17 70) (mkRat 11 45) 1)
                      (.witness (mkRat 17 70) (mkRat 11 45) 2)))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.witness (mkRat 3 10) (mkRat 59 195) 1))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 6 5
                      (.witness (mkRat 17 70) (mkRat 11 45) 1)
                      (.witness (mkRat 17 70) (mkRat 11 45) 2))))))))))
    (.splitMask 2 6
      (.witness (mkRat 52 165) (mkRat 19 60) 2)
      (.splitMask 3 3
        (.splitMask 7 5
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.splitMask 7 1
                      (.witness (mkRat 58 195) (mkRat 3 10) 1)
                      (.splitMask 9 4
                        (.witness (mkRat 11 30) (mkRat 24 65) 1)
                        (.witness (mkRat 11 30) (mkRat 24 65) 2))))
                  (.splitMask 10 6
                    (.witness (mkRat 71 195) (mkRat 11 30) 2)
                    (.splitMask 6 6
                      (.witness (mkRat 19 45) (mkRat 89 210) 2)
                      (.splitMask 4 3
                        (.witness (mkRat 7 15) (mkRat 33 70) 1)
                        (.witness (mkRat 7 15) (mkRat 33 70) 2))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.splitMask 4 6
                      (.witness (mkRat 83 210) (mkRat 2 5) 1)
                      (.witness (mkRat 11 40) (mkRat 29 105) 2)))
                  (.splitMask 10 6
                    (.witness (mkRat 71 195) (mkRat 11 30) 2)
                    (.splitMask 6 6
                      (.witness (mkRat 19 45) (mkRat 89 210) 2)
                      (.splitMask 4 3
                        (.witness (mkRat 7 15) (mkRat 33 70) 1)
                        (.witness (mkRat 7 15) (mkRat 33 70) 2))))))))
          (.splitMask 11 6
            (.splitMask 3 1
              (.witness (mkRat 1 12) (mkRat 14 165) 2)
              (.witness (mkRat 41 165) (mkRat 1 4) 1))
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 59 195) 2))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 4 6
                      (.witness (mkRat 41 105) (mkRat 47 120) 2)
                      (.splitMask 13 6
                        (.witness (mkRat 1 15) (mkRat 1 14) 1)
                        (.witness (mkRat 3 25) (mkRat 4 33) 1))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 59 195) 2))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 4 6
                      (.witness (mkRat 41 105) (mkRat 47 120) 1)
                      (.splitMask 13 6
                        (.witness (mkRat 1 15) (mkRat 1 14) 1)
                        (.witness (mkRat 3 25) (mkRat 4 33) 2)))))))))
        (.splitMask 7 3
          (.splitMask 11 6
            (.witness (mkRat 1 12) (mkRat 14 165) 2)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 59 195) 2))
                  (.splitMask 5 4
                    (.witness (mkRat 4 25) (mkRat 29 180) 1)
                    (.splitMask 10 6
                      (.witness (mkRat 71 195) (mkRat 11 30) 2)
                      (.splitMask 12 6
                        (.witness (mkRat 2 13) (mkRat 7 45) 1)
                        (.witness (mkRat 19 39) (mkRat 22 45) 1))))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 5
                  (.witness (mkRat 4 25) (mkRat 29 180) 1)
                  (.splitMask 10 3
                    (.witness (mkRat 58 195) (mkRat 3 10) 1)
                    (.witness (mkRat 3 10) (mkRat 59 195) 2))))))
          (.splitMask 11 6
            (.witness (mkRat 41 165) (mkRat 1 4) 1)
            (.splitMask 5 5
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 1)
                (.splitMask 9 6
                  (.splitMask 10 5
                    (.witness (mkRat 58 195) (mkRat 3 10) 2)
                    (.splitMask 9 4
                      (.witness (mkRat 11 30) (mkRat 24 65) 1)
                      (.witness (mkRat 11 30) (mkRat 24 65) 2)))
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 1)
                      (.witness (mkRat 19 39) (mkRat 22 45) 1)))))
              (.splitMask 8 6
                (.witness (mkRat 1 9) (mkRat 22 195) 2)
                (.splitMask 9 6
                  (.witness (mkRat 37 75) (mkRat 89 180) 1)
                  (.splitMask 10 6
                    (.witness (mkRat 11 30) (mkRat 24 65) 1)
                    (.splitMask 12 6
                      (.witness (mkRat 2 13) (mkRat 7 45) 1)
                      (.witness (mkRat 19 39) (mkRat 22 45) 1)))))))))))

def certTree_K15_d2_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 17 48) (mkRat 37 104) 1
                                                          ],
                                                        .witness (mkRat 19 64) (mkRat 31 104) 1
                                                      ],
                                                    .witness (mkRat 5 16) (mkRat 19 60) 1
                                                  ],
                                                .witness (mkRat 11 120) (mkRat 3 32) 1
                                              ],
                                            .witness (mkRat 37 120) (mkRat 5 16) 1
                                          ],
                                        .witness (mkRat 43 208) (mkRat 5 24) 1
                                      ],
                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ],
                            .witness (mkRat 7 16) (mkRat 53 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 107 224) (mkRat 23 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 7 32) (mkRat 53 240) 1,
                                .split 14 [
                                    .witness (mkRat 13 30) (mkRat 7 16) 1,
                                    .split 4 [
                                        .witness (mkRat 7 24) (mkRat 61 208) 1,
                                        .split 12 [
                                            .witness (mkRat 3 16) (mkRat 23 120) 1,
                                            .split 10 [
                                                .witness (mkRat 13 32) (mkRat 49 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 15 104) (mkRat 7 48) 1
                                                          ],
                                                        .witness (mkRat 21 104) (mkRat 13 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 1 48) (mkRat 5 224) 1
              ]
          ],
        .witness (mkRat 17 208) (mkRat 1 12) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 10 [
                                        .witness (mkRat 5 16) (mkRat 19 60) 1,
                                        .witness (mkRat 29 80) (mkRat 4 11) 1
                                      ]
                                  ],
                                .witness (mkRat 1 16) (mkRat 1 15) 1
                              ],
                            .witness (mkRat 67 240) (mkRat 9 32) 1
                          ],
                        .witness (mkRat 7 16) (mkRat 53 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .witness (mkRat 9 80) (mkRat 5 44) 1
                                  ],
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .split 12 [
                                .witness (mkRat 41 120) (mkRat 11 32) 1,
                                .split 8 [
                                    .witness (mkRat 17 44) (mkRat 31 80) 1,
                                    .witness (mkRat 17 52) (mkRat 21 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 107 224) (mkRat 23 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 7 120) (mkRat 1 16) 1,
                        .split 11 [
                            .witness (mkRat 29 240) (mkRat 1 8) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 12 [
                                        .witness (mkRat 41 120) (mkRat 11 32) 1,
                                        .witness (mkRat 17 44) (mkRat 31 80) 1
                                      ]
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 7 32) (mkRat 53 240) 1,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 9 80) (mkRat 5 44) 1,
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .witness (mkRat 17 52) (mkRat 21 64) 1
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 1 48) (mkRat 5 224) 1
          ]
      ]
  ]

def stepTree_K15_2_4_j0_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 17 48) (mkRat 37 104) 1
                                                          ],
                                                        .witness (mkRat 19 64) (mkRat 31 104) 1
                                                      ],
                                                    .witness (mkRat 5 16) (mkRat 19 60) 1
                                                  ],
                                                .witness (mkRat 11 120) (mkRat 3 32) 1
                                              ],
                                            .witness (mkRat 37 120) (mkRat 5 16) 1
                                          ],
                                        .witness (mkRat 43 208) (mkRat 5 24) 1
                                      ],
                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ],
                            .witness (mkRat 7 16) (mkRat 53 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 107 224) (mkRat 23 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 7 32) (mkRat 53 240) 1,
                                .split 14 [
                                    .witness (mkRat 13 30) (mkRat 7 16) 1,
                                    .split 4 [
                                        .witness (mkRat 7 24) (mkRat 61 208) 1,
                                        .split 12 [
                                            .witness (mkRat 3 16) (mkRat 23 120) 1,
                                            .split 10 [
                                                .witness (mkRat 13 32) (mkRat 49 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 15 104) (mkRat 7 48) 1
                                                          ],
                                                        .witness (mkRat 21 104) (mkRat 13 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 1 48) (mkRat 5 224) 1
              ]
          ],
        .witness (mkRat 17 208) (mkRat 1 12) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 10 [
                                        .witness (mkRat 5 16) (mkRat 19 60) 1,
                                        .witness (mkRat 29 80) (mkRat 4 11) 1
                                      ]
                                  ],
                                .witness (mkRat 1 16) (mkRat 1 15) 1
                              ],
                            .witness (mkRat 67 240) (mkRat 9 32) 1
                          ],
                        .witness (mkRat 7 16) (mkRat 53 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .witness (mkRat 9 80) (mkRat 5 44) 1
                                  ],
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .split 12 [
                                .witness (mkRat 41 120) (mkRat 11 32) 1,
                                .split 8 [
                                    .witness (mkRat 17 44) (mkRat 31 80) 1,
                                    .witness (mkRat 17 52) (mkRat 21 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 107 224) (mkRat 23 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 7 120) (mkRat 1 16) 1,
                        .split 11 [
                            .witness (mkRat 29 240) (mkRat 1 8) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 12 [
                                        .witness (mkRat 41 120) (mkRat 11 32) 1,
                                        .witness (mkRat 17 44) (mkRat 31 80) 1
                                      ]
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 7 32) (mkRat 53 240) 1,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 9 80) (mkRat 5 44) 1,
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .witness (mkRat 17 52) (mkRat 21 64) 1
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 1 48) (mkRat 5 224) 1
          ]
      ]
  ]

def stepTree_K15_2_4_j1_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 1
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 1
                                                      ],
                                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                                  ],
                                                .witness (mkRat 5 32) (mkRat 19 120) 3
                                              ],
                                            .witness (mkRat 7 120) (mkRat 1 16) 1
                                          ],
                                        .witness (mkRat 1 24) (mkRat 9 208) 3
                                      ],
                                    .witness (mkRat 11 60) (mkRat 3 16) 3
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .witness (mkRat 3 16) (mkRat 23 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 3 16) (mkRat 23 120) 3,
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 14 [
                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                    .split 4 [
                                        .witness (mkRat 1 24) (mkRat 9 208) 1,
                                        .split 12 [
                                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                                            .split 10 [
                                                .witness (mkRat 5 32) (mkRat 19 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 1 16) (mkRat 1 15) 3,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 3
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 3
              ]
          ],
        .witness (mkRat 1 6) (mkRat 35 208) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 10 [
                                        .witness (mkRat 1 16) (mkRat 1 15) 1,
                                        .witness (mkRat 9 80) (mkRat 5 44) 1
                                      ]
                                  ],
                                .witness (mkRat 11 60) (mkRat 3 16) 3
                              ],
                            .witness (mkRat 7 240) (mkRat 1 32) 1
                          ],
                        .witness (mkRat 3 16) (mkRat 23 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 3 16) (mkRat 23 120) 3,
                        .split 6 [
                            .witness (mkRat 7 240) (mkRat 1 32) 3,
                            .split 14 [
                                .witness (mkRat 11 60) (mkRat 3 16) 1,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 9 80) (mkRat 5 44) 3,
                                        .witness (mkRat 1 16) (mkRat 1 15) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 3
          ]
      ]
  ]

def stepTree_K15_4_8_j0_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 17 48) (mkRat 37 104) 1
                                                          ],
                                                        .witness (mkRat 19 64) (mkRat 31 104) 1
                                                      ],
                                                    .witness (mkRat 5 16) (mkRat 19 60) 1
                                                  ],
                                                .witness (mkRat 11 120) (mkRat 3 32) 1
                                              ],
                                            .witness (mkRat 37 120) (mkRat 5 16) 1
                                          ],
                                        .witness (mkRat 43 208) (mkRat 5 24) 1
                                      ],
                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ],
                            .witness (mkRat 7 16) (mkRat 53 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 107 224) (mkRat 23 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 7 32) (mkRat 53 240) 1,
                                .split 14 [
                                    .witness (mkRat 13 30) (mkRat 7 16) 1,
                                    .split 4 [
                                        .witness (mkRat 7 24) (mkRat 61 208) 1,
                                        .split 12 [
                                            .witness (mkRat 3 16) (mkRat 23 120) 1,
                                            .split 10 [
                                                .witness (mkRat 13 32) (mkRat 49 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 15 104) (mkRat 7 48) 1
                                                          ],
                                                        .witness (mkRat 21 104) (mkRat 13 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 1 48) (mkRat 5 224) 1
              ]
          ],
        .witness (mkRat 17 208) (mkRat 1 12) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 10 [
                                        .witness (mkRat 5 16) (mkRat 19 60) 1,
                                        .witness (mkRat 29 80) (mkRat 4 11) 1
                                      ]
                                  ],
                                .witness (mkRat 1 16) (mkRat 1 15) 1
                              ],
                            .witness (mkRat 67 240) (mkRat 9 32) 1
                          ],
                        .witness (mkRat 7 16) (mkRat 53 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .witness (mkRat 9 80) (mkRat 5 44) 1
                                  ],
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .split 12 [
                                .witness (mkRat 41 120) (mkRat 11 32) 1,
                                .split 8 [
                                    .witness (mkRat 17 44) (mkRat 31 80) 1,
                                    .witness (mkRat 17 52) (mkRat 21 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 107 224) (mkRat 23 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 7 120) (mkRat 1 16) 1,
                        .split 11 [
                            .witness (mkRat 29 240) (mkRat 1 8) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 12 [
                                        .witness (mkRat 41 120) (mkRat 11 32) 1,
                                        .witness (mkRat 17 44) (mkRat 31 80) 1
                                      ]
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 7 32) (mkRat 53 240) 1,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 9 80) (mkRat 5 44) 1,
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .witness (mkRat 17 52) (mkRat 21 64) 1
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 1 48) (mkRat 5 224) 1
          ]
      ]
  ]

def stepTree_K15_4_8_j1_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 5
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 5
                                                      ],
                                                    .witness (mkRat 7 120) (mkRat 1 16) 5
                                                  ],
                                                .witness (mkRat 1 32) (mkRat 1 30) 7
                                              ],
                                            .witness (mkRat 1 16) (mkRat 1 15) 5
                                          ],
                                        .witness (mkRat 17 208) (mkRat 1 12) 1
                                      ],
                                    .witness (mkRat 7 120) (mkRat 1 16) 7
                                  ],
                                .witness (mkRat 3 32) (mkRat 23 240) 5
                              ],
                            .witness (mkRat 1 16) (mkRat 1 15) 3
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 1
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 3
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 1 16) (mkRat 1 15) 7,
                            .split 6 [
                                .witness (mkRat 3 32) (mkRat 23 240) 1,
                                .split 14 [
                                    .witness (mkRat 7 120) (mkRat 1 16) 3,
                                    .split 4 [
                                        .witness (mkRat 17 208) (mkRat 1 12) 5,
                                        .split 12 [
                                            .witness (mkRat 1 16) (mkRat 1 15) 1,
                                            .split 10 [
                                                .witness (mkRat 1 32) (mkRat 1 30) 3,
                                                .split 2 [
                                                    .witness (mkRat 7 120) (mkRat 1 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 1
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 1
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 7
              ]
          ],
        .witness (mkRat 1 24) (mkRat 9 208) 3
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .split 10 [
                                        .witness (mkRat 7 120) (mkRat 1 16) 5,
                                        .witness (mkRat 1 88) (mkRat 1 80) 5
                                      ]
                                  ],
                                .witness (mkRat 7 120) (mkRat 1 16) 7
                              ],
                            .witness (mkRat 3 32) (mkRat 23 240) 5
                          ],
                        .witness (mkRat 1 16) (mkRat 1 15) 3
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .witness (mkRat 1 88) (mkRat 1 80) 7
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 1
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 3,
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 1
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 3
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 1 16) (mkRat 1 15) 7,
                        .split 6 [
                            .witness (mkRat 3 32) (mkRat 23 240) 1,
                            .split 14 [
                                .witness (mkRat 7 120) (mkRat 1 16) 3,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 1 88) (mkRat 1 80) 1,
                                        .witness (mkRat 7 120) (mkRat 1 16) 1
                                      ],
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .witness (mkRat 1 88) (mkRat 1 80) 7
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 1
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 3,
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 1
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 7
          ]
      ]
  ]

def stepTree_K15_4_8_j2_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 1
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 1
                                                      ],
                                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                                  ],
                                                .witness (mkRat 5 32) (mkRat 19 120) 3
                                              ],
                                            .witness (mkRat 7 120) (mkRat 1 16) 1
                                          ],
                                        .witness (mkRat 1 24) (mkRat 9 208) 3
                                      ],
                                    .witness (mkRat 11 60) (mkRat 3 16) 3
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .witness (mkRat 3 16) (mkRat 23 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 3 16) (mkRat 23 120) 3,
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 14 [
                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                    .split 4 [
                                        .witness (mkRat 1 24) (mkRat 9 208) 1,
                                        .split 12 [
                                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                                            .split 10 [
                                                .witness (mkRat 5 32) (mkRat 19 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 1 16) (mkRat 1 15) 3,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 3
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 3
              ]
          ],
        .witness (mkRat 1 6) (mkRat 35 208) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 10 [
                                        .witness (mkRat 1 16) (mkRat 1 15) 1,
                                        .witness (mkRat 9 80) (mkRat 5 44) 1
                                      ]
                                  ],
                                .witness (mkRat 11 60) (mkRat 3 16) 3
                              ],
                            .witness (mkRat 7 240) (mkRat 1 32) 1
                          ],
                        .witness (mkRat 3 16) (mkRat 23 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 3 16) (mkRat 23 120) 3,
                        .split 6 [
                            .witness (mkRat 7 240) (mkRat 1 32) 3,
                            .split 14 [
                                .witness (mkRat 11 60) (mkRat 3 16) 1,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 9 80) (mkRat 5 44) 3,
                                        .witness (mkRat 1 16) (mkRat 1 15) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 3
          ]
      ]
  ]

def stepTree_K15_4_8_j3_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 7
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 7
                                                      ],
                                                    .witness (mkRat 7 120) (mkRat 1 16) 7
                                                  ],
                                                .witness (mkRat 1 32) (mkRat 1 30) 5
                                              ],
                                            .witness (mkRat 1 16) (mkRat 1 15) 7
                                          ],
                                        .witness (mkRat 17 208) (mkRat 1 12) 3
                                      ],
                                    .witness (mkRat 7 120) (mkRat 1 16) 5
                                  ],
                                .witness (mkRat 3 32) (mkRat 23 240) 7
                              ],
                            .witness (mkRat 1 16) (mkRat 1 15) 1
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 3
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 1 16) (mkRat 1 15) 5,
                            .split 6 [
                                .witness (mkRat 3 32) (mkRat 23 240) 3,
                                .split 14 [
                                    .witness (mkRat 7 120) (mkRat 1 16) 1,
                                    .split 4 [
                                        .witness (mkRat 17 208) (mkRat 1 12) 7,
                                        .split 12 [
                                            .witness (mkRat 1 16) (mkRat 1 15) 3,
                                            .split 10 [
                                                .witness (mkRat 1 32) (mkRat 1 30) 1,
                                                .split 2 [
                                                    .witness (mkRat 7 120) (mkRat 1 16) 3,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 3
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 3
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 5
              ]
          ],
        .witness (mkRat 1 24) (mkRat 9 208) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .split 10 [
                                        .witness (mkRat 7 120) (mkRat 1 16) 7,
                                        .witness (mkRat 1 88) (mkRat 1 80) 7
                                      ]
                                  ],
                                .witness (mkRat 7 120) (mkRat 1 16) 5
                              ],
                            .witness (mkRat 3 32) (mkRat 23 240) 7
                          ],
                        .witness (mkRat 1 16) (mkRat 1 15) 1
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .witness (mkRat 1 88) (mkRat 1 80) 5
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 3
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 1,
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 3
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 1 16) (mkRat 1 15) 5,
                        .split 6 [
                            .witness (mkRat 3 32) (mkRat 23 240) 3,
                            .split 14 [
                                .witness (mkRat 7 120) (mkRat 1 16) 1,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 1 88) (mkRat 1 80) 3,
                                        .witness (mkRat 7 120) (mkRat 1 16) 3
                                      ],
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .witness (mkRat 1 88) (mkRat 1 80) 5
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 3
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 1,
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 3
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 5
          ]
      ]
  ]

def stepTree_K15_8_16_j0_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 17 48) (mkRat 37 104) 1
                                                          ],
                                                        .witness (mkRat 19 64) (mkRat 31 104) 1
                                                      ],
                                                    .witness (mkRat 5 16) (mkRat 19 60) 1
                                                  ],
                                                .witness (mkRat 11 120) (mkRat 3 32) 1
                                              ],
                                            .witness (mkRat 37 120) (mkRat 5 16) 1
                                          ],
                                        .witness (mkRat 43 208) (mkRat 5 24) 1
                                      ],
                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ],
                            .witness (mkRat 7 16) (mkRat 53 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 107 224) (mkRat 23 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 7 32) (mkRat 53 240) 1,
                                .split 14 [
                                    .witness (mkRat 13 30) (mkRat 7 16) 1,
                                    .split 4 [
                                        .witness (mkRat 7 24) (mkRat 61 208) 1,
                                        .split 12 [
                                            .witness (mkRat 3 16) (mkRat 23 120) 1,
                                            .split 10 [
                                                .witness (mkRat 13 32) (mkRat 49 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 15 104) (mkRat 7 48) 1
                                                          ],
                                                        .witness (mkRat 21 104) (mkRat 13 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 19 80) (mkRat 21 88) 1
                  ],
                .witness (mkRat 1 48) (mkRat 5 224) 1
              ]
          ],
        .witness (mkRat 17 208) (mkRat 1 12) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 10 [
                                        .witness (mkRat 5 16) (mkRat 19 60) 1,
                                        .witness (mkRat 29 80) (mkRat 4 11) 1
                                      ]
                                  ],
                                .witness (mkRat 1 16) (mkRat 1 15) 1
                              ],
                            .witness (mkRat 67 240) (mkRat 9 32) 1
                          ],
                        .witness (mkRat 7 16) (mkRat 53 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .witness (mkRat 9 80) (mkRat 5 44) 1
                                  ],
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .split 12 [
                                .witness (mkRat 41 120) (mkRat 11 32) 1,
                                .split 8 [
                                    .witness (mkRat 17 44) (mkRat 31 80) 1,
                                    .witness (mkRat 17 52) (mkRat 21 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 107 224) (mkRat 23 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 7 120) (mkRat 1 16) 1,
                        .split 11 [
                            .witness (mkRat 29 240) (mkRat 1 8) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 11 64) (mkRat 9 52) 1,
                                    .split 12 [
                                        .witness (mkRat 41 120) (mkRat 11 32) 1,
                                        .witness (mkRat 17 44) (mkRat 31 80) 1
                                      ]
                                  ],
                                .witness (mkRat 67 240) (mkRat 9 32) 1
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 7 32) (mkRat 53 240) 1,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 9 80) (mkRat 5 44) 1,
                                .witness (mkRat 5 32) (mkRat 19 120) 1
                              ],
                            .witness (mkRat 17 52) (mkRat 21 64) 1
                          ]
                      ]
                  ],
                .witness (mkRat 19 80) (mkRat 21 88) 1
              ],
            .witness (mkRat 1 48) (mkRat 5 224) 1
          ]
      ]
  ]

def stepTree_K15_8_16_j1_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 5
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 11
                                                      ],
                                                    .witness (mkRat 0 1) (mkRat 1 240) 5
                                                  ],
                                                .witness (mkRat 7 240) (mkRat 1 32) 1
                                              ],
                                            .witness (mkRat 0 1) (mkRat 1 240) 11
                                          ],
                                        .witness (mkRat 1 52) (mkRat 1 48) 3
                                      ],
                                    .witness (mkRat 0 1) (mkRat 1 240) 1
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 11
                              ],
                            .witness (mkRat 0 1) (mkRat 1 240) 7
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 1
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 3
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 7
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 0 1) (mkRat 1 240) 15,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 3,
                                .split 14 [
                                    .witness (mkRat 0 1) (mkRat 1 240) 9,
                                    .split 4 [
                                        .witness (mkRat 1 52) (mkRat 1 48) 11,
                                        .split 12 [
                                            .witness (mkRat 0 1) (mkRat 1 240) 3,
                                            .split 10 [
                                                .witness (mkRat 7 240) (mkRat 1 32) 9,
                                                .split 2 [
                                                    .witness (mkRat 0 1) (mkRat 1 240) 13,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 13
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 1
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 3
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 15
              ]
          ],
        .witness (mkRat 1 52) (mkRat 1 48) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 6 [
                        .split 2 [
                            .witness (mkRat 3 208) (mkRat 1 64) 13,
                            .split 12 [
                                .witness (mkRat 7 240) (mkRat 1 32) 5,
                                .witness (mkRat 1 20) (mkRat 9 176) 9
                              ]
                          ],
                        .witness (mkRat 1 32) (mkRat 1 30) 11
                      ],
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 7,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 1 20) (mkRat 9 176) 1,
                                        .witness (mkRat 7 240) (mkRat 1 32) 13
                                      ],
                                    .witness (mkRat 3 208) (mkRat 1 64) 5
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 3
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 7
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 15,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 3 208) (mkRat 1 64) 13,
                                    .split 12 [
                                        .witness (mkRat 7 240) (mkRat 1 32) 5,
                                        .witness (mkRat 1 20) (mkRat 9 176) 9
                                      ]
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 11
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 1 32) (mkRat 1 30) 3,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 1 20) (mkRat 9 176) 1,
                                .witness (mkRat 7 240) (mkRat 1 32) 13
                              ],
                            .witness (mkRat 3 208) (mkRat 1 64) 5
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 3
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 15
          ]
      ]
  ]

def stepTree_K15_8_16_j2_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 5
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 5
                                                      ],
                                                    .witness (mkRat 7 120) (mkRat 1 16) 5
                                                  ],
                                                .witness (mkRat 1 32) (mkRat 1 30) 7
                                              ],
                                            .witness (mkRat 1 16) (mkRat 1 15) 5
                                          ],
                                        .witness (mkRat 17 208) (mkRat 1 12) 1
                                      ],
                                    .witness (mkRat 7 120) (mkRat 1 16) 7
                                  ],
                                .witness (mkRat 3 32) (mkRat 23 240) 5
                              ],
                            .witness (mkRat 1 16) (mkRat 1 15) 3
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 1
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 3
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 1 16) (mkRat 1 15) 7,
                            .split 6 [
                                .witness (mkRat 3 32) (mkRat 23 240) 1,
                                .split 14 [
                                    .witness (mkRat 7 120) (mkRat 1 16) 3,
                                    .split 4 [
                                        .witness (mkRat 17 208) (mkRat 1 12) 5,
                                        .split 12 [
                                            .witness (mkRat 1 16) (mkRat 1 15) 1,
                                            .split 10 [
                                                .witness (mkRat 1 32) (mkRat 1 30) 3,
                                                .split 2 [
                                                    .witness (mkRat 7 120) (mkRat 1 16) 1,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 1
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 1
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 7
              ]
          ],
        .witness (mkRat 1 24) (mkRat 9 208) 3
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .split 10 [
                                        .witness (mkRat 7 120) (mkRat 1 16) 5,
                                        .witness (mkRat 1 88) (mkRat 1 80) 5
                                      ]
                                  ],
                                .witness (mkRat 7 120) (mkRat 1 16) 7
                              ],
                            .witness (mkRat 3 32) (mkRat 23 240) 5
                          ],
                        .witness (mkRat 1 16) (mkRat 1 15) 3
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .witness (mkRat 1 88) (mkRat 1 80) 7
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 1
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 3,
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 1
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 3
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 1 16) (mkRat 1 15) 7,
                        .split 6 [
                            .witness (mkRat 3 32) (mkRat 23 240) 1,
                            .split 14 [
                                .witness (mkRat 7 120) (mkRat 1 16) 3,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 1 88) (mkRat 1 80) 1,
                                        .witness (mkRat 7 120) (mkRat 1 16) 1
                                      ],
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 1,
                                    .witness (mkRat 1 88) (mkRat 1 80) 7
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 1
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 3,
                                    .witness (mkRat 3 64) (mkRat 5 104) 5
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 1
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 7
          ]
      ]
  ]

def stepTree_K15_8_16_j3_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 7
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 9
                                                      ],
                                                    .witness (mkRat 0 1) (mkRat 1 240) 7
                                                  ],
                                                .witness (mkRat 7 240) (mkRat 1 32) 11
                                              ],
                                            .witness (mkRat 0 1) (mkRat 1 240) 9
                                          ],
                                        .witness (mkRat 1 52) (mkRat 1 48) 1
                                      ],
                                    .witness (mkRat 0 1) (mkRat 1 240) 11
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 9
                              ],
                            .witness (mkRat 0 1) (mkRat 1 240) 13
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 3
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 1
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 13
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 0 1) (mkRat 1 240) 5,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 1,
                                .split 14 [
                                    .witness (mkRat 0 1) (mkRat 1 240) 3,
                                    .split 4 [
                                        .witness (mkRat 1 52) (mkRat 1 48) 9,
                                        .split 12 [
                                            .witness (mkRat 0 1) (mkRat 1 240) 1,
                                            .split 10 [
                                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                                .split 2 [
                                                    .witness (mkRat 0 1) (mkRat 1 240) 15,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 15
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 1
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 3
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 1
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 5
              ]
          ],
        .witness (mkRat 1 52) (mkRat 1 48) 3
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 6 [
                        .split 2 [
                            .witness (mkRat 3 208) (mkRat 1 64) 15,
                            .split 12 [
                                .witness (mkRat 7 240) (mkRat 1 32) 7,
                                .witness (mkRat 1 20) (mkRat 9 176) 3
                              ]
                          ],
                        .witness (mkRat 1 32) (mkRat 1 30) 9
                      ],
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 13,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 1,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 1 20) (mkRat 9 176) 11,
                                        .witness (mkRat 7 240) (mkRat 1 32) 15
                                      ],
                                    .witness (mkRat 3 208) (mkRat 1 64) 7
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 1
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 13
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 5,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 3 208) (mkRat 1 64) 15,
                                    .split 12 [
                                        .witness (mkRat 7 240) (mkRat 1 32) 7,
                                        .witness (mkRat 1 20) (mkRat 9 176) 3
                                      ]
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 9
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 1 32) (mkRat 1 30) 1,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 1 20) (mkRat 9 176) 11,
                                .witness (mkRat 7 240) (mkRat 1 32) 15
                              ],
                            .witness (mkRat 3 208) (mkRat 1 64) 7
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 1
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 5
          ]
      ]
  ]

def stepTree_K15_8_16_j4_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 1
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 1
                                                      ],
                                                    .witness (mkRat 1 16) (mkRat 1 15) 1
                                                  ],
                                                .witness (mkRat 5 32) (mkRat 19 120) 3
                                              ],
                                            .witness (mkRat 7 120) (mkRat 1 16) 1
                                          ],
                                        .witness (mkRat 1 24) (mkRat 9 208) 3
                                      ],
                                    .witness (mkRat 11 60) (mkRat 3 16) 3
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .witness (mkRat 3 16) (mkRat 23 120) 1
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 3 16) (mkRat 23 120) 3,
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 14 [
                                    .witness (mkRat 11 60) (mkRat 3 16) 1,
                                    .split 4 [
                                        .witness (mkRat 1 24) (mkRat 9 208) 1,
                                        .split 12 [
                                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                                            .split 10 [
                                                .witness (mkRat 5 32) (mkRat 19 120) 1,
                                                .split 2 [
                                                    .witness (mkRat 1 16) (mkRat 1 15) 3,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 5 48) (mkRat 11 104) 3
                                                          ],
                                                        .witness (mkRat 3 64) (mkRat 5 104) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 29 240) (mkRat 1 8) 1
                      ],
                    .witness (mkRat 1 88) (mkRat 1 80) 1
                  ],
                .witness (mkRat 51 224) (mkRat 11 48) 3
              ]
          ],
        .witness (mkRat 1 6) (mkRat 35 208) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 10 [
                                        .witness (mkRat 1 16) (mkRat 1 15) 1,
                                        .witness (mkRat 9 80) (mkRat 5 44) 1
                                      ]
                                  ],
                                .witness (mkRat 11 60) (mkRat 3 16) 3
                              ],
                            .witness (mkRat 7 240) (mkRat 1 32) 1
                          ],
                        .witness (mkRat 3 16) (mkRat 23 120) 1
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 3 16) (mkRat 23 120) 3,
                        .split 6 [
                            .witness (mkRat 7 240) (mkRat 1 32) 3,
                            .split 14 [
                                .witness (mkRat 11 60) (mkRat 3 16) 1,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 9 80) (mkRat 5 44) 3,
                                        .witness (mkRat 1 16) (mkRat 1 15) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 29 240) (mkRat 1 8) 1,
                        .split 8 [
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 1 13) (mkRat 5 64) 3,
                                    .split 12 [
                                        .witness (mkRat 11 120) (mkRat 3 32) 1,
                                        .witness (mkRat 3 22) (mkRat 11 80) 1
                                      ]
                                  ],
                                .witness (mkRat 7 240) (mkRat 1 32) 1
                              ],
                            .split 6 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 3 22) (mkRat 11 80) 3,
                                        .witness (mkRat 11 120) (mkRat 3 32) 3
                                      ],
                                    .witness (mkRat 1 13) (mkRat 5 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 88) (mkRat 1 80) 1
              ],
            .witness (mkRat 51 224) (mkRat 11 48) 3
          ]
      ]
  ]

def stepTree_K15_8_16_j5_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 1
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 15
                                                      ],
                                                    .witness (mkRat 0 1) (mkRat 1 240) 1
                                                  ],
                                                .witness (mkRat 7 240) (mkRat 1 32) 13
                                              ],
                                            .witness (mkRat 0 1) (mkRat 1 240) 15
                                          ],
                                        .witness (mkRat 1 52) (mkRat 1 48) 7
                                      ],
                                    .witness (mkRat 0 1) (mkRat 1 240) 13
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 15
                              ],
                            .witness (mkRat 0 1) (mkRat 1 240) 11
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 1
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 7
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 11
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 0 1) (mkRat 1 240) 3,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 14 [
                                    .witness (mkRat 0 1) (mkRat 1 240) 5,
                                    .split 4 [
                                        .witness (mkRat 1 52) (mkRat 1 48) 15,
                                        .split 12 [
                                            .witness (mkRat 0 1) (mkRat 1 240) 7,
                                            .split 10 [
                                                .witness (mkRat 7 240) (mkRat 1 32) 5,
                                                .split 2 [
                                                    .witness (mkRat 0 1) (mkRat 1 240) 9,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 9
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 7
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 1
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 7
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 3
              ]
          ],
        .witness (mkRat 1 52) (mkRat 1 48) 5
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 6 [
                        .split 2 [
                            .witness (mkRat 3 208) (mkRat 1 64) 9,
                            .split 12 [
                                .witness (mkRat 7 240) (mkRat 1 32) 1,
                                .witness (mkRat 1 20) (mkRat 9 176) 5
                              ]
                          ],
                        .witness (mkRat 1 32) (mkRat 1 30) 15
                      ],
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 11,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 1 20) (mkRat 9 176) 13,
                                        .witness (mkRat 7 240) (mkRat 1 32) 9
                                      ],
                                    .witness (mkRat 3 208) (mkRat 1 64) 1
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 7
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 11
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 3,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 1,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 3 208) (mkRat 1 64) 9,
                                    .split 12 [
                                        .witness (mkRat 7 240) (mkRat 1 32) 1,
                                        .witness (mkRat 1 20) (mkRat 9 176) 5
                                      ]
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 15
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 1 32) (mkRat 1 30) 7,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 1 20) (mkRat 9 176) 13,
                                .witness (mkRat 7 240) (mkRat 1 32) 9
                              ],
                            .witness (mkRat 3 208) (mkRat 1 64) 1
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 7
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 3
          ]
      ]
  ]

def stepTree_K15_8_16_j6_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 7
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 7
                                                      ],
                                                    .witness (mkRat 7 120) (mkRat 1 16) 7
                                                  ],
                                                .witness (mkRat 1 32) (mkRat 1 30) 5
                                              ],
                                            .witness (mkRat 1 16) (mkRat 1 15) 7
                                          ],
                                        .witness (mkRat 17 208) (mkRat 1 12) 3
                                      ],
                                    .witness (mkRat 7 120) (mkRat 1 16) 5
                                  ],
                                .witness (mkRat 3 32) (mkRat 23 240) 7
                              ],
                            .witness (mkRat 1 16) (mkRat 1 15) 1
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 3
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 1 16) (mkRat 1 15) 5,
                            .split 6 [
                                .witness (mkRat 3 32) (mkRat 23 240) 3,
                                .split 14 [
                                    .witness (mkRat 7 120) (mkRat 1 16) 1,
                                    .split 4 [
                                        .witness (mkRat 17 208) (mkRat 1 12) 7,
                                        .split 12 [
                                            .witness (mkRat 1 16) (mkRat 1 15) 3,
                                            .split 10 [
                                                .witness (mkRat 1 32) (mkRat 1 30) 1,
                                                .split 2 [
                                                    .witness (mkRat 7 120) (mkRat 1 16) 3,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 52) (mkRat 1 48) 3
                                                          ],
                                                        .witness (mkRat 1 13) (mkRat 5 64) 3
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 0 1) (mkRat 1 240) 1
                      ],
                    .witness (mkRat 9 80) (mkRat 5 44) 3
                  ],
                .witness (mkRat 23 224) (mkRat 5 48) 5
              ]
          ],
        .witness (mkRat 1 24) (mkRat 9 208) 1
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .split 6 [
                            .split 14 [
                                .split 2 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .split 10 [
                                        .witness (mkRat 7 120) (mkRat 1 16) 7,
                                        .witness (mkRat 1 88) (mkRat 1 80) 7
                                      ]
                                  ],
                                .witness (mkRat 7 120) (mkRat 1 16) 5
                              ],
                            .witness (mkRat 3 32) (mkRat 23 240) 7
                          ],
                        .witness (mkRat 1 16) (mkRat 1 15) 1
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .witness (mkRat 1 88) (mkRat 1 80) 5
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 3
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 1,
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 3
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 1
          ],
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 8 [
                        .witness (mkRat 1 16) (mkRat 1 15) 5,
                        .split 6 [
                            .witness (mkRat 3 32) (mkRat 23 240) 3,
                            .split 14 [
                                .witness (mkRat 7 120) (mkRat 1 16) 1,
                                .split 2 [
                                    .split 10 [
                                        .witness (mkRat 1 88) (mkRat 1 80) 3,
                                        .witness (mkRat 7 120) (mkRat 1 16) 3
                                      ],
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 2 [
                            .split 12 [
                                .split 8 [
                                    .witness (mkRat 3 64) (mkRat 5 104) 3,
                                    .witness (mkRat 1 88) (mkRat 1 80) 5
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 3
                              ],
                            .split 12 [
                                .witness (mkRat 1 32) (mkRat 1 30) 7,
                                .split 8 [
                                    .witness (mkRat 1 88) (mkRat 1 80) 1,
                                    .witness (mkRat 3 64) (mkRat 5 104) 7
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 9 80) (mkRat 5 44) 3
              ],
            .witness (mkRat 23 224) (mkRat 5 48) 5
          ]
      ]
  ]

def stepTree_K15_8_16_j7_881 : TightCertTree 15 :=
.split 5 [
    .split 11 [
        .split 0 [
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .split 6 [
                                .split 14 [
                                    .split 4 [
                                        .split 12 [
                                            .split 10 [
                                                .split 2 [
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 0,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 3
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 13
                                                      ],
                                                    .witness (mkRat 0 1) (mkRat 1 240) 3
                                                  ],
                                                .witness (mkRat 7 240) (mkRat 1 32) 7
                                              ],
                                            .witness (mkRat 0 1) (mkRat 1 240) 13
                                          ],
                                        .witness (mkRat 1 52) (mkRat 1 48) 5
                                      ],
                                    .witness (mkRat 0 1) (mkRat 1 240) 7
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 13
                              ],
                            .witness (mkRat 0 1) (mkRat 1 240) 1
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 3
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 5
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 1
              ],
            .split 1 [
                .split 3 [
                    .split 7 [
                        .split 8 [
                            .witness (mkRat 0 1) (mkRat 1 240) 9,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 14 [
                                    .witness (mkRat 0 1) (mkRat 1 240) 15,
                                    .split 4 [
                                        .witness (mkRat 1 52) (mkRat 1 48) 13,
                                        .split 12 [
                                            .witness (mkRat 0 1) (mkRat 1 240) 5,
                                            .split 10 [
                                                .witness (mkRat 7 240) (mkRat 1 32) 15,
                                                .split 2 [
                                                    .witness (mkRat 0 1) (mkRat 1 240) 11,
                                                    .split 9 [
                                                        .split 13 [
                                                            .diag 1,
                                                            .witness (mkRat 1 24) (mkRat 9 208) 11
                                                          ],
                                                        .witness (mkRat 3 208) (mkRat 1 64) 5
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 7 120) (mkRat 1 16) 3
                      ],
                    .witness (mkRat 1 20) (mkRat 9 176) 5
                  ],
                .witness (mkRat 9 224) (mkRat 1 24) 9
              ]
          ],
        .witness (mkRat 1 52) (mkRat 1 48) 7
      ],
    .split 0 [
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 6 [
                        .split 2 [
                            .witness (mkRat 3 208) (mkRat 1 64) 11,
                            .split 12 [
                                .witness (mkRat 7 240) (mkRat 1 32) 3,
                                .witness (mkRat 1 20) (mkRat 9 176) 15
                              ]
                          ],
                        .witness (mkRat 1 32) (mkRat 1 30) 13
                      ],
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 1,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                            .split 6 [
                                .witness (mkRat 1 32) (mkRat 1 30) 5,
                                .split 2 [
                                    .split 12 [
                                        .witness (mkRat 1 20) (mkRat 9 176) 7,
                                        .witness (mkRat 7 240) (mkRat 1 32) 11
                                      ],
                                    .witness (mkRat 3 208) (mkRat 1 64) 3
                                  ]
                              ]
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 5
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 1
          ],
        .split 1 [
            .split 3 [
                .split 8 [
                    .split 7 [
                        .witness (mkRat 0 1) (mkRat 1 240) 9,
                        .split 11 [
                            .witness (mkRat 7 120) (mkRat 1 16) 3,
                            .split 6 [
                                .split 2 [
                                    .witness (mkRat 3 208) (mkRat 1 64) 11,
                                    .split 12 [
                                        .witness (mkRat 7 240) (mkRat 1 32) 3,
                                        .witness (mkRat 1 20) (mkRat 9 176) 15
                                      ]
                                  ],
                                .witness (mkRat 1 32) (mkRat 1 30) 13
                              ]
                          ]
                      ],
                    .split 6 [
                        .witness (mkRat 1 32) (mkRat 1 30) 5,
                        .split 2 [
                            .split 12 [
                                .witness (mkRat 1 20) (mkRat 9 176) 7,
                                .witness (mkRat 7 240) (mkRat 1 32) 11
                              ],
                            .witness (mkRat 3 208) (mkRat 1 64) 3
                          ]
                      ]
                  ],
                .witness (mkRat 1 20) (mkRat 9 176) 5
              ],
            .witness (mkRat 9 224) (mkRat 1 24) 9
          ]
      ]
  ]

/-! #### `k = 8` (`K = 7, N = 8 = 2^3`, exact minimal `Q₀ = 121`) -/

theorem certTree_K7_d2_121_valid :
    checkTightCertTree 7 2 121 certTree_K7_d2_121 = true := by decide
theorem stepTree_K7_2_4_j0_121_valid :
    checkTightStepTree 7 2 2 0 121 stepTree_K7_2_4_j0_121 = true := by decide
theorem stepTree_K7_2_4_j1_121_valid :
    checkTightStepTree 7 2 2 1 121 stepTree_K7_2_4_j1_121 = true := by decide
theorem stepTree_K7_4_8_j0_121_valid :
    checkTightStepTree 7 4 2 0 121 stepTree_K7_4_8_j0_121 = true := by decide
theorem stepTree_K7_4_8_j1_121_valid :
    checkTightStepTree 7 4 2 1 121 stepTree_K7_4_8_j1_121 = true := by decide
theorem stepTree_K7_4_8_j2_121_valid :
    checkTightStepTree 7 4 2 2 121 stepTree_K7_4_8_j2_121 = true := by decide
theorem stepTree_K7_4_8_j3_121_valid :
    checkTightStepTree 7 4 2 3 121 stepTree_K7_4_8_j3_121 = true := by decide

def stepTrees_K7_2_4_121 : Fin 2 → TightCertTree 7
  | ⟨0, _⟩ => stepTree_K7_2_4_j0_121
  | ⟨1, _⟩ => stepTree_K7_2_4_j1_121

def stepTrees_K7_4_8_121 : Fin 4 → TightCertTree 7
  | ⟨0, _⟩ => stepTree_K7_4_8_j0_121
  | ⟨1, _⟩ => stepTree_K7_4_8_j1_121
  | ⟨2, _⟩ => stepTree_K7_4_8_j2_121
  | ⟨3, _⟩ => stepTree_K7_4_8_j3_121

theorem stepTrees_K7_2_4_121_valid :
    ∀ j0 : Fin 2, checkTightStepTree 7 2 2 j0.1 121 (stepTrees_K7_2_4_121 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K7_2_4_j0_121_valid
  · exact stepTree_K7_2_4_j1_121_valid

theorem stepTrees_K7_4_8_121_valid :
    ∀ j0 : Fin 4, checkTightStepTree 7 4 2 j0.1 121 (stepTrees_K7_4_8_121 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K7_4_8_j0_121_valid
  · exact stepTree_K7_4_8_j1_121_valid
  · exact stepTree_K7_4_8_j2_121_valid
  · exact stepTree_K7_4_8_j3_121_valid

/-- Full unconditional `k = 8` (`K = 7, N = 8`) tight-orbit theorem for all `Q ≥ 121`. -/
theorem hypTightH_7_ge121 : ∀ Q ≥ 121, HypTightH 7 Q :=
  hypTightH_7_of_stepTrees (by decide) stepTrees_K7_2_4_121 stepTrees_K7_4_8_121
    certTree_K7_d2_121_valid stepTrees_K7_2_4_121_valid stepTrees_K7_4_8_121_valid

/-- Every primitive tight lift of `k = 8` (`K = 7, N = 8`) modulo any `Q ≥ 121`
(coprime to `8` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift7_ge121 {Q : ℕ} (hQ : 121 ≤ Q) {v : Fin 7 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 7 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_7_ge121 Q hQ) hgcd hlift

/-! #### `k = 9` (`K = 8, N = 9 = 3^2`, exact minimal `Q₀ = 217`) -/

theorem maskTree_K8_d3_217_valid :
    checkTightMaskTree 8 3 217 maskTree_K8_d3_217 = true := by decide
theorem stepTree_K8_3_9_j0_217_valid :
    checkTightStepTree 8 3 3 0 217 stepTree_K8_3_9_j0_217 = true := by decide
theorem stepTree_K8_3_9_j1_217_valid :
    checkTightStepTree 8 3 3 1 217 stepTree_K8_3_9_j1_217 = true := by decide
theorem stepTree_K8_3_9_j2_217_valid :
    checkTightStepTree 8 3 3 2 217 stepTree_K8_3_9_j2_217 = true := by decide

def stepTrees_K8_3_9_217 : Fin 3 → TightCertTree 8
  | ⟨0, _⟩ => stepTree_K8_3_9_j0_217
  | ⟨1, _⟩ => stepTree_K8_3_9_j1_217
  | ⟨2, _⟩ => stepTree_K8_3_9_j2_217

theorem stepTrees_K8_3_9_217_valid :
    ∀ j0 : Fin 3, checkTightStepTree 8 3 3 j0.1 217 (stepTrees_K8_3_9_217 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K8_3_9_j0_217_valid
  · exact stepTree_K8_3_9_j1_217_valid
  · exact stepTree_K8_3_9_j2_217_valid

/-- Full unconditional `k = 9` (`K = 8, N = 9`) tight-orbit theorem for all `Q ≥ 217`. -/
theorem hypTightH_8_ge217 : ∀ Q ≥ 217, HypTightH 8 Q :=
  hypTightH_8_of_mask_and_stepTrees (by decide) stepTrees_K8_3_9_217
    maskTree_K8_d3_217_valid stepTrees_K8_3_9_217_valid

/-- Every primitive tight lift of `k = 9` (`K = 8, N = 9`) modulo any `Q ≥ 217`
(coprime to `9` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift8_ge217 {Q : ℕ} (hQ : 217 ≤ Q) {v : Fin 8 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 8 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_8_ge217 Q hQ) hgcd hlift

/-! #### `k = 10` (`K = 9, N = 10 = 2 · 5`, exact `d = 2` at `Q₀ = 241`, full closure at `Q₀ = 500`) -/

theorem certTree_K9_d2_241_valid :
    checkTightCertTree 9 2 241 certTree_K9_d2_241 = true := by decide
theorem certTree_K9_d2_500_valid :
    checkTightCertTree 9 2 500 certTree_K9_d2_500 = true := by decide
theorem maskTree_K9_d5_500_valid :
    checkTightMaskTree 9 5 500 maskTree_K9_d5_500 = true := by decide +kernel

/-- Exact minimal-`Q₀` diagonal-lift theorem for `k = 10` (`K = 9, d = 2, Q₀ = 241`). -/
theorem diagLift_9_2_ge241 {Q : ℕ} (hQ : 241 ≤ Q) {m : Fin 9 → ℤ}
    (hm : WitnessFreeLift 9 Q 2 m) : DiagLift 9 2 m :=
  diagLift_of_checkTightCertTree (by decide : 2 ∣ 10) certTree_K9_d2_241_valid hQ hm

/-- Full unconditional `k = 10` (`K = 9, N = 10`) tight-orbit theorem for all `Q ≥ 500`. -/
theorem hypTightH_9_ge500 : ∀ Q ≥ 500, HypTightH 9 Q :=
  hypTightH_9_of_cert_and_mask certTree_K9_d2_500_valid maskTree_K9_d5_500_valid

/-- Every primitive tight lift of `k = 10` (`K = 9, N = 10`) modulo any `Q ≥ 500`
(coprime to `10` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift9_ge500 {Q : ℕ} (hQ : 500 ≤ Q) {v : Fin 9 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 9 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_9_ge500 Q hQ) hgcd hlift

/-! #### `k = 12` (`K = 11, N = 12 = 2^2 · 3`, exact minimal `Q₀ = 505`) -/

theorem certTree_K11_d2_505_valid :
    checkTightCertTree 11 2 505 certTree_K11_d2_505 = true := by decide
theorem stepTree_K11_2_4_j0_505_valid :
    checkTightStepTree 11 2 2 0 505 stepTree_K11_2_4_j0_505 = true := by decide
theorem stepTree_K11_2_4_j1_505_valid :
    checkTightStepTree 11 2 2 1 505 stepTree_K11_2_4_j1_505 = true := by decide
theorem maskTree_K11_d3_505_valid :
    checkTightMaskTree 11 3 505 maskTree_K11_d3_505 = true := by decide

def stepTrees_K11_2_4_505 : Fin 2 → TightCertTree 11
  | ⟨0, _⟩ => stepTree_K11_2_4_j0_505
  | ⟨1, _⟩ => stepTree_K11_2_4_j1_505

theorem stepTrees_K11_2_4_505_valid :
    ∀ j0 : Fin 2, checkTightStepTree 11 2 2 j0.1 505 (stepTrees_K11_2_4_505 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K11_2_4_j0_505_valid
  · exact stepTree_K11_2_4_j1_505_valid

/-- Full unconditional `k = 12` (`K = 11, N = 12`) tight-orbit theorem for all `Q ≥ 505`. -/
theorem hypTightH_11_ge505 : ∀ Q ≥ 505, HypTightH 11 Q :=
  hypTightH_11_of_step_and_mask stepTrees_K11_2_4_505
    certTree_K11_d2_505_valid stepTrees_K11_2_4_505_valid maskTree_K11_d3_505_valid

/-- Every primitive tight lift of `k = 12` (`K = 11, N = 12`) modulo any `Q ≥ 505`
(coprime to `12` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift11_ge505 {Q : ℕ} (hQ : 505 ≤ Q) {v : Fin 11 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 11 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_11_ge505 Q hQ) hgcd hlift

/-! #### `k = 14` (`K = 13, N = 14 = 2 · 7`, `d = 2` at exact minimal `Q₀ = 771`) -/

theorem certTree_K13_d2_771_valid :
    checkTightCertTree 13 2 771 certTree_K13_d2_771 = true := by decide

/-- Exact minimal-`Q₀` diagonal-lift theorem for `k = 14` (`K = 13, d = 2, Q₀ = 771`).
(`d = 7` is structurally blocked: `min_fail = 13/13` across `1,561` rules.) -/
theorem diagLift_13_2_ge771 {Q : ℕ} (hQ : 771 ≤ Q) {m : Fin 13 → ℤ}
    (hm : WitnessFreeLift 13 Q 2 m) : DiagLift 13 2 m :=
  diagLift_of_checkTightCertTree (by decide : 2 ∣ 14) certTree_K13_d2_771_valid hQ hm

/-! #### `k = 15` (`K = 14, N = 15 = 3 · 5`, `d = 3` at `Q₀ = 901`) -/

theorem maskTree_K14_d3_901_valid :
    checkTightMaskTree 14 3 901 maskTree_K14_d3_901 = true := by decide

/-- Diagonal-lift theorem for `k = 15` (`K = 14, d = 3, Q₀ = 901`).
(`d = 5` is structurally blocked: `min_fail = 7/14` across `1,305` rules.) -/
theorem diagLift_14_3_ge901 {Q : ℕ} (hQ : 901 ≤ Q) {m : Fin 14 → ℤ}
    (hm : WitnessFreeLift 14 Q 3 m) : DiagLift 14 3 m :=
  diagLift_of_checkTightMaskTree (by decide : 3 ∣ 15) maskTree_K14_d3_901_valid hQ hm

/-! #### `k = 16` (`K = 15, N = 16 = 2^4`, exact minimal `Q₀ = 881`) -/

theorem certTree_K15_d2_881_valid :
    checkTightCertTree 15 2 881 certTree_K15_d2_881 = true := by decide
theorem stepTree_K15_2_4_j0_881_valid :
    checkTightStepTree 15 2 2 0 881 stepTree_K15_2_4_j0_881 = true := by decide
theorem stepTree_K15_2_4_j1_881_valid :
    checkTightStepTree 15 2 2 1 881 stepTree_K15_2_4_j1_881 = true := by decide
theorem stepTree_K15_4_8_j0_881_valid :
    checkTightStepTree 15 4 2 0 881 stepTree_K15_4_8_j0_881 = true := by decide
theorem stepTree_K15_4_8_j1_881_valid :
    checkTightStepTree 15 4 2 1 881 stepTree_K15_4_8_j1_881 = true := by decide
theorem stepTree_K15_4_8_j2_881_valid :
    checkTightStepTree 15 4 2 2 881 stepTree_K15_4_8_j2_881 = true := by decide
theorem stepTree_K15_4_8_j3_881_valid :
    checkTightStepTree 15 4 2 3 881 stepTree_K15_4_8_j3_881 = true := by decide
theorem stepTree_K15_8_16_j0_881_valid :
    checkTightStepTree 15 8 2 0 881 stepTree_K15_8_16_j0_881 = true := by decide
theorem stepTree_K15_8_16_j1_881_valid :
    checkTightStepTree 15 8 2 1 881 stepTree_K15_8_16_j1_881 = true := by decide
theorem stepTree_K15_8_16_j2_881_valid :
    checkTightStepTree 15 8 2 2 881 stepTree_K15_8_16_j2_881 = true := by decide
theorem stepTree_K15_8_16_j3_881_valid :
    checkTightStepTree 15 8 2 3 881 stepTree_K15_8_16_j3_881 = true := by decide
theorem stepTree_K15_8_16_j4_881_valid :
    checkTightStepTree 15 8 2 4 881 stepTree_K15_8_16_j4_881 = true := by decide
theorem stepTree_K15_8_16_j5_881_valid :
    checkTightStepTree 15 8 2 5 881 stepTree_K15_8_16_j5_881 = true := by decide
theorem stepTree_K15_8_16_j6_881_valid :
    checkTightStepTree 15 8 2 6 881 stepTree_K15_8_16_j6_881 = true := by decide
theorem stepTree_K15_8_16_j7_881_valid :
    checkTightStepTree 15 8 2 7 881 stepTree_K15_8_16_j7_881 = true := by decide

def stepTrees_K15_2_4_881 : Fin 2 → TightCertTree 15
  | ⟨0, _⟩ => stepTree_K15_2_4_j0_881
  | ⟨1, _⟩ => stepTree_K15_2_4_j1_881

def stepTrees_K15_4_8_881 : Fin 4 → TightCertTree 15
  | ⟨0, _⟩ => stepTree_K15_4_8_j0_881
  | ⟨1, _⟩ => stepTree_K15_4_8_j1_881
  | ⟨2, _⟩ => stepTree_K15_4_8_j2_881
  | ⟨3, _⟩ => stepTree_K15_4_8_j3_881

def stepTrees_K15_8_16_881 : Fin 8 → TightCertTree 15
  | ⟨0, _⟩ => stepTree_K15_8_16_j0_881
  | ⟨1, _⟩ => stepTree_K15_8_16_j1_881
  | ⟨2, _⟩ => stepTree_K15_8_16_j2_881
  | ⟨3, _⟩ => stepTree_K15_8_16_j3_881
  | ⟨4, _⟩ => stepTree_K15_8_16_j4_881
  | ⟨5, _⟩ => stepTree_K15_8_16_j5_881
  | ⟨6, _⟩ => stepTree_K15_8_16_j6_881
  | ⟨7, _⟩ => stepTree_K15_8_16_j7_881

theorem stepTrees_K15_2_4_881_valid :
    ∀ j0 : Fin 2, checkTightStepTree 15 2 2 j0.1 881 (stepTrees_K15_2_4_881 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K15_2_4_j0_881_valid
  · exact stepTree_K15_2_4_j1_881_valid

theorem stepTrees_K15_4_8_881_valid :
    ∀ j0 : Fin 4, checkTightStepTree 15 4 2 j0.1 881 (stepTrees_K15_4_8_881 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K15_4_8_j0_881_valid
  · exact stepTree_K15_4_8_j1_881_valid
  · exact stepTree_K15_4_8_j2_881_valid
  · exact stepTree_K15_4_8_j3_881_valid

theorem stepTrees_K15_8_16_881_valid :
    ∀ j0 : Fin 8, checkTightStepTree 15 8 2 j0.1 881 (stepTrees_K15_8_16_881 j0) = true := by
  intro j0; fin_cases j0
  · exact stepTree_K15_8_16_j0_881_valid
  · exact stepTree_K15_8_16_j1_881_valid
  · exact stepTree_K15_8_16_j2_881_valid
  · exact stepTree_K15_8_16_j3_881_valid
  · exact stepTree_K15_8_16_j4_881_valid
  · exact stepTree_K15_8_16_j5_881_valid
  · exact stepTree_K15_8_16_j6_881_valid
  · exact stepTree_K15_8_16_j7_881_valid

/-- Full unconditional `k = 16` (`K = 15, N = 16`) tight-orbit theorem for all `Q ≥ 881`. -/
theorem hypTightH_15_ge881 : ∀ Q ≥ 881, HypTightH 15 Q :=
  hypTightH_15_of_stepTrees (by decide) stepTrees_K15_2_4_881 stepTrees_K15_4_8_881
    stepTrees_K15_8_16_881 certTree_K15_d2_881_valid stepTrees_K15_2_4_881_valid
    stepTrees_K15_4_8_881_valid stepTrees_K15_8_16_881_valid

/-- Every primitive tight lift of `k = 16` (`K = 15, N = 16`) modulo any `Q ≥ 881`
(coprime to `16` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift15_ge881 {Q : ℕ} (hQ : 881 ≤ Q) {v : Fin 15 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 15 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_15_ge881 Q hQ) hgcd hlift

end LonelyRunner.CompositeTight
