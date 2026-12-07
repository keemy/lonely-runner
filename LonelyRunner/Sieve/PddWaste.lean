module

public import LonelyRunner.Sieve.StagedClosure
public import LonelyRunner.Sieve.GcdShiftGen
public import LonelyRunner.Sieve.FlagGeometry

@[expose] public section

/-!
# Cofactor Prime-Divisibility Gain (Silver Lemma 3.1) & PDD-Sharp PD Closure

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932`, `lean/LonelyRunner/K18Sieve.lean` §1), integrated with
`LonelyRunner.Staged`, `LonelyRunner.GcdShiftGen`, and `LonelyRunner.FlagGeometry`.

Contains:
1. **Silver Lemma 3.1 (`pddExp`, `pdd_dvd_prod`, `pdd_exponent_bound`):**
   When `D ≥ 1`, `Q` is a finite set of primes not dividing `D`, `D * (∏ q ∈ Q, q) ∣ ∏ i, v i`,
   and `d ≥ 1` divides `k = M.card ≥ 1` coordinates `v i` (`i ∈ M`),
   `d ^ (k - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p k) ∣ ∏ i, v i`.
2. **`speedProd` and Logarithmic Forms (`pdd_dvd_speedProd`, `pdd_log_speedProd`).**
3. **Fast Computable `pddBonusList` & `pddBonusProd_eq_of_facs`:**
   Avoids `Nat.primeFactors` at `decide +kernel` time via verified prime-power factorization
   lists `facs : List (ℕ × ℕ)` (`checkDvdFacs D facs = true`), making `D15..D20` (`baseLcm` and
   `D_forced`) instant in `decide +kernel`.
4. **PDD-Sharp Cell-Coupled PD Closure (`checkPDWitnessCellSharpPdd`,
   `heavy_class_closed_PD_pdd_of_cell_table`):**
   Upgrades `checkPDWitnessCellSharp` / `heavy_class_closed_PD_of_cell_table` to replace
   squarefree `N_sqf` with `N_Q * pddBonusList facs k` (= `N_Q * pddBonusProd D k`) when
   `D * N_Q ∣ speedProd v`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.PddWaste

open scoped BigOperators Matrix
open LonelyRunner.Staged
open LonelyRunner.GcdShiftGen
open LonelyRunner.FlagGeometry

/-! ## §1  Silver Lemma 3.1 (`pddExp`, `pdd_dvd_prod`, `pdd_exponent_bound`) -/

section Lemma31

/-- Optimal residual `p`-adic exponent `e_p(k) = min_{a ∈ ℕ} (max(k * a, ν_p(D)) - (k - 1) * a)`
guaranteed beyond `(k - 1) * ν_p(d)` at each prime `p ∣ D` when `d` divides `k` coordinates. -/
def pddExp (D p k : ℕ) : ℕ :=
  (Finset.range (D.factorization p + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun a => max (k * a) (D.factorization p) - (k - 1) * a)

/-- `pddExp D p k` is bounded above by `max (k * a) (D.factorization p) - (k - 1) * a` for
**every** `a : ℕ` (not only `a ≤ D.factorization p`). -/
theorem pddExp_le (D p k a : ℕ) :
    pddExp D p k ≤ max (k * a) (D.factorization p) - (k - 1) * a := by
  unfold pddExp
  have hne : (Finset.range (D.factorization p + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  by_cases ha : a ≤ D.factorization p
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  · have h0 :
        (Finset.range (D.factorization p + 1)).inf' hne
          (fun b => max (k * b) (D.factorization p) - (k - 1) * b) ≤ D.factorization p := by
      have hm := (Finset.range (D.factorization p + 1)).inf'_le
        (f := fun b => max (k * b) (D.factorization p) - (k - 1) * b)
        (Finset.mem_range.mpr (Nat.succ_pos _))
      rw [Nat.mul_zero, Nat.mul_zero, Nat.sub_zero, Nat.zero_max] at hm
      exact hm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_mul, Nat.zero_sub, Nat.sub_zero, Nat.zero_max] at h0 ⊢
      exact h0
    · have hka : D.factorization p ≤ k * a := by
        calc D.factorization p ≤ 1 * a := by omega
          _ ≤ k * a := Nat.mul_le_mul_right a hk
      have hval : max (k * a) (D.factorization p) - (k - 1) * a = a := by
        rw [Nat.max_eq_left hka]
        have hmul : k * a = (k - 1) * a + a := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, Nat.add_mul, Nat.one_mul]
        omega
      rw [hval]
      omega

/-- `pddExp D p k` is attained at some `a : ℕ`, so `pddExp D p k = min_{a ∈ ℕ} (...)`. -/
theorem exists_eq_pddExp (D p k : ℕ) :
    ∃ a : ℕ, pddExp D p k = max (k * a) (D.factorization p) - (k - 1) * a := by
  unfold pddExp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (D.factorization p + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun b => max (k * b) (D.factorization p) - (k - 1) * b)
  exact ⟨a, ha⟩

private theorem factorization_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) :
    (∏ q ∈ Q, q).factorization p = if p ∈ Q then 1 else 0 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hQ a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    rw [Finset.prod_insert ha,
      Nat.factorization_mul ha_prime.ne_zero hs_pos.ne', Finsupp.add_apply, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa
      simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by
        rw [ha_prime.factorization]
        simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

private theorem factorization_prod_prime_pows {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ S, r ^ f r).factorization p = if p ∈ S then f p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have ha_pow_ne : a ^ f a ≠ 0 := pow_ne_zero _ ha_prime.ne_zero
    have hs_pos : 0 < ∏ r ∈ s, r ^ f r :=
      Finset.prod_pos fun r hr => pow_pos (hs_prime r hr).pos _
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_pow_ne hs_pos.ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa
      simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by
        rw [ha_prime.factorization]
        simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

/-- Divisibility form of Silver Lemma 3.1: under the hypotheses of `pdd_exponent_bound`,
`d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card)` divides
`∏ i, v i`. -/
theorem pdd_dvd_prod {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (_hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ ∏ i, v i)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (_hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ∣
      ∏ i, v i := by
  classical
  set Pv : ℕ := ∏ i, v i
  have hPv_pos : 0 < Pv := Finset.prod_pos fun i _ => hv i
  set NQ : ℕ := ∏ q ∈ Q, q
  have hNQ_pos : 0 < NQ := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  set PD : ℕ := ∏ p ∈ D.primeFactors, p ^ pddExp D p M.card
  have hPD_pos : 0 < PD :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd_pow_pos : 0 < d ^ (M.card - 1) := pow_pos (by omega) _
  set LHS : ℕ := d ^ (M.card - 1) * NQ * PD
  have hLHS_pos : 0 < LHS := Nat.mul_pos (Nat.mul_pos hd_pow_pos hNQ_pos) hPD_pos
  have hd_dvd : d ^ M.card ∣ Pv := by
    have h1 : (∏ _i ∈ M, d) ∣ ∏ i ∈ M, v i := Finset.prod_dvd_prod_of_dvd _ _ hM
    rw [Finset.prod_const] at h1
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ M))
  have hfac_d : (d ^ M.card).factorization ≤ Pv.factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) hPv_pos.ne').mpr hd_dvd
  have hfac_DNQ : (D * NQ).factorization ≤ Pv.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.mul_pos (by omega) hNQ_pos).ne' hPv_pos.ne').mpr hdvd
  refine (Nat.factorization_le_iff_dvd hLHS_pos.ne' hPv_pos.ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · have hLHS_p :
        LHS.factorization p =
          (M.card - 1) * d.factorization p +
            (if p ∈ Q then 1 else 0) +
            (if p ∈ D.primeFactors then pddExp D p M.card else 0) := by
      dsimp only [LHS]
      rw [Nat.factorization_mul (Nat.mul_pos hd_pow_pos hNQ_pos).ne' hPD_pos.ne',
        Finsupp.add_apply,
        Nat.factorization_mul hd_pow_pos.ne' hNQ_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        factorization_prod_primes (fun q hq => (hQ q hq).1),
        factorization_prod_prime_pows (fun r hr => Nat.prime_of_mem_primeFactors hr)]
    have hPv_ge_kd : M.card * d.factorization p ≤ Pv.factorization p := by
      have h := hfac_d p
      rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    have hPv_ge_DNQ :
        D.factorization p + (if p ∈ Q then 1 else 0) ≤ Pv.factorization p := by
      have h := hfac_DNQ p
      rwa [Nat.factorization_mul (by omega) hNQ_pos.ne', Finsupp.add_apply,
        factorization_prod_primes (fun q hq => (hQ q hq).1)] at h
    rw [hLHS_p]
    set α : ℕ := d.factorization p
    have hPv_kd' : M.card * α ≤ Pv.factorization p := hPv_ge_kd
    have hkm1_le : (M.card - 1) * α + α = M.card * α := by
      have hk1 : M.card = (M.card - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.add_mul, Nat.one_mul]
    by_cases hpD : p ∈ D.primeFactors
    · have hp_dvd_D : p ∣ D := Nat.dvd_of_mem_primeFactors hpD
      have hp_not_Q : p ∉ Q := fun hpQ => (hQ p hpQ).2 hp_dvd_D
      simp only [hp_not_Q, ↓reduceIte, hpD, Nat.add_zero] at hPv_ge_DNQ ⊢
      have hexp := pddExp_le D p M.card α
      have hmax_le : max (M.card * α) (D.factorization p) ≤ Pv.factorization p :=
        max_le hPv_kd' hPv_ge_DNQ
      omega
    · simp only [hpD, ↓reduceIte, Nat.add_zero]
      by_cases hpQ : p ∈ Q
      · simp only [hpQ, ↓reduceIte] at hPv_ge_DNQ ⊢
        rcases Nat.eq_zero_or_pos α with hα0 | hαpos
        · rw [hα0, Nat.mul_zero, Nat.zero_add]
          omega
        · omega
      · simp only [hpQ, ↓reduceIte, Nat.add_zero]
        omega
  · rw [Nat.factorization_eq_zero_of_not_prime LHS hp]
    exact Nat.zero_le _

/-- **Silver Lemma 3.1 (`pdd_exponent_bound`, Squarefree-cofactor prime-divisibility gain).**
Let `v : Fin n → ℕ` have positive entries, `D ≥ 1`, and `Q` be a finite set of primes not dividing
`D` such that `D * (∏ q ∈ Q, q) ∣ ∏ i, v i`. If `d ≥ 1` divides every `v i` for `i ∈ M` with
`1 ≤ M.card`, then
`d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ≤ ∏ i, v i`. -/
theorem pdd_exponent_bound {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ ∏ i, v i)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ≤
      ∏ i, v i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => hv i) (pdd_dvd_prod v hv D hD Q hQ hdvd d hd M hM hk)

end Lemma31

/-! ## §2  `pddBonusProd`, `speedProd` Forms, and Fast Factorization Evaluation -/

section BonusAndLog

/-- Cofactor prime-divisibility bonus product `∏_{p ∣ D} p ^ pddExp D p k`. -/
def pddBonusProd (D k : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, p ^ pddExp D p k

theorem pddBonusProd_pos (D k : ℕ) : 0 < pddBonusProd D k := by
  unfold pddBonusProd
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- `speedProd` divisibility form of Silver Lemma 3.1. -/
theorem pdd_dvd_speedProd {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProd D M.card ∣ speedProd v := by
  rw [Staged.speedProd_eq_prod] at hdvd ⊢
  exact pdd_dvd_prod v hv D hD Q hQ hdvd d hd M hM hk

/-- Logarithmic `speedProd` form of Silver Lemma 3.1:
`Real.log ((∏ q ∈ Q, q) * pddBonusProd D M.card : ℕ) + (M.card - 1) * Real.log d ≤ Real.log (speedProd v)`. -/
theorem pdd_log_speedProd {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    Real.log (((∏ q ∈ Q, q) * pddBonusProd D M.card : ℕ) : ℝ) +
        ((M.card : ℝ) - 1) * Real.log (d : ℝ) ≤
      Real.log (speedProd v : ℝ) := by
  have hdvd' := pdd_dvd_speedProd v hv D hD Q hQ hdvd d hd M hM hk
  have hsp_pos : 0 < speedProd v := Staged.speedProd_pos hv
  have hle : d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProd D M.card ≤ speedProd v :=
    Nat.le_of_dvd hsp_pos hdvd'
  have hNQ_pos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hB_pos : 0 < pddBonusProd D M.card := pddBonusProd_pos D M.card
  have hd_pos : 0 < d := by omega
  have hNB_pos : 0 < (∏ q ∈ Q, q) * pddBonusProd D M.card := Nat.mul_pos hNQ_pos hB_pos
  have hLHS_pos : 0 < ((∏ q ∈ Q, q) * pddBonusProd D M.card) * d ^ (M.card - 1) :=
    Nat.mul_pos hNB_pos (pow_pos hd_pos _)
  have hle' : ((∏ q ∈ Q, q) * pddBonusProd D M.card) * d ^ (M.card - 1) ≤ speedProd v := by
    calc ((∏ q ∈ Q, q) * pddBonusProd D M.card) * d ^ (M.card - 1)
        = d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProd D M.card := by ring
      _ ≤ speedProd v := hle
  have hLHS_R :
      (0 : ℝ) < (((∏ q ∈ Q, q) * pddBonusProd D M.card * d ^ (M.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast hLHS_pos
  have hle_R :
      (((∏ q ∈ Q, q) * pddBonusProd D M.card * d ^ (M.card - 1) : ℕ) : ℝ) ≤ (speedProd v : ℝ) := by
    exact_mod_cast hle'
  have hlog := Real.log_le_log hLHS_R hle_R
  have hNB_ne : (((∏ q ∈ Q, q) * pddBonusProd D M.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hNB_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hNB_ne (pow_ne_zero _ hd_ne), Real.log_pow,
    Nat.cast_sub hk, Nat.cast_one] at hlog
  exact hlog

/-- Pure-`List` evaluator for `min_{a ≤ vp} (max (k * a) vp - (k - 1) * a)`. -/
def pddExpNat (vp k : ℕ) : ℕ :=
  (List.range (vp + 1)).foldl (fun acc a => min acc (max (k * a) vp - (k - 1) * a)) vp

private theorem foldl_min_le_init (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc a => min acc (f a)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min init (f x))).trans (min_le_left _ _)

private theorem foldl_min_le_mem (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) {a : ℕ} (ha : a ∈ l) :
    l.foldl (fun acc x => min acc (f x)) init ≤ f a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact (foldl_min_le_init f xs (min init (f a))).trans (min_le_right _ _)
    · exact ih (min init (f x)) hxs

private theorem foldl_min_eq_init_or_mem (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc x => min acc (f x)) init = init ∨
      ∃ a ∈ l, l.foldl (fun acc x => min acc (f x)) init = f a := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min init (f x)) with hinit | ⟨a, hax, haeq⟩
    · rw [hinit]
      rcases min_choice init (f x) with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨x, List.mem_cons_self, hm⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem x hax, haeq⟩

theorem pddExpNat_eq_pddExp (D p k : ℕ) :
    pddExpNat (D.factorization p) k = pddExp D p k := by
  set vp := D.factorization p
  let f : ℕ → ℕ := fun a => max (k * a) vp - (k - 1) * a
  have hf0 : f 0 = vp := by simp [f]
  unfold pddExpNat pddExp
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun a ha => ?_
    have ha_list : a ∈ List.range (vp + 1) := List.mem_range.mpr (Finset.mem_range.mp ha)
    exact foldl_min_le_mem f (List.range (vp + 1)) vp ha_list
  · rcases foldl_min_eq_init_or_mem f (List.range (vp + 1)) vp with h0 | ⟨a, ha, haeq⟩
    · rw [h0, ← hf0]
      exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.succ_pos _))
    · rw [haeq]
      rw [List.mem_range] at ha
      exact Finset.inf'_le _ (Finset.mem_range.mpr ha)

/-- Fast computable cofactor bonus product from an explicit prime-power list `facs = [(p, ν_p(D))]`. -/
def pddBonusList (facs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  facs.foldl (fun acc pv => acc * pv.1 ^ pddExpNat pv.2 k) 1

theorem pddBonusList_pos (facs : List (ℕ × ℕ)) (k : ℕ)
    (hfacs : ∀ pv ∈ facs, 0 < pv.1) : 0 < pddBonusList facs k := by
  unfold pddBonusList
  suffices h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), 0 < acc → (∀ pv ∈ l, 0 < pv.1) →
      0 < l.foldl (fun a pv => a * pv.1 ^ pddExpNat pv.2 k) acc from
    h facs 1 Nat.one_pos hfacs
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons pv rest ih =>
    intro acc hacc hpos
    simp only [List.foldl_cons]
    refine ih _ (Nat.mul_pos hacc (pow_pos (hpos pv List.mem_cons_self) _)) ?_
    intro q hq
    exact hpos q (List.mem_cons_of_mem pv hq)

private theorem pddBonusList_foldl_mul (l : List (ℕ × ℕ)) (k acc : ℕ) :
    l.foldl (fun a pv => a * pv.1 ^ pddExpNat pv.2 k) acc = acc * pddBonusList l k := by
  unfold pddBonusList
  suffices h : ∀ (xs : List (ℕ × ℕ)) (a b : ℕ),
      xs.foldl (fun x pv => x * pv.1 ^ pddExpNat pv.2 k) (a * b) =
        a * xs.foldl (fun x pv => x * pv.1 ^ pddExpNat pv.2 k) b by
    simpa [mul_one] using h l acc 1
  intro xs
  induction xs with
  | nil => intro a b; rfl
  | cons pv rest ih =>
    intro a b
    simp only [List.foldl_cons, mul_assoc]
    exact ih a (b * pv.1 ^ pddExpNat pv.2 k)

theorem pddBonusList_cons (pv : ℕ × ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    pddBonusList (pv :: rest) k = pv.1 ^ pddExpNat pv.2 k * pddBonusList rest k := by
  unfold pddBonusList
  simp only [List.foldl_cons, one_mul]
  exact pddBonusList_foldl_mul rest k _

/-- Strict-increasing check for `List ℕ` (`Nodup` in `O(L)` time for `decide +kernel`). -/
def pddIsStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && pddIsStrictSorted (b :: t)

private theorem pddIsStrictSorted_head_lt {a : ℕ} {t : List ℕ}
    (h : pddIsStrictSorted (a :: t) = true) : ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; simp at hx
  | cons b t ih =>
    simp only [pddIsStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hxt)

theorem pddIsStrictSorted_nodup {xs : List ℕ} (h : pddIsStrictSorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih ?_⟩
    · exact Nat.lt_irrefl a (pddIsStrictSorted_head_lt h a ha)
    · cases t with
      | nil => rfl
      | cons b t' =>
        simp only [pddIsStrictSorted, Bool.and_eq_true] at h
        exact h.2

/-- Structural bounded odd trial division for fast pure-kernel primality verification. -/
def pddPrimeOddLoop (q d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if q < d * d then true
    else if q % d == 0 then false
    else pddPrimeOddLoop q (d + 2) fuel

/-- Fast structural primality check in `ℕ`. -/
def pddIsPrimeFast (q : ℕ) : Bool :=
  if q = 2 then true
  else if q < 2 ∨ q % 2 = 0 then false
  else pddPrimeOddLoop q 3 q

private theorem pddPrimeOddLoop_sound {q d fuel : ℕ} (hq : 3 ≤ q) (hodd : q % 2 ≠ 0)
    (hd_odd : d % 2 = 1) (hinv : ∀ m, 2 ≤ m → m < d → ¬ m ∣ q)
    (h : pddPrimeOddLoop q d fuel = true) : Nat.Prime q := by
  induction fuel generalizing d with
  | zero => simp [pddPrimeOddLoop] at h
  | succ fuel ih =>
    unfold pddPrimeOddLoop at h
    split_ifs at h with hlt hdiv
    · rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hmq => ?_⟩
      by_contra hdvd
      obtain ⟨k, hqk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      by_cases hmd : m < d
      · exact hinv m hm2 hmd ⟨k, hqk⟩
      · by_cases hkd : k < d
        · exact hinv k hk2 hkd ⟨m, by rw [hqk, mul_comm]⟩
        · have hm_ge : d ≤ m := Nat.le_of_not_lt hmd
          have hk_ge : d ≤ k := Nat.le_of_not_lt hkd
          have hsq : d * d ≤ m * k := Nat.mul_le_mul hm_ge hk_ge
          omega
    · refine ih (by omega) ?_ h
      intro m hm2 hm_lt hdvd
      by_cases hmd : m < d
      · exact hinv m hm2 hmd hdvd
      · have hmod : q % d ≠ 0 := by simpa [beq_iff_eq] using hdiv
        have hd_ndvd : ¬ d ∣ q := fun hd' => hmod (Nat.mod_eq_zero_of_dvd hd')
        have hd1_ndvd : ¬ (d + 1) ∣ q := by
          intro h2
          have htwo : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
          exact hodd (Nat.mod_eq_zero_of_dvd (htwo.trans h2))
        have hm_cases : m = d ∨ m = d + 1 := by omega
        rcases hm_cases with rfl | rfl
        · exact hd_ndvd hdvd
        · exact hd1_ndvd hdvd

theorem pddIsPrimeFast_sound {q : ℕ} (h : pddIsPrimeFast q = true) : Nat.Prime q := by
  unfold pddIsPrimeFast at h
  split_ifs at h with h2 hbad
  · subst h2; exact Nat.prime_two
  · have hge3 : 3 ≤ q := by omega
    have hmod2 : q % 2 ≠ 0 := by omega
    exact pddPrimeOddLoop_sound hge3 hmod2 (by decide) (fun m hm2 hm3 => by
      have hm_eq : m = 2 := by omega
      subst hm_eq
      exact Nat.dvd_iff_mod_eq_zero.not.mpr hmod2) h

/-- Product of prime powers from a list of `(p, vp)` pairs. -/
def facsProd (facs : List (ℕ × ℕ)) : ℕ :=
  facs.foldl (fun acc pv => acc * pv.1 ^ pv.2) 1

private theorem facsProd_foldl_mul (l : List (ℕ × ℕ)) (acc : ℕ) :
    l.foldl (fun a pv => a * pv.1 ^ pv.2) acc = acc * facsProd l := by
  unfold facsProd
  suffices h : ∀ (xs : List (ℕ × ℕ)) (a b : ℕ),
      xs.foldl (fun x pv => x * pv.1 ^ pv.2) (a * b) =
        a * xs.foldl (fun x pv => x * pv.1 ^ pv.2) b by
    simpa [mul_one] using h l acc 1
  intro xs
  induction xs with
  | nil => intro a b; rfl
  | cons pv rest ih =>
    intro a b
    simp only [List.foldl_cons, mul_assoc]
    exact ih a (b * pv.1 ^ pv.2)

theorem facsProd_cons (pv : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    facsProd (pv :: rest) = pv.1 ^ pv.2 * facsProd rest := by
  unfold facsProd
  simp only [List.foldl_cons, one_mul]
  exact facsProd_foldl_mul rest _

theorem facsProd_pos (facs : List (ℕ × ℕ)) (hfacs : ∀ pv ∈ facs, 0 < pv.1) :
    0 < facsProd facs := by
  induction facs with
  | nil => simp [facsProd]
  | cons pv rest ih =>
    rw [facsProd_cons]
    exact Nat.mul_pos (pow_pos (hfacs pv List.mem_cons_self) _)
      (ih fun q hq => hfacs q (List.mem_cons_of_mem pv hq))

/-- Fast pure-kernel verification that `facs = [(p, ν_p(D))]` is the prime factorization of `D`. -/
def checkDvdFacs (D : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  decide (0 < D) &&
  pddIsStrictSorted (facs.map Prod.fst) &&
  facs.all (fun pv => pddIsPrimeFast pv.1 && decide (0 < pv.2)) &&
  decide (facsProd facs = D)

theorem checkDvdFacs_sound {D : ℕ} {facs : List (ℕ × ℕ)} (h : checkDvdFacs D facs = true) :
    0 < D ∧ (facs.map Prod.fst).Nodup ∧
      (∀ pv ∈ facs, pv.1.Prime ∧ 0 < pv.2) ∧
      facsProd facs = D := by
  unfold checkDvdFacs at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hD, hsort⟩, hall⟩, hprod⟩
  refine ⟨hD, pddIsStrictSorted_nodup hsort, ?_, hprod⟩
  intro pv hpv
  have h1 := hall pv hpv
  exact ⟨pddIsPrimeFast_sound h1.1, h1.2⟩

private theorem primeFactors_facsProd (facs : List (ℕ × ℕ))
    (hprimes : ∀ pv ∈ facs, pv.1.Prime ∧ 0 < pv.2) :
    (facsProd facs).primeFactors = (facs.map Prod.fst).toFinset := by
  induction facs with
  | nil => simp [facsProd]
  | cons pv rest ih =>
    rcases pv with ⟨p, vp⟩
    have hpv := hprimes (p, vp) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1.Prime ∧ 0 < q.2 :=
      fun q hq => hprimes q (List.mem_cons_of_mem (p, vp) hq)
    have hpow_ne : p ^ vp ≠ 0 := pow_ne_zero _ hpv.1.ne_zero
    have hrest_pos : 0 < facsProd rest := facsProd_pos rest fun q hq => (hrest q hq).1.pos
    rw [facsProd_cons, Nat.primeFactors_mul hpow_ne hrest_pos.ne',
      Nat.primeFactors_pow p hpv.2.ne', hpv.1.primeFactors, ih hrest]
    ext q
    simp

private theorem pddBonusProd_facsProd (facs : List (ℕ × ℕ))
    (hnodup : (facs.map Prod.fst).Nodup)
    (hprimes : ∀ pv ∈ facs, pv.1.Prime ∧ 0 < pv.2) (k : ℕ) :
    pddBonusProd (facsProd facs) k = pddBonusList facs k := by
  induction facs with
  | nil =>
    simp [facsProd, pddBonusProd, pddBonusList]
  | cons pv rest ih =>
    rcases pv with ⟨p, vp⟩
    have hpv := hprimes (p, vp) List.mem_cons_self
    have hrest_primes : ∀ q ∈ rest, q.1.Prime ∧ 0 < q.2 :=
      fun q hq => hprimes q (List.mem_cons_of_mem (p, vp) hq)
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_rest, hnodup_rest⟩
    have hpow_ne : p ^ vp ≠ 0 := pow_ne_zero _ hpv.1.ne_zero
    have hrest_pos : 0 < facsProd rest := facsProd_pos rest fun q hq => (hrest_primes q hq).1.pos
    have hp_not_mem_pf : p ∉ (facsProd rest).primeFactors := by
      rw [primeFactors_facsProd rest hrest_primes, List.mem_toFinset]
      exact hp_not_rest
    have hp_not_dvd_rest : ¬ p ∣ facsProd rest := by
      intro hdvd
      exact hp_not_mem_pf (Nat.mem_primeFactors.mpr ⟨hpv.1, hdvd, hrest_pos.ne'⟩)
    have hfac_p : (facsProd (⟨p, vp⟩ :: rest)).factorization p = vp := by
      rw [facsProd_cons, Nat.factorization_mul hpow_ne hrest_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpv.1.factorization_self,
        mul_one, Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_rest, add_zero]
    have hfac_rest : ∀ q ∈ (facsProd rest).primeFactors,
        (facsProd (⟨p, vp⟩ :: rest)).factorization q = (facsProd rest).factorization q := by
      intro q hq
      have hq_ne : q ≠ p := fun hqp => hp_not_mem_pf (hqp ▸ hq)
      have hq_zero : p.factorization q = 0 := by
        rw [hpv.1.factorization]
        simp [hq_ne]
      rw [facsProd_cons, Nat.factorization_mul hpow_ne hrest_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_zero, mul_zero, zero_add]
    have hpf_eq :
        (facsProd (⟨p, vp⟩ :: rest)).primeFactors = insert p (facsProd rest).primeFactors := by
      rw [facsProd_cons, Nat.primeFactors_mul hpow_ne hrest_pos.ne',
        Nat.primeFactors_pow p hpv.2.ne', hpv.1.primeFactors]
      ext q
      simp
    unfold pddBonusProd at ih ⊢
    rw [hpf_eq, Finset.prod_insert hp_not_mem_pf]
    have hexp_p : pddExp (facsProd (⟨p, vp⟩ :: rest)) p k = pddExpNat vp k := by
      rw [← pddExpNat_eq_pddExp, hfac_p]
    have hprod_rest :
        ∏ q ∈ (facsProd rest).primeFactors,
            q ^ pddExp (facsProd (⟨p, vp⟩ :: rest)) q k =
          ∏ q ∈ (facsProd rest).primeFactors, q ^ pddExp (facsProd rest) q k := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hfq := hfac_rest q hq
      rw [← pddExpNat_eq_pddExp, hfq, pddExpNat_eq_pddExp]
    rw [hexp_p, hprod_rest, ih hnodup_rest hrest_primes, pddBonusList_cons]

/-- Equivalence between `pddBonusProd D k` and fast computable `pddBonusList facs k` when
`checkDvdFacs D facs = true`. Makes `D15..D20` (`baseLcm` and `D_forced`) instant in `decide +kernel`. -/
theorem pddBonusProd_eq_of_facs {D : ℕ} {facs : List (ℕ × ℕ)} (h : checkDvdFacs D facs = true)
    (k : ℕ) :
    pddBonusProd D k = pddBonusList facs k := by
  rcases checkDvdFacs_sound h with ⟨_, hnodup, hprimes, hprod⟩
  rw [← hprod]
  exact pddBonusProd_facsProd facs hnodup hprimes k

/-- Kernel sanity checks on `baseLcm 17 = 12252240` and `D_forced 18 = 33522128640`. -/
def facsBase17 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
def facsForced18 : List (ℕ × ℕ) :=
  [(2, 8), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

theorem checkDvdFacs_base17 : checkDvdFacs 12252240 facsBase17 = true := by decide +kernel
theorem checkDvdFacs_forced18 : checkDvdFacs 33522128640 facsForced18 = true := by decide +kernel

theorem pddBonusProd_base17_18 :
    pddBonusProd 12252240 18 = pddBonusList facsBase17 18 :=
  pddBonusProd_eq_of_facs checkDvdFacs_base17 18

theorem pddBonusProd_forced18_19 :
    pddBonusProd 33522128640 19 = pddBonusList facsForced18 19 :=
  pddBonusProd_eq_of_facs checkDvdFacs_forced18 19

end BonusAndLog

/-! ## §3  PDD-Sharp Cell-Coupled PD Closure (`checkPDWitnessCellSharpPdd`) -/

section CellSharpPdd

private theorem pdd_log_rat_gt_of_cert_sub (m k c d Nnum Nden : ℕ) (B : ℚ)
    (hd : 0 < d) (hNnum : 0 < Nnum) (hNden : 0 < Nden)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow : 13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k) :
    (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hNnumR : (0 : ℝ) < (Nnum : ℝ) := Nat.cast_pos.mpr hNnum
  have hNdenR : (0 : ℝ) < (Nden : ℝ) := Nat.cast_pos.mpr hNden
  have hcdR : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by positivity
  have he_lt : Real.exp 1 < (13591409143 : ℝ) / 5000000000 := by
    have hd9 := Real.exp_one_lt_d9
    linarith
  have hm_le : Real.exp (m : ℝ) ≤ ((13591409143 : ℝ) / 5000000000) ^ m := by
    calc
      Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ ((13591409143 : ℝ) / 5000000000) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le m
  have h1c_le : ((c : ℝ) + (d : ℝ)) / (d : ℝ) ≤ Real.exp ((c : ℝ) / (d : ℝ)) := by
    have hadd := Real.add_one_le_exp ((c : ℝ) / (d : ℝ))
    have heq : (c : ℝ) / (d : ℝ) + 1 = ((c : ℝ) + (d : ℝ)) / (d : ℝ) := by
      field_simp [hdR.ne']
    linarith
  have hcdk_le :
      ((c : ℝ) + (d : ℝ)) ^ k ≤ (d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
    have hpow_le : (((c : ℝ) + (d : ℝ)) / (d : ℝ)) ^ k ≤ (Real.exp ((c : ℝ) / (d : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hcdR.le hdR.le) h1c_le k
    rw [div_pow, ← Real.exp_natCast_mul, div_le_iff₀ (pow_pos hdR k), mul_comm] at hpow_le
    exact hpow_le
  have hBR : (B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr hB
    push_cast at hq
    rw [← mul_div_assoc]
    exact hq
  have hpowR : (13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ) <
      (Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k := by
    exact_mod_cast hpow
  have h5_pos : (0 : ℝ) < (5000000000 : ℝ) ^ m := by positivity
  have hchain :
      Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k * (Nden : ℝ) <
        (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
    have hstep1 :
        Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k ≤
          (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m := by
      calc
        Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k
            ≤ Real.exp (B : ℝ) * ((d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hcdk_le (Real.exp_pos _).le
        _ = (d : ℝ) ^ k * Real.exp ((B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
              rw [Real.exp_add]; ring
        _ ≤ (d : ℝ) ^ k * Real.exp (m : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBR) (pow_nonneg hdR.le k)
        _ ≤ (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m :=
              mul_le_mul_of_nonneg_left hm_le (pow_nonneg hdR.le k)
    have hstep2 :
        (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ) <
          (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
      calc
        (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ)
            = ((13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ)) / (5000000000 : ℝ) ^ m := by
                rw [div_pow]; ring
        _ < ((Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k) /
              (5000000000 : ℝ) ^ m :=
            div_lt_div_of_pos_right hpowR h5_pos
        _ = (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
            field_simp [h5_pos.ne']
    have hstep1' := mul_le_mul_of_nonneg_right hstep1 hNdenR.le
    exact lt_of_le_of_lt hstep1' hstep2
  have hexp_lt : Real.exp (B : ℝ) < (Nnum : ℝ) / (Nden : ℝ) := by
    have hpos_ck : (0 : ℝ) < ((c : ℝ) + (d : ℝ)) ^ k := pow_pos hcdR k
    rw [lt_div_iff₀ hNdenR]
    nlinarith
  exact (Real.lt_log_iff_exp_lt (div_pos hNnumR hNdenR)).mpr hexp_lt

private theorem pdd_log_rat_gt_of_cert_sub_rat (m k c d : ℕ) (B Nq : ℚ)
    (hd : 0 < d) (hNq : 0 < Nq)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow :
      (13591409143 : ℚ) ^ m * (d : ℚ) ^ k <
        Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k) :
    (B : ℝ) < Real.log (Nq : ℝ) := by
  have hNnum : 0 < Nq.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hNq).ne'
  have hNnum_eq : (Nq.num.natAbs : ℤ) = Nq.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hNq).le
  have hNq_q : ((Nq.num.natAbs : ℚ) / (Nq.den : ℚ)) = Nq := by
    have hnum : (Nq.num.natAbs : ℚ) = (Nq.num : ℚ) := by
      have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
      simpa using this
    rw [hnum, Rat.num_div_den]
  have hNq_eq : ((Nq.num.natAbs : ℝ) / (Nq.den : ℝ)) = (Nq : ℝ) := by
    have hq : (((Nq.num.natAbs : ℚ) / (Nq.den : ℚ) : ℚ) : ℝ) = (Nq : ℝ) := by
      exact_mod_cast hNq_q
    simpa using hq
  rw [← hNq_eq]
  refine pdd_log_rat_gt_of_cert_sub m k c d Nq.num.natAbs Nq.den B hd hNnum Nq.den_pos hB ?_
  have hpowQ : ((13591409143 ^ m * d ^ k * Nq.den : ℕ) : ℚ) <
      ((Nq.num.natAbs * 5000000000 ^ m * (c + d) ^ k : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < (Nq.den : ℚ) := Nat.cast_pos.mpr Nq.den_pos
    have hmul := mul_lt_mul_of_pos_right hpow hden_pos
    have hnd : Nq * (Nq.den : ℚ) = (Nq.num.natAbs : ℚ) := by
      calc
        Nq * (Nq.den : ℚ) = ((Nq.num : ℚ) / (Nq.den : ℚ)) * (Nq.den : ℚ) := by
          conv_lhs => left; rw [← Rat.num_div_den Nq]
        _ = (Nq.num : ℚ) := div_mul_cancel₀ _ hden_pos.ne'
        _ = (Nq.num.natAbs : ℚ) := by
          have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
          simpa using this.symm
    have hrhs : Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ) =
        (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by
      calc
        Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ)
            = (Nq * (Nq.den : ℚ)) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by ring
        _ = (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by rw [hnd]
    rw [hrhs] at hmul
    push_cast at hmul ⊢
    exact hmul
  exact_mod_cast hpowQ

private lemma half_mul_log_eq_U_bound_pdd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
    {prefQ th2 x : ℝ} (hprefQ : 0 < prefQ) (hth2 : 0 < th2) (hx : 0 < x) (hx_lt : x ^ 2 * th2 < 1) :
    ((1 : ℝ) / 2) *
        Real.log (prefQ * (((n - k : ℕ) : ℝ) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))) ^ k) =
      Staged.U_bound n k (4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ))) 1 th2 x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have h1_sub_pos : 0 < 1 - x ^ 2 * th2 := sub_pos.mpr hx_lt
  let inner : ℝ := ((n : ℝ) - (k : ℝ)) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))
  have hinner_pos : 0 < inner := by dsimp [inner]; positivity
  have hpref_rp_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hprefQ _
  have harg_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) :=
    mul_pos hpref_rp_pos (Real.rpow_pos_of_pos hinner_pos _)
  have hrpow : (prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ) =
      prefQ * inner ^ k := by
    rw [Real.mul_rpow hpref_rp_pos.le (Real.rpow_nonneg hinner_pos.le _),
      ← Real.rpow_mul hprefQ.le, ← Real.rpow_mul hinner_pos.le,
      div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne',
      Real.rpow_one, Real.rpow_natCast]
  have hfrac : 4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) /
      (4 * (n : ℝ) ^ 2 * 1) = prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  unfold Staged.U_bound
  dsimp only [inner] at hrpow harg_pos hfrac
  conv_lhs => rw [hnk_cast]
  rw [← hrpow, Real.log_rpow harg_pos, hfrac]
  ring

/-- Cell-coupled sharp/AM-GM `PDWitness` verifier upgraded with Silver Lemma 3.1 (`pddBonusList`),
parameterized by an arbitrary rational partial-sum threshold `Fj`. -/
def checkPDWitnessCellSharpPddF (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (j k : ℕ) (Fj Gp : ℚ) (uCert : Staged.RatLogCert) (mPd kPd cPd dPd : ℕ) : Bool :=
  let th2 := (2 : ℚ) ^ j * (Fj / (j : ℚ)) ^ j
  let gp2th2 := Gp ^ 2 * th2
  let isSharp := decide (gp2th2 < 1 / (n : ℚ))
  let inner := ((n - k : ℕ) : ℚ) * gp2th2 / ((k : ℚ) * (1 - gp2th2))
  let prefPowN := GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList
  let Xu := prefPowN * inner ^ k
  let N_eff := N_Q * pddBonusList facs k
  decide (0 < Gp ∧ 0 < Mn ∧ 2 * Mn ≤ 1 ∧ 0 < Fj ∧ 1 ≤ j ∧ 2 ≤ k ∧ k < n ∧
    gp2th2 < 1 ∧ 0 < inner ∧ 0 < prefPowN ∧ 0 < N_eff ∧ 0 < dPd ∧
    B0 + ((kPd * cPd : ℕ) : ℚ) / (dPd : ℚ) ≤ (mPd : ℚ) ∧
    (13591409143 : ℚ) ^ mPd * (dPd : ℚ) ^ kPd <
      (N_eff : ℚ) * Gp ^ (k - 1) * (5000000000 : ℚ) ^ mPd *
        ((cPd + dPd : ℕ) : ℚ) ^ kPd) &&
  Staged.checkRatLogCert 1 Xu B0 uCert

/-- Cell-coupled sharp/AM-GM `PDWitness` verifier upgraded with Silver Lemma 3.1 (`pddBonusList`):
uses `N_eff = N_Q * pddBonusList facs k` instead of squarefree `N_sqf`. -/
def checkPDWitnessCellSharpPdd (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (j k a : ℕ) (Gp : ℚ) (uCert : Staged.RatLogCert) (mPd kPd cPd dPd : ℕ) : Bool :=
  checkPDWitnessCellSharpPddF n B0 Mn lamList N_Q facs j k (Staged.flagFdelta n j a)
    Gp uCert mPd kPd cPd dPd

/-- General-shift (`σ = a / Q`) PDD-sharp `PDWitness` verifier. -/
def checkPDWitnessCellSharpPddQ (Q n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (j k a : ℕ) (Gp : ℚ) (uCert : Staged.RatLogCert) (mPd kPd cPd dPd : ℕ) : Bool :=
  checkPDWitnessCellSharpPddF n B0 Mn lamList N_Q facs j k (Staged.flagFdeltaQ Q n j a)
    Gp uCert mPd kPd cPd dPd

/-- **Cell-Coupled End-to-End PDD-Sharp PD Closure (`heavy_class_closed_PD_pdd_of_cell_tableF`):**
Threshold-parameterized version over an arbitrary rational `Fj`. -/
theorem heavy_class_closed_PD_pdd_of_cell_tableF {n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    {r m : ℕ} (hmr : m + r = n - 1)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩) ≤
        4 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {Dcell : ℕ} (hD_pos : 0 < Dcell) (hD_zero : r = 0 → Dcell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {lam : ℚ}
    (hlam_mem : (r, lam) ∈ lamList)
    (hlam_le : (Dcell : ℚ) / (∏ i : Fin m, ds i) ≤ lam)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    {j k : ℕ} {Fj Gp : ℚ} {uCert : Staged.RatLogCert} {mPd kPd cPd dPd : ℕ}
    (hw : checkPDWitnessCellSharpPddF n B0 Mn lamList N_Q facs j k Fj Gp uCert mPd kPd cPd dPd = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (Fj : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False := by
  unfold checkPDWitnessCellSharpPddF at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hGp, hMn, hMn2, hFj, hj1, hk2, hkn, hgp2, hinner, _hpref_posQ, hNeff, hdPd, hBpd, hpow⟩, hu⟩
  have hn_pos : 0 < n := by omega
  have hk1 : 0 < k := by omega
  set N_eff : ℕ := N_Q * pddBonusList facs k
  set FjQ : ℚ := Fj
  set th2Q : ℚ := (2 : ℚ) ^ j * (FjQ / (j : ℚ)) ^ j
  set gp2th2Q : ℚ := Gp ^ 2 * th2Q
  set isSharp : Bool := decide (gp2th2Q < 1 / (n : ℚ))
  set innerQ : ℚ := ((n - k : ℕ) : ℚ) * gp2th2Q / ((k : ℚ) * (1 - gp2th2Q))
  set XuQ : ℚ := GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList * innerQ ^ k
  set th2R : ℝ := (2 : ℝ) ^ j * ((FjQ : ℝ) / (j : ℝ)) ^ j
  have hth2_eq : (th2Q : ℝ) = th2R := by simp only [th2Q, th2R]; push_cast; rfl
  have hGpR : (0 : ℝ) < (Gp : ℝ) := by exact_mod_cast hGp
  have hMnR : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn
  have hMn2R : 2 * (Mn : ℝ) ≤ 1 := by exact_mod_cast hMn2
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hFjR : (0 : ℝ) < (FjQ : ℝ) := by exact_mod_cast hFj
  have hth2_pos : 0 < th2R := by positivity
  have hgp2_eq : (gp2th2Q : ℝ) = (Gp : ℝ) ^ 2 * th2R := by simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
  have hgp2_lt : (Gp : ℝ) ^ 2 * th2R < 1 := by rw [← hgp2_eq]; exact_mod_cast hgp2
  have hinner_eq : (innerQ : ℝ) =
      ((n - k : ℕ) : ℝ) * ((Gp : ℝ) ^ 2 * th2R) / ((k : ℝ) * (1 - (Gp : ℝ) ^ 2 * th2R)) := by
    simp only [innerQ]; push_cast [hgp2_eq]; rfl
  have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
  have hlam_geR : (Dcell : ℝ) / (∏ i : Fin m, (ds i : ℝ)) ≤ (lam : ℝ) := by
    have h1 : (((Dcell : ℚ) / (∏ i : Fin m, ds i) : ℚ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_le
    simpa using h1
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, _, _⟩
  have hds_prod_pos : (0 : ℝ) < ∏ i : Fin m, (ds i : ℝ) := Finset.prod_pos fun i _ => hds_pos i
  have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_geR
  have hNq_pos : (0 : ℚ) < (N_eff : ℚ) * Gp ^ (k - 1) := by positivity
  have hlog_pd := pdd_log_rat_gt_of_cert_sub_rat mPd kPd cPd dPd B0
    ((N_eff : ℚ) * Gp ^ (k - 1)) hdPd hNq_pos hBpd hpow
  have hbonus_eq : pddBonusProd D k = pddBonusList facs k := pddBonusProd_eq_of_facs hfacs k
  have hNeff_eq : (∏ q ∈ Q, q) * pddBonusProd D k = N_eff := by
    rw [hNQ, hbonus_eq]
  have hPD_Gp : (B0 : ℝ) ≤ Real.log (N_eff : ℝ) + ((k : ℝ) - 1) * Real.log (Gp : ℝ) := by
    have hNeffR : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
    have hlog_pd_eq : Real.log (((N_eff : ℚ) * Gp ^ (k - 1) : ℚ) : ℝ) =
        Real.log (N_eff : ℝ) + ((k : ℝ) - 1) * Real.log (Gp : ℝ) := by
      push_cast
      rw [Real.log_mul hNeffR.ne' (pow_pos hGpR _).ne', Real.log_pow]
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
      rw [hk1']
    rw [← hlog_pd_eq]
    exact hlog_pd.le
  have hm1 : 1 ≤ C.card := by omega
  have hdvd' : D * (∏ q ∈ Q, q) ∣ speedProd v := by rwa [hNQ]
  have hwaste := pdd_log_speedProd v hv D hD Q hQ hdvd' d_div hd C hdiv hm1
  rw [hk_eq, hNeff_eq] at hwaste
  have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
  have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert hu
  have hXu_log' : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) < (B0 : ℝ) := by simpa using hXu_log
  have hth2_div : th2R = (2 : ℝ) ^ j * ((FjQ : ℝ) / (j : ℝ)) ^ j / (1 : ℝ) := by
    dsimp [th2R]; simp
  let prefQ : ℚ := GcdShiftGen.rankPrefPowN n k Mn isSharp r lam
  have hprefQ_pos : 0 < prefQ := by
    dsimp [prefQ, GcdShiftGen.rankPrefPowN]
    have he_posQ : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hk_posQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hlamQ_pos : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
    split_ifs <;> positivity
  have hprefR_pos : (0 : ℝ) < (prefQ : ℝ) := by exact_mod_cast hprefQ_pos
  have hpref_leQ : prefQ ≤ GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList :=
    GcdShiftGen.rankPrefPowN_le_maxCellPrefPowN hlam_mem
  let prefR : ℝ := 4 * (n : ℝ) ^ 2 * (prefQ : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hprefR_val_pos : 0 < prefR := by
    dsimp [prefR]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hprefR_pos _)
  have hGp_U : Staged.U_bound n k prefR 1 th2R (Gp : ℝ) ≤ (B0 : ℝ) := by
    rw [← half_mul_log_eq_U_bound_pdd hn_pos hk1 hkn hprefR_pos hth2_pos hGpR hgp2_lt]
    have hpref_leR : (prefQ : ℝ) ≤ (GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList : ℝ) := by
      exact_mod_cast hpref_leQ
    have harg_le : (prefQ : ℝ) * (innerQ : ℝ) ^ k ≤ (XuQ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpref_leR (pow_nonneg hinner_pos.le k)
      refine h1.trans_eq ?_
      simp only [XuQ]; push_cast; rfl
    have hlhs_pos : 0 < (prefQ : ℝ) * (innerQ : ℝ) ^ k :=
      mul_pos hprefR_pos (pow_pos hinner_pos k)
    have hlog_le : ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * (innerQ : ℝ) ^ k) ≤
        ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hlhs_pos harg_le) (by norm_num)
    have hfin := hlog_le.trans hXu_log'.le
    simpa [hinner_eq] using hfin
  by_cases hcmp : (Gp : ℝ) ≤ (d_div : ℝ)
  · have hlog_le : Real.log (Gp : ℝ) ≤ Real.log (d_div : ℝ) := Real.log_le_log hGpR hcmp
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    have hmul_le : ((k : ℝ) - 1) * Real.log (Gp : ℝ) ≤ ((k : ℝ) - 1) * Real.log (d_div : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hk1_nn
    linarith
  · push Not at hcmp
    have hd_sq_lt : (d_div : ℝ) ^ 2 < (Gp : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
    have hd_lt1 : (d_div : ℝ) ^ 2 * th2R < 1 :=
      (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_lt
    have hU_le : Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k prefR 1 th2R (d_div : ℝ) := by
      by_cases hsharp : gp2th2Q < 1 / (n : ℚ)
      · have hsh_true : isSharp = true := decide_eq_true hsharp
        have hgp2_inv_n : (Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := by
          have h1 : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
          rw [← hgp2_eq, ← h1]; exact_mod_cast hsharp
        have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2R < 1 / (n : ℝ) :=
          (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_inv_n
        have hbound_sh := FlagGeometry.log_prod_le_cell_sharp hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hMnR hMn2R hMn_bound hFjR zero_lt_one hd_pos hth2_div
          hd_lt_inv_n hsum_sub (by simpa using hprod_sub)
        have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hFjR zero_lt_one hd_pos hth2_div hd_lt1 hsum_sub
          (by simpa using hprod_sub)
        rw [← half_mul_log_eq_U_bound_pdd hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt1]
        by_cases hr0 : r = 0
        · set shR : ℝ := (lam : ℝ) ^ n * (Mn : ℝ) ^ ((n - k) - 1) / ((2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k)
          set amR : ℝ := (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
          have hpref_min : (prefQ : ℝ) = min shR amR := by
            dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
            simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
            push_cast [shR, amR]; rfl
          rw [hpref_min]
          rcases min_choice shR amR with hmin | hmin
          · rw [hmin]; simpa [shR, hr0] using hbound_sh
          · rw [hmin]; simpa [amR, hr0] using hbound_am
        · set shR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ ((n - k) + r - min r (n - k)) *
              (Mn : ℝ) ^ ((n - k) - min r (n - k)) / ((n - k : ℕ) : ℝ) ^ k
          set amR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n
          have hpref_min : (prefQ : ℝ) = min shR amR := by
            dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
            simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
            push_cast [shR, amR]; rfl
          rw [hpref_min]
          rcases min_choice shR amR with hmin | hmin
          · rw [hmin]; simpa [shR, hr0] using hbound_sh
          · rw [hmin]; simpa [amR, hr0] using hbound_am
      · have hsh_false : isSharp = false := decide_eq_false hsharp
        have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hFjR zero_lt_one hd_pos hth2_div hd_lt1 hsum_sub
          (by simpa using hprod_sub)
        rw [← half_mul_log_eq_U_bound_pdd hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt1]
        have hpref_eqR : (prefQ : ℝ) =
            if r = 0 then (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
            else (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n := by
          dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
          by_cases hr0 : r = 0 <;> simp [hr0, hsh_false]
        rw [hpref_eqR]
        exact hbound_am
    have hstrict := Staged.U_sub_PD_strictMono hk2 hkn (Real.log (N_eff : ℝ))
      hprefR_val_pos zero_lt_one hth2_pos hd_pos hcmp hgp2_lt
    linarith

/-- **Cell-Coupled End-to-End PDD-Sharp PD Closure (`heavy_class_closed_PD_pdd_of_cell_table`):**
Specializes `heavy_class_closed_PD_pdd_of_cell_tableF` to `Fj := Staged.flagFdelta n j a`. -/
theorem heavy_class_closed_PD_pdd_of_cell_table {n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    {r m : ℕ} (hmr : m + r = n - 1)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩) ≤
        4 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {Dcell : ℕ} (hD_pos : 0 < Dcell) (hD_zero : r = 0 → Dcell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {lam : ℚ}
    (hlam_mem : (r, lam) ∈ lamList)
    (hlam_le : (Dcell : ℚ) / (∏ i : Fin m, ds i) ≤ lam)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    {j k a : ℕ} {Gp : ℚ} {uCert : Staged.RatLogCert} {mPd kPd cPd dPd : ℕ}
    (hw : checkPDWitnessCellSharpPdd n B0 Mn lamList N_Q facs j k a Gp uCert mPd kPd cPd dPd = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (Staged.flagFdelta n j a : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False :=
  heavy_class_closed_PD_pdd_of_cell_tableF v hv k₀ hmax z hdet bStar horth hgs hmr ht_kz
    Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
    hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub

/-- **General-Shift (`σ = a / Q`) Cell-Coupled PDD-Sharp PD Closure (`heavy_class_closed_PD_pdd_of_cell_tableQ`):**
Specializes `heavy_class_closed_PD_pdd_of_cell_tableF` to `Fj := Staged.flagFdeltaQ Q_den n j a`. -/
theorem heavy_class_closed_PD_pdd_of_cell_tableQ {Q_den n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    {r m : ℕ} (hmr : m + r = n - 1)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩) ≤
        4 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {Dcell : ℕ} (hD_pos : 0 < Dcell) (hD_zero : r = 0 → Dcell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {lam : ℚ}
    (hlam_mem : (r, lam) ∈ lamList)
    (hlam_le : (Dcell : ℚ) / (∏ i : Fin m, ds i) ≤ lam)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    {j k a : ℕ} {Gp : ℚ} {uCert : Staged.RatLogCert} {mPd kPd cPd dPd : ℕ}
    (hw : checkPDWitnessCellSharpPddQ Q_den n B0 Mn lamList N_Q facs j k a Gp uCert mPd kPd cPd dPd = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (Staged.flagFdeltaQ Q_den n j a : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False :=
  heavy_class_closed_PD_pdd_of_cell_tableF v hv k₀ hmax z hdet bStar horth hgs hmr ht_kz
    Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
    hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub

end CellSharpPdd

end LonelyRunner.PddWaste
