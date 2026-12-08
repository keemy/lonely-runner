module

public import Mathlib
public import LonelyRunner.Sieve.CompositeTightOrbit

@[expose] public section

/-!
# Generalized-Base Composite-`K` Tight-Orbit Interval Model & Kernel Checkers (`CompositeTightBase`)

Generalizes §1–§2 of `LonelyRunner.Sieve.CompositeTightOrbit` from the standard base
`fun i => (i : ℕ) + 1` to an arbitrary positive integer base vector `base : Fin K → ℕ`
satisfying `∀ i, 0 < base i` and `∀ i, ¬ (K + 1) ∣ base i`.

Primary application: `k = 20` (`K = 19, N = 20`) tight-variant orbit
`u19Base = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36]`,
whose maximal loneliness is `1 / 20` and which generates improper orbits at every
level `ℓ * p` with `5 ∤ ℓ`.
-/

namespace LonelyRunner.CompositeTight

open scoped BigOperators

/-! ### §0  Local CRT and Modular Fin Helpers -/

private theorem crt_finset_base {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ → ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b))) :
    ∃ x : ℤ, ∀ a ∈ S, x ≡ r a [ZMOD (f a : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    obtain ⟨x₁, hx₁⟩ := ih hcops
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_prod
    refine ⟨r a * (v * ((∏ b ∈ s, f b : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · refine Int.modEq_iff_dvd.mpr ⟨(r b - x₁) * u, ?_⟩
      linear_combination -r b * huv
    · have hfb : (f b : ℤ) ∣ ((∏ c ∈ s, f c : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem f hbs)
      have hx_eq : r a * (v * ((∏ c ∈ s, f c : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)) ≡
          x₁ [ZMOD ((∏ c ∈ s, f c : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨(x₁ - r a) * v, ?_⟩
        linear_combination -x₁ * huv
      exact (Int.ModEq.of_dvd hfb hx_eq).trans (hx₁ b hbs)

private theorem prod_dvd_of_pairwise_coprime_base {S : Finset ℕ} (f : ℕ → ℕ) (z : ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, (f a : ℤ) ∣ z) :
    ((∏ a ∈ S, f a : ℕ) : ℤ) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hiscop : IsCoprime (f a : ℤ) ((∏ b ∈ s, f b : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_prod
    exact hiscop.mul_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcops fun b hb => hdvd b (Finset.mem_insert_of_mem hb))

private def modFinVecBase {K d : ℕ} (hdpos : 0 < d) (m : Fin K → ℤ) : Fin K → Fin d :=
  fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩

private theorem modFinVecBase_modEq {K d : ℕ} (hdpos : 0 < d) (m : Fin K → ℤ) (i : Fin K) :
    (((modFinVecBase hdpos m i).1 : ℤ)) ≡ m i [ZMOD (d : ℤ)] := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
  show ((modFinVecBase hdpos m i).1 : ℤ) % (d : ℤ) = m i % (d : ℤ)
  simp only [modFinVecBase]
  rw [Int.toNat_of_nonneg h0, Int.emod_emod]

private theorem factor_eq_two_prime_powers_base {N p₁ e₁ p₂ e₂ p : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (_he₁ : 1 ≤ e₁) (_he₂ : 1 ≤ e₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = N) (hp : p.Prime) (hpdvd : p ∣ N) :
    (p = p₁ ∧ N.factorization p = e₁) ∨ (p = p₂ ∧ N.factorization p = e₂) := by
  have hp_mul : p ∣ p₁ ^ e₁ * p₂ ^ e₂ := hprod ▸ hpdvd
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hpp₁ : p = p₁ := (hp₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hpp₁
    left
    refine ⟨rfl, ?_⟩
    have hpow : N.factorization p = (p ^ e₁).factorization p + (p₂ ^ e₂).factorization p := by
      rw [← hprod, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp₂.ne_zero)]
      simp
    have hf1 : (p ^ e₁).factorization p = e₁ := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    have hf2 : (p₂ ^ e₂).factorization p = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h0 : p₂.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h =>
          hne ((hp₂.dvd_iff_eq hp.ne_one).mp h |>.symm)
      simp [h0]
    omega
  · have hpp₂ : p = p₂ := (hp₂.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h2) |>.symm
    subst hpp₂
    right
    refine ⟨rfl, ?_⟩
    have hpow : N.factorization p = (p₁ ^ e₁).factorization p + (p ^ e₂).factorization p := by
      rw [← hprod, Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp.ne_zero)]
      simp
    have hf1 : (p₁ ^ e₁).factorization p = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h0 : p₁.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h =>
          hne ((hp₁.dvd_iff_eq hp.ne_one).mp h)
      simp [h0]
    have hf2 : (p ^ e₂).factorization p = e₂ := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    omega

/-! ### §1  Generalized-Base Tight-Orbit Interval Reduction -/

/-- Generalized tight lift modulo `Q` relative to `base : Fin K → ℕ`:
`w i ≡ b * (ε i * base (σ i)) [ZMOD Q]` with `b` invertible mod `Q` and `ε i ∈ {1, -1}`. -/
def IsTightLiftBase (K Q : ℕ) (base : Fin K → ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
    b * b' ≡ 1 [ZMOD (Q : ℤ)] ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, w i ≡ b * (ε i * (base (σ i) : ℤ)) [ZMOD (Q : ℤ)]

/-- Lifted vector `x(m)_i = base i + Q * m_i`. -/
def liftVecBase (Q : ℕ) {K : ℕ} (base : Fin K → ℕ) (m : Fin K → ℤ) : Fin K → ℤ :=
  fun i => (base i : ℤ) + (Q : ℤ) * m i

/-- `W_base(K, Q, d)`: `m` is witness-free at level `d` over `Q` for `base`. -/
def WitnessFreeLiftBase (K Q d : ℕ) (base : Fin K → ℕ) (m : Fin K → ℤ) : Prop :=
  WitnessFree K (d * Q) (liftVecBase Q base m)

/-- `D_base(d)`: `m` is a diagonal lift mod `d` for `base`, i.e. `m i ≡ j * base i [ZMOD d]`. -/
def DiagLiftBase (K d : ℕ) (base : Fin K → ℕ) (m : Fin K → ℤ) : Prop :=
  ∃ j : ℤ, ∀ i : Fin K, m i ≡ j * (base i : ℤ) [ZMOD (d : ℤ)]

/-- `H_base(K, Q)`: for every prime `p ∣ K + 1`, with maximal prime power
`d = p ^ (K + 1).factorization p`, every witness-free lift at level `d` over `Q`
is diagonal relative to `base`. -/
def HypTightHBase (K Q : ℕ) (base : Fin K → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ K + 1 →
    ∀ m : Fin K → ℤ, WitnessFreeLiftBase K Q (p ^ (K + 1).factorization p) base m →
      DiagLiftBase K (p ^ (K + 1).factorization p) base m

/-- `WitnessFreeLiftBase K Q d base m` depends only on `m` mod `d`. -/
theorem witnessFreeLiftBase_congr {K Q d : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {base : Fin K → ℕ} {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    WitnessFreeLiftBase K Q d base m ↔ WitnessFreeLiftBase K Q d base m' := by
  apply witnessFree_congr (Nat.mul_pos hd hQ)
  intro i
  unfold liftVecBase
  have hm : (Q : ℤ) * m i ≡ (Q : ℤ) * m' i [ZMOD ((d * Q : ℕ) : ℤ)] := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast
    linear_combination (Q : ℤ) * hk
  exact (Int.ModEq.refl _).add hm

/-- Reduction to the `1 / (d * Q)` grid: if `x = liftVecBase Q base m` has no witness on the
`1 / ((K + 1) * Q)` grid, then `m ∈ W_base(K, Q, d)` for every `d ∣ K + 1`. -/
theorem witnessFreeLiftBase_of_not_hasLR {K Q d : ℕ} (hQ : 0 < Q) (hd : d ∣ K + 1)
    {base : Fin K → ℕ} {x m : Fin K → ℤ} (hx : ∀ i, x i = liftVecBase Q base m i)
    (hno : ¬ ∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) :
    WitnessFreeLiftBase K Q d base m := by
  have hWF : WitnessFree K ((K + 1) * Q) (liftVecBase Q base m) := by
    intro T
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨T, fun i => ?_⟩
    have hi := not_lt.mp (hcon i)
    rw [hx i]
    have heq : (T : ℝ) / (((K + 1) * Q : ℕ) : ℝ) * (liftVecBase Q base m i : ℝ) =
        ((T * liftVecBase Q base m i : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact hi
  exact witnessFree_of_dvd (Nat.mul_pos (Nat.succ_pos K) hQ) (Nat.mul_dvd_mul_right hd Q) hWF

/-- Divisor monotonicity for `WitnessFreeLiftBase`. -/
theorem witnessFreeLiftBase_of_dvd {K Q d' d : ℕ} (hd : 0 < d) (hQ : 0 < Q) (hdvd : d' ∣ d)
    {base : Fin K → ℕ} {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    WitnessFreeLiftBase K Q d' base m :=
  witnessFree_of_dvd (Nat.mul_pos hd hQ) (Nat.mul_dvd_mul_right hdvd Q) hm

/-- If an open interval `(α, β)` contains no breakpoint `k / ((K + 1) * base i)`, then
`⌊(K + 1) * τ * base i⌋` is constant on `(α, β)` and strictly below `(K + 1) * τ * base i`. -/
theorem floor_const_of_no_breakpoint_base {K : ℕ} {base : Fin K → ℕ}
    (hbase_pos : ∀ i : Fin K, 0 < base i) {α β : ℝ} {τ₀ : ℝ}
    (hτ₀ : α < τ₀ ∧ τ₀ < β)
    (hnb : ∀ τ : ℝ, α < τ → τ < β → ∀ (i : Fin K) (k : ℤ),
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ≠ (k : ℝ)) :
    ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ)⌋ : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) <
        ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ)⌋ : ℤ) : ℝ) + 1 := by
  intro τ hα hβ i
  set c : ℝ := ((K + 1 : ℕ) : ℝ) * (base i : ℝ)
  have hbi_pos : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast hbase_pos i
  have hcpos : 0 < c := by positivity
  set A : ℤ := ⌊((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ)⌋
  have hτ₀_lo : (A : ℝ) < c * τ₀ := by
    have hle : (A : ℝ) ≤ c * τ₀ := by
      have := Int.floor_le (((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ))
      linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ) by ring]
    have hne : c * τ₀ ≠ (A : ℝ) := by
      rw [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ) by ring]
      exact hnb τ₀ hτ₀.1 hτ₀.2 i A
    exact lt_of_le_of_ne hle hne.symm
  have hτ₀_hi : c * τ₀ < (A : ℝ) + 1 := by
    have := Int.lt_floor_add_one (((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ))
    linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (base i : ℝ) by ring]
  have hmul : c * τ = ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) := by ring
  rw [← hmul]
  constructor
  · by_contra hle
    push Not at hle
    have hτ1 : α < (A : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; nlinarith
    have hτ2 : (A : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (base i : ℝ) = (A : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (base i : ℝ) = c * ((A : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb ((A : ℝ) / c) hτ1 hτ2 i A heq
  · by_contra hge
    push Not at hge
    have hτ1 : α < ((A + 1 : ℤ) : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; push_cast; nlinarith
    have hτ2 : ((A + 1 : ℤ) : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; push_cast; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (base i : ℝ) =
        ((A + 1 : ℤ) : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (base i : ℝ) =
        c * (((A + 1 : ℤ) : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb (((A + 1 : ℤ) : ℝ) / c) hτ1 hτ2 i (A + 1) heq

/-- **Interval model for general `base`.** Let `N = K + 1`, `d ∣ N`, `M = N / d`, `0 < Q₀ ≤ Q`,
and `m ∈ W_base(K, Q, d)`. If `(α, β)` has length `> 1 / Q₀` and `A i < N * τ * base i < A i + 1`
for all `τ ∈ (α, β)` and `i`, then for every `s : ℤ` there exists `i : Fin K` with
`(A i + s * M * m i) % N ∈ {0, N - 1}`. -/
theorem interval_model_base {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {base : Fin K → ℕ} {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m)
    {α β : ℝ} (hlen : 1 / (Q0 : ℝ) < β - α)
    (A : Fin K → ℤ)
    (hA : ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) < (A i : ℝ) + 1)
    (s : ℤ) :
    ∃ i : Fin K,
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = 0 ∨
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) - 1 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQleR : (Q0 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hinv : 1 / (Q : ℝ) ≤ 1 / (Q0 : ℝ) := one_div_le_one_div_of_le hQ0R hQleR
  have hlenQ : 1 / (Q : ℝ) < β - α := lt_of_le_of_lt hinv hlen
  set u : ℝ := (α * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  set v : ℝ := (β * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  have huv : 1 < v - u := by
    have hvu : v - u = (β - α) * (Q : ℝ) := by
      dsimp only [u, v]
      push_cast
      field_simp
      ring
    rw [hvu]
    have := mul_lt_mul_of_pos_right hlenQ hQR
    rwa [one_div_mul_cancel hQR.ne'] at this
  set k : ℤ := ⌊u⌋ + 1
  have huk : u < (k : ℝ) := by
    push_cast [k]; exact Int.lt_floor_add_one u
  have hkv : (k : ℝ) < v := by
    have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    push_cast [k]; linarith
  set T : ℤ := s + k * (d : ℤ)
  set τ : ℝ := (T : ℝ) / ((d * Q : ℕ) : ℝ)
  have hdQR : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdpos hQpos
  have hατ : α < τ := by
    dsimp only [τ, T]
    rw [lt_div_iff₀ hdQR]
    have h1 := (div_lt_iff₀ hdR).mp huk
    push_cast at h1 ⊢
    linarith
  have hτβ : τ < β := by
    dsimp only [τ, T]
    rw [div_lt_iff₀ hdQR]
    have h1 := (lt_div_iff₀ hdR).mp hkv
    push_cast at h1 ⊢
    linarith
  obtain ⟨i, hi⟩ := hm T
  refine ⟨i, ?_⟩
  unfold BadAt liftVecBase at hi
  set N : ℕ := K + 1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hdM : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hdMR : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdM
  set x : ℝ := τ * (base i : ℝ) + ((s * m i : ℤ) : ℝ) / (d : ℝ)
  have hgrid : ((T * ((base i : ℤ) + (Q : ℤ) * m i) : ℤ) : ℝ) / ((d * Q : ℕ) : ℝ) =
      x + ((k * m i : ℤ) : ℝ) := by
    dsimp only [x, τ, T]
    push_cast
    field_simp
    ring
  rw [hgrid, distToInt_add_intCast] at hi
  have hiN : distToInt x < 1 / (N : ℝ) := by
    have hNK : ((K : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
    rwa [hNK] at hi
  set z : ℤ := round x
  have hdist : |((N : ℝ) * x - ((N : ℤ) * z : ℤ))| < 1 := by
    rw [distToInt_eq_abs_sub_round] at hiN
    have hmul := mul_lt_mul_of_pos_left hiN hNR
    rw [mul_one_div_cancel hNR.ne'] at hmul
    have habs : (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by
      calc (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ)| * |x - (z : ℝ)| := by rw [abs_of_pos hNR]
        _ = |(N : ℝ) * (x - (z : ℝ))| := (abs_mul _ _).symm
        _ = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by congr 1; push_cast; ring
    rwa [habs] at hmul
  have ⟨hlo_z, hhi_z⟩ := abs_lt.mp hdist
  set B : ℤ := A i + s * ((N / d : ℕ) : ℤ) * m i
  have hNx : (N : ℝ) * x = (N : ℝ) * τ * (base i : ℝ) +
      ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
    dsimp only [x]
    rw [mul_add, ← mul_assoc]
    congr 1
    calc (N : ℝ) * (((s * m i : ℤ) : ℝ) / (d : ℝ))
        = (d : ℝ) * ((N / d : ℕ) : ℝ) * (((s : ℝ) * (m i : ℝ)) / (d : ℝ)) := by
          rw [← hdMR, Int.cast_mul]
      _ = (s : ℝ) * ((N / d : ℕ) : ℝ) * (m i : ℝ) := by field_simp
      _ = ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  obtain ⟨hAlo, hAhi⟩ := hA τ hατ hτβ i
  have hBlo : (B : ℝ) < (N : ℝ) * x := by
    rw [hNx]; push_cast [B]; linarith
  have hBhi : (N : ℝ) * x < (B : ℝ) + 1 := by
    rw [hNx]; push_cast [B]; linarith
  have hB_le : B ≤ (N : ℤ) * z := by
    have h1 : (B : ℝ) < ((N : ℤ) * z : ℤ) + 1 := by linarith
    have h2 : B < (N : ℤ) * z + 1 := by exact_mod_cast h1
    omega
  have hB_ge : (N : ℤ) * z - 1 ≤ B := by
    have h1 : ((N : ℤ) * z : ℤ) - 1 < (B : ℝ) + 1 := by linarith
    have h2 : (N : ℤ) * z - 1 < B + 1 := by exact_mod_cast h1
    omega
  have hcases : B = (N : ℤ) * z ∨ B = (N : ℤ) * z - 1 := by omega
  rcases hcases with h0 | h1
  · left
    rw [h0]
    exact Int.mul_emod_right (N : ℤ) z
  · right
    rw [h1]
    have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.succ_pos K
    have h1' : (N : ℤ) * z - 1 = (N : ℤ) * (z - 1) + ((N : ℤ) - 1) := by ring
    rw [h1', Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ### §1b  Generalized-Base Interval-Model Obstruction & `d(d - 1)` Symmetry Lemmas -/

/-- Interval-model obstruction predicate `B_base(K, Q₀, d)` for an arbitrary positive base vector
`base : Fin K → ℕ`. -/
def IntervalModelBadBase (K Q0 d : ℕ) (base : Fin K → ℕ) (m : Fin K → ℤ) : Prop :=
  ∀ (α β : ℝ) (A : Fin K → ℤ) (s : ℤ),
    1 / (Q0 : ℝ) < β - α →
    (∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) < (A i : ℝ) + 1) →
    ∃ i : Fin K,
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = 0 ∨
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) - 1

/-- Any `WitnessFreeLiftBase K Q d base m` with `Q ≥ Q₀ > 0` satisfies `IntervalModelBadBase`. -/
theorem intervalModelBadBase_of_witnessFreeLiftBase {K Q0 Q d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    IntervalModelBadBase K Q0 d base m :=
  fun _ _ A s hlen hA => interval_model_base hd hQ0 hQ hm hlen A hA s

/-- `IntervalModelBadBase K Q0 d base m` depends only on `m` modulo `d`. -/
theorem intervalModelBadBase_congr {K Q0 d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    IntervalModelBadBase K Q0 d base m ↔ IntervalModelBadBase K Q0 d base m' := by
  have hmod_eq : ∀ (A : Fin K → ℤ) (s : ℤ) (i : Fin K),
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) =
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m' i) % ((K + 1 : ℕ) : ℤ) := by
    intro A s i
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
    have hdM : (d : ℤ) * (((K + 1) / d : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    have hme : A i + s * (((K + 1) / d : ℕ) : ℤ) * m i ≡
        A i + s * (((K + 1) / d : ℕ) : ℤ) * m' i [ZMOD ((K + 1 : ℕ) : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨s * k, ?_⟩
      linear_combination s * (((K + 1) / d : ℕ) : ℤ) * hk + s * k * hdM
    exact hme
  constructor <;> intro hm α β A s hlen hA <;> obtain ⟨i, hi⟩ := hm α β A s hlen hA
  · exact ⟨i, by rwa [hmod_eq A s i] at hi⟩
  · exact ⟨i, by rwa [← hmod_eq A s i] at hi⟩

private theorem intervalModelBadBase_diag_shift_imp {K Q0 d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) {m : Fin K → ℤ} (hm : IntervalModelBadBase K Q0 d base m) (j : ℤ) :
    IntervalModelBadBase K Q0 d base (fun i => m i + j * (base i : ℤ)) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdMR : (d : ℝ) * (((K + 1) / d : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  intro α β A s hlen hA
  set δ : ℝ := ((s * j : ℤ) : ℝ) / (d : ℝ)
  set A' : Fin K → ℤ := fun i =>
    A i + s * j * (((K + 1) / d : ℕ) : ℤ) * (base i : ℤ)
  have hlen' : 1 / (Q0 : ℝ) < (β + δ) - (α + δ) := by linarith
  have hA' : ∀ τ' : ℝ, α + δ < τ' → τ' < β + δ → ∀ i : Fin K,
      (A' i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ' * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ' * (base i : ℝ) < (A' i : ℝ) + 1 := by
    intro τ' hα' hβ' i
    obtain ⟨hlo, hhi⟩ := hA (τ' - δ) (by linarith) (by linarith) i
    have hshift : ((K + 1 : ℕ) : ℝ) * τ' * (base i : ℝ) =
        ((K + 1 : ℕ) : ℝ) * (τ' - δ) * (base i : ℝ) +
        ((s * j * (((K + 1) / d : ℕ) : ℤ) * (base i : ℤ) : ℤ) : ℝ) := by
      have hNδ : ((K + 1 : ℕ) : ℝ) * δ = (s : ℝ) * (j : ℝ) * (((K + 1) / d : ℕ) : ℝ) := by
        dsimp only [δ]
        rw [← hdMR, Int.cast_mul]
        field_simp
      have hcast : ((s * j * (((K + 1) / d : ℕ) : ℤ) * (base i : ℤ) : ℤ) : ℝ) =
          (s : ℝ) * (j : ℝ) * (((K + 1) / d : ℕ) : ℝ) * (base i : ℝ) := by
        simp only [Int.cast_mul, Int.cast_natCast]
      rw [hcast]
      linear_combination hNδ * (base i : ℝ)
    rw [hshift]
    have hA'i : (A' i : ℝ) = (A i : ℝ) +
        ((s * j * (((K + 1) / d : ℕ) : ℤ) * (base i : ℤ) : ℤ) : ℝ) := by
      dsimp only [A']; rw [Int.cast_add]
    rw [hA'i]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := hm (α + δ) (β + δ) A' s hlen' hA'
  refine ⟨i, ?_⟩
  have heq : A' i + s * (((K + 1) / d : ℕ) : ℤ) * m i =
      A i + s * (((K + 1) / d : ℕ) : ℤ) * (m i + j * (base i : ℤ)) := by
    dsimp only [A']; ring
  rwa [heq] at hi

/-- **Symmetry Lemma 1 (generalized-base diagonal shift on the interval model):**
`m ↦ m + j · base` preserves `IntervalModelBadBase K Q0 d base` (`τ ↦ τ + s·j/d`,
`×d` reduction). -/
theorem intervalModelBadBase_diag_shift {K Q0 d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) {m : Fin K → ℤ} (j : ℤ) :
    IntervalModelBadBase K Q0 d base (fun i => m i + j * (base i : ℤ)) ↔
      IntervalModelBadBase K Q0 d base m := by
  constructor
  · intro hm'
    have h := intervalModelBadBase_diag_shift_imp hd hm' (-j)
    convert h using 1
    funext i; ring
  · exact fun hm => intervalModelBadBase_diag_shift_imp hd hm j

/-- **Symmetry Lemma 1 (`WitnessFreeLiftBase` diagonal shift):** if `m` is witness-free at level
`d` over `Q ≥ Q₀ > 0` relative to `base`, then `m + j · base` satisfies `IntervalModelBadBase`. -/
theorem witnessFreeLiftBase_diag_shift {K Q0 Q d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) (j : ℤ) :
    IntervalModelBadBase K Q0 d base (fun i => m i + j * (base i : ℤ)) :=
  (intervalModelBadBase_diag_shift hd j).mpr
    (intervalModelBadBase_of_witnessFreeLiftBase hd hQ0 hQ hm)

/-- Diagonal shift `m ↦ m + j · base` preserves `DiagLiftBase K d base`. -/
theorem diagLiftBase_diag_shift {K d : ℕ} {base : Fin K → ℕ} {m : Fin K → ℤ} (j : ℤ) :
    DiagLiftBase K d base (fun i => m i + j * (base i : ℤ)) ↔ DiagLiftBase K d base m := by
  constructor
  · rintro ⟨j', hj'⟩
    refine ⟨j' - j, fun i => ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj' i)
    exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination hq⟩
  · rintro ⟨j', hj'⟩
    refine ⟨j' + j, fun i => ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj' i)
    exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination hq⟩

/-- Scaling `m ↦ c · m` maps `Box(A, s)` to `Box(A, s · c)` on `IntervalModelBadBase`. -/
theorem intervalModelBadBase_smul {K Q0 d : ℕ} {base : Fin K → ℕ} {m : Fin K → ℤ}
    (hm : IntervalModelBadBase K Q0 d base m) (c : ℤ) :
    IntervalModelBadBase K Q0 d base (fun i => c * m i) := by
  intro α β A s hlen hA
  obtain ⟨i, hi⟩ := hm α β A (s * c) hlen hA
  refine ⟨i, ?_⟩
  have heq : A i + s * c * (((K + 1) / d : ℕ) : ℤ) * m i =
      A i + s * (((K + 1) / d : ℕ) : ℤ) * (c * m i) := by ring
  rwa [heq] at hi

/-- **Symmetry Lemma 2 (generalized-base unit scaling on the interval model):**
for `c * c' ≡ 1 [ZMOD d]`, `m ↦ c · m` preserves `IntervalModelBadBase K Q0 d base`
(`Box(A, s) ↦ Box(A, s · c')`, `×(d - 1)` reduction for prime `d`). -/
theorem intervalModelBadBase_unit_smul {K Q0 d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) {m : Fin K → ℤ} {c c' : ℤ} (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    IntervalModelBadBase K Q0 d base (fun i => c * m i) ↔ IntervalModelBadBase K Q0 d base m := by
  constructor
  · intro hcm
    have h1 := intervalModelBadBase_smul hcm c'
    refine (intervalModelBadBase_congr hd (fun i => ?_)).mp h1
    have hmul := hcc'.mul_right (m i)
    rw [one_mul] at hmul
    have heq : c' * (c * m i) = c * c' * m i := by ring
    rwa [heq]
  · exact fun hm => intervalModelBadBase_smul hm c

/-- **Symmetry Lemma 2 (`WitnessFreeLiftBase` unit scaling):** if `m` is witness-free at level `d`
over `Q ≥ Q₀ > 0` relative to `base` and `c ∈ (ℤ/dℤ)^×`, then `c · m` satisfies
`IntervalModelBadBase K Q0 d base`. -/
theorem witnessFreeLiftBase_unit_smul {K Q0 Q d : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) {c c' : ℤ}
    (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    IntervalModelBadBase K Q0 d base (fun i => c * m i) :=
  (intervalModelBadBase_unit_smul hd hcc').mpr
    (intervalModelBadBase_of_witnessFreeLiftBase hd hQ0 hQ hm)

/-- Unit scaling `m ↦ c · m` (`c * c' ≡ 1 [ZMOD d]`) preserves `DiagLiftBase K d base`. -/
theorem diagLiftBase_unit_smul {K d : ℕ} {base : Fin K → ℕ} {m : Fin K → ℤ} {c c' : ℤ}
    (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    DiagLiftBase K d base (fun i => c * m i) ↔ DiagLiftBase K d base m := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨c' * j, fun i => ?_⟩
    have h1 : c' * (c * m i) ≡ c' * (j * (base i : ℤ)) [ZMOD (d : ℤ)] := (hj i).mul_left c'
    have h2 : c' * (c * m i) ≡ m i [ZMOD (d : ℤ)] := by
      have hmul := hcc'.mul_right (m i)
      rw [one_mul] at hmul
      have heq : c' * (c * m i) = c * c' * m i := by ring
      rwa [heq]
    have h3 : c' * (j * (base i : ℤ)) = (c' * j) * (base i : ℤ) := by ring
    exact h2.symm.trans (h3 ▸ h1)
  · rintro ⟨j, hj⟩
    refine ⟨c * j, fun i => ?_⟩
    have h1 : c * m i ≡ c * (j * (base i : ℤ)) [ZMOD (d : ℤ)] := (hj i).mul_left c
    have h2 : c * (j * (base i : ℤ)) = (c * j) * (base i : ℤ) := by ring
    rwa [h2] at h1

/-- Grid tight-orbit theorem for arbitrary `base` satisfying `∀ i, ¬ (K + 1) ∣ base i`. -/
theorem tight_orbit_grid_of_H_base {K Q : ℕ} {base : Fin K → ℕ}
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ (base i : ℤ) [ZMOD (Q : ℤ)]) :
    (∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) ∨
    (Q = 0 ∧ ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ distToInt ((1 / ((K : ℝ) + 1)) * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · right; left
    refine ⟨rfl, fun i => ?_⟩
    have hxi : x i = (base i : ℤ) := Int.modEq_zero_iff.mp (hx i)
    have hnd : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
      rw [hxi]
      intro hdvd
      exact hbase_ndvd i (Int.natCast_dvd_natCast.mp hdvd)
    have h1 := le_distToInt_div_of_not_dvd (Nat.succ_pos K) hnd
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hcast] at h1
  · by_cases hgood : ∃ T : ℤ, ∀ i : Fin K,
        1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))
    · exact Or.inl hgood
    · right; right
      have hm_ex : ∀ i : Fin K, ∃ mi : ℤ, x i = (base i : ℤ) + (Q : ℤ) * mi := by
        intro i
        obtain ⟨mi, hmi⟩ := Int.modEq_iff_dvd.mp (hx i).symm
        exact ⟨mi, by linarith⟩
      choose m hm using hm_ex
      have hdiag : ∀ p ∈ (K + 1).primeFactors,
          DiagLiftBase K (p ^ (K + 1).factorization p) base m := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ K + 1 := Nat.dvd_of_mem_primeFactors hp
        have hd_dvd : p ^ (K + 1).factorization p ∣ K + 1 :=
          Nat.ordProj_dvd (K + 1) p
        have hWF : WitnessFreeLiftBase K Q (p ^ (K + 1).factorization p) base m :=
          witnessFreeLiftBase_of_not_hasLR hQpos hd_dvd hm hgood
        exact hH p hp_prime hp_dvd m hWF
      choose j_p hj_p using hdiag
      have hcop : ((K + 1).primeFactors : Set ℕ).Pairwise
          (fun p q => Nat.Coprime (p ^ (K + 1).factorization p) (q ^ (K + 1).factorization q)) := by
        intro p hp q hq hpq
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
      obtain ⟨j, hj⟩ := crt_finset_base
        (fun p => p ^ (K + 1).factorization p)
        (fun p => if hp : p ∈ (K + 1).primeFactors then j_p p hp else 0)
        hcop
      have hprod : ∏ p ∈ (K + 1).primeFactors, p ^ (K + 1).factorization p = K + 1 := by
        rw [← Nat.support_factorization (K + 1)]
        exact Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero K)
      have hm_mod : ∀ i : Fin K, m i ≡ j * (base i : ℤ) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd, ← hprod]
        refine prod_dvd_of_pairwise_coprime_base (fun p => p ^ (K + 1).factorization p) _ hcop ?_
        intro p hp
        have h1 : m i ≡ j_p p hp * (base i : ℤ) [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] :=
          hj_p p hp i
        have h2 : j ≡ j_p p hp [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] := by
          have := hj p hp
          simpa [hp] using this
        exact Int.modEq_iff_dvd.mp ((h2.mul_right _).trans h1.symm)
      set c : ℤ := 1 + j * (Q : ℤ)
      have hxc : ∀ i : Fin K, x i ≡ c * (base i : ℤ) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        rw [hm i]
        have h1 := (hm_mod i).mul_left (Q : ℤ)
        have h2 := (Int.ModEq.refl (base i : ℤ)).add h1
        have heq : (base i : ℤ) + (Q : ℤ) * (j * (base i : ℤ)) = c * (base i : ℤ) := by
          dsimp only [c]; ring
        rwa [heq] at h2
      have hQ_fail : ¬ ∀ i : Fin K,
          1 / ((K : ℝ) + 1) ≤ distToInt ((((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ)) :=
        fun h => hgood ⟨(Q : ℤ), h⟩
      push Not at hQ_fail
      obtain ⟨i₀, hi₀⟩ := hQ_fail
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
      have htime : ((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) = 1 / ((K + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [htime] at hi₀
      have hdvd_i₀ : ((K + 1 : ℕ) : ℤ) ∣ x i₀ := by
        by_contra hnd
        have hle := le_distToInt_div_of_not_dvd (Nat.succ_pos K) hnd
        have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hle hi₀
        linarith
      have hdvd_ci₀ : ((K + 1 : ℕ) : ℤ) ∣ c * (base i₀ : ℤ) :=
        Int.modEq_zero_iff_dvd.mp ((hxc i₀).symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_i₀))
      have hnotcop : ¬ Nat.Coprime c.natAbs (K + 1) := by
        intro hcop_c
        have hiscop : IsCoprime ((K + 1 : ℕ) : ℤ) c := by
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_c
          rcases Int.natAbs_eq c with hc | hc
          · exact ⟨v, u, by rw [hc]; linear_combination huv⟩
          · have h2 : (c.natAbs : ℤ) = -c := by omega
            exact ⟨v, -u, by rw [h2] at huv; linear_combination huv⟩
        have hdvd1 : ((K + 1 : ℕ) : ℤ) ∣ (base i₀ : ℤ) :=
          hiscop.dvd_of_dvd_mul_left hdvd_ci₀
        exact hbase_ndvd i₀ (Int.natCast_dvd_natCast.mp hdvd1)
      set g : ℕ := Nat.gcd c.natAbs (K + 1)
      have hg_ne1 : g ≠ 1 := hnotcop
      set p : ℕ := g.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
      have hp_g : p ∣ g := Nat.minFac_dvd g
      have hp_c_nat : p ∣ c.natAbs := hp_g.trans (Nat.gcd_dvd_left _ _)
      have hp_c : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hp_c_nat
      have hp_N : p ∣ K + 1 := hp_g.trans (Nat.gcd_dvd_right _ _)
      have hp_not_Q : ¬ p ∣ Q := by
        intro hpQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
        have hp1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = c - j * (Q : ℤ) := by dsimp only [c]; ring
          rw [this]
          exact dvd_sub hp_c (dvd_mul_of_dvd_right hpQZ j)
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
        exact hp_prime.not_dvd_one this
      refine ⟨p, hp_prime, hp_N, hp_not_Q, fun i => ?_⟩
      have hp_NZ : (p : ℤ) ∣ ((K + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hp_N
      have hmod_p : x i ≡ c * (base i : ℤ) [ZMOD (p : ℤ)] :=
        Int.ModEq.of_dvd hp_NZ (hxc i)
      exact Int.modEq_zero_iff_dvd.mp
        (hmod_p.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_c _)))

/-- Real-time tight-orbit theorem for arbitrary `base`. -/
theorem tight_orbit_of_H_base {K Q : ℕ} {base : Fin K → ℕ}
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ (base i : ℤ) [ZMOD (Q : ℤ)]) :
    (∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ distToInt (t * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases tight_orbit_grid_of_H_base hbase_ndvd hH hx with ⟨T, hT⟩ | ⟨_, h0⟩ | hdiv
  · exact Or.inl ⟨(T : ℝ) / (((K + 1) * Q : ℕ) : ℝ), hT⟩
  · exact Or.inl ⟨1 / ((K : ℝ) + 1), h0⟩
  · exact Or.inr hdiv

/-- Units, signs, and permutations bridge for arbitrary `base`: no coprimality of `Q` and `K + 1`
needed. -/
theorem tight_lift_hasLR_of_H_base {K Q : ℕ} {base : Fin K → ℕ}
    (_hbase_pos : ∀ i : Fin K, 0 < base i)
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {v : Fin K → ℕ}
    (hprim : IsPrimitive v) (hlift : IsTightLiftBase K Q base (fun i => (v i : ℤ))) :
    HasLR v := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  set S : Finset ℕ := (K + 1).primeFactors.filter (fun p => ¬ p ∣ Q)
  have hcopS : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hp' hq').mpr hpq
  obtain ⟨k, hk⟩ := crt_finset_base (fun p => p)
    (fun p => if (p : ℤ) ∣ b' then (1 : ℤ) else 0) hcopS
  set c' : ℤ := b' + k * (Q : ℤ)
  have hc'Q : c' ≡ b' [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-k, by dsimp only [c']; ring⟩
  have hc'_ndvd : ∀ p : ℕ, p.Prime → p ∣ K + 1 → ¬ (p : ℤ) ∣ c' := by
    intro p hp hpN hdvd_c'
    by_cases hpQ : p ∣ Q
    · have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
      have hp_b' : (p : ℤ) ∣ b' := by
        have : b' = c' - k * (Q : ℤ) := by dsimp only [c']; ring
        rw [this]
        exact dvd_sub hdvd_c' (dvd_mul_of_dvd_right hpQZ k)
      have h1 : b * b' ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpQZ hbb'
      have h2 : (p : ℤ) ∣ 1 :=
        Int.modEq_zero_iff_dvd.mp
          (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp_b' b)))
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h2)
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, Nat.succ_ne_zero K⟩, hpQ⟩
      have hkp := hk p hpS
      by_cases hpb' : (p : ℤ) ∣ b'
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ (Q : ℤ) [ZMOD (p : ℤ)] := by
          have hb'0 : b' ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpb'
          have hkQ : k * (Q : ℤ) ≡ 1 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using hb'0.add hkQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) :=
          Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c'))
        exact hpQ (Int.natCast_dvd_natCast.mp hpQZ)
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ b' [ZMOD (p : ℤ)] := by
          have hkQ : k * (Q : ℤ) ≡ 0 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using (Int.ModEq.refl b').add hkQ
        exact hpb' (Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c')))
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h | h <;> rw [h] <;> ring
  set x : Fin K → ℤ := fun j => ε (σ.symm j) * (c' * (v (σ.symm j) : ℤ))
  have hxσ : ∀ i : Fin K, x (σ i) = ε i * (c' * (v i : ℤ)) := by
    intro i; simp [x]
  have hxmod : ∀ j : Fin K, x j ≡ (base j : ℤ) [ZMOD (Q : ℤ)] := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hxσ i]
    have h1 : c' * (v i : ℤ) ≡ b' * (v i : ℤ) [ZMOD (Q : ℤ)] := hc'Q.mul_right _
    have h2 : b' * (v i : ℤ) ≡ b' * (b * (ε i * (base (σ i) : ℤ))) [ZMOD (Q : ℤ)] :=
      (hw i).mul_left b'
    have h3 : b' * (b * (ε i * (base (σ i) : ℤ))) ≡ ε i * (base (σ i) : ℤ) [ZMOD (Q : ℤ)] := by
      have h := hbb'.mul_right (ε i * (base (σ i) : ℤ))
      rw [one_mul] at h
      have he : b' * (b * (ε i * (base (σ i) : ℤ))) =
          b * b' * (ε i * (base (σ i) : ℤ)) := by ring
      rwa [he]
    have h4 := ((h1.trans h2).trans h3).mul_left (ε i)
    rwa [hεsq] at h4
  rcases tight_orbit_of_H_base hbase_ndvd hH hxmod with ⟨t, ht⟩ | ⟨p, hp, hpN, _, hpx⟩
  · refine exists_pos_time_of_exists (one_div_pos.mpr (by positivity)) ⟨t * (c' : ℝ), fun i => ?_⟩
    have hi := ht (σ i)
    rw [hxσ i] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      have he : t * ((1 * (c' * (v i : ℤ)) : ℤ) : ℝ) = (v i : ℝ) * (t * (c' : ℝ)) := by
        push_cast; ring
      rwa [he] at hi
    · rw [h1] at hi
      have he : t * ((-1 * (c' * (v i : ℤ)) : ℤ) : ℝ) = -((v i : ℝ) * (t * (c' : ℝ))) := by
        push_cast; ring
      rwa [he, distToInt_neg] at hi
  · exfalso
    have hall : ∀ i : Fin K, p ∣ v i := by
      intro i
      have h1 : (p : ℤ) ∣ ε i * (c' * (v i : ℤ)) := by
        have h := hpx (σ i); rwa [hxσ i] at h
      have h2 : (p : ℤ) ∣ c' * (v i : ℤ) := by
        have h := dvd_mul_of_dvd_right h1 (ε i); rwa [hεsq] at h
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd h2 with hpc | hpv
      · exact (hc'_ndvd p hp hpN hpc).elim
      · exact Int.natCast_dvd_natCast.mp hpv
    exact hp.ne_one (hprim p hall)

/-- Bridge to `LonelyRunner.speedGcd v = 1` and `LonelyRunner.HasLR v` for arbitrary `base`. -/
theorem tight_lift_hasLR_of_H_base_nat {K Q : ℕ} {base : Fin K → ℕ}
    (hbase_pos : ∀ i : Fin K, 0 < base i)
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLiftBase K Q base (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_base hbase_pos hbase_ndvd hH (isPrimitive_of_speedGcd_eq_one hgcd) hlift

/-- Bridge from integer-signed modular residues with `Nat.Coprime b Q` and `speedGcd v = 1`
to `HasLR v` for arbitrary `base`. -/
theorem tight_residue_int_hasLR_of_H_base {K Q : ℕ} {base : Fin K → ℕ}
    (hbase_pos : ∀ i : Fin K, 0 < base i)
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i : Fin K, (v i : ℤ) ≡ (b : ℤ) * (ε i * (base (σ i) : ℤ)) [ZMOD (Q : ℤ)]) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hε, hmod⟩ := hres
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hbb' : (b : ℤ) * u ≡ 1 [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨w, by linear_combination -huw⟩
  exact tight_lift_hasLR_of_H_base_nat hbase_pos hbase_ndvd hH hgcd
    ⟨(b : ℤ), u, ε, σ, hbb', hε, hmod⟩

/-- Bridge from natural-number signed residues modulo `Q` directly to `HasLR v`
for arbitrary `base`. -/
theorem tight_residue_hasLR_of_H_base {K Q : ℕ} (hQ : 0 < Q) {base : Fin K → ℕ}
    (hbase_pos : ∀ i : Fin K, 0 < base i)
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → Bool) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧
      ∀ i : Fin K, v i % Q =
        if ε i then (Q - (b * base (σ i)) % Q) % Q else (b * base (σ i)) % Q) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hmod⟩ := hres
  refine tight_residue_int_hasLR_of_H_base hbase_pos hbase_ndvd hH hgcd
    ⟨b, fun i => if ε i then -1 else 1, σ, hcop, fun i => by cases ε i <;> simp, fun i => ?_⟩
  have hi := hmod i
  have hvi_mod : (v i : ℤ) ≡ ((v i % Q : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
    show (v i : ℤ) % (Q : ℤ) = ((v i % Q : ℕ) : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
  cases hεi : ε i
  · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (b : ℤ) * (1 * (base (σ i) : ℤ)) [ZMOD (Q : ℤ)] := by
      rw [hi]
      show (((b * base (σ i) % Q : ℕ) : ℤ)) % (Q : ℤ) =
        ((b : ℤ) * (1 * (base (σ i) : ℤ))) % (Q : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      simp
    exact hvi_mod.trans hcongr
  · simp only [hεi, ↓reduceIte] at hi ⊢
    set r : ℕ := (b * base (σ i)) % Q
    have hrlt : r < Q := Nat.mod_lt _ hQ
    have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (b : ℤ) * (-1 * (base (σ i) : ℤ)) [ZMOD (Q : ℤ)] := by
      rw [hi]
      have h1 : (((Q - r) % Q : ℕ) : ℤ) ≡ ((Q - r : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        show (((Q - r) % Q : ℕ) : ℤ) % (Q : ℤ) = ((Q - r : ℕ) : ℤ) % (Q : ℤ)
        rw [Int.natCast_emod, Int.emod_emod]
      have h2 : ((Q - r : ℕ) : ℤ) ≡ -((b * base (σ i) : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        have hsub : ((Q - r : ℕ) : ℤ) = (Q : ℤ) - (r : ℤ) := Int.ofNat_sub hrlt.le
        have hr_mod : (r : ℤ) ≡ ((b * base (σ i) : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
          show ((b * base (σ i) % Q : ℕ) : ℤ) % (Q : ℤ) =
            ((b * base (σ i) : ℕ) : ℤ) % (Q : ℤ)
          rw [Int.natCast_emod, Int.emod_emod]
        have hneg := hr_mod.neg
        refine Int.ModEq.trans ?_ hneg
        refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
        rw [hsub]; ring
      have h3 : -((b * base (σ i) : ℕ) : ℤ) = (b : ℤ) * (-1 * (base (σ i) : ℤ)) := by
        push_cast; ring
      exact (h1.trans h2).trans (h3 ▸ Int.ModEq.refl _)
    exact hvi_mod.trans hcongr

/-- Orbit-indexed variant (`v (σ i) % Q = ... base i ...`) for arbitrary `base`. -/
theorem tight_orbit_hasLR_of_H_base {K Q : ℕ} (hQ : 0 < Q) {base : Fin K → ℕ}
    (hbase_pos : ∀ i : Fin K, 0 < base i)
    (hbase_ndvd : ∀ i : Fin K, ¬ (K + 1) ∣ base i)
    (hH : HypTightHBase K Q base) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → Bool) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧
      ∀ i : Fin K, v (σ i) % Q =
        if ε i then (Q - (b * base i) % Q) % Q else (b * base i) % Q) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hmod⟩ := hres
  refine tight_residue_hasLR_of_H_base hQ hbase_pos hbase_ndvd hH hgcd
    ⟨b, fun i => ε (σ.symm i), σ.symm, hcop, fun i => ?_⟩
  simpa using hmod (σ.symm i)

/-! ### §2  Integer-Arithmetic Interval Soundness and Executable Base Checkers -/

private theorem interval_bounds_of_int_check_base_full {K Q0 : ℕ} {base : Fin K → ℕ}
    {α β : ℚ} (hQ0 : 0 < Q0)
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hpos : ∀ i : Fin K, 0 < base i)
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ)) :
    (1 / (Q0 : ℝ) < (β : ℝ) - (α : ℝ)) ∧
    (∀ τ : ℝ, (α : ℝ) < τ → τ < (β : ℝ) → ∀ i : Fin K,
      ((((((K + 1) * base i : ℕ) : ℤ) * α.num) / (α.den : ℤ) : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) <
        ((((((K + 1) * base i : ℕ) : ℤ) * α.num) / (α.den : ℤ) : ℤ) : ℝ) + 1) := by
  have had_pos : (0 : ℤ) < (α.den : ℤ) := by exact_mod_cast α.den_pos
  have had_R : (0 : ℝ) < (α.den : ℝ) := by exact_mod_cast α.den_pos
  have hbd_R : (0 : ℝ) < (β.den : ℝ) := by exact_mod_cast β.den_pos
  have hQ0_R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hαR : (α : ℝ) = (α.num : ℝ) / (α.den : ℝ) := Rat.cast_def α
  have hβR : (β : ℝ) = (β.num : ℝ) / (β.den : ℝ) := Rat.cast_def β
  constructor
  · have hlenR : ((α.den : ℤ) * (β.den : ℤ) : ℝ) <
        ((Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)) : ℝ) := by
      exact_mod_cast hlen
    rw [hαR, hβR, ← sub_pos]
    have heq : (β.num : ℝ) / (β.den : ℝ) - (α.num : ℝ) / (α.den : ℝ) - 1 / (Q0 : ℝ) =
        (((Q0 : ℝ) * ((β.num : ℝ) * (α.den : ℝ) - (α.num : ℝ) * (β.den : ℝ)) -
          (α.den : ℝ) * (β.den : ℝ)) / ((Q0 : ℝ) * (α.den : ℝ) * (β.den : ℝ))) := by
      field_simp
    rw [heq]
    apply div_pos
    · push_cast at hlenR; linarith
    · positivity
  · intro τ hατ hτβ i
    set ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
    set Ai : ℤ := (ci * α.num) / (α.den : ℤ)
    have hci_posZ : (0 : ℤ) < ci := by
      dsimp only [ci]
      exact_mod_cast Nat.mul_pos (Nat.succ_pos K) (hpos i)
    have hci_pos : (0 : ℝ) < (ci : ℝ) := by exact_mod_cast hci_posZ
    have hdiv : ci * α.num = (α.den : ℤ) * Ai + (ci * α.num) % (α.den : ℤ) :=
      (Int.mul_ediv_add_emod (ci * α.num) (α.den : ℤ)).symm
    have hrem_nn : 0 ≤ (ci * α.num) % (α.den : ℤ) :=
      Int.emod_nonneg _ had_pos.ne'
    have hlo_Z : (α.den : ℤ) * Ai ≤ ci * α.num := by omega
    have hlo_R : (Ai : ℝ) ≤ (ci : ℝ) * (α : ℝ) := by
      have h1 : ((α.den : ℤ) * Ai : ℝ) ≤ (ci * α.num : ℝ) := by exact_mod_cast hlo_Z
      push_cast at h1
      rw [hαR, mul_div_assoc', le_div_iff₀ had_R]
      linarith
    have hhi_R : (ci : ℝ) * (β : ℝ) ≤ (Ai : ℝ) + 1 := by
      have h1 : ((ci * β.num : ℤ) : ℝ) ≤ (((Ai + 1) * (β.den : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hhi i
      push_cast at h1
      rw [hβR, mul_div_assoc', div_le_iff₀ hbd_R]
      exact h1
    have hprod : ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) = (ci : ℝ) * τ := by
      dsimp only [ci]; push_cast; ring
    rw [hprod]
    exact ⟨lt_of_le_of_lt hlo_R (mul_lt_mul_of_pos_left hατ hci_pos),
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hτβ hci_pos) hhi_R⟩

/-- Integer-arithmetic box hit from `IntervalModelBadBase`: if `(α, β)` passes the integer
length and floor-constancy checks for `Q₀` and `base`, then any `m` satisfying
`IntervalModelBadBase K Q0 d base m` has some coordinate `i` with
`(Ai + s * ((K + 1) / d) * m i) % (K + 1) ∈ {0, K}`. -/
theorem intervalModelBadBase_box_hit_of_int_check {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hQ0 : 0 < Q0) {m : Fin K → ℤ} (hm : IntervalModelBadBase K Q0 d base m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hpos : ∀ i : Fin K, 0 < base i)
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ)) :
    ∃ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem = 0 ∨ rem = (K : ℤ) := by
  obtain ⟨hlenR, hAR⟩ := interval_bounds_of_int_check_base_full hQ0 hlen hpos hhi
  let A : Fin K → ℤ := fun i => ((((K + 1) * base i : ℕ) : ℤ) * α.num) / (α.den : ℤ)
  obtain ⟨i, hi⟩ := hm (α : ℝ) (β : ℝ) A (s : ℤ) hlenR hAR
  refine ⟨i, ?_⟩
  rcases hi with h0 | hK
  · exact Or.inl h0
  · right
    have hKeq : ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) := by push_cast; ring
    rwa [hKeq] at hK

/-- Refutation step from `IntervalModelBadBase K Q0 d base m` + integer witness check. -/
theorem not_intervalModelBadBase_of_int_check {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hQ0 : 0 < Q0) {m : Fin K → ℤ} (hm : IntervalModelBadBase K Q0 d base m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hpos : ∀ i : Fin K, 0 < base i)
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ))
    (hrem : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem ≠ 0 ∧ rem ≠ (K : ℤ)) :
    False := by
  obtain ⟨i, hi⟩ := intervalModelBadBase_box_hit_of_int_check hQ0 hm hlen hpos hhi
  obtain ⟨hne0, hneK⟩ := hrem i
  rcases hi with h0 | hK
  · exact hne0 h0
  · exact hneK hK

private theorem not_witnessFreeLiftBase_of_int_check {K d Q0 Q : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hpos : ∀ i : Fin K, 0 < base i)
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ))
    (hrem : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * base i : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem ≠ 0 ∧ rem ≠ (K : ℤ)) :
    False :=
  not_intervalModelBadBase_of_int_check hQ0
    (intervalModelBadBase_of_witnessFreeLiftBase hd hQ0 hQ hm) hlen hpos hhi hrem

/-! ### Executable Checkers Parameterized by `base : Fin K → ℕ` -/

mutual
/-- Check a `TightCertTree K` under partial coordinate assignments `known : Fin K → Option ℕ`
relative to `base : Fin K → ℕ` (for `d = d_prev * p` with known prefix `j₀ * base i mod d_prev`). -/
def checkTightStepTreeAuxBase (K : ℕ) (base : Fin K → ℕ) (d_prev p j0 Q0 : ℕ)
    (known : Fin K → Option ℕ) : TightCertTree K → Bool
  | .diag j =>
    decide (j < p) &&
    allFin K fun i => known i == some ((j * base i) % p)
  | .witness α β s =>
    decide (0 < Q0) &&
    decide ((0 : ℤ) ≤ α.num) &&
    decide ((α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ))) &&
    allFin K fun i =>
      let bi := base i
      let ci : ℤ := (((K + 1) * bi : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let d := d_prev * p
      decide (0 < bi) &&
      decide (ci * β.num ≤ (Ai + 1) * (β.den : ℤ)) &&
        match known i with
        | some ki =>
          let mi := (j0 * bi + d_prev * ki) % d
          let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi : ℤ)) % ((K + 1 : ℕ) : ℤ)
          (rem != 0) && (rem != (K : ℤ))
        | none =>
          allFin p fun ki =>
            let mi := (j0 * bi + d_prev * ki.1) % d
            let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi : ℤ)) % ((K + 1 : ℕ) : ℤ)
            (rem != 0) && (rem != (K : ℤ))
  | .split coord branches =>
    (branches.length == p) &&
    checkTightStepBranchesBase K base d_prev p j0 Q0 known coord 0 branches

/-- Check each branch `idx = 0, 1, …` of a `.split` node for `base`. -/
def checkTightStepBranchesBase (K : ℕ) (base : Fin K → ℕ) (d_prev p j0 Q0 : ℕ)
    (known : Fin K → Option ℕ) (coord : Fin K) (idx : ℕ) : List (TightCertTree K) → Bool
  | [] => true
  | sub :: rest =>
    (match known coord with
     | some v => if v == idx then checkTightStepTreeAuxBase K base d_prev p j0 Q0 known sub else true
     | none =>
       checkTightStepTreeAuxBase K base d_prev p j0 Q0
         (fun i => if i = coord then some idx else known i) sub) &&
    checkTightStepBranchesBase K base d_prev p j0 Q0 known coord (idx + 1) rest
end

/-- Top-level prime-power step-lift checker (`d_prev ↦ d_prev * p` along diagonal branch `j₀`)
for `base : Fin K → ℕ`. -/
def checkTightStepTreeBase (K : ℕ) (base : Fin K → ℕ) (d_prev p j0 Q0 : ℕ)
    (t : TightCertTree K) : Bool :=
  checkTightStepTreeAuxBase K base d_prev p j0 Q0 (fun _ => none) t

/-- Top-level decision-tree checker for `TightCertTree K` at divisor `d` relative to `base`. -/
def checkTightCertTreeBase (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ)
    (t : TightCertTree K) : Bool :=
  checkTightStepTreeBase K base 1 d 0 Q0 t

private theorem checkTightStepBranchesBase_get {K : ℕ} {base : Fin K → ℕ} {d_prev p j0 Q0 : ℕ}
    {known : Fin K → Option ℕ} {coord : Fin K}
    {k₀ : Fin K → Fin p} (hk₀ : ∀ i, ∀ v, known i = some v → (k₀ i).1 = v)
    (idx : ℕ) (branches : List (TightCertTree K))
    (hbr : checkTightStepBranchesBase K base d_prev p j0 Q0 known coord idx branches = true)
    (k : ℕ) (hk : k < branches.length) (hval : (k₀ coord).1 = idx + k) :
    ∃ known' : Fin K → Option ℕ,
      (∀ i, ∀ v, known' i = some v → (k₀ i).1 = v) ∧
      checkTightStepTreeAuxBase K base d_prev p j0 Q0 known' (branches[k]'hk) = true := by
  induction branches generalizing idx k with
  | nil => simp at hk
  | cons sub rest ih =>
    unfold checkTightStepBranchesBase at hbr
    rw [Bool.and_eq_true] at hbr
    rcases k with _ | k'
    · simp only [Nat.add_zero] at hval
      simp only [List.getElem_cons_zero]
      cases hkc : known coord with
      | some v =>
        simp only [hkc] at hbr
        have hv : v = idx := by
          have := hk₀ coord v hkc
          omega
        subst hv
        simp only [beq_self_eq_true, ↓reduceIte] at hbr
        exact ⟨known, hk₀, hbr.1⟩
      | none =>
        simp only [hkc] at hbr
        refine ⟨fun i => if i = coord then some idx else known i, ?_, hbr.1⟩
        intro i v hiv
        by_cases hic : i = coord
        · subst hic
          simp only [↓reduceIte, Option.some.injEq] at hiv
          omega
        · simp only [hic, ↓reduceIte] at hiv
          exact hk₀ i v hiv
    · simp only [List.getElem_cons_succ]
      exact ih (idx + 1) hbr.2 k' (Nat.lt_of_succ_lt_succ hk) (by omega)

private theorem diagStepBase_of_checkTightStepTreeAuxBase {K : ℕ} {base : Fin K → ℕ}
    {d_prev p j0 Q0 : ℕ} (hd : d_prev * p ∣ K + 1) {Q : ℕ} (hQ : Q0 ≤ Q) {k₀ : Fin K → Fin p}
    (hm₀_wf : 0 < Q0 → WitnessFreeLiftBase K Q (d_prev * p) base
      (fun i => (((j0 * base i + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ))) :
    ∀ (t : TightCertTree K) (known : Fin K → Option ℕ),
      (∀ i, ∀ v, known i = some v → (k₀ i).1 = v) →
      checkTightStepTreeAuxBase K base d_prev p j0 Q0 known t = true →
      ∃ j₁ : Fin p, ∀ i : Fin K, (k₀ i).1 = (j₁.1 * base i) % p
  | .diag j₁, known, hk₀, ht => by
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, beq_iff_eq] at ht
    exact ⟨⟨j₁, ht.1⟩, fun i => hk₀ i _ (ht.2 i)⟩
  | .witness α β s, known, hk₀, ht => by
    exfalso
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := ht
    refine not_witnessFreeLiftBase_of_int_check hd hQ0 hQ (hm₀_wf hQ0) (s := s) hlen
      (fun i => (hall i).1.1) (fun i => (hall i).1.2) (fun i => ?_)
    obtain ⟨_, hrem⟩ := hall i
    cases hki : known i with
    | some ki =>
      rw [hki, Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hrem
      have hval : (k₀ i).1 = ki := hk₀ i ki hki
      simpa [hval] using hrem
    | none =>
      rw [hki, allFin_eq_true] at hrem
      have hr := hrem (k₀ i)
      rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hr
      exact hr
  | .split coord branches, known, hk₀, ht => by
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hk : (k₀ coord).1 < branches.length := by rw [ht.1]; exact (k₀ coord).2
    obtain ⟨known', hk₀', hsub⟩ :=
      checkTightStepBranchesBase_get hk₀ 0 branches ht.2 (k₀ coord).1 hk (by omega)
    exact diagStepBase_of_checkTightStepTreeAuxBase hd hQ hm₀_wf (branches[(k₀ coord).1]'hk)
      known' hk₀' hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

/-- Soundness of `checkTightStepTreeBase`: given `m i ≡ j₀ * base i [ZMOD d_prev]` and a passing
step tree `t`, `m` is diagonal modulo `d_prev * p` relative to `base`. -/
theorem diagLiftBase_step_of_checkTightStepTreeBase {K : ℕ} {base : Fin K → ℕ}
    {d_prev p j0 Q0 : ℕ}
    (hd : d_prev * p ∣ K + 1) (hd_prev : 0 < d_prev) (hp : 0 < p)
    {t : TightCertTree K} (ht : checkTightStepTreeBase K base d_prev p j0 Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q (d_prev * p) base m)
    (hm_prev : ∀ i : Fin K, m i ≡ (j0 : ℤ) * (base i : ℤ) [ZMOD (d_prev : ℤ)]) :
    DiagLiftBase K (d_prev * p) base m := by
  have hdpos : 0 < d_prev * p := Nat.mul_pos hd_prev hp
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hk_ex : ∀ i : Fin K, ∃ ki : ℤ,
      m i = (j0 : ℤ) * (base i : ℤ) + (d_prev : ℤ) * ki := by
    intro i
    obtain ⟨ki, hki⟩ := Int.modEq_iff_dvd.mp (hm_prev i).symm
    exact ⟨ki, by linarith⟩
  choose k hk using hk_ex
  let k₀ : Fin K → Fin p := fun i =>
    ⟨(k i % (p : ℤ)).toNat, by
      have h0 : 0 ≤ k i % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
      have h1 : k i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
      omega⟩
  let m₀ : Fin K → ℤ := fun i =>
    (((j0 * base i + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ)
  have hm₀_mod : ∀ i : Fin K, m₀ i ≡ m i [ZMOD ((d_prev * p : ℕ) : ℤ)] := by
    intro i
    have hk0_eq : ((k₀ i).1 : ℤ) = k i % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hk_mod : ((k₀ i).1 : ℤ) ≡ k i [ZMOD (p : ℤ)] := by
      show ((k₀ i).1 : ℤ) % (p : ℤ) = k i % (p : ℤ)
      rw [hk0_eq, Int.emod_emod]
    have hd_mod : (d_prev : ℤ) * ((k₀ i).1 : ℤ) ≡ (d_prev : ℤ) * k i [ZMOD ((d_prev * p : ℕ) : ℤ)] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_mod
      refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
      push_cast
      linear_combination (d_prev : ℤ) * hq
    have hm₀_self : m₀ i ≡ (j0 : ℤ) * (base i : ℤ) + (d_prev : ℤ) * ((k₀ i).1 : ℤ)
        [ZMOD ((d_prev * p : ℕ) : ℤ)] := by
      show (((j0 * base i + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ) % ((d_prev * p : ℕ) : ℤ) =
        ((j0 : ℤ) * (base i : ℤ) + (d_prev : ℤ) * ((k₀ i).1 : ℤ)) % ((d_prev * p : ℕ) : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    have hstep := (Int.ModEq.refl ((j0 : ℤ) * (base i : ℤ))).add hd_mod
    exact (hm₀_self.trans hstep).trans (hk i ▸ Int.ModEq.refl _)
  have hm₀_wf : 0 < Q0 → WitnessFreeLiftBase K Q (d_prev * p) base m₀ := fun hQ0 =>
    (witnessFreeLiftBase_congr hdpos (lt_of_lt_of_le hQ0 hQ) hm₀_mod).mpr hm
  obtain ⟨j₁, hj₁⟩ := diagStepBase_of_checkTightStepTreeAuxBase hd hQ hm₀_wf t (fun _ => none)
    (by intro _ _ h; simp at h) ht
  refine ⟨(j0 : ℤ) + (d_prev : ℤ) * (j₁.1 : ℤ), fun i => ?_⟩
  have hk0_eq : ((k₀ i).1 : ℤ) = k i % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hki_mod : ((k₀ i).1 : ℤ) ≡ k i [ZMOD (p : ℤ)] := by
    show ((k₀ i).1 : ℤ) % (p : ℤ) = k i % (p : ℤ)
    rw [hk0_eq, Int.emod_emod]
  have hj1_mod : ((k₀ i).1 : ℤ) ≡ (j₁.1 : ℤ) * (base i : ℤ) [ZMOD (p : ℤ)] := by
    have h1 : ((k₀ i).1 : ℤ) = (((j₁.1 * base i) % p : ℕ) : ℤ) := by
      exact_mod_cast hj₁ i
    rw [h1]
    show (((j₁.1 * base i) % p : ℕ) : ℤ) % (p : ℤ) =
      ((j₁.1 : ℤ) * (base i : ℤ)) % (p : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
    push_cast; rfl
  have hk_j1 : k i ≡ (j₁.1 : ℤ) * (base i : ℤ) [ZMOD (p : ℤ)] :=
    hki_mod.symm.trans hj1_mod
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_j1
  refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
  rw [hk i]
  push_cast
  linear_combination (d_prev : ℤ) * hq

/-- Soundness of `checkTightCertTreeBase` for any divisor `d ∣ K + 1` and arbitrary `base`. -/
theorem diagLiftBase_of_checkTightCertTreeBase {K : ℕ} {base : Fin K → ℕ} {d Q0 : ℕ}
    (hd : d ∣ K + 1)
    {t : TightCertTree K} (ht : checkTightCertTreeBase K base d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hd' : 1 * d ∣ K + 1 := by simpa using hd
  have hm' : WitnessFreeLiftBase K Q (1 * d) base m := by simpa using hm
  have h1 : ∀ i : Fin K, m i ≡ (0 : ℤ) * (base i : ℤ) [ZMOD (1 : ℤ)] := by
    intro i; simp [Int.ModEq]
  have res := diagLiftBase_step_of_checkTightStepTreeBase hd' Nat.one_pos hdpos ht hQ hm' h1
  simpa using res

private theorem pos_Q0_of_checkTightCertTreeBase_aux {K d Q0 : ℕ} {base : Fin K → ℕ}
    {m₀ : Fin K → Fin d}
    (hndiag : ¬ ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * base i) % d) :
    ∀ (t : TightCertTree K) (known : Fin K → Option ℕ),
      (∀ i, ∀ v, known i = some v → (m₀ i).1 = v) →
      checkTightStepTreeAuxBase K base 1 d 0 Q0 known t = true →
      0 < Q0
  | .diag j, known, hk₀, ht => by
    exfalso
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, beq_iff_eq] at ht
    exact hndiag ⟨⟨j, ht.1⟩, fun i => hk₀ i _ (ht.2 i)⟩
  | .witness _ _ _, _, _, ht => by
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1
  | .split coord branches, known, hk₀, ht => by
    unfold checkTightStepTreeAuxBase at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hk : (m₀ coord).1 < branches.length := by rw [ht.1]; exact (m₀ coord).2
    obtain ⟨known', hk₀', hsub⟩ :=
      checkTightStepBranchesBase_get hk₀ 0 branches ht.2 (m₀ coord).1 hk (by omega)
    exact pos_Q0_of_checkTightCertTreeBase_aux hndiag (branches[(m₀ coord).1]'hk) known' hk₀' hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

private theorem pos_Q0_of_checkTightCertTreeBase {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hK : 2 ≤ K) (hd : 2 ≤ d)
    {t : TightCertTree K} (ht : checkTightCertTreeBase K base d Q0 t = true) : 0 < Q0 := by
  have hnot_surj : ¬ Function.Surjective (fun j : Fin d =>
      (fun i : Fin K => ⟨(j.1 * base i) % d, Nat.mod_lt _ (by omega)⟩ : Fin K → Fin d)) := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fun, Fintype.card_fin] at hle
    have hd_pow : d < d ^ K := by
      calc d = d ^ 1 := (pow_one d).symm
        _ < d ^ 2 := Nat.pow_lt_pow_right (by omega) (by omega)
        _ ≤ d ^ K := Nat.pow_le_pow_right (by omega) hK
    omega
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨m₀, hm₀⟩ := hnot_surj
  refine pos_Q0_of_checkTightCertTreeBase_aux (m₀ := m₀) ?_ t (fun _ => none)
    (by intro _ _ h; simp at h) ht
  rintro ⟨j, hj⟩
  apply hm₀ j
  funext i
  exact Fin.ext (hj i).symm

/-- Combine a base `d_prev` tree and `d_prev` step trees (`d_prev ↦ d_prev * p`) to prove
`DiagLiftBase K (d_prev * p) base m`. -/
theorem diagLiftBase_mul_of_stepTreesBase {K : ℕ} {base : Fin K → ℕ} {d_prev p Q0 : ℕ}
    (hK : 2 ≤ K) (hd : d_prev * p ∣ K + 1) (hd_prev : 2 ≤ d_prev) (hp : 0 < p)
    {t_prev : TightCertTree K} (ht_prev : checkTightCertTreeBase K base d_prev Q0 t_prev = true)
    (t_step : Fin d_prev → TightCertTree K)
    (ht_step : ∀ j0 : Fin d_prev, checkTightStepTreeBase K base d_prev p j0.1 Q0 (t_step j0) = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q (d_prev * p) base m) :
    DiagLiftBase K (d_prev * p) base m := by
  have hd_prev_pos : 0 < d_prev := by omega
  have hQ0 : 0 < Q0 := pos_Q0_of_checkTightCertTreeBase hK hd_prev ht_prev
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdpos : 0 < d_prev * p := Nat.mul_pos hd_prev_pos hp
  have hd_prev_dvd : d_prev ∣ K + 1 := (dvd_mul_right d_prev p).trans hd
  have hm_prev_wf : WitnessFreeLiftBase K Q d_prev base m :=
    witnessFreeLiftBase_of_dvd hdpos hQpos (dvd_mul_right d_prev p) hm
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkTightCertTreeBase hd_prev_dvd ht_prev hQ hm_prev_wf
  have hdprevZ : (0 : ℤ) < (d_prev : ℤ) := by exact_mod_cast hd_prev_pos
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
  have hm_prev : ∀ i : Fin K, m i ≡ (j0.1 : ℤ) * (base i : ℤ) [ZMOD (d_prev : ℤ)] :=
    fun i => (hj i).trans (hj0_mod.symm.mul_right _)
  exact diagLiftBase_step_of_checkTightStepTreeBase hd hd_prev_pos hp (ht_step j0) hQ hm hm_prev

/-! ### Binary Mask-Partition Checker (`TightMaskTree`) Parameterized by `base` -/

/-- Check a `TightMaskTree K` under coordinatewise allowed-residue bitmasks `allowed : Fin K → ℕ`
relative to `base : Fin K → ℕ`. -/
def checkTightMaskTreeAuxBase (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ) (allowed : Fin K → ℕ) :
    TightMaskTree K → Bool
  | .diag j =>
    decide (j < d) &&
    allFin K fun i => (allowed i == 0) || (allowed i == 1 <<< ((j * base i) % d))
  | .witness α β s =>
    decide (0 < Q0) &&
    decide ((0 : ℤ) ≤ α.num) &&
    decide ((α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ))) &&
    allFin K fun i =>
      let bi := base i
      let ci : ℤ := (((K + 1) * bi : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      decide (0 < bi) &&
      decide (ci * β.num ≤ (Ai + 1) * (β.den : ℤ)) &&
        allFin d fun mi =>
          !((allowed i).testBit mi.1) ||
          (let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi.1 : ℤ)) % ((K + 1 : ℕ) : ℤ)
           (rem != 0) && (rem != (K : ℤ)))
  | .splitMask coord mask inMask outMask =>
    let a := allowed coord
    checkTightMaskTreeAuxBase K base d Q0
      (fun i => if i = coord then a &&& mask else allowed i) inMask &&
    checkTightMaskTreeAuxBase K base d Q0
      (fun i => if i = coord then a ^^^ (a &&& mask) else allowed i) outMask

/-- Top-level checker for `TightMaskTree K` at divisor `d` relative to `base`. -/
def checkTightMaskTreeBase (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ) (t : TightMaskTree K) : Bool :=
  checkTightMaskTreeAuxBase K base d Q0 (fun _ => 2 ^ d - 1) t

private theorem diagLiftBase_of_mod_diag {K d : ℕ} {base : Fin K → ℕ}
    {m : Fin K → ℤ} {m₀ : Fin K → Fin d}
    (hm₀_mod : ∀ i : Fin K, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)])
    (j : ℕ) (hj : ∀ i : Fin K, (m₀ i).1 = (j * base i) % d) :
    DiagLiftBase K d base m := by
  refine ⟨(j : ℤ), fun i => ?_⟩
  have hi : ((m₀ i).1 : ℤ) = (((j * base i) % d : ℕ) : ℤ) := by
    exact_mod_cast hj i
  have hmod_j : (((j * base i) % d : ℕ) : ℤ) ≡ (j : ℤ) * (base i : ℤ) [ZMOD (d : ℤ)] := by
    show (((j * base i) % d : ℕ) : ℤ) % (d : ℤ) = ((j : ℤ) * (base i : ℤ)) % (d : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
    push_cast; rfl
  exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)

private theorem diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel {K d Q0 : ℕ}
    {base : Fin K → ℕ} {m₀ : Fin K → Fin d}
    (hm₀_bad : 0 < Q0 → IntervalModelBadBase K Q0 d base (fun i => ((m₀ i).1 : ℤ))) :
    ∀ (t : TightMaskTree K) (allowed : Fin K → ℕ),
      (∀ i : Fin K, (allowed i).testBit (m₀ i).1 = true) →
      checkTightMaskTreeAuxBase K base d Q0 allowed t = true →
      ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * base i) % d
  | .diag j, allowed, hm, ht => by
    unfold checkTightMaskTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, Bool.or_eq_true,
      beq_iff_eq] at ht
    refine ⟨⟨j, ht.1⟩, fun i => ?_⟩
    have hbit := hm i
    rcases ht.2 i with h0 | hpow
    · rw [h0] at hbit
      simp at hbit
    · rw [hpow, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hbit
      simp only [decide_eq_true_eq] at hbit
      exact hbit.symm
  | .witness α β s, allowed, hm, ht => by
    exfalso
    unfold checkTightMaskTreeAuxBase at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := ht
    refine not_intervalModelBadBase_of_int_check hQ0 (hm₀_bad hQ0) (s := s) hlen
      (fun i => (hall i).1.1) (fun i => (hall i).1.2) (fun i => ?_)
    have hall_mi := (hall i).2 (m₀ i)
    have hbit := hm i
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hall_mi
    rcases hall_mi with hf | hr
    · rw [hbit] at hf; cases hf
    · rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hr
      exact hr
  | .splitMask coord mask inMask outMask, allowed, hm, ht => by
    unfold checkTightMaskTreeAuxBase at ht
    rw [Bool.and_eq_true] at ht
    by_cases hmask : mask.testBit (m₀ coord).1 = true
    · refine diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel hm₀_bad inMask
        (fun i => if i = coord then allowed coord &&& mask else allowed i) ?_ ht.1
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [↓reduceIte, Nat.testBit_and, hm i, hmask, Bool.and_self]
      · simp only [hic, ↓reduceIte, hm i]
    · have hfalse : mask.testBit (m₀ coord).1 = false := by
        cases h : mask.testBit (m₀ coord).1 <;> simp_all
      refine diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel hm₀_bad outMask
        (fun i => if i = coord then allowed coord ^^^ (allowed coord &&& mask) else allowed i)
        ?_ ht.2
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_and, hm i, hfalse,
          Bool.and_false, Bool.xor_false]
      · simp only [hic, ↓reduceIte, hm i]

/-- Soundness of `checkTightMaskTreeBase` for any divisor `d ∣ K + 1` and arbitrary `base`. -/
theorem diagLiftBase_of_checkTightMaskTreeBase {K : ℕ} {base : Fin K → ℕ} {d Q0 : ℕ}
    (hd : d ∣ K + 1)
    {t : TightMaskTree K} (ht : checkTightMaskTreeBase K base d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  let m₀ := modFinVecBase hdpos m
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)] := modFinVecBase_modEq hdpos m
  have hm₀_bad : 0 < Q0 → IntervalModelBadBase K Q0 d base (fun i => ((m₀ i).1 : ℤ)) :=
    fun hQ0 => (intervalModelBadBase_congr hd hm₀_mod).mpr
      (intervalModelBadBase_of_witnessFreeLiftBase hd hQ0 hQ hm)
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel hm₀_bad t
    (fun _ => 2 ^ d - 1) (fun i => by simp [Nat.testBit_two_pow_sub_one, (m₀ i).2]) ht
  exact diagLiftBase_of_mod_diag hm₀_mod j.1 hj

/-! ### Generalized-Base Symmetry-Reduced Normalization & Normalized Mask-Tree Checkers -/

/-- **Diagonal-shift normalization (`×d` reduction) for arbitrary `base`:**
if `Nat.Coprime (base 0) d` and `d ∣ K + 1`, any non-diagonal `m ∈ W_base(K, Q, d)` with
`0 < Q₀ ≤ Q` shifts to `m₀ : Fin K → Fin d` satisfying `IntervalModelBadBase K Q0 d base`,
`m₀ 0 = 0`, and `∃ i, m₀ i ≠ 0`. -/
theorem exists_zero0_base_of_not_diagLiftBase {K Q0 Q d : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd : d ∣ K + 1) (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d)
    (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q) {m : Fin K → ℤ}
    (hm : WitnessFreeLiftBase K Q d base m) (hnd : ¬ DiagLiftBase K d base m) :
    ∃ m₀ : Fin K → Fin d,
      IntervalModelBadBase K Q0 d base (fun i => ((m₀ i).1 : ℤ)) ∧
      (m₀ ⟨0, hK⟩).1 = 0 ∧
      ∃ i : Fin K, (m₀ i).1 ≠ 0 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  obtain ⟨u0, v0, huv0⟩ := Nat.isCoprime_iff_coprime.mpr hcop0
  have hb0_inv : u0 * (base ⟨0, hK⟩ : ℤ) ≡ 1 [ZMOD (d : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨v0, by linear_combination -huv0⟩
  let j : ℤ := - (u0 * m ⟨0, hK⟩)
  let m₁ : Fin K → ℤ := fun i => m i + j * (base i : ℤ)
  have hm₁_bad : IntervalModelBadBase K Q0 d base m₁ :=
    witnessFreeLiftBase_diag_shift hd hQ0 hQ hm j
  have hm₁_nd : ¬ DiagLiftBase K d base m₁ :=
    fun h => hnd ((diagLiftBase_diag_shift j).mp h)
  let m₀ : Fin K → Fin d := modFinVecBase hdpos m₁
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (d : ℤ)] := modFinVecBase_modEq hdpos m₁
  refine ⟨m₀, (intervalModelBadBase_congr hd hm₀_mod).mpr hm₁_bad, ?_, ?_⟩
  · have hm1_0 : m₁ ⟨0, hK⟩ ≡ 0 [ZMOD (d : ℤ)] := by
      have hmul := hb0_inv.mul_right (m ⟨0, hK⟩)
      rw [one_mul] at hmul
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmul
      refine Int.modEq_iff_dvd.mpr ⟨-q, ?_⟩
      dsimp only [m₁, j]
      linear_combination -hq
    have hmod0 : m₁ ⟨0, hK⟩ % (d : ℤ) = 0 := by
      have h : m₁ ⟨0, hK⟩ % (d : ℤ) = (0 : ℤ) % (d : ℤ) := hm1_0
      simpa using h
    simp [m₀, modFinVecBase, hmod0]
  · by_contra hall0
    push Not at hall0
    apply hm₁_nd
    refine ⟨0, fun i => ?_⟩
    have h0 : ((m₀ i).1 : ℤ) = 0 := by exact_mod_cast hall0 i
    have hi := (hm₀_mod i).symm
    rw [h0] at hi
    simpa using hi

/-- **Combined `d(d - 1)` normalization for arbitrary `base` and prime `d ∣ K + 1`:**
if `Nat.Coprime (base 0) d`, any non-diagonal `m ∈ W_base(K, Q, d)` with `0 < Q₀ ≤ Q` maps via
diagonal shift (`×d`) and unit scaling (`×(d - 1)`) to `m₀ : Fin K → Fin d` and `r : Fin K`
(`0 < r`) satisfying `IntervalModelBadBase K Q0 d base`, `m₀ i = 0` for `i < r`, and `m₀ r = 1`. -/
theorem exists_normalized_base_of_not_diagLiftBase {K Q0 Q d : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) (hnd : ¬ DiagLiftBase K d base m) :
    ∃ (m₀ : Fin K → Fin d) (r : Fin K),
      0 < r.1 ∧
      IntervalModelBadBase K Q0 d base (fun i => ((m₀ i).1 : ℤ)) ∧
      (∀ i : Fin K, i.1 < r.1 → (m₀ i).1 = 0) ∧
      (m₀ r).1 = 1 := by
  classical
  obtain ⟨m₁, hm₁_bad, hm₁_0, ⟨i_nz, hi_nz⟩⟩ :=
    exists_zero0_base_of_not_diagLiftBase hK hd hcop0 hQ0 hQ hm hnd
  have hex : ∃ n : ℕ, ∃ h : n < K, (m₁ ⟨n, h⟩).1 ≠ 0 := ⟨i_nz.1, i_nz.2, hi_nz⟩
  let rNat : ℕ := Nat.find hex
  obtain ⟨hrlt, hr_nz⟩ := Nat.find_spec hex
  let r : Fin K := ⟨rNat, hrlt⟩
  have hr_pos : 0 < r.1 := by
    by_contra h0
    have hrNat0 : Nat.find hex = 0 := by
      change ¬ 0 < Nat.find hex at h0
      omega
    have hr0 : (⟨Nat.find hex, hrlt⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext hrNat0
    rw [hr0] at hr_nz
    exact hr_nz hm₁_0
  have hr_min : ∀ i : Fin K, i.1 < r.1 → (m₁ i).1 = 0 := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi ⟨i.2, hne⟩
  have hmr_ndvd : ¬ d ∣ (m₁ r).1 := fun hdvd =>
    hr_nz (by have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_nz) hdvd; have := (m₁ r).2; omega)
  have hcop : Nat.Coprime (m₁ r).1 d := (hd_prime.coprime_iff_not_dvd.mpr hmr_ndvd).symm
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hcu : u * ((m₁ r).1 : ℤ) ≡ 1 [ZMOD (d : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
  let m₂ : Fin K → ℤ := fun i => u * ((m₁ i).1 : ℤ)
  have hm₂_bad : IntervalModelBadBase K Q0 d base m₂ := intervalModelBadBase_smul hm₁_bad u
  let m₀ : Fin K → Fin d := modFinVecBase hd_prime.pos m₂
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₂ i [ZMOD (d : ℤ)] := modFinVecBase_modEq hd_prime.pos m₂
  refine ⟨m₀, r, hr_pos, (intervalModelBadBase_congr hd hm₀_mod).mpr hm₂_bad, ?_, ?_⟩
  · intro i hi
    have h0 : m₂ i = 0 := by simp [m₂, hr_min i hi]
    simp [m₀, modFinVecBase, h0]
  · have h1lt : (1 : ℤ) < (d : ℤ) := by exact_mod_cast hd_prime.one_lt
    have hmod1 : m₂ r % (d : ℤ) = 1 := by
      have h1 : m₂ r % (d : ℤ) = (1 : ℤ) % (d : ℤ) := hcu
      rw [h1, Int.emod_eq_of_lt (by omega) h1lt]
    simp [m₀, modFinVecBase, hmod1]

/-- `×d`-normalized `TightMaskTree` checker (`m₀ 0 = 0`) relative to `base`. -/
def checkZero0MaskTreeBase (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ) (t : TightMaskTree K) : Bool :=
  checkTightMaskTreeAuxBase K base d Q0 (fun i => if i.1 == 0 then 1 else 2 ^ d - 1) t

/-- Soundness of `checkZero0MaskTreeBase` (using diagonal-shift `×d` symmetry). -/
theorem diagLiftBase_of_checkZero0MaskTreeBase {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd : d ∣ K + 1) (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d) (hQ0 : 0 < Q0)
    {t : TightMaskTree K} (ht : checkZero0MaskTreeBase K base d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  by_contra hnd
  obtain ⟨m₀, hm₀_bad, hm₀_0, ⟨i_nz, hi_nz⟩⟩ :=
    exists_zero0_base_of_not_diagLiftBase hK hd hcop0 hQ0 hQ hm hnd
  have hall : ∀ i : Fin K, (if i.1 == 0 then 1 else 2 ^ d - 1).testBit (m₀ i).1 = true := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, hK⟩ := Fin.ext h0
      subst hi0
      simp [hm₀_0]
    · simp [h0, Nat.testBit_two_pow_sub_one, (m₀ i).2]
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel (fun _ => hm₀_bad)
    t _ hall ht
  have hj0 : j.1 = 0 := by
    have h := hj ⟨0, hK⟩
    rw [hm₀_0] at h
    have hdvd : d ∣ j.1 * base ⟨0, hK⟩ := Nat.dvd_of_mod_eq_zero h.symm
    have hdvd_j : d ∣ j.1 := hcop0.symm.dvd_of_dvd_mul_right hdvd
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · exact h0
    · have hle := Nat.le_of_dvd hpos hdvd_j
      have := j.2
      omega
  have hzero := hj i_nz
  rw [hj0, zero_mul, Nat.zero_mod] at hzero
  exact hi_nz hzero

/-- `d(d - 1)`-normalized `TightMaskTree` family checker for prime `d ∣ K + 1` relative to `base`. -/
def checkNormMaskTreesBase (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ)
    (ts : Fin (K - 1) → TightMaskTree K) : Bool :=
  allFin (K - 1) fun idx =>
    let r := idx.1 + 1
    checkTightMaskTreeAuxBase K base d Q0
      (fun i => if i.1 < r then 1 else if i.1 == r then 2 else 2 ^ d - 1) (ts idx)

/-- Soundness of `checkNormMaskTreesBase` (using the full `d(d - 1)` symmetry reduction). -/
theorem diagLiftBase_of_checkNormMaskTreesBase {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d) (hQ0 : 0 < Q0)
    {ts : Fin (K - 1) → TightMaskTree K}
    (hts : checkNormMaskTreesBase K base d Q0 ts = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  by_contra hnd
  obtain ⟨m₀, r, hr_pos, hm₀_bad, hm₀_lt, hm₀_r⟩ :=
    exists_normalized_base_of_not_diagLiftBase hK hd_prime hd hcop0 hQ0 hQ hm hnd
  let idx : Fin (K - 1) := ⟨r.1 - 1, by have := r.2; omega⟩
  have hidx_succ : idx.1 + 1 = r.1 := by dsimp only [idx]; omega
  unfold checkNormMaskTreesBase at hts
  rw [allFin_eq_true] at hts
  have ht := hts idx
  rw [hidx_succ] at ht
  have hall : ∀ i : Fin K,
      (if i.1 < r.1 then 1 else if i.1 == r.1 then 2 else 2 ^ d - 1).testBit (m₀ i).1 = true := by
    intro i
    by_cases hlt : i.1 < r.1
    · simp [hlt, hm₀_lt i hlt]
    · by_cases heq : i.1 = r.1
      · have hir : i = r := Fin.ext heq
        subst hir
        simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true, hm₀_r]
        decide
      · simp [hlt, heq, Nat.testBit_two_pow_sub_one, (m₀ i).2]
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkTightMaskTreeAuxBase_intervalModel (fun _ => hm₀_bad)
    (ts idx) _ hall ht
  have hj0 : j.1 = 0 := by
    have h := hj ⟨0, hK⟩
    have hm0 : (m₀ ⟨0, hK⟩).1 = 0 := hm₀_lt ⟨0, hK⟩ hr_pos
    rw [hm0] at h
    have hdvd : d ∣ j.1 * base ⟨0, hK⟩ := Nat.dvd_of_mod_eq_zero h.symm
    have hdvd_j : d ∣ j.1 := hcop0.symm.dvd_of_dvd_mul_right hdvd
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · exact h0
    · have hle := Nat.le_of_dvd hpos hdvd_j
      have := j.2
      omega
  have hr0 := hj r
  rw [hj0, zero_mul, Nat.zero_mod, hm₀_r] at hr0
  omega

/-! ### §3  General `HypTightHBase` Tree Combiners -/

/-- General prime-power tree-list combiner for `HypTightHBase`: given a list of `(d, tree)` pairs
passing `checkTightCertTreeBase` covering every maximal prime power `p ^ (K + 1).factorization p`
dividing `K + 1`, `HypTightHBase K Q base` holds for all `Q ≥ Q₀`. -/
theorem hypTightHBase_of_trees {K Q0 : ℕ} {base : Fin K → ℕ}
    (trees : List (ℕ × TightCertTree K))
    (hvalid : ∀ entry ∈ trees,
      entry.1 ∣ K + 1 ∧ checkTightCertTreeBase K base entry.1 Q0 entry.2 = true)
    (hcover : ∀ p : ℕ, p.Prime → p ∣ K + 1 →
      ∃ t : TightCertTree K, (p ^ (K + 1).factorization p, t) ∈ trees) :
    ∀ Q ≥ Q0, HypTightHBase K Q base := by
  intro Q hQ p hp hp_dvd m hm
  obtain ⟨t, ht_mem⟩ := hcover p hp hp_dvd
  obtain ⟨hd, ht⟩ := hvalid (p ^ (K + 1).factorization p, t) ht_mem
  exact diagLiftBase_of_checkTightCertTreeBase hd ht hQ hm

/-- Two-prime-power combiner for `HypTightHBase`: if `K + 1 = p₁ ^ e₁ * p₂ ^ e₂`, two passing
`TightCertTree` certificates close `HypTightHBase K Q base` for all `Q ≥ Q₀`. -/
theorem hypTightHBase_of_two_trees {K p₁ e₁ p₂ e₂ Q0 : ℕ} {base : Fin K → ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = K + 1)
    {t₁ t₂ : TightCertTree K}
    (ht₁ : checkTightCertTreeBase K base (p₁ ^ e₁) Q0 t₁ = true)
    (ht₂ : checkTightCertTreeBase K base (p₂ ^ e₂) Q0 t₂ = true) :
    ∀ Q ≥ Q0, HypTightHBase K Q base := by
  intro Q hQ p hp hp_dvd m hm
  have hd₁ : p₁ ^ e₁ ∣ K + 1 := ⟨p₂ ^ e₂, hprod.symm⟩
  have hd₂ : p₂ ^ e₂ ∣ K + 1 := ⟨p₁ ^ e₁, by rw [← hprod, mul_comm]⟩
  rcases factor_eq_two_prime_powers_base hp₁ hp₂ hne he₁ he₂ hprod hp hp_dvd with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLiftBase_of_checkTightCertTreeBase hd₁ ht₁ hQ hm
  · rw [hfac] at hm ⊢
    exact diagLiftBase_of_checkTightCertTreeBase hd₂ ht₂ hQ hm

/-- Step-tree combiner for `k = 20` (`K = 19, N = 20 = 2² · 5`) relative to `base`. -/
theorem hypTightHBase_19_of_stepTrees {Q0 : ℕ} {base : Fin 19 → ℕ}
    {t2 t5 : TightCertTree 19} (t4step : Fin 2 → TightCertTree 19)
    (ht2 : checkTightCertTreeBase 19 base 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTreeBase 19 base 2 2 j0.1 Q0 (t4step j0) = true)
    (ht5 : checkTightCertTreeBase 19 base 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightHBase 19 Q base := by
  intro Q hQ p hp hp20 m hm
  rcases factor_eq_two_prime_powers_base Nat.prime_two (by decide : Nat.Prime 5) (by decide)
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 2 ^ 2 * 5 ^ 1 = 20) hp hp20 with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLiftBase_mul_of_stepTreesBase (by decide) (by decide : 2 * 2 ∣ 20)
      (by decide) (by decide) ht2 t4step ht4 hQ hm
  · rw [hfac] at hm ⊢
    exact diagLiftBase_of_checkTightCertTreeBase (by decide : 5 ∣ 20) ht5 hQ hm

/-! ### §4  `k = 20` Tight-Variant Base `u* = (1..17, 19, 36)` & Embedded Certificates -/

/-- The unique `k = 20` (`K = 19, N = 20`) tight-variant base vector `u* = (1..17, 19, 36)`. -/
def u19Base : Fin 19 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36]

theorem u19Base_pos : ∀ i : Fin 19, 0 < u19Base i := by
  decide

theorem u19Base_ndvd20 : ∀ i : Fin 19, ¬ (19 + 1) ∣ u19Base i := by
  decide

/-- `u19Base`, `d = 2, Q₀ = 2081`: 75-node `TightCertTree` closing `DiagLiftBase 19 2 u19Base`. -/
def certTree_u19_d2_2081 : TightCertTree 19 :=
  .split 17 [
      .split 0 [
          .split 1 [
              .split 3 [
                  .split 7 [
                      .split 15 [
                          .split 10 [
                              .split 8 [
                                  .split 18 [
                                      .split 6 [
                                          .split 13 [
                                              .split 14 [
                                                  .split 12 [
                                                      .split 16 [
                                                          .split 2 [
                                                              .split 5 [
                                                                  .split 4 [
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 0,
                                                                              .witness (mkRat 21 260) (mkRat 13 160) 1
                                                                            ],
                                                                          .witness (mkRat 71 720) (mkRat 1 10) 1
                                                                        ],
                                                                      .witness (mkRat 5 26) (mkRat 27 140) 1
                                                                    ],
                                                                  .witness (mkRat 31 180) (mkRat 19 110) 1
                                                                ],
                                                              .witness (mkRat 123 380) (mkRat 13 40) 1
                                                            ],
                                                          .witness (mkRat 7 60) (mkRat 2 17) 1
                                                        ],
                                                      .witness (mkRat 147 380) (mkRat 31 80) 1
                                                    ],
                                                  .witness (mkRat 1 15) (mkRat 23 340) 1
                                                ],
                                              .witness (mkRat 5 14) (mkRat 93 260) 1
                                            ],
                                          .witness (mkRat 13 95) (mkRat 11 80) 1
                                        ],
                                      .witness (mkRat 61 220) (mkRat 5 18) 1
                                    ],
                                  .witness (mkRat 17 76) (mkRat 9 40) 1
                                ],
                              .witness (mkRat 11 60) (mkRat 7 38) 1
                            ],
                          .witness (mkRat 21 340) (mkRat 1 16) 1
                        ],
                      .witness (mkRat 11 85) (mkRat 13 100) 1
                    ],
                  .witness (mkRat 91 380) (mkRat 6 25) 1
                ],
              .witness (mkRat 41 85) (mkRat 29 60) 1
            ],
          .witness (mkRat 1 40) (mkRat 1 38) 1
        ],
      .split 0 [
          .witness (mkRat 9 19) (mkRat 19 40) 1,
          .split 1 [
              .split 3 [
                  .split 7 [
                      .split 15 [
                          .split 10 [
                              .witness (mkRat 6 19) (mkRat 19 60) 1,
                              .split 8 [
                                  .witness (mkRat 11 40) (mkRat 21 76) 1,
                                  .split 18 [
                                      .split 12 [
                                          .witness (mkRat 9 80) (mkRat 43 380) 1,
                                          .split 16 [
                                              .witness (mkRat 13 34) (mkRat 23 60) 1,
                                              .split 6 [
                                                  .witness (mkRat 29 80) (mkRat 69 190) 1,
                                                  .split 13 [
                                                      .split 2 [
                                                          .witness (mkRat 7 40) (mkRat 67 380) 1,
                                                          .split 5 [
                                                              .split 14 [
                                                                  .witness (mkRat 147 340) (mkRat 13 30) 1,
                                                                  .split 4 [
                                                                      .witness (mkRat 6 65) (mkRat 13 140) 1,
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 1,
                                                                              .witness (mkRat 67 160) (mkRat 109 260) 1
                                                                            ],
                                                                          .witness (mkRat 143 720) (mkRat 1 5) 1
                                                                        ]
                                                                    ]
                                                                ],
                                                              .witness (mkRat 18 55) (mkRat 59 180) 1
                                                            ]
                                                        ],
                                                      .witness (mkRat 37 260) (mkRat 1 7) 1
                                                    ]
                                                ]
                                            ]
                                        ],
                                      .witness (mkRat 2 9) (mkRat 49 220) 1
                                    ]
                                ]
                            ],
                          .witness (mkRat 21 340) (mkRat 1 16) 1
                        ],
                      .witness (mkRat 37 100) (mkRat 63 170) 1
                    ],
                  .witness (mkRat 91 380) (mkRat 6 25) 1
                ],
              .witness (mkRat 1 60) (mkRat 3 170) 1
            ]
        ]
    ]

/-- `u19Base`, `2 → 4` (`j₀ = 0`), `Q₀ = 2081`: 75-node step tree. -/
def stepTree_u19_2_4_j0_2081 : TightCertTree 19 :=
  .split 17 [
      .split 0 [
          .split 1 [
              .split 3 [
                  .split 7 [
                      .split 15 [
                          .split 10 [
                              .split 8 [
                                  .split 18 [
                                      .split 6 [
                                          .split 13 [
                                              .split 14 [
                                                  .split 12 [
                                                      .split 16 [
                                                          .split 2 [
                                                              .split 5 [
                                                                  .split 4 [
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 0,
                                                                              .witness (mkRat 21 260) (mkRat 13 160) 1
                                                                            ],
                                                                          .witness (mkRat 71 720) (mkRat 1 10) 1
                                                                        ],
                                                                      .witness (mkRat 5 26) (mkRat 27 140) 1
                                                                    ],
                                                                  .witness (mkRat 31 180) (mkRat 19 110) 1
                                                                ],
                                                              .witness (mkRat 123 380) (mkRat 13 40) 1
                                                            ],
                                                          .witness (mkRat 7 60) (mkRat 2 17) 1
                                                        ],
                                                      .witness (mkRat 147 380) (mkRat 31 80) 1
                                                    ],
                                                  .witness (mkRat 1 15) (mkRat 23 340) 1
                                                ],
                                              .witness (mkRat 5 14) (mkRat 93 260) 1
                                            ],
                                          .witness (mkRat 13 95) (mkRat 11 80) 1
                                        ],
                                      .witness (mkRat 61 220) (mkRat 5 18) 1
                                    ],
                                  .witness (mkRat 17 76) (mkRat 9 40) 1
                                ],
                              .witness (mkRat 11 60) (mkRat 7 38) 1
                            ],
                          .witness (mkRat 21 340) (mkRat 1 16) 1
                        ],
                      .witness (mkRat 11 85) (mkRat 13 100) 1
                    ],
                  .witness (mkRat 91 380) (mkRat 6 25) 1
                ],
              .witness (mkRat 41 85) (mkRat 29 60) 1
            ],
          .witness (mkRat 1 40) (mkRat 1 38) 1
        ],
      .split 0 [
          .witness (mkRat 9 19) (mkRat 19 40) 1,
          .split 1 [
              .split 3 [
                  .split 7 [
                      .split 15 [
                          .split 10 [
                              .witness (mkRat 6 19) (mkRat 19 60) 1,
                              .split 8 [
                                  .witness (mkRat 11 40) (mkRat 21 76) 1,
                                  .split 18 [
                                      .split 12 [
                                          .witness (mkRat 9 80) (mkRat 43 380) 1,
                                          .split 16 [
                                              .witness (mkRat 13 34) (mkRat 23 60) 1,
                                              .split 6 [
                                                  .witness (mkRat 29 80) (mkRat 69 190) 1,
                                                  .split 13 [
                                                      .split 2 [
                                                          .witness (mkRat 7 40) (mkRat 67 380) 1,
                                                          .split 5 [
                                                              .split 14 [
                                                                  .witness (mkRat 147 340) (mkRat 13 30) 1,
                                                                  .split 4 [
                                                                      .witness (mkRat 6 65) (mkRat 13 140) 1,
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 1,
                                                                              .witness (mkRat 67 160) (mkRat 109 260) 1
                                                                            ],
                                                                          .witness (mkRat 143 720) (mkRat 1 5) 1
                                                                        ]
                                                                    ]
                                                                ],
                                                              .witness (mkRat 18 55) (mkRat 59 180) 1
                                                            ]
                                                        ],
                                                      .witness (mkRat 37 260) (mkRat 1 7) 1
                                                    ]
                                                ]
                                            ]
                                        ],
                                      .witness (mkRat 2 9) (mkRat 49 220) 1
                                    ]
                                ]
                            ],
                          .witness (mkRat 21 340) (mkRat 1 16) 1
                        ],
                      .witness (mkRat 37 100) (mkRat 63 170) 1
                    ],
                  .witness (mkRat 91 380) (mkRat 6 25) 1
                ],
              .witness (mkRat 1 60) (mkRat 3 170) 1
            ]
        ]
    ]

/-- `u19Base`, `2 → 4` (`j₀ = 1`), `Q₀ = 2081`: 95-node step tree. -/
def stepTree_u19_2_4_j1_2081 : TightCertTree 19 :=
  .split 10 [
      .split 8 [
          .split 18 [
              .split 17 [
                  .split 0 [
                      .split 1 [
                          .split 3 [
                              .split 6 [
                                  .split 13 [
                                      .split 12 [
                                          .split 16 [
                                              .split 2 [
                                                  .split 5 [
                                                      .split 7 [
                                                          .split 15 [
                                                              .split 14 [
                                                                  .split 4 [
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 0,
                                                                              .witness (mkRat 27 160) (mkRat 11 65) 3
                                                                            ],
                                                                          .witness (mkRat 7 144) (mkRat 1 20) 1
                                                                        ],
                                                                      .witness (mkRat 2 35) (mkRat 3 52) 3
                                                                    ],
                                                                  .witness (mkRat 31 170) (mkRat 11 60) 3
                                                                ],
                                                              .witness (mkRat 21 340) (mkRat 1 16) 1
                                                            ],
                                                          .witness (mkRat 3 25) (mkRat 41 340) 3
                                                        ],
                                                      .witness (mkRat 17 220) (mkRat 7 90) 3
                                                    ],
                                                  .witness (mkRat 7 95) (mkRat 3 40) 1
                                                ],
                                              .witness (mkRat 9 68) (mkRat 2 15) 3
                                            ],
                                          .witness (mkRat 13 95) (mkRat 11 80) 1
                                        ],
                                      .witness (mkRat 3 28) (mkRat 7 65) 1
                                    ],
                                  .witness (mkRat 9 80) (mkRat 43 380) 3
                                ],
                              .witness (mkRat 1 100) (mkRat 1 95) 1
                            ],
                          .witness (mkRat 79 340) (mkRat 7 30) 1
                        ],
                      .witness (mkRat 17 76) (mkRat 9 40) 3
                    ],
                  .split 0 [
                      .witness (mkRat 17 76) (mkRat 9 40) 1,
                      .split 1 [
                          .split 3 [
                              .split 9 [
                                  .witness (mkRat 143 720) (mkRat 1 5) 3,
                                  .split 7 [
                                      .witness (mkRat 5 76) (mkRat 1 15) 1,
                                      .witness (mkRat 3 25) (mkRat 41 340) 1
                                    ]
                                ],
                              .witness (mkRat 1 100) (mkRat 1 95) 1
                            ],
                          .witness (mkRat 79 340) (mkRat 7 30) 3
                        ]
                    ]
                ],
              .witness (mkRat 3 110) (mkRat 1 36) 1
            ],
          .witness (mkRat 1 40) (mkRat 1 38) 3
        ],
      .split 8 [
          .witness (mkRat 1 40) (mkRat 1 38) 1,
          .split 18 [
              .split 17 [
                  .split 0 [
                      .split 1 [
                          .split 3 [
                              .split 9 [
                                  .witness (mkRat 143 720) (mkRat 1 5) 1,
                                  .split 7 [
                                      .witness (mkRat 5 76) (mkRat 1 15) 3,
                                      .witness (mkRat 3 25) (mkRat 41 340) 3
                                    ]
                                ],
                              .witness (mkRat 1 100) (mkRat 1 95) 1
                            ],
                          .witness (mkRat 79 340) (mkRat 7 30) 1
                        ],
                      .witness (mkRat 17 76) (mkRat 9 40) 3
                    ],
                  .split 0 [
                      .witness (mkRat 17 76) (mkRat 9 40) 1,
                      .split 1 [
                          .split 3 [
                              .split 6 [
                                  .witness (mkRat 9 80) (mkRat 43 380) 1,
                                  .split 13 [
                                      .split 12 [
                                          .witness (mkRat 13 95) (mkRat 11 80) 3,
                                          .split 16 [
                                              .witness (mkRat 9 68) (mkRat 2 15) 1,
                                              .split 2 [
                                                  .witness (mkRat 7 95) (mkRat 3 40) 3,
                                                  .split 5 [
                                                      .split 7 [
                                                          .split 15 [
                                                              .split 14 [
                                                                  .witness (mkRat 31 170) (mkRat 11 60) 1,
                                                                  .split 4 [
                                                                      .witness (mkRat 2 35) (mkRat 3 52) 1,
                                                                      .split 9 [
                                                                          .split 11 [
                                                                              .diag 1,
                                                                              .witness (mkRat 27 160) (mkRat 11 65) 1
                                                                            ],
                                                                          .witness (mkRat 7 144) (mkRat 1 20) 3
                                                                        ]
                                                                    ]
                                                                ],
                                                              .witness (mkRat 21 340) (mkRat 1 16) 1
                                                            ],
                                                          .witness (mkRat 3 25) (mkRat 41 340) 1
                                                        ],
                                                      .witness (mkRat 17 220) (mkRat 7 90) 1
                                                    ]
                                                ]
                                            ]
                                        ],
                                      .witness (mkRat 3 28) (mkRat 7 65) 3
                                    ]
                                ],
                              .witness (mkRat 1 100) (mkRat 1 95) 1
                            ],
                          .witness (mkRat 79 340) (mkRat 7 30) 3
                        ]
                    ]
                ],
              .witness (mkRat 3 110) (mkRat 1 36) 3
            ]
        ]
    ]

theorem certTree_u19_d2_2081_valid :
    checkTightCertTreeBase 19 u19Base 2 2081 certTree_u19_d2_2081 = true := by
  decide

theorem stepTree_u19_2_4_j0_2081_valid :
    checkTightStepTreeBase 19 u19Base 2 2 0 2081 stepTree_u19_2_4_j0_2081 = true := by
  decide

theorem stepTree_u19_2_4_j1_2081_valid :
    checkTightStepTreeBase 19 u19Base 2 2 1 2081 stepTree_u19_2_4_j1_2081 = true := by
  decide

/-- Embedded 2-branch step-lift selector for `u19Base`, `2 → 4`, `Q₀ = 2081`. -/
def stepTrees_u19_2_4_2081 : Fin 2 → TightCertTree 19
  | ⟨0, _⟩ => stepTree_u19_2_4_j0_2081
  | ⟨1, _⟩ => stepTree_u19_2_4_j1_2081

theorem stepTrees_u19_2_4_2081_valid :
    ∀ j0 : Fin 2, checkTightStepTreeBase 19 u19Base 2 2 j0.1 2081 (stepTrees_u19_2_4_2081 j0) = true := by
  intro j0
  fin_cases j0
  · exact stepTree_u19_2_4_j0_2081_valid
  · exact stepTree_u19_2_4_j1_2081_valid

/-- Exact minimal-`Q₀` diagonal-lift theorem for `u19Base` (`K = 19, d = 2, Q₀ = 2081`). -/
theorem diagLift_u19_2_ge2081 {Q : ℕ} (hQ : 2081 ≤ Q) {m : Fin 19 → ℤ}
    (hm : WitnessFreeLiftBase 19 Q 2 u19Base m) : DiagLiftBase 19 2 u19Base m :=
  diagLiftBase_of_checkTightCertTreeBase (by decide : 2 ∣ 20) certTree_u19_d2_2081_valid hQ hm

/-- Exact minimal-`Q₀` diagonal-lift theorem for `u19Base` (`K = 19, d = 4, Q₀ = 2081`)
via the `2 → 4` step lift. -/
theorem diagLift_u19_4_ge2081 {Q : ℕ} (hQ : 2081 ≤ Q) {m : Fin 19 → ℤ}
    (hm : WitnessFreeLiftBase 19 Q 4 u19Base m) : DiagLiftBase 19 4 u19Base m :=
  diagLiftBase_mul_of_stepTreesBase (by decide) (by decide : 2 * 2 ∣ 20) (by decide) (by decide)
    certTree_u19_d2_2081_valid stepTrees_u19_2_4_2081 stepTrees_u19_2_4_2081_valid hQ hm

/-- Given an additional `d = 5` certificate for `u19Base` at `Q₀ ≥ 2081`, closes `HypTightHBase 19 Q u19Base`. -/
theorem hypTightH_u19_of_d5Tree {Q0 : ℕ} (hQ0 : 2081 ≤ Q0) {t5 : TightCertTree 19}
    (ht5 : checkTightCertTreeBase 19 u19Base 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightHBase 19 Q u19Base := by
  intro Q hQ p hp hp20 m hm
  rcases factor_eq_two_prime_powers_base Nat.prime_two (by decide : Nat.Prime 5) (by decide)
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 2 ^ 2 * 5 ^ 1 = 20) hp hp20 with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_u19_4_ge2081 (le_trans hQ0 hQ) hm
  · rw [hfac] at hm ⊢
    exact diagLiftBase_of_checkTightCertTreeBase (by decide : 5 ∣ 20) ht5 hQ hm

/-- Any primitive `u19Base`-tight lift modulo `Q` satisfying `HypTightHBase 19 Q u19Base` has `HasLR v`. -/
theorem hasLR_u19Lift_of_H {Q : ℕ} (hH : HypTightHBase 19 Q u19Base) {v : Fin 19 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLiftBase 19 Q u19Base (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_base_nat u19Base_pos u19Base_ndvd20 hH hgcd hlift

end LonelyRunner.CompositeTight
