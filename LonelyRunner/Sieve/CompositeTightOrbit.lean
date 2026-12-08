module

public import Mathlib
public import LonelyRunner.Sieve.Basic
public import LonelyRunner.Sieve.BaseDiv

@[expose] public section

/-!
# Composite-`K` Tight-Orbit Interval Model & Kernel Certificate Checkers (`CompositeTightOrbit`)

Formalizes the general tight-orbit interval-covering reduction and kernel-verifiable
certificate checkers for arbitrary `K` and arbitrary modulus `Q` (prime or composite `K + 1`,
with **no** coprimality assumption `Nat.Coprime Q (K + 1)`).

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), `lean/LRC17/LonelyRunner/Tight.lean` (Part 1) and
`lean/LRC17/LonelyRunner/CertCheckers.lean` (§1), bridged directly to this repository's
`LonelyRunner.HasLR`, `LonelyRunner.distToInt`, and `LonelyRunner.speedGcd`:

## Main Components

1. **General Tight-Orbit Interval Reduction (Silver `Tight.lean` Part 1):**
   * `liftVec`, `WitnessFreeLift`, `DiagLift`, `HypTightH`.
   * `witnessFreeLift_congr`, `witnessFreeLift_of_not_hasLR`, `witnessFreeLift_of_dvd`.
   * `floor_const_of_no_breakpoint`, `interval_model`: reduces `W(K, Q, d) ⊆ D(d)` for all
     `Q ≥ Q₀` to a finite rational interval check `(α, β, s)` independent of `Q`.
   * `tight_orbit_grid_of_H`, `tight_orbit_of_H`, `tight_lift_hasLR_of_H`: proves `HasLR v`
     for primitive tight lifts without requiring `gcd(Q, K + 1) = 1`.
   * Repository bridges `tight_lift_hasLR_of_H_nat`, `tight_residue_hasLR_of_H`,
     `tight_orbit_hasLR_of_H`, and `tight_residue_int_hasLR_of_H` directly using
     `LonelyRunner.speedGcd v = 1` and `LonelyRunner.HasLR v`.

2. **Kernel-Verifiable Certificate Checkers (`CertCheckers.lean` §1 + extensions):**
   * `TightModelCert` (`checkNonDiagRefuted`), `TightCertTree` (`checkTightCertTree`),
     prime-power step-lift trees (`checkTightStepTree`, lifting `d_prev ↦ d_prev * p`
     to bypass `3^17` blowup at `K = 17, d = 9`), and binary mask-partition trees
     (`TightMaskTree`, `checkTightMaskTree`).
   * General soundness theorems `hypTightH_of_cert`, `hypTightH_of_checkTightCertTree`,
     `diagLift_mul_of_coprime`, `diagLift_of_two_trees`, `hypTightH_of_two_trees`,
     and `hypTightH_of_primePowerTrees`.

3. **Composite-`K` Glue & Embedded Pure-Kernel Certificates:**
   * `hypTightH_5_of_trees`, `hypTightH_17_of_trees`, `hypTightH_19_of_trees`,
     `diagLift_19_10_of_trees`, `hypTightH_20_of_trees` (plus `HasLR` corollaries).
   * Embedded `by decide` certificates (zero `native_decide`, strictly
     `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.CompositeTight

open scoped BigOperators

/-! ### §0  Core `distToInt`, CRT, and Grid Monotonicity Helpers -/

/-- `w` is bad at grid time `T / N` in coordinate `i` when `distToInt (T * w i / N) < 1 / (K + 1)`. -/
def BadAt (K N : ℕ) (w : Fin K → ℤ) (T : ℤ) (i : Fin K) : Prop :=
  distToInt (((T * w i : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)

/-- Witness-free on the `1 / N` grid: every integer grid time `T` has a bad coordinate. -/
def WitnessFree (K N : ℕ) (w : Fin K → ℤ) : Prop :=
  ∀ T : ℤ, ∃ i : Fin K, BadAt K N w T i

/-- Primitive integer speed tuple: the only common divisor of all coordinates is `1`. -/
def IsPrimitive {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∀ n : ℕ, (∀ i : Fin K, n ∣ v i) → n = 1

theorem isPrimitive_iff_speedGcd_eq_one {K : ℕ} (v : Fin K → ℕ) :
    IsPrimitive v ↔ speedGcd v = 1 := by
  constructor
  · intro h
    exact h (speedGcd v) (speedGcd_dvd v)
  · intro h n hn
    have hd : n ∣ speedGcd v := Finset.dvd_gcd fun i _ => hn i
    rw [h] at hd
    exact Nat.dvd_one.mp hd

theorem isPrimitive_of_speedGcd_eq_one {K : ℕ} {v : Fin K → ℕ} (h : speedGcd v = 1) :
    IsPrimitive v :=
  (isPrimitive_iff_speedGcd_eq_one v).mpr h

/-- Tight lift modulo `Q`: `w i ≡ b * (ε i * (σ i + 1)) [ZMOD Q]` with `b` invertible mod `Q`
and `ε i ∈ {1, -1}`. -/
def IsTightLift (K Q : ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
    b * b' ≡ 1 [ZMOD (Q : ℤ)] ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, w i ≡ b * (ε i * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)]

/-- If `x = m + y` with `m : ℤ` and `δ ≤ y ≤ 1 - δ`, then `δ ≤ distToInt x`. -/
theorem le_distToInt_of_mem {δ : ℝ} (m : ℤ) {y : ℝ} (h1 : δ ≤ y) (h2 : y ≤ 1 - δ) :
    δ ≤ distToInt ((m : ℝ) + y) := by
  apply le_distToInt_of_mem_Icc m
  · linarith
  · linarith

/-- If `N > 0` does not divide `z : ℤ`, then `1 / N ≤ distToInt ((1 / N) * z)`. -/
theorem le_distToInt_div_of_not_dvd {N : ℕ} (hN : 0 < N) {z : ℤ} (hnd : ¬ (N : ℤ) ∣ z) :
    1 / (N : ℝ) ≤ distToInt (1 / (N : ℝ) * (z : ℝ)) := by
  have heq : 1 / (N : ℝ) * (z : ℝ) = (z : ℝ) / (N : ℝ) := by ring
  rw [heq]
  exact distToInt_int_div_ge hN hnd

theorem badAt_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) (T : ℤ) (i : Fin K) :
    BadAt K N w T i ↔ BadAt K N w' T i := by
  unfold BadAt
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk' : (w' i : ℝ) = (w i : ℝ) + (N : ℝ) * (k : ℝ) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at h1
    linarith
  have e : ((T * w' i : ℤ) : ℝ) / (N : ℝ) =
      ((T * w i : ℤ) : ℝ) / (N : ℝ) + ((T * k : ℤ) : ℝ) := by
    rw [div_add' _ _ _ hNr]
    congr 1
    push_cast
    rw [hk']
    ring
  rw [e, distToInt_add_intCast]

theorem witnessFree_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) :
    WitnessFree K N w ↔ WitnessFree K N w' := by
  unfold WitnessFree
  exact forall_congr' fun T => exists_congr fun i => badAt_congr hN h T i

/-- Witness-freeness is inherited by divisors of the grid size (for positive grids). -/
theorem witnessFree_of_dvd {K N₁ N₂ : ℕ} (hN₂ : 0 < N₂) (hdvd : N₁ ∣ N₂) {w : Fin K → ℤ}
    (h : WitnessFree K N₂ w) : WitnessFree K N₁ w := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp at hk; omega
    · exact hk'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  intro T
  obtain ⟨i, hi⟩ := h (T * (k : ℤ))
  refine ⟨i, ?_⟩
  unfold BadAt at hi ⊢
  have heq : ((T * (k : ℤ) * w i : ℤ) : ℝ) / (N₂ : ℝ) = ((T * w i : ℤ) : ℝ) / (N₁ : ℝ) := by
    rw [hk]
    push_cast
    rw [show (T : ℝ) * (k : ℝ) * (w i : ℝ) = ((T : ℝ) * (w i : ℝ)) * (k : ℝ) by ring]
    exact mul_div_mul_right _ _ hkR
  rw [heq] at hi
  exact hi

/-- Chinese Remainder Theorem over a `Finset ℕ` of pairwise coprime moduli. -/
private theorem crt_finset {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ → ℤ)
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

/-- If pairwise coprime integers `f a` (`a ∈ S`) all divide `z`, then their product divides `z`. -/
private theorem prod_dvd_of_pairwise_coprime {S : Finset ℕ} (f : ℕ → ℕ) (z : ℤ)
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

/-! ### §1  General Tight-Orbit Interval Reduction (Silver `Tight.lean` Part 1) -/

/-- The lifted vector `x(m)_i = (i + 1) + Q * m_i` (with 1-indexed coordinates `1, …, K`). -/
def liftVec (Q : ℕ) {K : ℕ} (m : Fin K → ℤ) : Fin K → ℤ :=
  fun i => ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i

/-- `W(K, Q, d)`: `m` is witness-free at level `d` over `Q`, meaning `liftVec Q m` is
witness-free on the `d * Q` grid. -/
def WitnessFreeLift (K Q d : ℕ) (m : Fin K → ℤ) : Prop :=
  WitnessFree K (d * Q) (liftVec Q m)

/-- `D(d)`: `m` is a diagonal lift mod `d`, i.e., `m_i ≡ j * (i + 1) [ZMOD d]` for some `j : ℤ`. -/
def DiagLift (K d : ℕ) (m : Fin K → ℤ) : Prop :=
  ∃ j : ℤ, ∀ i : Fin K, m i ≡ j * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)]

/-- `H(K, Q)`: for every prime `p ∣ K + 1`, with maximal prime power
`d = p ^ (K + 1).factorization p`, every witness-free lift at level `d` over `Q` is diagonal. -/
def HypTightH (K Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ K + 1 →
    ∀ m : Fin K → ℤ, WitnessFreeLift K Q (p ^ (K + 1).factorization p) m →
      DiagLift K (p ^ (K + 1).factorization p) m

/-- `WitnessFreeLift K Q d m` depends only on `m` mod `d`. -/
theorem witnessFreeLift_congr {K Q d : ℕ} (hd : 0 < d) (hQ : 0 < Q) {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    WitnessFreeLift K Q d m ↔ WitnessFreeLift K Q d m' := by
  apply witnessFree_congr (Nat.mul_pos hd hQ)
  intro i
  unfold liftVec
  have hm : (Q : ℤ) * m i ≡ (Q : ℤ) * m' i [ZMOD ((d * Q : ℕ) : ℤ)] := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast
    linear_combination (Q : ℤ) * hk
  exact (Int.ModEq.refl _).add hm

/-- **Lemma 0 (reduction to the `1 / (d * Q)` grid).** If `x = liftVec Q m` has no witness on the
`1 / ((K + 1) * Q)` grid, then `m ∈ W(K, Q, d)` for every divisor `d ∣ K + 1`. -/
theorem witnessFreeLift_of_not_hasLR {K Q d : ℕ} (hQ : 0 < Q) (hd : d ∣ K + 1)
    {x m : Fin K → ℤ} (hx : ∀ i, x i = liftVec Q m i)
    (hno : ¬ ∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) :
    WitnessFreeLift K Q d m := by
  have hWF : WitnessFree K ((K + 1) * Q) (liftVec Q m) := by
    intro T
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨T, fun i => ?_⟩
    have hi := not_lt.mp (hcon i)
    rw [hx i]
    have heq : (T : ℝ) / (((K + 1) * Q : ℕ) : ℝ) * (liftVec Q m i : ℝ) =
        ((T * liftVec Q m i : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact hi
  exact witnessFree_of_dvd (Nat.mul_pos (Nat.succ_pos K) hQ) (Nat.mul_dvd_mul_right hd Q) hWF

/-- **Lemma 0 (divisor monotonicity).** If `d' ∣ d` and `m ∈ W(K, Q, d)`, then
`m ∈ W(K, Q, d')`. -/
theorem witnessFreeLift_of_dvd {K Q d' d : ℕ} (hd : 0 < d) (hQ : 0 < Q) (hdvd : d' ∣ d)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    WitnessFreeLift K Q d' m :=
  witnessFree_of_dvd (Nat.mul_pos hd hQ) (Nat.mul_dvd_mul_right hdvd Q) hm

/-- If an open interval `(α, β)` contains no breakpoint `k / ((K + 1) * (i + 1))`, then
`⌊(K + 1) * τ * (i + 1)⌋` is constant on `(α, β)` and strictly below `(K + 1) * τ * (i + 1)`. -/
theorem floor_const_of_no_breakpoint {K : ℕ} {α β : ℝ} {τ₀ : ℝ}
    (hτ₀ : α < τ₀ ∧ τ₀ < β)
    (hnb : ∀ τ : ℝ, α < τ → τ < β → ∀ (i : Fin K) (k : ℤ),
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ≠ (k : ℝ)) :
    ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋ : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) <
        ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 := by
  intro τ hα hβ i
  set c : ℝ := ((K + 1 : ℕ) : ℝ) * (((i : ℕ) : ℝ) + 1)
  have hcpos : 0 < c := by positivity
  set A : ℤ := ⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋
  have hτ₀_lo : (A : ℝ) < c * τ₀ := by
    have hle : (A : ℝ) ≤ c * τ₀ := by
      have := Int.floor_le (((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1))
      linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
    have hne : c * τ₀ ≠ (A : ℝ) := by
      rw [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
      exact hnb τ₀ hτ₀.1 hτ₀.2 i A
    exact lt_of_le_of_ne hle hne.symm
  have hτ₀_hi : c * τ₀ < (A : ℝ) + 1 := by
    have := Int.lt_floor_add_one (((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1))
    linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
  have hmul : c * τ = ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) := by ring
  rw [← hmul]
  constructor
  · by_contra hle
    push Not at hle
    have hτ1 : α < (A : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; nlinarith
    have hτ2 : (A : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (((i : ℕ) : ℝ) + 1) = (A : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (((i : ℕ) : ℝ) + 1) = c * ((A : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb ((A : ℝ) / c) hτ1 hτ2 i A heq
  · by_contra hge
    push Not at hge
    have hτ1 : α < ((A + 1 : ℤ) : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; push_cast; nlinarith
    have hτ2 : ((A + 1 : ℤ) : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; push_cast; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (((i : ℕ) : ℝ) + 1) =
        ((A + 1 : ℤ) : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (((i : ℕ) : ℝ) + 1) =
        c * (((A + 1 : ℤ) : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb (((A + 1 : ℤ) : ℝ) / c) hτ1 hτ2 i (A + 1) heq

/-- **Theorem 2 (interval model).** Let `N = K + 1`, `d ∣ N`, `M = N / d`, `0 < Q₀ ≤ Q`, and
`m ∈ W(K, Q, d)`. If `(α, β)` has length `> 1 / Q₀` and `⌊N * τ * (i + 1)⌋ = A i` is constant
with no breakpoints on `(α, β)`, then for every `s : ℤ` there exists `i : Fin K` with
`(A i + s * M * m i) % N ∈ {0, N - 1}`. -/
theorem interval_model {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m)
    {α β : ℝ} (hlen : 1 / (Q0 : ℝ) < β - α)
    (A : Fin K → ℤ)
    (hA : ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) < (A i : ℝ) + 1)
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
  unfold BadAt liftVec at hi
  set N : ℕ := K + 1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hdM : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hdMR : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdM
  set x : ℝ := τ * (((i : ℕ) : ℝ) + 1) + ((s * m i : ℤ) : ℝ) / (d : ℝ)
  have hgrid : ((T * (((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i) : ℤ) : ℝ) / ((d * Q : ℕ) : ℝ) =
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
  have hNx : (N : ℝ) * x = (N : ℝ) * τ * (((i : ℕ) : ℝ) + 1) +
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

/-! ### §1b  Interval-Model Obstruction & `d(d - 1)` Symmetry Lemmas -/

/-- The interval-model obstruction predicate `B(K, Q₀, d)`: every breakpoint-free interval
`(α, β)` of length `> 1 / Q₀` with floor vector `A` and every shift `s : ℤ` has some coordinate
`i` with `(A i + s * ((K + 1) / d) * m i) % (K + 1) ∈ {0, K}`.
This is the exact finite box-covering obstruction induced by `interval_model`. -/
def IntervalModelBad (K Q0 d : ℕ) (m : Fin K → ℤ) : Prop :=
  ∀ (α β : ℝ) (A : Fin K → ℤ) (s : ℤ),
    1 / (Q0 : ℝ) < β - α →
    (∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) < (A i : ℝ) + 1) →
    ∃ i : Fin K,
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = 0 ∨
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) - 1

/-- Any `WitnessFreeLift K Q d m` with `Q ≥ Q₀ > 0` satisfies `IntervalModelBad K Q0 d m`. -/
theorem intervalModelBad_of_witnessFreeLift {K Q0 Q d : ℕ} (hd : d ∣ K + 1)
    (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    IntervalModelBad K Q0 d m :=
  fun _ _ A s hlen hA => interval_model hd hQ0 hQ hm hlen A hA s

/-- `IntervalModelBad K Q0 d m` depends only on `m` modulo `d`. -/
theorem intervalModelBad_congr {K Q0 d : ℕ} (hd : d ∣ K + 1) {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    IntervalModelBad K Q0 d m ↔ IntervalModelBad K Q0 d m' := by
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

private theorem intervalModelBad_diag_shift_imp {K Q0 d : ℕ} (hd : d ∣ K + 1)
    {m : Fin K → ℤ} (hm : IntervalModelBad K Q0 d m) (j : ℤ) :
    IntervalModelBad K Q0 d (fun i => m i + j * (((i : ℕ) : ℤ) + 1)) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdMR : (d : ℝ) * (((K + 1) / d : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  intro α β A s hlen hA
  set δ : ℝ := ((s * j : ℤ) : ℝ) / (d : ℝ)
  set A' : Fin K → ℤ := fun i =>
    A i + s * j * (((K + 1) / d : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)
  have hlen' : 1 / (Q0 : ℝ) < (β + δ) - (α + δ) := by linarith
  have hA' : ∀ τ' : ℝ, α + δ < τ' → τ' < β + δ → ∀ i : Fin K,
      (A' i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ' * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ' * (((i : ℕ) : ℝ) + 1) < (A' i : ℝ) + 1 := by
    intro τ' hα' hβ' i
    obtain ⟨hlo, hhi⟩ := hA (τ' - δ) (by linarith) (by linarith) i
    have hshift : ((K + 1 : ℕ) : ℝ) * τ' * (((i : ℕ) : ℝ) + 1) =
        ((K + 1 : ℕ) : ℝ) * (τ' - δ) * (((i : ℕ) : ℝ) + 1) +
        ((s * j * (((K + 1) / d : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) : ℤ) : ℝ) := by
      have hNδ : ((K + 1 : ℕ) : ℝ) * δ = (s : ℝ) * (j : ℝ) * (((K + 1) / d : ℕ) : ℝ) := by
        dsimp only [δ]
        rw [← hdMR, Int.cast_mul]
        field_simp
      have hcast : ((s * j * (((K + 1) / d : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) : ℤ) : ℝ) =
          (s : ℝ) * (j : ℝ) * (((K + 1) / d : ℕ) : ℝ) * (((i : ℕ) : ℝ) + 1) := by
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [hcast]
      linear_combination hNδ * (((i : ℕ) : ℝ) + 1)
    rw [hshift]
    have hA'i : (A' i : ℝ) = (A i : ℝ) +
        ((s * j * (((K + 1) / d : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) : ℤ) : ℝ) := by
      dsimp only [A']; rw [Int.cast_add]
    rw [hA'i]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := hm (α + δ) (β + δ) A' s hlen' hA'
  refine ⟨i, ?_⟩
  have heq : A' i + s * (((K + 1) / d : ℕ) : ℤ) * m i =
      A i + s * (((K + 1) / d : ℕ) : ℤ) * (m i + j * (((i : ℕ) : ℤ) + 1)) := by
    dsimp only [A']; ring
  rwa [heq] at hi

/-- **Symmetry Lemma 1 (diagonal shift on the interval model):** `m ↦ m + j · u` preserves
`IntervalModelBad K Q0 d` by mapping `Box(A, s)` on `(α, β)` to `Box(A', s)` on
`(α + s·j/d, β + s·j/d)` (`×d` reduction normalizing `m 0 = 0`). -/
theorem intervalModelBad_diag_shift {K Q0 d : ℕ} (hd : d ∣ K + 1)
    {m : Fin K → ℤ} (j : ℤ) :
    IntervalModelBad K Q0 d (fun i => m i + j * (((i : ℕ) : ℤ) + 1)) ↔
      IntervalModelBad K Q0 d m := by
  constructor
  · intro hm'
    have h := intervalModelBad_diag_shift_imp hd hm' (-j)
    convert h using 1
    funext i; ring
  · exact fun hm => intervalModelBad_diag_shift_imp hd hm j

/-- **Symmetry Lemma 1 (`WitnessFreeLift` diagonal shift):** if `m` is witness-free at level `d`
over `Q ≥ Q₀ > 0`, then `m + j · u` satisfies every interval-model box `(A, s)` of length
`> 1 / Q₀` (`τ ↦ τ + s·j/d`). -/
theorem witnessFreeLift_diag_shift {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) (j : ℤ) :
    IntervalModelBad K Q0 d (fun i => m i + j * (((i : ℕ) : ℤ) + 1)) :=
  (intervalModelBad_diag_shift hd j).mpr (intervalModelBad_of_witnessFreeLift hd hQ0 hQ hm)

/-- Diagonal shift `m ↦ m + j · u` preserves `DiagLift K d`. -/
theorem diagLift_diag_shift {K d : ℕ} {m : Fin K → ℤ} (j : ℤ) :
    DiagLift K d (fun i => m i + j * (((i : ℕ) : ℤ) + 1)) ↔ DiagLift K d m := by
  constructor
  · rintro ⟨j', hj'⟩
    refine ⟨j' - j, fun i => ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj' i)
    exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination hq⟩
  · rintro ⟨j', hj'⟩
    refine ⟨j' + j, fun i => ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj' i)
    exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination hq⟩

/-- Scaling `m ↦ c · m` maps `Box(A, s)` to `Box(A, s · c)` on `IntervalModelBad`. -/
theorem intervalModelBad_smul {K Q0 d : ℕ} {m : Fin K → ℤ}
    (hm : IntervalModelBad K Q0 d m) (c : ℤ) :
    IntervalModelBad K Q0 d (fun i => c * m i) := by
  intro α β A s hlen hA
  obtain ⟨i, hi⟩ := hm α β A (s * c) hlen hA
  refine ⟨i, ?_⟩
  have heq : A i + s * c * (((K + 1) / d : ℕ) : ℤ) * m i =
      A i + s * (((K + 1) / d : ℕ) : ℤ) * (c * m i) := by ring
  rwa [heq] at hi

/-- **Symmetry Lemma 2 (unit scaling on the interval model):** for `c ∈ (ℤ/dℤ)^×`
(`c * c' ≡ 1 [ZMOD d]`), `m ↦ c · m` preserves `IntervalModelBad K Q0 d` by mapping `Box(A, s)`
to `Box(A, s · c')` (`×(d - 1)` reduction for prime `d`, normalizing the first nonzero entry to `1`). -/
theorem intervalModelBad_unit_smul {K Q0 d : ℕ} (hd : d ∣ K + 1)
    {m : Fin K → ℤ} {c c' : ℤ} (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    IntervalModelBad K Q0 d (fun i => c * m i) ↔ IntervalModelBad K Q0 d m := by
  constructor
  · intro hcm
    have h1 := intervalModelBad_smul hcm c'
    refine (intervalModelBad_congr hd (fun i => ?_)).mp h1
    have hmul := hcc'.mul_right (m i)
    rw [one_mul] at hmul
    have heq : c' * (c * m i) = c * c' * m i := by ring
    rwa [heq]
  · exact fun hm => intervalModelBad_smul hm c

/-- **Symmetry Lemma 2 (`WitnessFreeLift` unit scaling):** if `m` is witness-free at level `d`
over `Q ≥ Q₀ > 0` and `c ∈ (ℤ/dℤ)^×`, then `c · m` satisfies every interval-model box `(A, s)`
of length `> 1 / Q₀`. -/
theorem witnessFreeLift_unit_smul {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) {c c' : ℤ}
    (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    IntervalModelBad K Q0 d (fun i => c * m i) :=
  (intervalModelBad_unit_smul hd hcc').mpr (intervalModelBad_of_witnessFreeLift hd hQ0 hQ hm)

/-- Unit scaling `m ↦ c · m` (`c * c' ≡ 1 [ZMOD d]`) preserves `DiagLift K d`. -/
theorem diagLift_unit_smul {K d : ℕ} {m : Fin K → ℤ} {c c' : ℤ}
    (hcc' : c * c' ≡ 1 [ZMOD (d : ℤ)]) :
    DiagLift K d (fun i => c * m i) ↔ DiagLift K d m := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨c' * j, fun i => ?_⟩
    have h1 : c' * (c * m i) ≡ c' * (j * (((i : ℕ) : ℤ) + 1)) [ZMOD (d : ℤ)] :=
      (hj i).mul_left c'
    have h2 : c' * (c * m i) ≡ m i [ZMOD (d : ℤ)] := by
      have hmul := hcc'.mul_right (m i)
      rw [one_mul] at hmul
      have heq : c' * (c * m i) = c * c' * m i := by ring
      rwa [heq]
    have h3 : c' * (j * (((i : ℕ) : ℤ) + 1)) = (c' * j) * (((i : ℕ) : ℤ) + 1) := by ring
    exact h2.symm.trans (h3 ▸ h1)
  · rintro ⟨j, hj⟩
    refine ⟨c * j, fun i => ?_⟩
    have h1 : c * m i ≡ c * (j * (((i : ℕ) : ℤ) + 1)) [ZMOD (d : ℤ)] := (hj i).mul_left c
    have h2 : c * (j * (((i : ℕ) : ℤ) + 1)) = (c * j) * (((i : ℕ) : ℤ) + 1) := by ring
    rwa [h2] at h1

/-- **Theorem 3 (grid version).** If `HypTightH K Q` holds and `x i ≡ i + 1 [ZMOD Q]`, then
either there is a witness `t = T / ((K + 1) * Q)` on the `1 / ((K + 1) * Q)` grid (or `t = 1/(K+1)`
if `Q = 0`), or there is a prime `p ∣ K + 1` with `¬ p ∣ Q` dividing every `x i`. -/
theorem tight_orbit_grid_of_H {K Q : ℕ} (hH : HypTightH K Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) :
    (∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) ∨
    (Q = 0 ∧ ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ distToInt ((1 / ((K : ℝ) + 1)) * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · right; left
    refine ⟨rfl, fun i => ?_⟩
    have hxi : x i = ((i : ℕ) : ℤ) + 1 := Int.modEq_zero_iff.mp (hx i)
    have hnd : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
      rw [hxi]
      intro hdvd
      have hdvd' : K + 1 ∣ (i : ℕ) + 1 := by exact_mod_cast hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd'
      omega
    have h1 := le_distToInt_div_of_not_dvd (Nat.succ_pos K) hnd
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hcast] at h1
  · by_cases hgood : ∃ T : ℤ, ∀ i : Fin K,
        1 / ((K : ℝ) + 1) ≤ distToInt (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))
    · exact Or.inl hgood
    · right; right
      have hm_ex : ∀ i : Fin K, ∃ mi : ℤ, x i = ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * mi := by
        intro i
        obtain ⟨mi, hmi⟩ := Int.modEq_iff_dvd.mp (hx i).symm
        exact ⟨mi, by linarith⟩
      choose m hm using hm_ex
      have hdiag : ∀ p ∈ (K + 1).primeFactors,
          DiagLift K (p ^ (K + 1).factorization p) m := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ K + 1 := Nat.dvd_of_mem_primeFactors hp
        have hd_dvd : p ^ (K + 1).factorization p ∣ K + 1 :=
          Nat.ordProj_dvd (K + 1) p
        have hWF : WitnessFreeLift K Q (p ^ (K + 1).factorization p) m :=
          witnessFreeLift_of_not_hasLR hQpos hd_dvd hm hgood
        exact hH p hp_prime hp_dvd m hWF
      choose j_p hj_p using hdiag
      have hcop : ((K + 1).primeFactors : Set ℕ).Pairwise
          (fun p q => Nat.Coprime (p ^ (K + 1).factorization p) (q ^ (K + 1).factorization q)) := by
        intro p hp q hq hpq
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
      obtain ⟨j, hj⟩ := crt_finset
        (fun p => p ^ (K + 1).factorization p)
        (fun p => if hp : p ∈ (K + 1).primeFactors then j_p p hp else 0)
        hcop
      have hprod : ∏ p ∈ (K + 1).primeFactors, p ^ (K + 1).factorization p = K + 1 := by
        rw [← Nat.support_factorization (K + 1)]
        exact Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero K)
      have hm_mod : ∀ i : Fin K, m i ≡ j * (((i : ℕ) : ℤ) + 1) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd, ← hprod]
        refine prod_dvd_of_pairwise_coprime (fun p => p ^ (K + 1).factorization p) _ hcop ?_
        intro p hp
        have h1 : m i ≡ j_p p hp * (((i : ℕ) : ℤ) + 1) [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] :=
          hj_p p hp i
        have h2 : j ≡ j_p p hp [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] := by
          have := hj p hp
          simpa [hp] using this
        exact Int.modEq_iff_dvd.mp ((h2.mul_right _).trans h1.symm)
      set c : ℤ := 1 + j * (Q : ℤ)
      have hxc : ∀ i : Fin K, x i ≡ c * (((i : ℕ) : ℤ) + 1) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        rw [hm i]
        have h1 := (hm_mod i).mul_left (Q : ℤ)
        have h2 := (Int.ModEq.refl (((i : ℕ) : ℤ) + 1)).add h1
        have heq : ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * (j * (((i : ℕ) : ℤ) + 1)) =
            c * (((i : ℕ) : ℤ) + 1) := by dsimp only [c]; ring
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
      have hdvd_ci₀ : ((K + 1 : ℕ) : ℤ) ∣ c * (((i₀ : ℕ) : ℤ) + 1) :=
        Int.modEq_zero_iff_dvd.mp ((hxc i₀).symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_i₀))
      have hnotcop : ¬ Nat.Coprime c.natAbs (K + 1) := by
        intro hcop_c
        have hiscop : IsCoprime ((K + 1 : ℕ) : ℤ) c := by
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_c
          rcases Int.natAbs_eq c with hc | hc
          · exact ⟨v, u, by rw [hc]; linear_combination huv⟩
          · have h2 : (c.natAbs : ℤ) = -c := by omega
            exact ⟨v, -u, by rw [h2] at huv; linear_combination huv⟩
        have hdvd1 : ((K + 1 : ℕ) : ℤ) ∣ ((i₀ : ℕ) : ℤ) + 1 :=
          hiscop.dvd_of_dvd_mul_left hdvd_ci₀
        have hdvd2 : K + 1 ∣ (i₀ : ℕ) + 1 := by exact_mod_cast hdvd1
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd2
        omega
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
      have hmod_p : x i ≡ c * (((i : ℕ) : ℤ) + 1) [ZMOD (p : ℤ)] :=
        Int.ModEq.of_dvd hp_NZ (hxc i)
      exact Int.modEq_zero_iff_dvd.mp
        (hmod_p.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_c _)))

/-- **Theorem 3 (the tight orbit, given `H(K, Q)`).** If `HypTightH K Q` holds and
`x i ≡ i + 1 [ZMOD Q]`, then either `x` has a real witness `t` with
`1 / (K + 1) ≤ distToInt (t * x i)` for all `i`, or there is a prime `p ∣ K + 1` with `¬ p ∣ Q`
dividing every `x i`. -/
theorem tight_orbit_of_H {K Q : ℕ} (hH : HypTightH K Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) :
    (∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ distToInt (t * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases tight_orbit_grid_of_H hH hx with ⟨T, hT⟩ | ⟨_, h0⟩ | hdiv
  · exact Or.inl ⟨(T : ℝ) / (((K + 1) * Q : ℕ) : ℝ), hT⟩
  · exact Or.inl ⟨1 / ((K : ℝ) + 1), h0⟩
  · exact Or.inr hdiv

/-- **Corollary 4 (units, signs, permutations; no coprimality of `Q` and `K + 1` needed).**
If `HypTightH K Q` holds, `v : Fin K → ℕ` is primitive, and
`IsTightLift K Q (fun i => (v i : ℤ))` holds, then `LonelyRunner.HasLR v` holds. -/
theorem tight_lift_hasLR_of_H {K Q : ℕ} (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hprim : IsPrimitive v) (hlift : IsTightLift K Q (fun i => (v i : ℤ))) :
    HasLR v := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  set S : Finset ℕ := (K + 1).primeFactors.filter (fun p => ¬ p ∣ Q)
  have hcopS : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hp' hq').mpr hpq
  obtain ⟨k, hk⟩ := crt_finset (fun p => p)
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
  have hxmod : ∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)] := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hxσ i]
    have h1 : c' * (v i : ℤ) ≡ b' * (v i : ℤ) [ZMOD (Q : ℤ)] := hc'Q.mul_right _
    have h2 : b' * (v i : ℤ) ≡ b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) [ZMOD (Q : ℤ)] :=
      (hw i).mul_left b'
    have h3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) ≡ ε i * (((σ i : ℕ) : ℤ) + 1) [ZMOD (Q : ℤ)] := by
      have h := hbb'.mul_right (ε i * (((σ i : ℕ) : ℤ) + 1))
      rw [one_mul] at h
      have he : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) =
          b * b' * (ε i * (((σ i : ℕ) : ℤ) + 1)) := by ring
      rwa [he]
    have h4 := ((h1.trans h2).trans h3).mul_left (ε i)
    rwa [hεsq] at h4
  rcases tight_orbit_of_H hH hxmod with ⟨t, ht⟩ | ⟨p, hp, hpN, _, hpx⟩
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

/-- Bridge to `LonelyRunner.speedGcd v = 1` and `LonelyRunner.HasLR v`. -/
theorem tight_lift_hasLR_of_H_nat {K Q : ℕ} (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift K Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H hH (isPrimitive_of_speedGcd_eq_one hgcd) hlift

/-- Bridge from integer-signed modular residues with `Nat.Coprime b Q` and `speedGcd v = 1`
to `HasLR v`. -/
theorem tight_residue_int_hasLR_of_H {K Q : ℕ} (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i : Fin K, (v i : ℤ) ≡ (b : ℤ) * (ε i * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)]) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hε, hmod⟩ := hres
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hbb' : (b : ℤ) * u ≡ 1 [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨w, by linear_combination -huw⟩
  exact tight_lift_hasLR_of_H_nat hH hgcd ⟨(b : ℤ), u, ε, σ, hbb', hε, hmod⟩

/-- Bridge from natural-number signed residues modulo `Q` (with `Nat.Coprime b Q` and
`speedGcd v = 1`) directly to `HasLR v`. -/
theorem tight_residue_hasLR_of_H {K Q : ℕ} (hQ : 0 < Q) (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → Bool) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧
      ∀ i : Fin K, v i % Q =
        if ε i then (Q - (b * ((σ i).val + 1)) % Q) % Q else (b * ((σ i).val + 1)) % Q) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hmod⟩ := hres
  refine tight_residue_int_hasLR_of_H hH hgcd
    ⟨b, fun i => if ε i then -1 else 1, σ, hcop, fun i => by cases ε i <;> simp, fun i => ?_⟩
  have hi := hmod i
  have hvi_mod : (v i : ℤ) ≡ ((v i % Q : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
    show (v i : ℤ) % (Q : ℤ) = ((v i % Q : ℕ) : ℤ) % (Q : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
  cases hεi : ε i
  · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (b : ℤ) * (1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)] := by
      rw [hi]
      show (((b * ((σ i).val + 1) % Q : ℕ) : ℤ)) % (Q : ℤ) =
        ((b : ℤ) * (1 * (((σ i : ℕ) : ℤ) + 1))) % (Q : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      simp
    exact hvi_mod.trans hcongr
  · simp only [hεi, ↓reduceIte] at hi ⊢
    set r : ℕ := (b * ((σ i).val + 1)) % Q
    have hrlt : r < Q := Nat.mod_lt _ hQ
    have hcongr : ((v i % Q : ℕ) : ℤ) ≡ (b : ℤ) * (-1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)] := by
      rw [hi]
      have h1 : (((Q - r) % Q : ℕ) : ℤ) ≡ ((Q - r : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        show (((Q - r) % Q : ℕ) : ℤ) % (Q : ℤ) = ((Q - r : ℕ) : ℤ) % (Q : ℤ)
        rw [Int.natCast_emod, Int.emod_emod]
      have h2 : ((Q - r : ℕ) : ℤ) ≡ -((b * ((σ i).val + 1) : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        have hsub : ((Q - r : ℕ) : ℤ) = (Q : ℤ) - (r : ℤ) := Int.ofNat_sub hrlt.le
        have hr_mod : (r : ℤ) ≡ ((b * ((σ i).val + 1) : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
          show ((b * ((σ i).val + 1) % Q : ℕ) : ℤ) % (Q : ℤ) =
            ((b * ((σ i).val + 1) : ℕ) : ℤ) % (Q : ℤ)
          rw [Int.natCast_emod, Int.emod_emod]
        have hneg := hr_mod.neg
        refine Int.ModEq.trans ?_ hneg
        refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
        rw [hsub]; ring
      have h3 : -((b * ((σ i).val + 1) : ℕ) : ℤ) = (b : ℤ) * (-1 * (((σ i : ℕ) : ℤ) + 1)) := by
        push_cast; ring
      exact (h1.trans h2).trans (h3 ▸ Int.ModEq.refl _)
    exact hvi_mod.trans hcongr

/-- Orbit-indexed variant matching `TightOrbitAssembly.inTightOrbitOf` (`v (σ i) % Q = ...`). -/
theorem tight_orbit_hasLR_of_H {K Q : ℕ} (hQ : 0 < Q) (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hgcd : speedGcd v = 1)
    (hres : ∃ (b : ℕ) (ε : Fin K → Bool) (σ : Equiv.Perm (Fin K)),
      Nat.Coprime b Q ∧
      ∀ i : Fin K, v (σ i) % Q =
        if ε i then (Q - (b * (i.val + 1)) % Q) % Q else (b * (i.val + 1)) % Q) :
    HasLR v := by
  obtain ⟨b, ε, σ, hcop, hmod⟩ := hres
  refine tight_residue_hasLR_of_H hQ hH hgcd ⟨b, fun i => ε (σ.symm i), σ.symm, hcop, fun i => ?_⟩
  simpa using hmod (σ.symm i)

/-! ### §2  First-Order Finite Quantifiers and Executable Checkers -/

/-- Check `p i = true` for all `i : Fin n` by structural recursion. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ && allFin n (fun i => p i.succ)

/-- Check `p i = true` for some `i : Fin n` by structural recursion. -/
def anyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ || anyFin n (fun i => p i.succ)

/-- Prepend `x` to `m : Fin K → α` by direct pattern matching on `Fin (K + 1)`. -/
def consVec {K : ℕ} {α : Type*} (x : α) (m : Fin K → α) : Fin (K + 1) → α
  | ⟨0, _⟩ => x
  | ⟨j + 1, hj⟩ => m ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Check `p m = true` for all `m : Fin K → Fin d` by structural recursion on `K`. -/
def allVec : (K d : ℕ) → ((Fin K → Fin d) → Bool) → Bool
  | 0, _, p => p Fin.elim0
  | K + 1, d, p => allFin d fun x => allVec K d fun m => p (consVec x m)

theorem allFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ ⟨_ | j, hj⟩
      · exact h0
      · exact hs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos n⟩, fun j => h j.succ⟩

theorem anyFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [anyFin, Bool.false_eq_true, false_iff]
    rintro ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨⟨0, Nat.succ_pos n⟩, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨⟨_ | j, hj⟩, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, h⟩

theorem allVec_eq_true (K d : ℕ) (p : (Fin K → Fin d) → Bool) :
    allVec K d p = true ↔ ∀ m : Fin K → Fin d, p m = true := by
  induction K with
  | zero =>
    simp only [allVec]
    constructor
    · intro h m
      have hm : m = Fin.elim0 := by funext i; exact i.elim0
      rwa [hm]
    · intro h; exact h Fin.elim0
  | succ K ih =>
    simp only [allVec, allFin_eq_true, ih]
    constructor
    · intro h m
      have hm : consVec (m ⟨0, Nat.succ_pos K⟩) (fun i => m i.succ) = m := by
        funext i; rcases i with ⟨_ | j, hj⟩ <;> rfl
      rw [← hm]
      exact h _ _
    · intro h x m
      exact h (consVec x m)

/-! ### Shared Integer-Arithmetic Interval Soundness Helper -/

/-- Integer cross-multiplication check for `1 / Q₀ < β - α` and `ci * β ≤ ⌊ci * α⌋ + 1`
implies the real hypotheses of `interval_model`. -/
private theorem interval_bounds_of_int_check {K Q0 : ℕ} {α β : ℚ}
    (hQ0 : 0 < Q0)
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ)) :
    (1 / (Q0 : ℝ) < (β : ℝ) - (α : ℝ)) ∧
    (∀ τ : ℝ, (α : ℝ) < τ → τ < (β : ℝ) → ∀ i : Fin K,
      ((((((K + 1) * (i.1 + 1) : ℕ) : ℤ) * α.num) / (α.den : ℤ) : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) <
        ((((((K + 1) * (i.1 + 1) : ℕ) : ℤ) * α.num) / (α.den : ℤ) : ℤ) : ℝ) + 1) := by
  have had_pos : (0 : ℤ) < (α.den : ℤ) := by exact_mod_cast α.den_pos
  have hbd_pos : (0 : ℤ) < (β.den : ℤ) := by exact_mod_cast β.den_pos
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
    set ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
    set Ai : ℤ := (ci * α.num) / (α.den : ℤ)
    have hci_pos : (0 : ℝ) < (ci : ℝ) := by dsimp only [ci]; positivity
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
    have hprod : ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) = (ci : ℝ) * τ := by
      dsimp only [ci]; push_cast; ring
    rw [hprod]
    exact ⟨lt_of_le_of_lt hlo_R (mul_lt_mul_of_pos_left hατ hci_pos),
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hτβ hci_pos) hhi_R⟩

/-- Integer-arithmetic box hit from `IntervalModelBad`: if `(α, β)` passes the length and
floor-constancy checks for `Q₀`, then any `m` satisfying `IntervalModelBad K Q0 d m` hits a bad
coordinate `(Ai + s * ((K + 1) / d) * m i) % (K + 1) ∈ {0, K}`. -/
theorem intervalModelBad_box_hit_of_int_check {K d Q0 : ℕ}
    (hQ0 : 0 < Q0) {m : Fin K → ℤ} (hm : IntervalModelBad K Q0 d m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ)) :
    ∃ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem = 0 ∨ rem = (K : ℤ) := by
  obtain ⟨hlenR, hAR⟩ := interval_bounds_of_int_check hQ0 hlen hhi
  let A : Fin K → ℤ := fun i => ((((K + 1) * (i.1 + 1) : ℕ) : ℤ) * α.num) / (α.den : ℤ)
  obtain ⟨i, hi⟩ := hm (α : ℝ) (β : ℝ) A (s : ℤ) hlenR hAR
  refine ⟨i, ?_⟩
  rcases hi with h0 | hK
  · exact Or.inl h0
  · right
    have hKeq : ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) := by push_cast; ring
    rwa [hKeq] at hK

/-- Refutation step from `IntervalModelBad K Q0 d m` + integer witness check. -/
theorem not_intervalModelBad_of_int_check {K d Q0 : ℕ}
    (hQ0 : 0 < Q0) {m : Fin K → ℤ} (hm : IntervalModelBad K Q0 d m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ))
    (hrem : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem ≠ 0 ∧ rem ≠ (K : ℤ)) :
    False := by
  obtain ⟨i, hi⟩ := intervalModelBad_box_hit_of_int_check hQ0 hm hlen hhi
  obtain ⟨hne0, hneK⟩ := hrem i
  rcases hi with h0 | hK
  · exact hne0 h0
  · exact hneK hK

/-- Common refutation step from `WitnessFreeLift K Q d m₀` + integer witness check. -/
private theorem not_witnessFreeLift_of_int_check {K d Q0 Q : ℕ} (hd : d ∣ K + 1)
    (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m)
    {α β : ℚ} {s : ℕ}
    (hlen : (α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ)))
    (hhi : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      ci * β.num ≤ ((ci * α.num) / (α.den : ℤ) + 1) * (β.den : ℤ))
    (hrem : ∀ i : Fin K,
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ)
      rem ≠ 0 ∧ rem ≠ (K : ℤ)) :
    False :=
  not_intervalModelBad_of_int_check hQ0 (intervalModelBad_of_witnessFreeLift hd hQ0 hQ hm)
    hlen hhi hrem

/-! ### Certificate Checker 1 (`TightModelCert` / `checkNonDiagRefuted`) -/

/-- Computable check that `m : Fin K → ℕ` is diagonal mod `d`:
`∃ j < d, ∀ i : Fin K, m i = (j * (i + 1)) % d`. -/
def isDiagMod (K d : ℕ) (m : Fin K → ℕ) : Bool :=
  anyFin d fun j =>
    allFin K fun i =>
      m i == (j.1 * (i.1 + 1)) % d

/-- Computable integer-cross-multiplied check that the open interval `(α, β)` and shift residue
`s` refute `WitnessFreeLift K Q d m` for all `Q ≥ Q₀` via `interval_model`. -/
def checkIntervalWitness (K d Q0 : ℕ) (m : Fin K → ℕ) (α β : ℚ) (s : ℕ) : Bool :=
  decide (0 < Q0) &&
  decide ((0 : ℤ) ≤ α.num) &&
  decide ((α.den : ℤ) * (β.den : ℤ) <
    (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ))) &&
  allFin K fun i =>
    let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
    let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
    decide (ci * β.num ≤ (Ai + 1) * (β.den : ℤ)) &&
      (let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (m i : ℤ)) % ((K + 1 : ℕ) : ℤ)
       (rem != 0) && (rem != (K : ℤ)))

/-- **Certificate Checker 1 (`TightModelCert`).**
Verifies that every `m : Fin K → Fin d` is either diagonal mod `d` or refuted for all `Q ≥ Q₀` by
`cert m = (α, β, s)`. -/
def checkNonDiagRefuted (K d Q0 : ℕ) (cert : (Fin K → Fin d) → ℚ × ℚ × ℕ) : Bool :=
  allVec K d fun m =>
    isDiagMod K d (fun i => (m i).1) ||
      let (α, β, s) := cert m
      checkIntervalWitness K d Q0 (fun i => (m i).1) α β s

theorem not_witnessFreeLift_of_checkIntervalWitness {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {m : Fin K → ℕ} {α β : ℚ} {s : ℕ}
    (hw : checkIntervalWitness K d Q0 m α β s = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) :
    ¬ WitnessFreeLift K Q d (fun i => (m i : ℤ)) := by
  unfold checkIntervalWitness at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, bne_iff_ne] at hw
  obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := hw
  intro hm
  exact not_witnessFreeLift_of_int_check hd hQ0 hQ hm hlen
    (fun i => (hall i).1) (fun i => (hall i).2)

private theorem diagLift_of_mod_diag {K d : ℕ} {m : Fin K → ℤ} {m₀ : Fin K → Fin d}
    (hm₀_mod : ∀ i : Fin K, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)])
    (j : ℕ) (hj : ∀ i : Fin K, (m₀ i).1 = (j * (i.1 + 1)) % d) :
    DiagLift K d m := by
  refine ⟨(j : ℤ), fun i => ?_⟩
  have hi : ((m₀ i).1 : ℤ) = (((j * (i.1 + 1)) % d : ℕ) : ℤ) := by
    exact_mod_cast hj i
  have hmod_j : (((j * (i.1 + 1)) % d : ℕ) : ℤ) ≡
      (j : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
    show (((j * (i.1 + 1)) % d : ℕ) : ℤ) % (d : ℤ) =
      ((j : ℤ) * (((i : ℕ) : ℤ) + 1)) % (d : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
    push_cast; rfl
  exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)

private def modFinVec {K d : ℕ} (hdpos : 0 < d) (m : Fin K → ℤ) : Fin K → Fin d :=
  fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩

private theorem modFinVec_modEq {K d : ℕ} (hdpos : 0 < d) (m : Fin K → ℤ) (i : Fin K) :
    (((modFinVec hdpos m i).1 : ℤ)) ≡ m i [ZMOD (d : ℤ)] := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
  show ((modFinVec hdpos m i).1 : ℤ) % (d : ℤ) = m i % (d : ℤ)
  simp only [modFinVec]
  rw [Int.toNat_of_nonneg h0, Int.emod_emod]

/-- Soundness of `checkNonDiagRefuted` for a single divisor `d ∣ K + 1`. -/
theorem diagLift_of_checkNonDiagRefuted {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {cert : (Fin K → Fin d) → ℚ × ℚ × ℕ}
    (hcert : checkNonDiagRefuted K d Q0 cert = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  let m₀ := modFinVec hdpos m
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)] := modFinVec_modEq hdpos m
  unfold checkNonDiagRefuted at hcert
  rw [allVec_eq_true] at hcert
  have hm₀_ok := hcert m₀
  rw [Bool.or_eq_true] at hm₀_ok
  rcases hm₀_ok with hdiag | hwit
  · unfold isDiagMod at hdiag
    simp only [anyFin_eq_true, allFin_eq_true, beq_iff_eq] at hdiag
    obtain ⟨j, hj⟩ := hdiag
    exact diagLift_of_mod_diag hm₀_mod j.1 hj
  · exfalso
    have hQ0 : 0 < Q0 := by
      unfold checkIntervalWitness at hwit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwit
      exact hwit.1.1.1
    have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
    have hm₀_wf : WitnessFreeLift K Q d (fun i => ((m₀ i).1 : ℤ)) :=
      (witnessFreeLift_congr hdpos hQpos hm₀_mod).mpr hm
    exact not_witnessFreeLift_of_checkIntervalWitness hd hwit hQ hm₀_wf

/-- Soundness of `TightModelCert` for arbitrary `K`: if every maximal prime-power divisor
`p ^ e ∣ K + 1` has a passing table `cert`, then `∀ Q ≥ Q₀, HypTightH K Q`. -/
theorem hypTightH_of_cert {K Q0 : ℕ}
    (hcerts : ∀ (p e : ℕ), p.Prime → 1 ≤ e → p ^ e ∣ K + 1 → ¬ p ^ (e + 1) ∣ K + 1 →
      ∃ cert : (Fin K → Fin (p ^ e)) → ℚ × ℚ × ℕ,
        checkNonDiagRefuted K (p ^ e) Q0 cert = true) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  set e := (K + 1).factorization p
  have he_pos : 1 ≤ e := by
    have hne0 : (K + 1).factorization p ≠ 0 := by
      intro h0
      have hmem : p ∈ (K + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.succ_ne_zero K⟩
      exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
    omega
  have hdvd : p ^ e ∣ K + 1 := Nat.ordProj_dvd (K + 1) p
  have hndvd : ¬ p ^ (e + 1) ∣ K + 1 :=
    Nat.pow_succ_factorization_not_dvd (Nat.succ_ne_zero K) hp
  obtain ⟨cert, hcert⟩ := hcerts p e hp he_pos hdvd hndvd
  exact diagLift_of_checkNonDiagRefuted hdvd hcert hQ hm

/-! ### Certificate Checker 2 (`TightCertTree`, Silver `CertCheckers.lean` §1) -/

/-- Coordinate decision tree over `m : Fin K → Fin d`, avoiding full `d^K` enumeration when
refutation witnesses `(α, β, s)` only depend on a few coordinates of `m`. -/
inductive TightCertTree (K : ℕ) where
  | diag (j : ℕ) : TightCertTree K
  | witness (α β : ℚ) (s : ℕ) : TightCertTree K
  | split (coord : Fin K) (branches : List (TightCertTree K)) : TightCertTree K

mutual
/-- Check a `TightCertTree K` under partial coordinate assignments `known : Fin K → Option ℕ`
(for `d = d_prev * p` with known prefix `j₀ * (i + 1) mod d_prev`; set `d_prev = 1, j₀ = 0`
for standard `TightCertTree` checking at divisor `d = p`). -/
def checkTightStepTreeAux (K d_prev p j0 Q0 : ℕ) (known : Fin K → Option ℕ) :
    TightCertTree K → Bool
  | .diag j =>
    decide (j < p) &&
    allFin K fun i => known i == some ((j * (i.1 + 1)) % p)
  | .witness α β s =>
    decide (0 < Q0) &&
    decide ((0 : ℤ) ≤ α.num) &&
    decide ((α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ))) &&
    allFin K fun i =>
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      let d := d_prev * p
      decide (ci * β.num ≤ (Ai + 1) * (β.den : ℤ)) &&
        match known i with
        | some ki =>
          let mi := (j0 * (i.1 + 1) + d_prev * ki) % d
          let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi : ℤ)) % ((K + 1 : ℕ) : ℤ)
          (rem != 0) && (rem != (K : ℤ))
        | none =>
          allFin p fun ki =>
            let mi := (j0 * (i.1 + 1) + d_prev * ki.1) % d
            let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi : ℤ)) % ((K + 1 : ℕ) : ℤ)
            (rem != 0) && (rem != (K : ℤ))
  | .split coord branches =>
    (branches.length == p) &&
    checkTightStepBranches K d_prev p j0 Q0 known coord 0 branches

/-- Check each branch `idx = 0, 1, …` of a `.split` node. -/
def checkTightStepBranches (K d_prev p j0 Q0 : ℕ) (known : Fin K → Option ℕ)
    (coord : Fin K) (idx : ℕ) : List (TightCertTree K) → Bool
  | [] => true
  | sub :: rest =>
    (match known coord with
     | some v => if v == idx then checkTightStepTreeAux K d_prev p j0 Q0 known sub else true
     | none =>
       checkTightStepTreeAux K d_prev p j0 Q0
         (fun i => if i = coord then some idx else known i) sub) &&
    checkTightStepBranches K d_prev p j0 Q0 known coord (idx + 1) rest
end

/-- Top-level prime-power step-lift checker (`d_prev ↦ d_prev * p` along diagonal branch `j₀`). -/
def checkTightStepTree (K d_prev p j0 Q0 : ℕ) (t : TightCertTree K) : Bool :=
  checkTightStepTreeAux K d_prev p j0 Q0 (fun _ => none) t

/-- Top-level decision-tree checker for `TightCertTree K` at divisor `d` (`d_prev = 1, j₀ = 0`). -/
def checkTightCertTree (K d Q0 : ℕ) (t : TightCertTree K) : Bool :=
  checkTightStepTree K 1 d 0 Q0 t

private theorem checkTightStepBranches_get {K d_prev p j0 Q0 : ℕ}
    {known : Fin K → Option ℕ} {coord : Fin K}
    {k₀ : Fin K → Fin p} (hk₀ : ∀ i, ∀ v, known i = some v → (k₀ i).1 = v)
    (idx : ℕ) (branches : List (TightCertTree K))
    (hbr : checkTightStepBranches K d_prev p j0 Q0 known coord idx branches = true)
    (k : ℕ) (hk : k < branches.length) (hval : (k₀ coord).1 = idx + k) :
    ∃ known' : Fin K → Option ℕ,
      (∀ i, ∀ v, known' i = some v → (k₀ i).1 = v) ∧
      checkTightStepTreeAux K d_prev p j0 Q0 known' (branches[k]'hk) = true := by
  induction branches generalizing idx k with
  | nil => simp at hk
  | cons sub rest ih =>
    unfold checkTightStepBranches at hbr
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

private theorem diagStep_of_checkTightStepTreeAux {K d_prev p j0 Q0 : ℕ}
    (hd : d_prev * p ∣ K + 1) {Q : ℕ} (hQ : Q0 ≤ Q) {k₀ : Fin K → Fin p}
    (hm₀_wf : 0 < Q0 → WitnessFreeLift K Q (d_prev * p)
      (fun i => (((j0 * (i.1 + 1) + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ))) :
    ∀ (t : TightCertTree K) (known : Fin K → Option ℕ),
      (∀ i, ∀ v, known i = some v → (k₀ i).1 = v) →
      checkTightStepTreeAux K d_prev p j0 Q0 known t = true →
      ∃ j₁ : Fin p, ∀ i : Fin K, (k₀ i).1 = (j₁.1 * (i.1 + 1)) % p
  | .diag j₁, known, hk₀, ht => by
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, beq_iff_eq] at ht
    exact ⟨⟨j₁, ht.1⟩, fun i => hk₀ i _ (ht.2 i)⟩
  | .witness α β s, known, hk₀, ht => by
    exfalso
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := ht
    refine not_witnessFreeLift_of_int_check hd hQ0 hQ (hm₀_wf hQ0) (s := s) hlen
      (fun i => (hall i).1) (fun i => ?_)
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
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hk : (k₀ coord).1 < branches.length := by rw [ht.1]; exact (k₀ coord).2
    obtain ⟨known', hk₀', hsub⟩ :=
      checkTightStepBranches_get hk₀ 0 branches ht.2 (k₀ coord).1 hk (by omega)
    exact diagStep_of_checkTightStepTreeAux hd hQ hm₀_wf (branches[(k₀ coord).1]'hk)
      known' hk₀' hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

/-- Soundness of `checkTightStepTree`: given `m i ≡ j₀ * (i + 1) [ZMOD d_prev]` and a passing
step tree `t`, `m` is diagonal modulo `d_prev * p`. -/
theorem diagLift_step_of_checkTightStepTree {K d_prev p j0 Q0 : ℕ}
    (hd : d_prev * p ∣ K + 1) (hd_prev : 0 < d_prev) (hp : 0 < p)
    {t : TightCertTree K} (ht : checkTightStepTree K d_prev p j0 Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q (d_prev * p) m)
    (hm_prev : ∀ i : Fin K, m i ≡ (j0 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d_prev : ℤ)]) :
    DiagLift K (d_prev * p) m := by
  have hdpos : 0 < d_prev * p := Nat.mul_pos hd_prev hp
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hdprevZ : (0 : ℤ) < (d_prev : ℤ) := by exact_mod_cast hd_prev
  have hk_ex : ∀ i : Fin K, ∃ ki : ℤ,
      m i = (j0 : ℤ) * (((i : ℕ) : ℤ) + 1) + (d_prev : ℤ) * ki := by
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
    (((j0 * (i.1 + 1) + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ)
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
    have hm₀_self : m₀ i ≡ (j0 : ℤ) * (((i : ℕ) : ℤ) + 1) + (d_prev : ℤ) * ((k₀ i).1 : ℤ)
        [ZMOD ((d_prev * p : ℕ) : ℤ)] := by
      show (((j0 * (i.1 + 1) + d_prev * (k₀ i).1) % (d_prev * p) : ℕ) : ℤ) % ((d_prev * p : ℕ) : ℤ) =
        ((j0 : ℤ) * (((i : ℕ) : ℤ) + 1) + (d_prev : ℤ) * ((k₀ i).1 : ℤ)) % ((d_prev * p : ℕ) : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    have hstep := (Int.ModEq.refl ((j0 : ℤ) * (((i : ℕ) : ℤ) + 1))).add hd_mod
    exact (hm₀_self.trans hstep).trans (hk i ▸ Int.ModEq.refl _)
  have hm₀_wf : 0 < Q0 → WitnessFreeLift K Q (d_prev * p) m₀ := fun hQ0 =>
    (witnessFreeLift_congr hdpos (lt_of_lt_of_le hQ0 hQ) hm₀_mod).mpr hm
  obtain ⟨j₁, hj₁⟩ := diagStep_of_checkTightStepTreeAux hd hQ hm₀_wf t (fun _ => none)
    (by intro _ _ h; simp at h) ht
  refine ⟨(j0 : ℤ) + (d_prev : ℤ) * (j₁.1 : ℤ), fun i => ?_⟩
  have hk0_eq : ((k₀ i).1 : ℤ) = k i % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hki_mod : ((k₀ i).1 : ℤ) ≡ k i [ZMOD (p : ℤ)] := by
    show ((k₀ i).1 : ℤ) % (p : ℤ) = k i % (p : ℤ)
    rw [hk0_eq, Int.emod_emod]
  have hj1_mod : ((k₀ i).1 : ℤ) ≡ (j₁.1 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (p : ℤ)] := by
    have h1 : ((k₀ i).1 : ℤ) = (((j₁.1 * (i.1 + 1)) % p : ℕ) : ℤ) := by
      exact_mod_cast hj₁ i
    rw [h1]
    show (((j₁.1 * (i.1 + 1)) % p : ℕ) : ℤ) % (p : ℤ) =
      ((j₁.1 : ℤ) * (((i : ℕ) : ℤ) + 1)) % (p : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
    push_cast; rfl
  have hk_j1 : k i ≡ (j₁.1 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (p : ℤ)] :=
    hki_mod.symm.trans hj1_mod
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_j1
  refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
  rw [hk i]
  push_cast
  linear_combination (d_prev : ℤ) * hq

/-- Soundness of `checkTightCertTree` for any divisor `d ∣ K + 1`. -/
theorem diagLift_of_checkTightCertTree {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {t : TightCertTree K} (ht : checkTightCertTree K d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hd' : 1 * d ∣ K + 1 := by simpa using hd
  have hm' : WitnessFreeLift K Q (1 * d) m := by simpa using hm
  have h1 : ∀ i : Fin K, m i ≡ (0 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (1 : ℤ)] := by
    intro i; simp [Int.ModEq]
  have res := diagLift_step_of_checkTightStepTree hd' Nat.one_pos hdpos ht hQ hm' h1
  simpa using res

private theorem pos_Q0_of_checkTightCertTree_aux {K d Q0 : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    {m₀ : Fin K → Fin d}
    (hndiag : ¬ ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * (i.1 + 1)) % d) :
    ∀ (t : TightCertTree K) (known : Fin K → Option ℕ),
      (∀ i, ∀ v, known i = some v → (m₀ i).1 = v) →
      checkTightStepTreeAux K 1 d 0 Q0 known t = true →
      0 < Q0
  | .diag j, known, hk₀, ht => by
    exfalso
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, beq_iff_eq] at ht
    exact hndiag ⟨⟨j, ht.1⟩, fun i => hk₀ i _ (ht.2 i)⟩
  | .witness _ _ _, _, _, ht => by
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1
  | .split coord branches, known, hk₀, ht => by
    unfold checkTightStepTreeAux at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hk : (m₀ coord).1 < branches.length := by rw [ht.1]; exact (m₀ coord).2
    obtain ⟨known', hk₀', hsub⟩ :=
      checkTightStepBranches_get hk₀ 0 branches ht.2 (m₀ coord).1 hk (by omega)
    exact pos_Q0_of_checkTightCertTree_aux hK hd hndiag (branches[(m₀ coord).1]'hk) known' hk₀' hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

private theorem pos_Q0_of_checkTightCertTree {K d Q0 : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    {t : TightCertTree K} (ht : checkTightCertTree K d Q0 t = true) : 0 < Q0 := by
  let m₀ : Fin K → Fin d := fun i =>
    if i.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  refine pos_Q0_of_checkTightCertTree_aux hK hd (m₀ := m₀) ?_ t (fun _ => none)
    (by intro _ _ h; simp at h) ht
  rintro ⟨j, hj⟩
  have h0 := hj ⟨0, by omega⟩
  have h1 := hj ⟨1, by omega⟩
  simp only [m₀, ↓reduceIte] at h0 h1
  norm_num at h1
  have h0' : (j.1 * 1) % d = 0 := h0.symm
  rw [mul_one] at h0'
  have hjd : d ∣ j.1 := Nat.dvd_of_mod_eq_zero h0'
  have hj2 : d ∣ j.1 * 2 := hjd.mul_right 2
  have hmod2 : (j.1 * 2) % d = 0 := Nat.mod_eq_zero_of_dvd hj2
  rw [hmod2] at h1
  omega

/-- Combine a base `d_prev` tree and `d_prev` step trees (`d_prev ↦ d_prev * p`) to prove
`DiagLift K (d_prev * p) m`. -/
theorem diagLift_mul_of_stepTrees {K d_prev p Q0 : ℕ} (hK : 2 ≤ K)
    (hd : d_prev * p ∣ K + 1) (hd_prev : 2 ≤ d_prev) (hp : 0 < p)
    {t_prev : TightCertTree K} (ht_prev : checkTightCertTree K d_prev Q0 t_prev = true)
    (t_step : Fin d_prev → TightCertTree K)
    (ht_step : ∀ j0 : Fin d_prev, checkTightStepTree K d_prev p j0.1 Q0 (t_step j0) = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q (d_prev * p) m) :
    DiagLift K (d_prev * p) m := by
  have hd_prev_pos : 0 < d_prev := by omega
  have hQ0 : 0 < Q0 := pos_Q0_of_checkTightCertTree hK hd_prev ht_prev
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdpos : 0 < d_prev * p := Nat.mul_pos hd_prev_pos hp
  have hd_prev_dvd : d_prev ∣ K + 1 := (dvd_mul_right d_prev p).trans hd
  have hm_prev_wf : WitnessFreeLift K Q d_prev m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_right d_prev p) hm
  obtain ⟨j, hj⟩ := diagLift_of_checkTightCertTree hd_prev_dvd ht_prev hQ hm_prev_wf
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
  have hm_prev : ∀ i : Fin K, m i ≡ (j0.1 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d_prev : ℤ)] :=
    fun i => (hj i).trans (hj0_mod.symm.mul_right _)
  exact diagLift_step_of_checkTightStepTree hd hd_prev_pos hp (ht_step j0) hQ hm hm_prev

/-! ### Certificate Checker 3 (`TightMaskTree` — Binary Bitmask Partition Trees) -/

/-- Binary mask-partition certificate tree over `m : Fin K → Fin d`, splitting coordinates by
bitmasks `mask : ℕ` (`m coord ∈ mask` vs `m coord ∉ mask`). Avoids `d^F` branching blowup. -/
inductive TightMaskTree (K : ℕ) where
  | diag (j : ℕ) : TightMaskTree K
  | witness (α β : ℚ) (s : ℕ) : TightMaskTree K
  | splitMask (coord : Fin K) (mask : ℕ) (inMask outMask : TightMaskTree K) : TightMaskTree K

/-- Check a `TightMaskTree K` under coordinatewise allowed-residue bitmasks `allowed : Fin K → ℕ`. -/
def checkTightMaskTreeAux (K d Q0 : ℕ) (allowed : Fin K → ℕ) : TightMaskTree K → Bool
  | .diag j =>
    decide (j < d) &&
    allFin K fun i => (allowed i == 0) || (allowed i == 1 <<< ((j * (i.1 + 1)) % d))
  | .witness α β s =>
    decide (0 < Q0) &&
    decide ((0 : ℤ) ≤ α.num) &&
    decide ((α.den : ℤ) * (β.den : ℤ) <
      (Q0 : ℤ) * (β.num * (α.den : ℤ) - α.num * (β.den : ℤ))) &&
    allFin K fun i =>
      let ci : ℤ := (((K + 1) * (i.1 + 1) : ℕ) : ℤ)
      let Ai : ℤ := (ci * α.num) / (α.den : ℤ)
      decide (ci * β.num ≤ (Ai + 1) * (β.den : ℤ)) &&
        allFin d fun mi =>
          !((allowed i).testBit mi.1) ||
          (let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi.1 : ℤ)) % ((K + 1 : ℕ) : ℤ)
           (rem != 0) && (rem != (K : ℤ)))
  | .splitMask coord mask inMask outMask =>
    let a := allowed coord
    checkTightMaskTreeAux K d Q0 (fun i => if i = coord then a &&& mask else allowed i) inMask &&
    checkTightMaskTreeAux K d Q0 (fun i => if i = coord then a ^^^ (a &&& mask) else allowed i) outMask

/-- Top-level checker for `TightMaskTree K` at divisor `d`, starting with all bits `< d` set. -/
def checkTightMaskTree (K d Q0 : ℕ) (t : TightMaskTree K) : Bool :=
  checkTightMaskTreeAux K d Q0 (fun _ => 2 ^ d - 1) t

private theorem diagLift_of_checkTightMaskTreeAux_intervalModel {K d Q0 : ℕ}
    {m₀ : Fin K → Fin d}
    (hm₀_bad : 0 < Q0 → IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ))) :
    ∀ (t : TightMaskTree K) (allowed : Fin K → ℕ),
      (∀ i : Fin K, (allowed i).testBit (m₀ i).1 = true) →
      checkTightMaskTreeAux K d Q0 allowed t = true →
      ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * (i.1 + 1)) % d
  | .diag j, allowed, hm, ht => by
    unfold checkTightMaskTreeAux at ht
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
    unfold checkTightMaskTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := ht
    refine not_intervalModelBad_of_int_check hQ0 (hm₀_bad hQ0) (s := s) hlen
      (fun i => (hall i).1) (fun i => ?_)
    have hall_mi := (hall i).2 (m₀ i)
    have hbit := hm i
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hall_mi
    rcases hall_mi with hf | hr
    · rw [hbit] at hf; cases hf
    · rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hr
      exact hr
  | .splitMask coord mask inMask outMask, allowed, hm, ht => by
    unfold checkTightMaskTreeAux at ht
    rw [Bool.and_eq_true] at ht
    by_cases hmask : mask.testBit (m₀ coord).1 = true
    · refine diagLift_of_checkTightMaskTreeAux_intervalModel hm₀_bad inMask
        (fun i => if i = coord then allowed coord &&& mask else allowed i) ?_ ht.1
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [↓reduceIte, Nat.testBit_and, hm i, hmask, Bool.and_self]
      · simp only [hic, ↓reduceIte, hm i]
    · have hfalse : mask.testBit (m₀ coord).1 = false := by
        cases h : mask.testBit (m₀ coord).1 <;> simp_all
      refine diagLift_of_checkTightMaskTreeAux_intervalModel hm₀_bad outMask
        (fun i => if i = coord then allowed coord ^^^ (allowed coord &&& mask) else allowed i)
        ?_ ht.2
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_and, hm i, hfalse,
          Bool.and_false, Bool.xor_false]
      · simp only [hic, ↓reduceIte, hm i]

/-- Soundness of `checkTightMaskTree` for any divisor `d ∣ K + 1`. -/
theorem diagLift_of_checkTightMaskTree {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {t : TightMaskTree K} (ht : checkTightMaskTree K d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  let m₀ := modFinVec hdpos m
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)] := modFinVec_modEq hdpos m
  have hm₀_bad : 0 < Q0 → IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ)) := fun hQ0 =>
    (intervalModelBad_congr hd hm₀_mod).mpr (intervalModelBad_of_witnessFreeLift hd hQ0 hQ hm)
  obtain ⟨j, hj⟩ := diagLift_of_checkTightMaskTreeAux_intervalModel hm₀_bad t (fun _ => 2 ^ d - 1)
    (fun i => by simp [Nat.testBit_two_pow_sub_one, (m₀ i).2]) ht
  exact diagLift_of_mod_diag hm₀_mod j.1 hj

/-! ### Symmetry-Reduced Normalization & Normalized Mask-Tree Checkers -/

/-- **Diagonal-shift normalization (`×d` reduction):** for any divisor `d ∣ K + 1` (prime or
composite) and `0 < K`, any non-diagonal `m ∈ W(K, Q, d)` with `0 < Q₀ ≤ Q` shifts to a
representative `m₀ : Fin K → Fin d` satisfying `IntervalModelBad K Q0 d`, `m₀ 0 = 0`, and
`∃ i, m₀ i ≠ 0`. -/
theorem exists_zero0_of_not_diagLift {K Q0 Q d : ℕ} (hK : 0 < K) (hd : d ∣ K + 1)
    (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q) {m : Fin K → ℤ}
    (hm : WitnessFreeLift K Q d m) (hnd : ¬ DiagLift K d m) :
    ∃ m₀ : Fin K → Fin d,
      IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ)) ∧
      (m₀ ⟨0, hK⟩).1 = 0 ∧
      ∃ i : Fin K, (m₀ i).1 ≠ 0 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  let j : ℤ := - m ⟨0, hK⟩
  let m₁ : Fin K → ℤ := fun i => m i + j * (((i : ℕ) : ℤ) + 1)
  have hm₁_bad : IntervalModelBad K Q0 d m₁ := witnessFreeLift_diag_shift hd hQ0 hQ hm j
  have hm₁_nd : ¬ DiagLift K d m₁ := fun h => hnd ((diagLift_diag_shift j).mp h)
  let m₀ : Fin K → Fin d := modFinVec hdpos m₁
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (d : ℤ)] := modFinVec_modEq hdpos m₁
  refine ⟨m₀, (intervalModelBad_congr hd hm₀_mod).mpr hm₁_bad, ?_, ?_⟩
  · have hm1_0 : m₁ ⟨0, hK⟩ = 0 := by dsimp only [m₁, j]; ring
    simp [m₀, modFinVec, hm1_0]
  · by_contra hall0
    push Not at hall0
    apply hm₁_nd
    refine ⟨0, fun i => ?_⟩
    have h0 : ((m₀ i).1 : ℤ) = 0 := by exact_mod_cast hall0 i
    have hi := (hm₀_mod i).symm
    rw [h0] at hi
    simpa using hi

/-- **Combined `d(d - 1)` normalization (for prime `d ∣ K + 1`):** any non-diagonal `m ∈ W(K, Q, d)`
with `0 < Q₀ ≤ Q` maps via diagonal shift (`×d`) and unit scaling (`×(d - 1)`) to a representative
`m₀ : Fin K → Fin d` and an index `r : Fin K` (`0 < r`) satisfying `IntervalModelBad K Q0 d`,
`m₀ i = 0` for all `i < r`, and `m₀ r = 1`. -/
theorem exists_normalized_of_not_diagLift {K Q0 Q d : ℕ} (hK : 0 < K) (hd_prime : d.Prime)
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q) {m : Fin K → ℤ}
    (hm : WitnessFreeLift K Q d m) (hnd : ¬ DiagLift K d m) :
    ∃ (m₀ : Fin K → Fin d) (r : Fin K),
      0 < r.1 ∧
      IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ)) ∧
      (∀ i : Fin K, i.1 < r.1 → (m₀ i).1 = 0) ∧
      (m₀ r).1 = 1 := by
  classical
  obtain ⟨m₁, hm₁_bad, hm₁_0, ⟨i_nz, hi_nz⟩⟩ :=
    exists_zero0_of_not_diagLift hK hd hQ0 hQ hm hnd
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
  have hm₂_bad : IntervalModelBad K Q0 d m₂ := intervalModelBad_smul hm₁_bad u
  let m₀ : Fin K → Fin d := modFinVec hd_prime.pos m₂
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₂ i [ZMOD (d : ℤ)] := modFinVec_modEq hd_prime.pos m₂
  refine ⟨m₀, r, hr_pos, (intervalModelBad_congr hd hm₀_mod).mpr hm₂_bad, ?_, ?_⟩
  · intro i hi
    have h0 : m₂ i = 0 := by simp [m₂, hr_min i hi]
    simp [m₀, modFinVec, h0]
  · have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_prime.pos
    have h1lt : (1 : ℤ) < (d : ℤ) := by exact_mod_cast hd_prime.one_lt
    have hmod1 : m₂ r % (d : ℤ) = 1 := by
      have h1 : m₂ r % (d : ℤ) = (1 : ℤ) % (d : ℤ) := hcu
      rw [h1, Int.emod_eq_of_lt (by omega) h1lt]
    simp [m₀, modFinVec, hmod1]

/-- `×d`-normalized `TightMaskTree` checker (`m₀ 0 = 0`, valid for prime or composite `d ∣ K + 1`). -/
def checkZero0MaskTree (K d Q0 : ℕ) (t : TightMaskTree K) : Bool :=
  checkTightMaskTreeAux K d Q0 (fun i => if i.1 == 0 then 1 else 2 ^ d - 1) t

/-- Soundness of `checkZero0MaskTree` (using diagonal-shift `×d` symmetry). -/
theorem diagLift_of_checkZero0MaskTree {K d Q0 : ℕ} (hK : 0 < K) (hd : d ∣ K + 1)
    (hQ0 : 0 < Q0) {t : TightMaskTree K} (ht : checkZero0MaskTree K d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  by_contra hnd
  obtain ⟨m₀, hm₀_bad, hm₀_0, ⟨i_nz, hi_nz⟩⟩ :=
    exists_zero0_of_not_diagLift hK hd hQ0 hQ hm hnd
  have hall : ∀ i : Fin K, (if i.1 == 0 then 1 else 2 ^ d - 1).testBit (m₀ i).1 = true := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, hK⟩ := Fin.ext h0
      subst hi0
      simp [hm₀_0]
    · simp [h0, Nat.testBit_two_pow_sub_one, (m₀ i).2]
  obtain ⟨j, hj⟩ := diagLift_of_checkTightMaskTreeAux_intervalModel (fun _ => hm₀_bad) t _ hall ht
  have hj0 : j.1 = 0 := by
    have h := hj ⟨0, hK⟩
    rw [hm₀_0] at h
    simp only [Nat.zero_add, mul_one, Nat.mod_eq_of_lt j.2] at h
    exact h.symm
  have hzero := hj i_nz
  rw [hj0, zero_mul, Nat.zero_mod] at hzero
  exact hi_nz hzero

/-- `d(d - 1)`-normalized `TightMaskTree` family checker for prime `d ∣ K + 1`:
branch `idx : Fin (K - 1)` covers `m₀ i = 0` for `i ≤ idx` and `m₀ (idx + 1) = 1`. -/
def checkNormMaskTrees (K d Q0 : ℕ) (ts : Fin (K - 1) → TightMaskTree K) : Bool :=
  allFin (K - 1) fun idx =>
    let r := idx.1 + 1
    checkTightMaskTreeAux K d Q0
      (fun i => if i.1 < r then 1 else if i.1 == r then 2 else 2 ^ d - 1) (ts idx)

/-- Soundness of `checkNormMaskTrees` (using the full `d(d - 1)` symmetry reduction). -/
theorem diagLift_of_checkNormMaskTrees {K d Q0 : ℕ} (hK : 0 < K) (hd_prime : d.Prime)
    (hd : d ∣ K + 1) (hQ0 : 0 < Q0) {ts : Fin (K - 1) → TightMaskTree K}
    (hts : checkNormMaskTrees K d Q0 ts = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  by_contra hnd
  obtain ⟨m₀, r, hr_pos, hm₀_bad, hm₀_lt, hm₀_r⟩ :=
    exists_normalized_of_not_diagLift hK hd_prime hd hQ0 hQ hm hnd
  let idx : Fin (K - 1) := ⟨r.1 - 1, by have := r.2; omega⟩
  have hidx_succ : idx.1 + 1 = r.1 := by dsimp only [idx]; omega
  unfold checkNormMaskTrees at hts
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
  obtain ⟨j, hj⟩ := diagLift_of_checkTightMaskTreeAux_intervalModel (fun _ => hm₀_bad)
    (ts idx) _ hall ht
  have hj0 : j.1 = 0 := by
    have h := hj ⟨0, hK⟩
    have hm0 : (m₀ ⟨0, hK⟩).1 = 0 := hm₀_lt ⟨0, hK⟩ hr_pos
    rw [hm0] at h
    simp only [Nat.zero_add, mul_one, Nat.mod_eq_of_lt j.2] at h
    exact h.symm
  have hr0 := hj r
  rw [hj0, zero_mul, Nat.zero_mod, hm₀_r] at hr0
  omega

/-! ### §3  General Prime-Power Combiners & Composite-`K` Glue Theorems -/

/-- Soundness of `checkTightCertTree` for arbitrary `K`: if every maximal prime-power divisor
`p ^ e ∣ K + 1` has a passing decision tree `t`, then `∀ Q ≥ Q₀, HypTightH K Q`. -/
theorem hypTightH_of_checkTightCertTree {K Q0 : ℕ}
    (htrees : ∀ (p e : ℕ), p.Prime → 1 ≤ e → p ^ e ∣ K + 1 → ¬ p ^ (e + 1) ∣ K + 1 →
      ∃ t : TightCertTree K, checkTightCertTree K (p ^ e) Q0 t = true) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  set e := (K + 1).factorization p
  have he_pos : 1 ≤ e := by
    have hne0 : (K + 1).factorization p ≠ 0 := by
      intro h0
      have hmem : p ∈ (K + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.succ_ne_zero K⟩
      exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
    omega
  have hdvd : p ^ e ∣ K + 1 := Nat.ordProj_dvd (K + 1) p
  have hndvd : ¬ p ^ (e + 1) ∣ K + 1 :=
    Nat.pow_succ_factorization_not_dvd (Nat.succ_ne_zero K) hp
  obtain ⟨t, ht⟩ := htrees p e hp he_pos hdvd hndvd
  exact diagLift_of_checkTightCertTree hdvd ht hQ hm

/-- CRT combiner for `DiagLift`: if `Nat.Coprime d₁ d₂`, diagonal lifts modulo `d₁` and `d₂`
combine into a diagonal lift modulo `d₁ * d₂`. -/
theorem diagLift_mul_of_coprime {K d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) {m : Fin K → ℤ}
    (h₁ : DiagLift K d₁ m) (h₂ : DiagLift K d₂ m) :
    DiagLift K (d₁ * d₂) m := by
  obtain ⟨j₁, hj₁⟩ := h₁
  obtain ⟨j₂, hj₂⟩ := h₂
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  refine ⟨j₁ * (v * (d₂ : ℤ)) + j₂ * (u * (d₁ : ℤ)), fun i => ?_⟩
  set j : ℤ := j₁ * (v * (d₂ : ℤ)) + j₂ * (u * (d₁ : ℤ))
  have hj_mod1 : j ≡ j₁ [ZMOD (d₁ : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(j₁ - j₂) * u, ?_⟩
    dsimp only [j]
    linear_combination -j₁ * huv
  have hj_mod2 : j ≡ j₂ [ZMOD (d₂ : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(j₂ - j₁) * v, ?_⟩
    dsimp only [j]
    linear_combination -j₂ * huv
  have hm1 : (d₁ : ℤ) ∣ m i - j * (((i : ℕ) : ℤ) + 1) :=
    Int.modEq_iff_dvd.mp ((hj_mod1.mul_right _).trans (hj₁ i).symm)
  have hm2 : (d₂ : ℤ) ∣ m i - j * (((i : ℕ) : ℤ) + 1) :=
    Int.modEq_iff_dvd.mp ((hj_mod2.mul_right _).trans (hj₂ i).symm)
  have hiscop : IsCoprime (d₁ : ℤ) (d₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hprod : ((d₁ * d₂ : ℕ) : ℤ) ∣ m i - j * (((i : ℕ) : ℤ) + 1) := by
    rw [Nat.cast_mul]
    exact hiscop.mul_dvd hm1 hm2
  exact (Int.modEq_iff_dvd.mpr hprod).symm

/-- Combine two coprime divisor trees (`d₁`, `d₂` with `d₁ * d₂ ∣ K + 1`) into `DiagLift K (d₁ * d₂)`
(e.g. `(2, 5)` for `K = 19, N = 20` giving `DiagLift 19 10`). -/
theorem diagLift_of_two_trees {K d₁ d₂ Q0 : ℕ} (hQ0 : 0 < Q0)
    (hcop : Nat.Coprime d₁ d₂) (hd : d₁ * d₂ ∣ K + 1)
    {t₁ t₂ : TightCertTree K}
    (ht₁ : checkTightCertTree K d₁ Q0 t₁ = true)
    (ht₂ : checkTightCertTree K d₂ Q0 t₂ = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q (d₁ * d₂) m) :
    DiagLift K (d₁ * d₂) m := by
  have hd₁ : d₁ ∣ K + 1 := (dvd_mul_right d₁ d₂).trans hd
  have hd₂ : d₂ ∣ K + 1 := (dvd_mul_left d₂ d₁).trans hd
  have hdpos : 0 < d₁ * d₂ := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hm₁ : WitnessFreeLift K Q d₁ m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_right d₁ d₂) hm
  have hm₂ : WitnessFreeLift K Q d₂ m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_left d₂ d₁) hm
  exact diagLift_mul_of_coprime hcop
    (diagLift_of_checkTightCertTree hd₁ ht₁ hQ hm₁)
    (diagLift_of_checkTightCertTree hd₂ ht₂ hQ hm₂)

/-- Mask-tree analogue of `diagLift_of_two_trees`. -/
theorem diagLift_of_two_maskTrees {K d₁ d₂ Q0 : ℕ} (hQ0 : 0 < Q0)
    (hcop : Nat.Coprime d₁ d₂) (hd : d₁ * d₂ ∣ K + 1)
    {t₁ t₂ : TightMaskTree K}
    (ht₁ : checkTightMaskTree K d₁ Q0 t₁ = true)
    (ht₂ : checkTightMaskTree K d₂ Q0 t₂ = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q (d₁ * d₂) m) :
    DiagLift K (d₁ * d₂) m := by
  have hd₁ : d₁ ∣ K + 1 := (dvd_mul_right d₁ d₂).trans hd
  have hd₂ : d₂ ∣ K + 1 := (dvd_mul_left d₂ d₁).trans hd
  have hdpos : 0 < d₁ * d₂ := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hm₁ : WitnessFreeLift K Q d₁ m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_right d₁ d₂) hm
  have hm₂ : WitnessFreeLift K Q d₂ m :=
    witnessFreeLift_of_dvd hdpos hQpos (dvd_mul_left d₂ d₁) hm
  exact diagLift_mul_of_coprime hcop
    (diagLift_of_checkTightMaskTree hd₁ ht₁ hQ hm₁)
    (diagLift_of_checkTightMaskTree hd₂ ht₂ hQ hm₂)

/-- Helper: if `p₁ ≠ p₂` are primes and `p₁ ^ e₁ * p₂ ^ e₂ = N`, then the maximal prime-power
factor of any prime `p ∣ N` is either `p₁ ^ e₁` or `p₂ ^ e₂`. -/
private theorem factor_eq_two_prime_powers {N p₁ e₁ p₂ e₂ p : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (_he₁ : 1 ≤ e₁) (_he₂ : 1 ≤ e₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = N) (hp : p.Prime) (hpdvd : p ∣ N) :
    (p = p₁ ∧ N.factorization p = e₁) ∨ (p = p₂ ∧ N.factorization p = e₂) := by
  have hN0 : N ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero)
  have hp_mul : p ∣ p₁ ^ e₁ * p₂ ^ e₂ := hprod ▸ hpdvd
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hpp₁ : p = p₁ := (hp₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hpp₁
    left
    refine ⟨rfl, ?_⟩
    have hcop : Nat.Coprime (p ^ e₁) (p₂ ^ e₂) :=
      ((Nat.coprime_primes hp hp₂).mpr hne).pow _ _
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

/-- General two-prime-power combiner for `HypTightH`: if `K + 1 = p₁ ^ e₁ * p₂ ^ e₂` (`p₁ ≠ p₂`
primes, `1 ≤ e₁, e₂`), two passing `TightCertTree` certificates for `p₁ ^ e₁` and `p₂ ^ e₂`
close `HypTightH K Q` for all `Q ≥ Q₀`. -/
theorem hypTightH_of_two_trees {K p₁ e₁ p₂ e₂ Q0 : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = K + 1)
    {t₁ t₂ : TightCertTree K}
    (ht₁ : checkTightCertTree K (p₁ ^ e₁) Q0 t₁ = true)
    (ht₂ : checkTightCertTree K (p₂ ^ e₂) Q0 t₂ = true) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  have hd₁ : p₁ ^ e₁ ∣ K + 1 := ⟨p₂ ^ e₂, hprod.symm⟩
  have hd₂ : p₂ ^ e₂ ∣ K + 1 := ⟨p₁ ^ e₁, by rw [← hprod, mul_comm]⟩
  rcases factor_eq_two_prime_powers hp₁ hp₂ hne he₁ he₂ hprod hp hp_dvd with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightCertTree hd₁ ht₁ hQ hm
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightCertTree hd₂ ht₂ hQ hm

/-- General two-prime-power combiner using `TightMaskTree` certificates. -/
theorem hypTightH_of_two_maskTrees {K p₁ e₁ p₂ e₂ Q0 : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hprod : p₁ ^ e₁ * p₂ ^ e₂ = K + 1)
    {t₁ t₂ : TightMaskTree K}
    (ht₁ : checkTightMaskTree K (p₁ ^ e₁) Q0 t₁ = true)
    (ht₂ : checkTightMaskTree K (p₂ ^ e₂) Q0 t₂ = true) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  have hd₁ : p₁ ^ e₁ ∣ K + 1 := ⟨p₂ ^ e₂, hprod.symm⟩
  have hd₂ : p₂ ^ e₂ ∣ K + 1 := ⟨p₁ ^ e₁, by rw [← hprod, mul_comm]⟩
  rcases factor_eq_two_prime_powers hp₁ hp₂ hne he₁ he₂ hprod hp hp_dvd with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightMaskTree hd₁ ht₁ hQ hm
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightMaskTree hd₂ ht₂ hQ hm

/-- General prime-power tree-list combiner for arbitrary `K` (2, 3, or more prime factors):
given a list of `(d, tree)` pairs all passing `checkTightCertTree` and covering every maximal
prime power `p ^ (K + 1).factorization p` dividing `K + 1`, `HypTightH K Q` holds for all `Q ≥ Q₀`. -/
theorem hypTightH_of_primePowerTrees {K Q0 : ℕ}
    (trees : List (ℕ × TightCertTree K))
    (hvalid : ∀ entry ∈ trees, entry.1 ∣ K + 1 ∧ checkTightCertTree K entry.1 Q0 entry.2 = true)
    (hcover : ∀ p : ℕ, p.Prime → p ∣ K + 1 →
      ∃ t : TightCertTree K, (p ^ (K + 1).factorization p, t) ∈ trees) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  obtain ⟨t, ht_mem⟩ := hcover p hp hp_dvd
  obtain ⟨hd, ht⟩ := hvalid (p ^ (K + 1).factorization p, t) ht_mem
  exact diagLift_of_checkTightCertTree hd ht hQ hm

/-! ### Explicit Composite-`K` Glue Theorems (`k = 6, 18, 20, 21`) -/

/-- `k = 6` (`K = 5`, `K + 1 = 6 = 2 · 3`): `d = 2` and `d = 3` trees close `HypTightH 5 Q`
for all `Q ≥ Q₀`. -/
theorem hypTightH_5_of_trees {Q0 : ℕ} {t2 t3 : TightCertTree 5}
    (ht2 : checkTightCertTree 5 2 Q0 t2 = true)
    (ht3 : checkTightCertTree 5 3 Q0 t3 = true) :
    ∀ Q ≥ Q0, HypTightH 5 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 1) Nat.prime_two Nat.prime_three (by decide)
    (by decide) (by decide) (by decide) ht2 ht3

/-- `k = 6` (`K = 5`, `K + 1 = 6 = 2 · 3`) mixing a `TightCertTree` for `d = 2` and a
`TightMaskTree` for `d = 3`. -/
theorem hypTightH_5_of_cert_and_mask {Q0 : ℕ} {t2 : TightCertTree 5} {t3 : TightMaskTree 5}
    (ht2 : checkTightCertTree 5 2 Q0 t2 = true)
    (ht3 : checkTightMaskTree 5 3 Q0 t3 = true) :
    ∀ Q ≥ Q0, HypTightH 5 Q := by
  intro Q hQ p hp hp6 m hm
  rcases factor_eq_two_prime_powers Nat.prime_two Nat.prime_three (by decide)
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) (by decide : 2 ^ 1 * 3 ^ 1 = 6) hp hp6 with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightCertTree (by decide : 2 ∣ 6) ht2 hQ hm
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightMaskTree (by decide : 3 ∣ 6) ht3 hQ hm

/-- `k = 18` (`K = 17`, `K + 1 = 18 = 2 · 3²`): `d = 2` and `d = 9` trees close `HypTightH 17 Q`
for all `Q ≥ Q₀`. -/
theorem hypTightH_17_of_trees {Q0 : ℕ} {t2 t9 : TightCertTree 17}
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht9 : checkTightCertTree 17 9 Q0 t9 = true) :
    ∀ Q ≥ Q0, HypTightH 17 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 2) Nat.prime_two Nat.prime_three (by decide)
    (by decide) (by decide) (by decide) ht2 ht9

/-- `k = 18` (`K = 17`, `K + 1 = 18 = 2 · 3²`) using `d = 2`, `d = 3`, and the `3 → 9`
prime-power step trees (`3` branches of size `~800` instead of `3^17` leaves). -/
theorem hypTightH_17_of_stepTrees {Q0 : ℕ}
    {t2 t3 : TightCertTree 17} (t9step : Fin 3 → TightCertTree 17)
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht3 : checkTightCertTree 17 3 Q0 t3 = true)
    (ht9 : ∀ j0 : Fin 3, checkTightStepTree 17 3 3 j0.1 Q0 (t9step j0) = true) :
    ∀ Q ≥ Q0, HypTightH 17 Q := by
  intro Q hQ p hp hp18 m hm
  rcases factor_eq_two_prime_powers Nat.prime_two Nat.prime_three (by decide)
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 ^ 1 * 3 ^ 2 = 18) hp hp18 with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightCertTree (by decide : 2 ∣ 18) ht2 hQ hm
  · rw [hfac] at hm ⊢
    exact diagLift_mul_of_stepTrees (by decide) (by decide : 3 * 3 ∣ 18)
      (by decide) (by decide) ht3 t9step ht9 hQ hm

/-- `k = 20` (`K = 19`, `K + 1 = 20 = 2² · 5`): `d = 4` and `d = 5` trees close `HypTightH 19 Q`
for all `Q ≥ Q₀`. -/
theorem hypTightH_19_of_trees {Q0 : ℕ} {t4 t5 : TightCertTree 19}
    (ht4 : checkTightCertTree 19 4 Q0 t4 = true)
    (ht5 : checkTightCertTree 19 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 19 Q :=
  hypTightH_of_two_trees (e₁ := 2) (e₂ := 1) Nat.prime_two (by decide : Nat.Prime 5) (by decide)
    (by decide) (by decide) (by decide) ht4 ht5

/-- `k = 20` (`K = 19`, `K + 1 = 20 = 2² · 5`) using `d = 2`, `2 → 4` step trees, and `d = 5`. -/
theorem hypTightH_19_of_stepTrees {Q0 : ℕ}
    {t2 t5 : TightCertTree 19} (t4step : Fin 2 → TightCertTree 19)
    (ht2 : checkTightCertTree 19 2 Q0 t2 = true)
    (ht4 : ∀ j0 : Fin 2, checkTightStepTree 19 2 2 j0.1 Q0 (t4step j0) = true)
    (ht5 : checkTightCertTree 19 5 Q0 t5 = true) :
    ∀ Q ≥ Q0, HypTightH 19 Q := by
  intro Q hQ p hp hp20 m hm
  rcases factor_eq_two_prime_powers Nat.prime_two (by decide : Nat.Prime 5) (by decide)
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 2 ^ 2 * 5 ^ 1 = 20) hp hp20 with
    ⟨rfl, hfac⟩ | ⟨rfl, hfac⟩
  · rw [hfac] at hm ⊢
    exact diagLift_mul_of_stepTrees (by decide) (by decide : 2 * 2 ∣ 20)
      (by decide) (by decide) ht2 t4step ht4 hQ hm
  · rw [hfac] at hm ⊢
    exact diagLift_of_checkTightCertTree (by decide : 5 ∣ 20) ht5 hQ hm

/-- `k = 20` (`K = 19`, `N = 20`): `(2, 5)` factor combiner proving `DiagLift 19 10 m`
for every `WitnessFreeLift 19 Q 10 m` when `Q ≥ Q₀`. -/
theorem diagLift_19_10_of_trees {Q0 : ℕ} (hQ0 : 0 < Q0) {t2 t5 : TightCertTree 19}
    (ht2 : checkTightCertTree 19 2 Q0 t2 = true)
    (ht5 : checkTightCertTree 19 5 Q0 t5 = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin 19 → ℤ} (hm : WitnessFreeLift 19 Q 10 m) :
    DiagLift 19 10 m :=
  diagLift_of_two_trees hQ0 (by decide : Nat.Coprime 2 5) (by decide : 2 * 5 ∣ 20) ht2 ht5 hQ hm

/-- `k = 21` (`K = 20`, `K + 1 = 21 = 3 · 7`): `d = 3` and `d = 7` trees close `HypTightH 20 Q`
for all `Q ≥ Q₀`. -/
theorem hypTightH_20_of_trees {Q0 : ℕ} {t3 t7 : TightCertTree 20}
    (ht3 : checkTightCertTree 20 3 Q0 t3 = true)
    (ht7 : checkTightCertTree 20 7 Q0 t7 = true) :
    ∀ Q ≥ Q0, HypTightH 20 Q :=
  hypTightH_of_two_trees (e₁ := 1) (e₂ := 1) Nat.prime_three (by decide : Nat.Prime 7) (by decide)
    (by decide) (by decide) (by decide) ht3 ht7

/-! ### Direct `HasLR` Corollaries for `k = 6, 18, 20, 21` -/

theorem hasLR_tightLift5_of_trees {Q0 Q : ℕ} {t2 t3 : TightCertTree 5}
    (ht2 : checkTightCertTree 5 2 Q0 t2 = true)
    (ht3 : checkTightCertTree 5 3 Q0 t3 = true)
    (hQ : Q0 ≤ Q) {v : Fin 5 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 5 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_5_of_trees ht2 ht3 Q hQ) hgcd hlift

theorem hasLR_tightLift17_of_trees {Q0 Q : ℕ} {t2 t9 : TightCertTree 17}
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht9 : checkTightCertTree 17 9 Q0 t9 = true)
    (hQ : Q0 ≤ Q) {v : Fin 17 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 17 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_17_of_trees ht2 ht9 Q hQ) hgcd hlift

theorem hasLR_tightLift19_of_trees {Q0 Q : ℕ} {t4 t5 : TightCertTree 19}
    (ht4 : checkTightCertTree 19 4 Q0 t4 = true)
    (ht5 : checkTightCertTree 19 5 Q0 t5 = true)
    (hQ : Q0 ≤ Q) {v : Fin 19 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 19 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_19_of_trees ht4 ht5 Q hQ) hgcd hlift

theorem hasLR_tightLift20_of_trees {Q0 Q : ℕ} {t3 t7 : TightCertTree 20}
    (ht3 : checkTightCertTree 20 3 Q0 t3 = true)
    (ht7 : checkTightCertTree 20 7 Q0 t7 = true)
    (hQ : Q0 ≤ Q) {v : Fin 20 → ℕ} (hgcd : speedGcd v = 1)
    (hlift : IsTightLift 20 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_20_of_trees ht3 ht7 Q hQ) hgcd hlift

/-! ### §4  Embedded Pure-Kernel `by decide` Certificates (Zero `native_decide`) -/

/-- `K = 5, d = 2, Q₀ = 91`: 17-node `TightCertTree` closing `DiagLift 5 2`. -/
def certTree_K5_d2 : TightCertTree 5 :=
  .split 1 [
      .split 3 [
          .split 0 [
              .split 2 [
                  .split 4 [
                      .diag 0,
                      .witness (mkRat 1 6) (mkRat 1 5) 1
                    ],
                  .witness (mkRat 1 3) (mkRat 11 30) 1
                ],
              .split 2 [
                  .witness (mkRat 2 15) (mkRat 1 6) 1,
                  .split 4 [
                      .witness (mkRat 3 10) (mkRat 1 3) 1,
                      .diag 1
                    ]
                ]
            ],
          .witness (mkRat 7 30) (mkRat 1 4) 1
        ],
      .split 0 [
          .witness (mkRat 13 30) (mkRat 4 9) 1,
          .witness (mkRat 1 18) (mkRat 1 15) 1
        ]
    ]

/-- `K = 5, d = 3, Q₀ = 73`: 91-node `TightMaskTree` closing `DiagLift 5 3`. -/
def maskTree_K5_d3 : TightMaskTree 5 :=
  .splitMask 0 6
    (.splitMask 1 6
      (.splitMask 2 6
        (.splitMask 3 6
          (.splitMask 4 6
            (.witness (mkRat 0 1) (mkRat 1 30) 1)
            (.splitMask 3 2
              (.witness (mkRat 1 24) (mkRat 1 18) 1)
              (.witness (mkRat 1 24) (mkRat 1 18) 2)))
          (.splitMask 4 3
            (.witness (mkRat 1 24) (mkRat 1 18) 1)
            (.witness (mkRat 1 24) (mkRat 1 18) 2)))
        (.splitMask 3 3
          (.splitMask 4 3
            (.witness (mkRat 1 15) (mkRat 1 12) 1)
            (.splitMask 3 1
              (.witness (mkRat 1 15) (mkRat 1 12) 2)
              (.splitMask 0 4
                (.witness (mkRat 7 15) (mkRat 1 2) 2)
                (.splitMask 1 2
                  (.witness (mkRat 1 9) (mkRat 1 8) 1)
                  (.diag 1)))))
          (.splitMask 4 5
            (.witness (mkRat 1 15) (mkRat 1 12) 2)
            (.splitMask 0 2
              (.witness (mkRat 7 15) (mkRat 1 2) 1)
              (.splitMask 1 4
                (.witness (mkRat 1 9) (mkRat 1 8) 2)
                (.diag 2))))))
      (.splitMask 2 3
        (.splitMask 3 5
          (.splitMask 4 5
            (.witness (mkRat 2 15) (mkRat 1 6) 1)
            (.splitMask 3 1
              (.witness (mkRat 1 12) (mkRat 1 10) 1)
              (.splitMask 0 2
                (.witness (mkRat 2 5) (mkRat 5 12) 1)
                (.witness (mkRat 5 24) (mkRat 2 9) 2))))
          (.splitMask 4 3
            (.witness (mkRat 1 12) (mkRat 1 10) 1)
            (.witness (mkRat 1 9) (mkRat 1 8) 1)))
        (.splitMask 3 3
          (.splitMask 4 3
            (.witness (mkRat 2 15) (mkRat 1 6) 2)
            (.splitMask 0 2
              (.witness (mkRat 3 10) (mkRat 1 3) 1)
              (.witness (mkRat 2 5) (mkRat 5 12) 2)))
          (.splitMask 4 5
            (.witness (mkRat 1 12) (mkRat 1 10) 2)
            (.witness (mkRat 1 9) (mkRat 1 8) 2)))))
    (.splitMask 1 3
      (.splitMask 2 5
        (.splitMask 3 5
          (.splitMask 4 6
            (.witness (mkRat 1 6) (mkRat 1 5) 1)
            (.splitMask 2 4
              (.witness (mkRat 3 10) (mkRat 1 3) 2)
              (.splitMask 3 4
                (.witness (mkRat 7 30) (mkRat 1 4) 1)
                (.splitMask 1 2
                  (.witness (mkRat 4 9) (mkRat 11 24) 1)
                  (.diag 0)))))
          (.splitMask 4 3
            (.witness (mkRat 7 30) (mkRat 1 4) 1)
            (.witness (mkRat 2 5) (mkRat 5 12) 2)))
        (.splitMask 3 5
          (.splitMask 4 3
            (.witness (mkRat 3 10) (mkRat 1 3) 2)
            (.splitMask 3 4
              (.witness (mkRat 1 4) (mkRat 4 15) 2)
              (.witness (mkRat 3 8) (mkRat 7 18) 2)))
          (.splitMask 4 5
            (.witness (mkRat 1 4) (mkRat 4 15) 2)
            (.witness (mkRat 3 8) (mkRat 7 18) 2))))
      (.splitMask 2 3
        (.splitMask 3 3
          (.splitMask 4 6
            (.witness (mkRat 1 6) (mkRat 1 5) 2)
            (.splitMask 2 2
              (.witness (mkRat 3 10) (mkRat 1 3) 1)
              (.witness (mkRat 4 9) (mkRat 11 24) 2)))
          (.splitMask 4 3
            (.witness (mkRat 7 15) (mkRat 1 2) 1)
            (.witness (mkRat 7 30) (mkRat 1 4) 2)))
        (.splitMask 3 3
          (.splitMask 4 5
            (.witness (mkRat 3 10) (mkRat 1 3) 1)
            (.witness (mkRat 5 12) (mkRat 13 30) 2))
          (.splitMask 4 5
            (.witness (mkRat 7 15) (mkRat 1 2) 2)
            (.witness (mkRat 1 4) (mkRat 4 15) 1)))))

theorem certTree_K5_d2_valid : checkTightCertTree 5 2 91 certTree_K5_d2 = true := by
  decide

theorem maskTree_K5_d3_valid : checkTightMaskTree 5 3 91 maskTree_K5_d3 = true := by
  decide

/-- Full unconditional composite `k = 6` (`K = 5, N = 6`) tight-orbit theorem:
`HypTightH 5 Q` holds for all `Q ≥ 91` (pure kernel `by decide`, zero `native_decide`). -/
theorem hypTightH_5_ge91 : ∀ Q ≥ 91, HypTightH 5 Q :=
  hypTightH_5_of_cert_and_mask certTree_K5_d2_valid maskTree_K5_d3_valid

/-- Smoke theorem for `k = 6` (`N = 6`): any primitive tight lift modulo `Q ≥ 91`
(coprime to `6` or not) satisfies `HasLR v`. -/
theorem hasLR_tightLift5_ge91 {Q : ℕ} (hQ : 91 ≤ Q) {v : Fin 5 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 5 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_5_ge91 Q hQ) hgcd hlift


/-- `K = 5, d = 2, Q₀ = 91`: 32-entry table certificate exercising `TightModelCert` /
`checkNonDiagRefuted` via pure kernel `by decide`. -/
def tableCert_K5_d2 : (Fin 5 → Fin 2) → ℚ × ℚ × ℕ := fun m =>
  match (m 1).1, (m 3).1, (m 0).1, (m 2).1, (m 4).1 with
  | 0, 0, 0, 0, 1 => (mkRat 1 6, mkRat 1 5, 1)
  | 0, 0, 0, 1, _ => (mkRat 1 3, mkRat 11 30, 1)
  | 0, 0, 1, 0, _ => (mkRat 2 15, mkRat 1 6, 1)
  | 0, 0, 1, 1, 0 => (mkRat 3 10, mkRat 1 3, 1)
  | 0, 1, _, _, _ => (mkRat 7 30, mkRat 1 4, 1)
  | 1, _, 0, _, _ => (mkRat 13 30, mkRat 4 9, 1)
  | 1, _, 1, _, _ => (mkRat 1 18, mkRat 1 15, 1)
  | _, _, _, _, _ => (0, 0, 0)

theorem tableCert_K5_d2_valid : checkNonDiagRefuted 5 2 91 tableCert_K5_d2 = true := by
  decide

-- OK verified=True nodes=364 (visited=364) in 0.002s
def certTree_K5_d3 : TightCertTree 5 :=
.split 0 [
    .split 1 [
        .split 2 [
            .split 3 [
                .split 4 [
                    .diag 0,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 30) (mkRat 1 4) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 30) (mkRat 1 4) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 7 30) (mkRat 1 4) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 7 30) (mkRat 1 4) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 4 9) (mkRat 11 24) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 5 12) (mkRat 13 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 1 4) (mkRat 4 15) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 4) (mkRat 4 15) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 7 30) (mkRat 1 4) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 4 9) (mkRat 11 24) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 30) (mkRat 1 4) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 5 12) (mkRat 13 30) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 4) (mkRat 4 15) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 1 4) (mkRat 4 15) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ]
              ]
          ]
      ],
    .split 1 [
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 9) (mkRat 1 8) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 12) (mkRat 1 10) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 12) (mkRat 1 10) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 2 5) (mkRat 5 12) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 1 12) (mkRat 1 10) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 1 9) (mkRat 1 8) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 30) (mkRat 1 4) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 15) (mkRat 1 12) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .diag 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 1 15) (mkRat 1 12) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ]
          ]
      ],
    .split 1 [
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 9) (mkRat 1 8) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 1 12) (mkRat 1 10) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 12) (mkRat 1 10) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 5) (mkRat 5 12) 2
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 12) (mkRat 1 10) 2
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .diag 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 1
                  ],
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 1 15) (mkRat 1 12) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 3 10) (mkRat 1 3) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ]
          ],
        .split 2 [
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 1 9) (mkRat 1 8) 2,
                    .witness (mkRat 7 15) (mkRat 1 2) 2
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 1 6) (mkRat 1 5) 2,
                    .witness (mkRat 1 6) (mkRat 1 5) 2
                  ],
                .split 4 [
                    .witness (mkRat 1 15) (mkRat 1 12) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 30) (mkRat 1 4) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ],
            .split 3 [
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 1 15) (mkRat 1 12) 2
                  ],
                .split 4 [
                    .witness (mkRat 2 15) (mkRat 1 6) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ],
                .split 4 [
                    .witness (mkRat 7 15) (mkRat 1 2) 2,
                    .witness (mkRat 0 1) (mkRat 1 30) 1,
                    .witness (mkRat 0 1) (mkRat 1 30) 1
                  ]
              ]
          ]
      ]
  ]

-- OK verified=True nodes=117 (visited=117) in 0.010s
def certTree_K17_d2_1621 : TightCertTree 17 :=
.split 5 [
    .split 11 [
        .split 1 [
            .split 3 [
                .split 7 [
                    .split 15 [
                        .split 13 [
                            .split 16 [
                                .split 8 [
                                    .split 10 [
                                        .split 6 [
                                            .split 12 [
                                                .split 4 [
                                                    .split 0 [
                                                        .split 14 [
                                                            .split 9 [
                                                                .split 2 [
                                                                    .diag 0,
                                                                    .witness (mkRat 25 72) (mkRat 47 135) 1
                                                                  ],
                                                                .witness (mkRat 35 117) (mkRat 3 10) 1
                                                              ],
                                                            .witness (mkRat 31 234) (mkRat 2 15) 1
                                                          ],
                                                        .witness (mkRat 1 36) (mkRat 1 34) 1
                                                      ],
                                                    .witness (mkRat 7 18) (mkRat 20 51) 1
                                                  ],
                                                .witness (mkRat 59 153) (mkRat 7 18) 1
                                              ],
                                            .witness (mkRat 5 18) (mkRat 43 153) 1
                                          ],
                                        .witness (mkRat 14 51) (mkRat 5 18) 1
                                      ],
                                    .witness (mkRat 15 34) (mkRat 4 9) 1
                                  ],
                                .split 8 [
                                    .witness (mkRat 1 18) (mkRat 1 17) 1,
                                    .split 4 [
                                        .witness (mkRat 11 102) (mkRat 1 9) 1,
                                        .split 12 [
                                            .witness (mkRat 1 9) (mkRat 35 306) 1,
                                            .split 6 [
                                                .witness (mkRat 67 306) (mkRat 2 9) 1,
                                                .split 10 [
                                                    .witness (mkRat 2 9) (mkRat 23 102) 1,
                                                    .split 0 [
                                                        .witness (mkRat 8 17) (mkRat 17 36) 1,
                                                        .split 14 [
                                                            .witness (mkRat 11 30) (mkRat 43 117) 1,
                                                            .split 9 [
                                                                .split 2 [
                                                                    .witness (mkRat 41 270) (mkRat 11 72) 1,
                                                                    .diag 1
                                                                  ],
                                                                .witness (mkRat 1 5) (mkRat 47 234) 1
                                                              ]
                                                          ]
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ],
                            .split 6 [
                                .witness (mkRat 7 99) (mkRat 1 14) 1,
                                .witness (mkRat 3 7) (mkRat 85 198) 1
                              ]
                          ],
                        .witness (mkRat 37 198) (mkRat 3 16) 1
                      ],
                    .witness (mkRat 37 288) (mkRat 7 54) 1
                  ],
                .witness (mkRat 23 96) (mkRat 13 54) 1
              ],
            .split 0 [
                .witness (mkRat 49 102) (mkRat 13 27) 1,
                .witness (mkRat 1 54) (mkRat 1 51) 1
              ]
          ],
        .witness (mkRat 25 306) (mkRat 1 12) 1
      ],
    .split 1 [
        .split 3 [
            .split 13 [
                .split 15 [
                    .split 8 [
                        .split 10 [
                            .split 6 [
                                .split 12 [
                                    .split 4 [
                                        .split 14 [
                                            .split 7 [
                                                .split 16 [
                                                    .split 0 [
                                                        .split 9 [
                                                            .split 2 [
                                                                .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                                .witness (mkRat 25 72) (mkRat 47 135) 1
                                                              ],
                                                            .witness (mkRat 35 117) (mkRat 3 10) 1
                                                          ],
                                                        .witness (mkRat 1 36) (mkRat 1 34) 1
                                                      ],
                                                    .witness (mkRat 1 18) (mkRat 1 17) 1
                                                  ],
                                                .witness (mkRat 113 306) (mkRat 10 27) 1
                                              ],
                                            .witness (mkRat 31 234) (mkRat 2 15) 1
                                          ],
                                        .witness (mkRat 7 18) (mkRat 20 51) 1
                                      ],
                                    .witness (mkRat 59 153) (mkRat 7 18) 1
                                  ],
                                .witness (mkRat 5 18) (mkRat 43 153) 1
                              ],
                            .witness (mkRat 14 51) (mkRat 5 18) 1
                          ],
                        .split 4 [
                            .witness (mkRat 11 102) (mkRat 1 9) 1,
                            .split 12 [
                                .witness (mkRat 1 9) (mkRat 35 306) 1,
                                .split 6 [
                                    .witness (mkRat 67 306) (mkRat 2 9) 1,
                                    .split 10 [
                                        .witness (mkRat 2 9) (mkRat 23 102) 1,
                                        .split 14 [
                                            .witness (mkRat 11 30) (mkRat 43 117) 1,
                                            .split 7 [
                                                .split 16 [
                                                    .witness (mkRat 15 34) (mkRat 4 9) 1,
                                                    .split 0 [
                                                        .witness (mkRat 8 17) (mkRat 17 36) 1,
                                                        .split 9 [
                                                            .split 2 [
                                                                .witness (mkRat 41 270) (mkRat 11 72) 1,
                                                                .witness (mkRat 53 162) (mkRat 59 180) 1
                                                              ],
                                                            .witness (mkRat 1 5) (mkRat 47 234) 1
                                                          ]
                                                      ]
                                                  ],
                                                .witness (mkRat 7 54) (mkRat 20 153) 1
                                              ]
                                          ]
                                      ]
                                  ]
                              ]
                          ]
                      ],
                    .split 7 [
                        .witness (mkRat 37 198) (mkRat 3 16) 1,
                        .split 11 [
                            .witness (mkRat 37 288) (mkRat 7 54) 1,
                            .split 14 [
                                .witness (mkRat 113 306) (mkRat 10 27) 1,
                                .witness (mkRat 7 54) (mkRat 20 153) 1
                              ]
                          ]
                      ]
                  ],
                .split 6 [
                    .witness (mkRat 7 99) (mkRat 1 14) 1,
                    .witness (mkRat 3 7) (mkRat 85 198) 1
                  ]
              ],
            .witness (mkRat 23 96) (mkRat 13 54) 1
          ],
        .split 0 [
            .witness (mkRat 49 102) (mkRat 13 27) 1,
            .witness (mkRat 1 54) (mkRat 1 51) 1
          ]
      ]
  ]

-- OK verified=True nodes=63 (visited=63) in 0.019s
def certTree_K17_d2_5000 : TightCertTree 17 :=
.split 5 [
    .split 11 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 0 [
                        .split 1 [
                            .split 16 [
                                .split 8 [
                                    .split 10 [
                                        .split 6 [
                                            .split 13 [
                                                .split 12 [
                                                    .split 4 [
                                                        .split 14 [
                                                            .split 9 [
                                                                .split 2 [
                                                                    .diag 0,
                                                                    .witness (mkRat 25 72) (mkRat 47 135) 1
                                                                  ],
                                                                .witness (mkRat 35 117) (mkRat 3 10) 1
                                                              ],
                                                            .witness (mkRat 31 234) (mkRat 2 15) 1
                                                          ],
                                                        .witness (mkRat 7 18) (mkRat 20 51) 1
                                                      ],
                                                    .witness (mkRat 59 153) (mkRat 7 18) 1
                                                  ],
                                                .witness (mkRat 7 99) (mkRat 1 14) 1
                                              ],
                                            .witness (mkRat 5 18) (mkRat 43 153) 1
                                          ],
                                        .witness (mkRat 14 51) (mkRat 5 18) 1
                                      ],
                                    .witness (mkRat 15 34) (mkRat 4 9) 1
                                  ],
                                .witness (mkRat 8 17) (mkRat 17 36) 1
                              ],
                            .witness (mkRat 49 102) (mkRat 13 27) 1
                          ],
                        .split 1 [
                            .split 16 [
                                .witness (mkRat 1 36) (mkRat 1 34) 1,
                                .split 8 [
                                    .witness (mkRat 1 18) (mkRat 1 17) 1,
                                    .split 12 [
                                        .witness (mkRat 1 9) (mkRat 35 306) 1,
                                        .split 6 [
                                            .witness (mkRat 67 306) (mkRat 2 9) 1,
                                            .split 13 [
                                                .split 4 [
                                                    .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                    .split 10 [
                                                        .witness (mkRat 2 9) (mkRat 23 102) 1,
                                                        .split 14 [
                                                            .witness (mkRat 11 30) (mkRat 43 117) 1,
                                                            .split 9 [
                                                                .split 2 [
                                                                    .witness (mkRat 41 270) (mkRat 11 72) 1,
                                                                    .diag 1
                                                                  ],
                                                                .witness (mkRat 1 5) (mkRat 47 234) 1
                                                              ]
                                                          ]
                                                      ]
                                                  ],
                                                .witness (mkRat 3 7) (mkRat 85 198) 1
                                              ]
                                          ]
                                      ]
                                  ]
                              ],
                            .witness (mkRat 1 54) (mkRat 1 51) 1
                          ]
                      ],
                    .witness (mkRat 37 198) (mkRat 3 16) 1
                  ],
                .witness (mkRat 37 288) (mkRat 7 54) 1
              ],
            .split 1 [
                .witness (mkRat 23 96) (mkRat 13 54) 1,
                .split 0 [
                    .witness (mkRat 49 102) (mkRat 13 27) 1,
                    .witness (mkRat 1 54) (mkRat 1 51) 1
                  ]
              ]
          ],
        .witness (mkRat 25 306) (mkRat 1 12) 1
      ],
    .split 2 [
        .witness (mkRat 23 144) (mkRat 49 306) 1,
        .witness (mkRat 52 153) (mkRat 49 144) 1
      ]
  ]

-- OK verified=True nodes=256 (visited=256) in 0.076s
def certTree_K17_d3_5000 : TightCertTree 17 :=
.split 2 [
    .split 14 [
        .split 10 [
            .split 6 [
                .split 3 [
                    .split 13 [
                        .split 7 [
                            .split 0 [
                                .split 11 [
                                    .split 9 [
                                        .split 16 [
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .split 4 [
                                                                .split 15 [
                                                                    .diag 0,
                                                                    .witness (mkRat 16 51) (mkRat 17 54) 1,
                                                                    .witness (mkRat 16 51) (mkRat 17 54) 1
                                                                  ],
                                                                .witness (mkRat 73 180) (mkRat 95 234) 1,
                                                                .witness (mkRat 73 180) (mkRat 95 234) 1
                                                              ],
                                                            .witness (mkRat 19 126) (mkRat 5 33) 1,
                                                            .witness (mkRat 19 126) (mkRat 5 33) 1
                                                          ],
                                                        .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                        .witness (mkRat 11 102) (mkRat 1 9) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ]
                                              ],
                                            .witness (mkRat 4 17) (mkRat 17 72) 1,
                                            .witness (mkRat 4 17) (mkRat 17 72) 1
                                          ],
                                        .witness (mkRat 49 162) (mkRat 10 33) 1,
                                        .witness (mkRat 49 162) (mkRat 10 33) 1
                                      ],
                                    .witness (mkRat 121 288) (mkRat 53 126) 1,
                                    .witness (mkRat 121 288) (mkRat 53 126) 1
                                  ],
                                .witness (mkRat 7 153) (mkRat 5 108) 1,
                                .witness (mkRat 7 153) (mkRat 5 108) 1
                              ],
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ]
                      ],
                    .witness (mkRat 8 33) (mkRat 35 144) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ],
                .split 3 [
                    .witness (mkRat 61 144) (mkRat 14 33) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 2,
                    .witness (mkRat 8 33) (mkRat 35 144) 2
                  ],
                .split 3 [
                    .witness (mkRat 61 144) (mkRat 14 33) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 2,
                    .witness (mkRat 8 33) (mkRat 35 144) 2,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 5 11) (mkRat 131 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .split 0 [
                                .witness (mkRat 31 108) (mkRat 44 153) 1,
                                .witness (mkRat 31 108) (mkRat 44 153) 1,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 1 33) (mkRat 5 162) 1,
                                        .witness (mkRat 1 33) (mkRat 5 162) 1,
                                        .split 16 [
                                            .witness (mkRat 7 72) (mkRat 5 51) 1,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 2,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 12 [
                                                        .witness (mkRat 8 153) (mkRat 1 18) 2,
                                                        .witness (mkRat 8 153) (mkRat 1 18) 2,
                                                        .split 4 [
                                                            .witness (mkRat 1 18) (mkRat 1 17) 2,
                                                            .split 8 [
                                                                .split 15 [
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 1,
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 1,
                                                                    .diag 2
                                                                  ],
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1
                                                              ],
                                                            .witness (mkRat 1 18) (mkRat 1 17) 2
                                                          ]
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 2,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2
                                                      ],
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1,
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1
                                                  ]
                                              ],
                                            .witness (mkRat 7 72) (mkRat 5 51) 1
                                          ]
                                      ],
                                    .witness (mkRat 25 288) (mkRat 11 126) 2,
                                    .witness (mkRat 25 288) (mkRat 11 126) 2
                                  ]
                              ],
                            .witness (mkRat 61 288) (mkRat 7 33) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ]
                      ]
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 2,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 5 11) (mkRat 131 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .split 0 [
                                .witness (mkRat 31 108) (mkRat 44 153) 2,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 1 33) (mkRat 5 162) 2,
                                        .split 16 [
                                            .witness (mkRat 7 72) (mkRat 5 51) 2,
                                            .witness (mkRat 7 72) (mkRat 5 51) 2,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 1
                                                      ],
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1,
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 12 [
                                                        .witness (mkRat 8 153) (mkRat 1 18) 1,
                                                        .split 4 [
                                                            .witness (mkRat 1 18) (mkRat 1 17) 1,
                                                            .witness (mkRat 1 18) (mkRat 1 17) 1,
                                                            .split 8 [
                                                                .split 15 [
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 2,
                                                                    .diag 1,
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 2
                                                                  ],
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1
                                                              ]
                                                          ],
                                                        .witness (mkRat 8 153) (mkRat 1 18) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ]
                                              ]
                                          ],
                                        .witness (mkRat 1 33) (mkRat 5 162) 2
                                      ],
                                    .witness (mkRat 25 288) (mkRat 11 126) 1,
                                    .witness (mkRat 25 288) (mkRat 11 126) 1
                                  ],
                                .witness (mkRat 31 108) (mkRat 44 153) 2
                              ]
                          ]
                      ],
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ]
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 1,
                .witness (mkRat 1 5) (mkRat 47 234) 1,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 1 5) (mkRat 47 234) 1
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 1,
                .witness (mkRat 1 5) (mkRat 47 234) 1,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 1 5) (mkRat 47 234) 1
              ]
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 2
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 2,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 2
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 2,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ]
      ]
  ]

-- OK verified=True nodes=256 (visited=256) in 0.158s
def stepTree_K17_3_9_j0_5000 : TightCertTree 17 :=
.split 2 [
    .split 14 [
        .split 10 [
            .split 6 [
                .split 3 [
                    .split 13 [
                        .split 7 [
                            .split 0 [
                                .split 11 [
                                    .split 9 [
                                        .split 16 [
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .split 4 [
                                                                .split 15 [
                                                                    .diag 0,
                                                                    .witness (mkRat 16 51) (mkRat 17 54) 1,
                                                                    .witness (mkRat 16 51) (mkRat 17 54) 1
                                                                  ],
                                                                .witness (mkRat 73 180) (mkRat 95 234) 1,
                                                                .witness (mkRat 73 180) (mkRat 95 234) 1
                                                              ],
                                                            .witness (mkRat 19 126) (mkRat 5 33) 1,
                                                            .witness (mkRat 19 126) (mkRat 5 33) 1
                                                          ],
                                                        .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                        .witness (mkRat 11 102) (mkRat 1 9) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 1,
                                                        .witness (mkRat 139 288) (mkRat 113 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ]
                                              ],
                                            .witness (mkRat 4 17) (mkRat 17 72) 1,
                                            .witness (mkRat 4 17) (mkRat 17 72) 1
                                          ],
                                        .witness (mkRat 49 162) (mkRat 10 33) 1,
                                        .witness (mkRat 49 162) (mkRat 10 33) 1
                                      ],
                                    .witness (mkRat 121 288) (mkRat 53 126) 1,
                                    .witness (mkRat 121 288) (mkRat 53 126) 1
                                  ],
                                .witness (mkRat 7 153) (mkRat 5 108) 1,
                                .witness (mkRat 7 153) (mkRat 5 108) 1
                              ],
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ]
                      ],
                    .witness (mkRat 8 33) (mkRat 35 144) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ],
                .split 3 [
                    .witness (mkRat 61 144) (mkRat 14 33) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 2,
                    .witness (mkRat 8 33) (mkRat 35 144) 2
                  ],
                .split 3 [
                    .witness (mkRat 61 144) (mkRat 14 33) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 2,
                    .witness (mkRat 8 33) (mkRat 35 144) 2,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 5 11) (mkRat 131 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .split 0 [
                                .witness (mkRat 31 108) (mkRat 44 153) 1,
                                .witness (mkRat 31 108) (mkRat 44 153) 1,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 1 33) (mkRat 5 162) 1,
                                        .witness (mkRat 1 33) (mkRat 5 162) 1,
                                        .split 16 [
                                            .witness (mkRat 7 72) (mkRat 5 51) 1,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 2,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 12 [
                                                        .witness (mkRat 8 153) (mkRat 1 18) 2,
                                                        .witness (mkRat 8 153) (mkRat 1 18) 2,
                                                        .split 4 [
                                                            .witness (mkRat 1 18) (mkRat 1 17) 2,
                                                            .split 8 [
                                                                .split 15 [
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 1,
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 1,
                                                                    .diag 2
                                                                  ],
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1
                                                              ],
                                                            .witness (mkRat 1 18) (mkRat 1 17) 2
                                                          ]
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 2,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 2
                                                      ],
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1,
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1
                                                  ]
                                              ],
                                            .witness (mkRat 7 72) (mkRat 5 51) 1
                                          ]
                                      ],
                                    .witness (mkRat 25 288) (mkRat 11 126) 2,
                                    .witness (mkRat 25 288) (mkRat 11 126) 2
                                  ]
                              ],
                            .witness (mkRat 61 288) (mkRat 7 33) 1
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 1
                          ]
                      ]
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 2,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 5 11) (mkRat 131 288) 1,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2,
                            .witness (mkRat 4 33) (mkRat 35 288) 2
                          ],
                        .split 7 [
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .witness (mkRat 61 288) (mkRat 7 33) 2,
                            .split 0 [
                                .witness (mkRat 31 108) (mkRat 44 153) 2,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 1 33) (mkRat 5 162) 2,
                                        .split 16 [
                                            .witness (mkRat 7 72) (mkRat 5 51) 2,
                                            .witness (mkRat 7 72) (mkRat 5 51) 2,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 288) (mkRat 35 234) 1,
                                                        .witness (mkRat 43 234) (mkRat 53 288) 1
                                                      ],
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1,
                                                    .witness (mkRat 40 81) (mkRat 89 180) 1
                                                  ],
                                                .split 5 [
                                                    .split 12 [
                                                        .witness (mkRat 8 153) (mkRat 1 18) 1,
                                                        .split 4 [
                                                            .witness (mkRat 1 18) (mkRat 1 17) 1,
                                                            .witness (mkRat 1 18) (mkRat 1 17) 1,
                                                            .split 8 [
                                                                .split 15 [
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 2,
                                                                    .diag 1,
                                                                    .witness (mkRat 1 54) (mkRat 1 51) 2
                                                                  ],
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1,
                                                                .witness (mkRat 11 102) (mkRat 1 9) 1
                                                              ]
                                                          ],
                                                        .witness (mkRat 8 153) (mkRat 1 18) 1
                                                      ],
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2,
                                                    .witness (mkRat 13 81) (mkRat 29 180) 2
                                                  ]
                                              ]
                                          ],
                                        .witness (mkRat 1 33) (mkRat 5 162) 2
                                      ],
                                    .witness (mkRat 25 288) (mkRat 11 126) 1,
                                    .witness (mkRat 25 288) (mkRat 11 126) 1
                                  ],
                                .witness (mkRat 31 108) (mkRat 44 153) 2
                              ]
                          ]
                      ],
                    .witness (mkRat 13 144) (mkRat 1 11) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 13 144) (mkRat 1 11) 1,
                    .witness (mkRat 8 33) (mkRat 35 144) 1
                  ]
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 1,
                .witness (mkRat 1 5) (mkRat 47 234) 1,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 1 5) (mkRat 47 234) 1
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 1,
                .witness (mkRat 1 5) (mkRat 47 234) 1,
                .witness (mkRat 31 234) (mkRat 2 15) 1
              ],
            .split 4 [
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 31 234) (mkRat 2 15) 2,
                .witness (mkRat 1 5) (mkRat 47 234) 1
              ]
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 2
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 2,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 43 135) (mkRat 23 72) 2
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 2,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ],
        .split 0 [
            .witness (mkRat 43 135) (mkRat 23 72) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1,
            .witness (mkRat 1 72) (mkRat 2 135) 1
          ]
      ]
  ]

-- OK verified=True nodes=256 (visited=256) in 0.164s
def stepTree_K17_3_9_j1_5000 : TightCertTree 17 :=
.split 2 [
    .split 14 [
        .split 10 [
            .split 6 [
                .split 3 [
                    .split 13 [
                        .split 7 [
                            .split 0 [
                                .split 11 [
                                    .split 9 [
                                        .split 16 [
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .split 4 [
                                                                .split 15 [
                                                                    .diag 0,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 2,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 2
                                                                  ],
                                                                .witness (mkRat 1 26) (mkRat 7 180) 5,
                                                                .witness (mkRat 1 26) (mkRat 7 180) 5
                                                              ],
                                                            .witness (mkRat 5 126) (mkRat 4 99) 1,
                                                            .witness (mkRat 5 126) (mkRat 4 99) 1
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 4,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 4,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 4
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 4,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 4,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 4
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 7,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 7
                                                  ]
                                              ],
                                            .witness (mkRat 2 153) (mkRat 1 72) 2,
                                            .witness (mkRat 2 153) (mkRat 1 72) 2
                                          ],
                                        .witness (mkRat 13 162) (mkRat 8 99) 2,
                                        .witness (mkRat 13 162) (mkRat 8 99) 2
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 5,
                                    .witness (mkRat 1 42) (mkRat 7 288) 5
                                  ],
                                .witness (mkRat 7 108) (mkRat 10 153) 8,
                                .witness (mkRat 7 108) (mkRat 10 153) 8
                              ],
                            .witness (mkRat 1 99) (mkRat 1 96) 1,
                            .witness (mkRat 1 99) (mkRat 1 96) 1
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .witness (mkRat 29 288) (mkRat 10 99) 1
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .witness (mkRat 1 99) (mkRat 1 96) 1,
                            .witness (mkRat 1 99) (mkRat 1 96) 1
                          ]
                      ],
                    .witness (mkRat 2 99) (mkRat 1 48) 2,
                    .witness (mkRat 2 99) (mkRat 1 48) 2
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 5,
                    .witness (mkRat 2 99) (mkRat 1 48) 2,
                    .witness (mkRat 2 99) (mkRat 1 48) 2
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 5,
                    .witness (mkRat 13 99) (mkRat 19 144) 1,
                    .witness (mkRat 2 99) (mkRat 1 48) 5
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .witness (mkRat 2 99) (mkRat 1 48) 2,
                    .witness (mkRat 2 99) (mkRat 1 48) 2
                  ],
                .split 3 [
                    .witness (mkRat 13 99) (mkRat 19 144) 4,
                    .witness (mkRat 2 99) (mkRat 1 48) 2,
                    .witness (mkRat 2 99) (mkRat 1 48) 2
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 4,
                            .witness (mkRat 1 99) (mkRat 1 96) 1,
                            .witness (mkRat 1 99) (mkRat 1 96) 1
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 4,
                            .split 0 [
                                .witness (mkRat 7 108) (mkRat 10 153) 5,
                                .witness (mkRat 7 108) (mkRat 10 153) 5,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 13 162) (mkRat 8 99) 8,
                                        .witness (mkRat 13 162) (mkRat 8 99) 8,
                                        .split 16 [
                                            .witness (mkRat 2 153) (mkRat 1 72) 8,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 7,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 7,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 7
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .witness (mkRat 5 126) (mkRat 4 99) 4,
                                                            .witness (mkRat 5 126) (mkRat 4 99) 4,
                                                            .split 4 [
                                                                .witness (mkRat 1 26) (mkRat 7 180) 2,
                                                                .split 15 [
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 8,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 8,
                                                                    .diag 2
                                                                  ],
                                                                .witness (mkRat 1 26) (mkRat 7 180) 2
                                                              ]
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 1
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 7,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 7,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 7
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4
                                                  ]
                                              ],
                                            .witness (mkRat 2 153) (mkRat 1 72) 8
                                          ]
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 2,
                                    .witness (mkRat 1 42) (mkRat 7 288) 2
                                  ]
                              ],
                            .witness (mkRat 1 99) (mkRat 1 96) 4
                          ],
                        .split 7 [
                            .witness (mkRat 29 288) (mkRat 10 99) 1,
                            .witness (mkRat 1 99) (mkRat 1 96) 1,
                            .witness (mkRat 1 99) (mkRat 1 96) 1
                          ]
                      ]
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .witness (mkRat 13 99) (mkRat 19 144) 1
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 5,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 4,
                            .witness (mkRat 29 288) (mkRat 10 99) 4,
                            .witness (mkRat 1 99) (mkRat 1 96) 4
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 4,
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .witness (mkRat 1 99) (mkRat 1 96) 4
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .witness (mkRat 1 99) (mkRat 1 96) 7,
                            .split 0 [
                                .witness (mkRat 7 108) (mkRat 10 153) 2,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 13 162) (mkRat 8 99) 5,
                                        .split 16 [
                                            .witness (mkRat 2 153) (mkRat 1 72) 5,
                                            .witness (mkRat 2 153) (mkRat 1 72) 5,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 1,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 1,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 7,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 7
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 1,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 1,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .witness (mkRat 5 126) (mkRat 4 99) 7,
                                                            .split 4 [
                                                                .witness (mkRat 1 26) (mkRat 7 180) 8,
                                                                .witness (mkRat 1 26) (mkRat 7 180) 8,
                                                                .split 15 [
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 5,
                                                                    .diag 1,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 5
                                                                  ]
                                                              ],
                                                            .witness (mkRat 5 126) (mkRat 4 99) 7
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 4
                                                  ]
                                              ]
                                          ],
                                        .witness (mkRat 13 162) (mkRat 8 99) 5
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 8,
                                    .witness (mkRat 1 42) (mkRat 7 288) 8
                                  ],
                                .witness (mkRat 7 108) (mkRat 10 153) 2
                              ]
                          ]
                      ],
                    .witness (mkRat 2 99) (mkRat 1 48) 5
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 5,
                    .witness (mkRat 2 99) (mkRat 1 48) 8,
                    .witness (mkRat 2 99) (mkRat 1 48) 5
                  ]
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 1,
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 1
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 1,
                .witness (mkRat 5 234) (mkRat 1 45) 7,
                .witness (mkRat 5 234) (mkRat 1 45) 1
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 7
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 1,
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 1
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 1,
                .witness (mkRat 5 234) (mkRat 1 45) 7,
                .witness (mkRat 5 234) (mkRat 1 45) 1
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 4,
                .witness (mkRat 5 234) (mkRat 1 45) 7
              ]
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 2,
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 2
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 2,
            .witness (mkRat 13 135) (mkRat 7 72) 8,
            .witness (mkRat 13 135) (mkRat 7 72) 2
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 8
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 2,
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 2
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 2,
            .witness (mkRat 13 135) (mkRat 7 72) 8,
            .witness (mkRat 13 135) (mkRat 7 72) 2
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 5,
            .witness (mkRat 13 135) (mkRat 7 72) 8
          ]
      ]
  ]

-- OK verified=True nodes=256 (visited=256) in 0.163s
def stepTree_K17_3_9_j2_5000 : TightCertTree 17 :=
.split 2 [
    .split 14 [
        .split 10 [
            .split 6 [
                .split 3 [
                    .split 13 [
                        .split 7 [
                            .split 0 [
                                .split 11 [
                                    .split 9 [
                                        .split 16 [
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .split 4 [
                                                                .split 15 [
                                                                    .diag 0,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 1,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 1
                                                                  ],
                                                                .witness (mkRat 1 26) (mkRat 7 180) 7,
                                                                .witness (mkRat 1 26) (mkRat 7 180) 7
                                                              ],
                                                            .witness (mkRat 5 126) (mkRat 4 99) 5,
                                                            .witness (mkRat 5 126) (mkRat 4 99) 5
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 2,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 2,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 2
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 8,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 8
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 2,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 2,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 2
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5
                                                  ]
                                              ],
                                            .witness (mkRat 2 153) (mkRat 1 72) 1,
                                            .witness (mkRat 2 153) (mkRat 1 72) 1
                                          ],
                                        .witness (mkRat 13 162) (mkRat 8 99) 1,
                                        .witness (mkRat 13 162) (mkRat 8 99) 1
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 7,
                                    .witness (mkRat 1 42) (mkRat 7 288) 7
                                  ],
                                .witness (mkRat 7 108) (mkRat 10 153) 4,
                                .witness (mkRat 7 108) (mkRat 10 153) 4
                              ],
                            .witness (mkRat 1 99) (mkRat 1 96) 5,
                            .witness (mkRat 1 99) (mkRat 1 96) 5
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 8,
                            .witness (mkRat 1 99) (mkRat 1 96) 5,
                            .witness (mkRat 1 99) (mkRat 1 96) 5
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 8,
                            .witness (mkRat 29 288) (mkRat 10 99) 5,
                            .witness (mkRat 1 99) (mkRat 1 96) 8
                          ]
                      ],
                    .witness (mkRat 2 99) (mkRat 1 48) 1,
                    .witness (mkRat 2 99) (mkRat 1 48) 1
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .witness (mkRat 13 99) (mkRat 19 144) 2
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .witness (mkRat 2 99) (mkRat 1 48) 1,
                    .witness (mkRat 2 99) (mkRat 1 48) 1
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 4,
                    .witness (mkRat 13 99) (mkRat 19 144) 5,
                    .witness (mkRat 2 99) (mkRat 1 48) 4
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 4,
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .witness (mkRat 2 99) (mkRat 1 48) 4
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .witness (mkRat 2 99) (mkRat 1 48) 7,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 29 288) (mkRat 10 99) 2
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 8,
                            .split 0 [
                                .witness (mkRat 7 108) (mkRat 10 153) 1,
                                .witness (mkRat 7 108) (mkRat 10 153) 1,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 13 162) (mkRat 8 99) 7,
                                        .witness (mkRat 13 162) (mkRat 8 99) 7,
                                        .split 16 [
                                            .witness (mkRat 2 153) (mkRat 1 72) 7,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 5,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 5,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 5
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 8,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 8
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .witness (mkRat 5 126) (mkRat 4 99) 8,
                                                            .witness (mkRat 5 126) (mkRat 4 99) 8,
                                                            .split 4 [
                                                                .witness (mkRat 1 26) (mkRat 7 180) 4,
                                                                .split 15 [
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 7,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 7,
                                                                    .diag 2
                                                                  ],
                                                                .witness (mkRat 1 26) (mkRat 7 180) 4
                                                              ]
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 5,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 5,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 5
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2
                                                  ]
                                              ],
                                            .witness (mkRat 2 153) (mkRat 1 72) 7
                                          ]
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 4,
                                    .witness (mkRat 1 42) (mkRat 7 288) 4
                                  ]
                              ],
                            .witness (mkRat 1 99) (mkRat 1 96) 8
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 8
                          ]
                      ]
                  ]
              ],
            .split 6 [
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 4,
                    .witness (mkRat 2 99) (mkRat 1 48) 1,
                    .witness (mkRat 2 99) (mkRat 1 48) 1
                  ],
                .split 3 [
                    .witness (mkRat 2 99) (mkRat 1 48) 4,
                    .split 13 [
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 5
                          ],
                        .split 7 [
                            .witness (mkRat 29 288) (mkRat 10 99) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 5,
                            .witness (mkRat 1 99) (mkRat 1 96) 5
                          ],
                        .split 7 [
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .witness (mkRat 1 99) (mkRat 1 96) 2,
                            .split 0 [
                                .witness (mkRat 7 108) (mkRat 10 153) 7,
                                .split 11 [
                                    .split 9 [
                                        .witness (mkRat 13 162) (mkRat 8 99) 4,
                                        .split 16 [
                                            .witness (mkRat 2 153) (mkRat 1 72) 4,
                                            .witness (mkRat 2 153) (mkRat 1 72) 4,
                                            .split 1 [
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 8,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 8,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 8
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 5
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .witness (mkRat 11 288) (mkRat 1 26) 8,
                                                        .witness (mkRat 17 234) (mkRat 7 96) 8,
                                                        .witness (mkRat 11 288) (mkRat 1 26) 8
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2
                                                  ],
                                                .split 5 [
                                                    .split 8 [
                                                        .split 12 [
                                                            .witness (mkRat 5 126) (mkRat 4 99) 2,
                                                            .split 4 [
                                                                .witness (mkRat 1 26) (mkRat 7 180) 1,
                                                                .witness (mkRat 1 26) (mkRat 7 180) 1,
                                                                .split 15 [
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 4,
                                                                    .diag 1,
                                                                    .witness (mkRat 14 153) (mkRat 5 54) 4
                                                                  ]
                                                              ],
                                                            .witness (mkRat 5 126) (mkRat 4 99) 2
                                                          ],
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1,
                                                        .witness (mkRat 0 1) (mkRat 1 306) 1
                                                      ],
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2,
                                                    .witness (mkRat 4 81) (mkRat 1 20) 2
                                                  ]
                                              ]
                                          ],
                                        .witness (mkRat 13 162) (mkRat 8 99) 4
                                      ],
                                    .witness (mkRat 1 42) (mkRat 7 288) 1,
                                    .witness (mkRat 1 42) (mkRat 7 288) 1
                                  ],
                                .witness (mkRat 7 108) (mkRat 10 153) 7
                              ]
                          ]
                      ],
                    .witness (mkRat 2 99) (mkRat 1 48) 4
                  ],
                .split 3 [
                    .witness (mkRat 13 99) (mkRat 19 144) 2,
                    .witness (mkRat 2 99) (mkRat 1 48) 1,
                    .witness (mkRat 2 99) (mkRat 1 48) 1
                  ]
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 2,
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 2
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 2,
                .witness (mkRat 5 234) (mkRat 1 45) 8,
                .witness (mkRat 5 234) (mkRat 1 45) 2
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 8
              ]
          ],
        .split 9 [
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 2,
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 2
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 2,
                .witness (mkRat 5 234) (mkRat 1 45) 8,
                .witness (mkRat 5 234) (mkRat 1 45) 2
              ],
            .split 4 [
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 5,
                .witness (mkRat 5 234) (mkRat 1 45) 8
              ]
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 7
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 7,
            .witness (mkRat 13 135) (mkRat 7 72) 4,
            .witness (mkRat 13 135) (mkRat 7 72) 4
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 4
          ]
      ],
    .split 1 [
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 7
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 7,
            .witness (mkRat 13 135) (mkRat 7 72) 4,
            .witness (mkRat 13 135) (mkRat 7 72) 4
          ],
        .split 0 [
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 1,
            .witness (mkRat 13 135) (mkRat 7 72) 4
          ]
      ]
  ]

-- OK verified=True nodes=87 (visited=87) in 0.009s
def certTree_K19_d2_1901 : TightCertTree 19 :=
.split 0 [
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .split 12 [
                                    .split 16 [
                                        .split 2 [
                                            .split 18 [
                                                .split 10 [
                                                    .split 8 [
                                                        .split 5 [
                                                            .split 4 [
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 0,
                                                                            .witness (mkRat 7 85) (mkRat 1 12) 1
                                                                          ],
                                                                        .witness (mkRat 37 95) (mkRat 39 100) 1
                                                                      ],
                                                                    .witness (mkRat 37 380) (mkRat 1 10) 1
                                                                  ],
                                                                .witness (mkRat 57 140) (mkRat 53 130) 1
                                                              ],
                                                            .witness (mkRat 11 68) (mkRat 13 80) 1
                                                          ],
                                                        .witness (mkRat 9 40) (mkRat 43 190) 1
                                                      ],
                                                    .witness (mkRat 11 60) (mkRat 7 38) 1
                                                  ],
                                                .witness (mkRat 21 80) (mkRat 5 19) 1
                                              ],
                                            .witness (mkRat 123 380) (mkRat 13 40) 1
                                          ],
                                        .witness (mkRat 7 60) (mkRat 2 17) 1
                                      ],
                                    .witness (mkRat 37 80) (mkRat 44 95) 1
                                  ],
                                .witness (mkRat 1 15) (mkRat 23 340) 1
                              ],
                            .witness (mkRat 7 100) (mkRat 6 85) 1
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 147 340) (mkRat 13 30) 1,
                                .witness (mkRat 7 15) (mkRat 159 340) 1
                              ],
                            .witness (mkRat 73 170) (mkRat 43 100) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 16 [
                    .witness (mkRat 129 340) (mkRat 19 50) 1,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 6 25) (mkRat 77 320) 1
          ],
        .witness (mkRat 41 85) (mkRat 29 60) 1
      ],
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 11 340) (mkRat 1 30) 1,
                                .witness (mkRat 1 15) (mkRat 23 340) 1
                              ],
                            .witness (mkRat 7 100) (mkRat 6 85) 1
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 147 340) (mkRat 13 30) 1,
                                .split 12 [
                                    .witness (mkRat 7 190) (mkRat 3 80) 1,
                                    .split 16 [
                                        .witness (mkRat 13 34) (mkRat 23 60) 1,
                                        .split 2 [
                                            .witness (mkRat 7 40) (mkRat 67 380) 1,
                                            .split 18 [
                                                .witness (mkRat 9 38) (mkRat 19 80) 1,
                                                .split 10 [
                                                    .witness (mkRat 6 19) (mkRat 19 60) 1,
                                                    .split 8 [
                                                        .witness (mkRat 26 95) (mkRat 11 40) 1,
                                                        .split 5 [
                                                            .split 4 [
                                                                .witness (mkRat 6 65) (mkRat 13 140) 1,
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 1,
                                                                            .witness (mkRat 7 85) (mkRat 1 12) 1
                                                                          ],
                                                                        .witness (mkRat 11 100) (mkRat 21 190) 1
                                                                      ],
                                                                    .witness (mkRat 15 76) (mkRat 1 5) 1
                                                                  ]
                                                              ],
                                                            .witness (mkRat 27 80) (mkRat 23 68) 1
                                                          ]
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ],
                            .witness (mkRat 73 170) (mkRat 43 100) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 16 [
                    .witness (mkRat 129 340) (mkRat 19 50) 1,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 6 25) (mkRat 77 320) 1
          ],
        .witness (mkRat 1 60) (mkRat 3 170) 1
      ]
  ]

-- OK verified=True nodes=87 (visited=87) in 0.015s
def stepTree_K19_2_4_j0_1901 : TightCertTree 19 :=
.split 0 [
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .split 12 [
                                    .split 16 [
                                        .split 2 [
                                            .split 18 [
                                                .split 10 [
                                                    .split 8 [
                                                        .split 5 [
                                                            .split 4 [
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 0,
                                                                            .witness (mkRat 7 85) (mkRat 1 12) 1
                                                                          ],
                                                                        .witness (mkRat 37 95) (mkRat 39 100) 1
                                                                      ],
                                                                    .witness (mkRat 37 380) (mkRat 1 10) 1
                                                                  ],
                                                                .witness (mkRat 57 140) (mkRat 53 130) 1
                                                              ],
                                                            .witness (mkRat 11 68) (mkRat 13 80) 1
                                                          ],
                                                        .witness (mkRat 9 40) (mkRat 43 190) 1
                                                      ],
                                                    .witness (mkRat 11 60) (mkRat 7 38) 1
                                                  ],
                                                .witness (mkRat 21 80) (mkRat 5 19) 1
                                              ],
                                            .witness (mkRat 123 380) (mkRat 13 40) 1
                                          ],
                                        .witness (mkRat 7 60) (mkRat 2 17) 1
                                      ],
                                    .witness (mkRat 37 80) (mkRat 44 95) 1
                                  ],
                                .witness (mkRat 1 15) (mkRat 23 340) 1
                              ],
                            .witness (mkRat 7 100) (mkRat 6 85) 1
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 147 340) (mkRat 13 30) 1,
                                .witness (mkRat 7 15) (mkRat 159 340) 1
                              ],
                            .witness (mkRat 73 170) (mkRat 43 100) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 16 [
                    .witness (mkRat 129 340) (mkRat 19 50) 1,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 6 25) (mkRat 77 320) 1
          ],
        .witness (mkRat 41 85) (mkRat 29 60) 1
      ],
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 11 340) (mkRat 1 30) 1,
                                .witness (mkRat 1 15) (mkRat 23 340) 1
                              ],
                            .witness (mkRat 7 100) (mkRat 6 85) 1
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 147 340) (mkRat 13 30) 1,
                                .split 12 [
                                    .witness (mkRat 7 190) (mkRat 3 80) 1,
                                    .split 16 [
                                        .witness (mkRat 13 34) (mkRat 23 60) 1,
                                        .split 2 [
                                            .witness (mkRat 7 40) (mkRat 67 380) 1,
                                            .split 18 [
                                                .witness (mkRat 9 38) (mkRat 19 80) 1,
                                                .split 10 [
                                                    .witness (mkRat 6 19) (mkRat 19 60) 1,
                                                    .split 8 [
                                                        .witness (mkRat 26 95) (mkRat 11 40) 1,
                                                        .split 5 [
                                                            .split 4 [
                                                                .witness (mkRat 6 65) (mkRat 13 140) 1,
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 1,
                                                                            .witness (mkRat 7 85) (mkRat 1 12) 1
                                                                          ],
                                                                        .witness (mkRat 11 100) (mkRat 21 190) 1
                                                                      ],
                                                                    .witness (mkRat 15 76) (mkRat 1 5) 1
                                                                  ]
                                                              ],
                                                            .witness (mkRat 27 80) (mkRat 23 68) 1
                                                          ]
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ],
                            .witness (mkRat 73 170) (mkRat 43 100) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 16 [
                    .witness (mkRat 129 340) (mkRat 19 50) 1,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 6 25) (mkRat 77 320) 1
          ],
        .witness (mkRat 1 60) (mkRat 3 170) 1
      ]
  ]

-- OK verified=True nodes=87 (visited=87) in 0.014s
def stepTree_K19_2_4_j1_1901 : TightCertTree 19 :=
.split 0 [
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .split 12 [
                                    .split 16 [
                                        .split 2 [
                                            .split 18 [
                                                .split 10 [
                                                    .split 8 [
                                                        .split 5 [
                                                            .split 4 [
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 0,
                                                                            .witness (mkRat 1 6) (mkRat 57 340) 1
                                                                          ],
                                                                        .witness (mkRat 53 380) (mkRat 7 50) 1
                                                                      ],
                                                                    .witness (mkRat 9 190) (mkRat 1 20) 1
                                                                  ],
                                                                .witness (mkRat 11 70) (mkRat 41 260) 1
                                                              ],
                                                            .witness (mkRat 7 80) (mkRat 3 34) 3
                                                          ],
                                                        .witness (mkRat 9 380) (mkRat 1 40) 3
                                                      ],
                                                    .witness (mkRat 5 76) (mkRat 1 15) 3
                                                  ],
                                                .witness (mkRat 1 80) (mkRat 1 76) 1
                                              ],
                                            .witness (mkRat 7 95) (mkRat 3 40) 1
                                          ],
                                        .witness (mkRat 9 68) (mkRat 2 15) 3
                                      ],
                                    .witness (mkRat 17 80) (mkRat 81 380) 1
                                  ],
                                .witness (mkRat 31 170) (mkRat 11 60) 3
                              ],
                            .witness (mkRat 61 340) (mkRat 9 50) 3
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 31 170) (mkRat 11 60) 1,
                                .witness (mkRat 13 60) (mkRat 37 170) 1
                              ],
                            .witness (mkRat 61 340) (mkRat 9 50) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 18 [
                    .witness (mkRat 3 25) (mkRat 41 340) 3,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 3 320) (mkRat 1 100) 1
          ],
        .witness (mkRat 79 340) (mkRat 7 30) 1
      ],
    .split 1 [
        .split 3 [
            .split 7 [
                .split 15 [
                    .split 6 [
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 13 60) (mkRat 37 170) 3,
                                .witness (mkRat 31 170) (mkRat 11 60) 3
                              ],
                            .witness (mkRat 61 340) (mkRat 9 50) 3
                          ],
                        .split 13 [
                            .split 14 [
                                .witness (mkRat 31 170) (mkRat 11 60) 1,
                                .split 12 [
                                    .witness (mkRat 17 80) (mkRat 81 380) 3,
                                    .split 16 [
                                        .witness (mkRat 9 68) (mkRat 2 15) 1,
                                        .split 2 [
                                            .witness (mkRat 7 95) (mkRat 3 40) 3,
                                            .split 18 [
                                                .witness (mkRat 1 80) (mkRat 1 76) 3,
                                                .split 10 [
                                                    .witness (mkRat 5 76) (mkRat 1 15) 1,
                                                    .split 8 [
                                                        .witness (mkRat 9 380) (mkRat 1 40) 1,
                                                        .split 5 [
                                                            .split 4 [
                                                                .witness (mkRat 11 70) (mkRat 41 260) 3,
                                                                .split 9 [
                                                                    .split 17 [
                                                                        .split 11 [
                                                                            .diag 1,
                                                                            .witness (mkRat 1 6) (mkRat 57 340) 1
                                                                          ],
                                                                        .witness (mkRat 53 380) (mkRat 7 50) 3
                                                                      ],
                                                                    .witness (mkRat 9 190) (mkRat 1 20) 3
                                                                  ]
                                                              ],
                                                            .witness (mkRat 7 80) (mkRat 3 34) 1
                                                          ]
                                                      ]
                                                  ]
                                              ]
                                          ]
                                      ]
                                  ]
                              ],
                            .witness (mkRat 61 340) (mkRat 9 50) 1
                          ]
                      ],
                    .witness (mkRat 21 340) (mkRat 1 16) 1
                  ],
                .split 18 [
                    .witness (mkRat 3 25) (mkRat 41 340) 3,
                    .witness (mkRat 3 25) (mkRat 41 340) 1
                  ]
              ],
            .witness (mkRat 3 320) (mkRat 1 100) 1
          ],
        .witness (mkRat 79 340) (mkRat 7 30) 3
      ]
  ]

-- OK verified=True nodes=805 (visited=805) in 0.217s
def certTree_K20_d3_4000 : TightCertTree 20 :=
.split 0 [
    .split 1 [
        .split 2 [
            .split 5 [
                .split 17 [
                    .split 18 [
                        .split 19 [
                            .split 15 [
                                .split 8 [
                                    .split 12 [
                                        .split 10 [
                                            .split 4 [
                                                .split 7 [
                                                    .split 16 [
                                                        .split 3 [
                                                            .split 13 [
                                                                .split 11 [
                                                                    .split 9 [
                                                                        .split 14 [
                                                                            .split 6 [
                                                                                .diag 0,
                                                                                .witness (mkRat 29 210) (mkRat 32 231) 1,
                                                                                .witness (mkRat 29 210) (mkRat 32 231) 1
                                                                              ],
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 2,
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 2
                                                                          ],
                                                                        .witness (mkRat 17 56) (mkRat 83 273) 1,
                                                                        .witness (mkRat 17 56) (mkRat 83 273) 1
                                                                      ],
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 1,
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 1
                                                                  ],
                                                                .witness (mkRat 85 399) (mkRat 3 14) 1,
                                                                .witness (mkRat 85 399) (mkRat 3 14) 1
                                                              ],
                                                            .witness (mkRat 43 168) (mkRat 10 39) 1,
                                                            .witness (mkRat 43 168) (mkRat 10 39) 1
                                                          ],
                                                        .witness (mkRat 33 112) (mkRat 31 105) 1,
                                                        .witness (mkRat 33 112) (mkRat 31 105) 1
                                                      ],
                                                    .witness (mkRat 5 39) (mkRat 9 70) 1,
                                                    .witness (mkRat 5 39) (mkRat 9 70) 1
                                                  ],
                                                .witness (mkRat 47 119) (mkRat 83 210) 1,
                                                .witness (mkRat 47 119) (mkRat 83 210) 1
                                              ],
                                            .witness (mkRat 19 105) (mkRat 61 336) 1,
                                            .witness (mkRat 19 105) (mkRat 61 336) 1
                                          ],
                                        .witness (mkRat 13 57) (mkRat 8 35) 1,
                                        .witness (mkRat 13 57) (mkRat 8 35) 1
                                      ],
                                    .witness (mkRat 19 84) (mkRat 27 119) 1,
                                    .witness (mkRat 19 84) (mkRat 27 119) 1
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 46 105) (mkRat 25 57) 1,
                                        .witness (mkRat 13 57) (mkRat 8 35) 2,
                                        .witness (mkRat 13 57) (mkRat 8 35) 2
                                      ],
                                    .witness (mkRat 19 84) (mkRat 27 119) 2,
                                    .witness (mkRat 19 84) (mkRat 27 119) 2
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 46 105) (mkRat 25 57) 1,
                                        .witness (mkRat 13 57) (mkRat 8 35) 1,
                                        .witness (mkRat 13 57) (mkRat 8 35) 1
                                      ],
                                    .witness (mkRat 19 84) (mkRat 27 119) 1,
                                    .witness (mkRat 19 84) (mkRat 27 119) 1
                                  ]
                              ],
                            .witness (mkRat 22 63) (mkRat 7 20) 1,
                            .witness (mkRat 22 63) (mkRat 7 20) 1
                          ],
                        .split 19 [
                            .witness (mkRat 19 60) (mkRat 20 63) 1,
                            .witness (mkRat 19 60) (mkRat 20 63) 1,
                            .witness (mkRat 19 60) (mkRat 20 63) 2
                          ],
                        .split 19 [
                            .witness (mkRat 19 60) (mkRat 20 63) 1,
                            .witness (mkRat 19 60) (mkRat 20 63) 1,
                            .witness (mkRat 19 60) (mkRat 20 63) 2
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 128 399) (mkRat 9 28) 1,
            .witness (mkRat 128 399) (mkRat 9 28) 1
          ],
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 2,
                                    .witness (mkRat 17 56) (mkRat 83 273) 2
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 1,
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 33 91) (mkRat 61 168) 1
                                  ],
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 128 399) (mkRat 9 28) 2,
            .witness (mkRat 128 399) (mkRat 9 28) 2
          ],
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 2,
                                    .witness (mkRat 17 56) (mkRat 83 273) 2
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ],
                                    .witness (mkRat 33 91) (mkRat 61 168) 1
                                  ],
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ]
                                  ]
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ]
              ],
            .witness (mkRat 128 399) (mkRat 9 28) 1,
            .witness (mkRat 128 399) (mkRat 9 28) 1
          ]
      ],
    .split 1 [
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 33 91) (mkRat 61 168) 1
                                  ]
                              ],
                            .split 10 [
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 128 399) (mkRat 9 28) 1,
            .witness (mkRat 128 399) (mkRat 9 28) 1
          ],
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 33 91) (mkRat 61 168) 1
                                  ]
                              ],
                            .split 10 [
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ]
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 1,
                                .witness (mkRat 43 119) (mkRat 38 105) 1
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 1,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 1,
                                    .witness (mkRat 17 56) (mkRat 83 273) 1
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 32 105) (mkRat 109 357) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 1 84) (mkRat 5 399) 1,
            .witness (mkRat 1 84) (mkRat 5 399) 1
          ],
        .split 2 [
            .split 5 [
                .split 17 [
                    .split 18 [
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 2
                          ],
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .split 15 [
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 2
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 1,
                                    .witness (mkRat 38 357) (mkRat 3 28) 1
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 2,
                                        .split 10 [
                                            .witness (mkRat 17 112) (mkRat 16 105) 2,
                                            .witness (mkRat 17 112) (mkRat 16 105) 2,
                                            .split 4 [
                                                .witness (mkRat 22 357) (mkRat 13 210) 1,
                                                .witness (mkRat 22 357) (mkRat 13 210) 1,
                                                .split 7 [
                                                    .witness (mkRat 43 210) (mkRat 8 39) 2,
                                                    .witness (mkRat 43 210) (mkRat 8 39) 2,
                                                    .split 16 [
                                                        .witness (mkRat 4 105) (mkRat 13 336) 2,
                                                        .witness (mkRat 4 105) (mkRat 13 336) 2,
                                                        .split 3 [
                                                            .witness (mkRat 1 13) (mkRat 13 168) 2,
                                                            .split 13 [
                                                                .witness (mkRat 5 42) (mkRat 16 133) 2,
                                                                .witness (mkRat 5 42) (mkRat 16 133) 2,
                                                                .split 11 [
                                                                    .split 9 [
                                                                        .witness (mkRat 8 273) (mkRat 5 168) 2,
                                                                        .split 14 [
                                                                            .split 6 [
                                                                                .witness (mkRat 3 70) (mkRat 10 231) 2,
                                                                                .diag 1,
                                                                                .witness (mkRat 3 70) (mkRat 10 231) 2
                                                                              ],
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 1,
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 1
                                                                          ],
                                                                        .witness (mkRat 8 273) (mkRat 5 168) 2
                                                                      ],
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 1,
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 1
                                                                  ]
                                                              ],
                                                            .witness (mkRat 1 13) (mkRat 13 168) 2
                                                          ]
                                                      ]
                                                  ]
                                              ]
                                          ],
                                        .witness (mkRat 11 105) (mkRat 2 19) 2
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 2,
                                    .witness (mkRat 38 357) (mkRat 3 28) 2
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 13 57) (mkRat 8 35) 1
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 1,
                                    .witness (mkRat 38 357) (mkRat 3 28) 1
                                  ]
                              ]
                          ],
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 2,
                            .witness (mkRat 19 60) (mkRat 20 63) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 2
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ]
              ],
            .witness (mkRat 1 84) (mkRat 5 399) 1,
            .witness (mkRat 1 84) (mkRat 5 399) 1
          ]
      ],
    .split 1 [
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 1,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 1
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 2,
                                    .witness (mkRat 17 56) (mkRat 83 273) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 128 399) (mkRat 9 28) 2,
            .witness (mkRat 128 399) (mkRat 9 28) 2
          ],
        .split 2 [
            .split 5 [
                .split 17 [
                    .split 18 [
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 2
                          ],
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 1 63) (mkRat 1 60) 1,
                            .witness (mkRat 19 60) (mkRat 20 63) 2
                          ],
                        .split 19 [
                            .witness (mkRat 1 63) (mkRat 1 60) 2,
                            .split 15 [
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 2
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 1,
                                    .witness (mkRat 38 357) (mkRat 3 28) 1
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 2,
                                        .witness (mkRat 13 57) (mkRat 8 35) 2,
                                        .witness (mkRat 11 105) (mkRat 2 19) 2
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 2,
                                    .witness (mkRat 38 357) (mkRat 3 28) 2
                                  ],
                                .split 8 [
                                    .split 12 [
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .witness (mkRat 11 105) (mkRat 2 19) 1,
                                        .split 10 [
                                            .witness (mkRat 17 112) (mkRat 16 105) 1,
                                            .split 4 [
                                                .witness (mkRat 22 357) (mkRat 13 210) 2,
                                                .split 7 [
                                                    .witness (mkRat 43 210) (mkRat 8 39) 1,
                                                    .split 16 [
                                                        .witness (mkRat 4 105) (mkRat 13 336) 1,
                                                        .split 3 [
                                                            .witness (mkRat 1 13) (mkRat 13 168) 1,
                                                            .witness (mkRat 1 13) (mkRat 13 168) 1,
                                                            .split 13 [
                                                                .witness (mkRat 5 42) (mkRat 16 133) 1,
                                                                .split 11 [
                                                                    .split 9 [
                                                                        .witness (mkRat 8 273) (mkRat 5 168) 1,
                                                                        .witness (mkRat 8 273) (mkRat 5 168) 1,
                                                                        .split 14 [
                                                                            .split 6 [
                                                                                .witness (mkRat 3 70) (mkRat 10 231) 1,
                                                                                .witness (mkRat 3 70) (mkRat 10 231) 1,
                                                                                .diag 2
                                                                              ],
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 2,
                                                                            .witness (mkRat 2 15) (mkRat 15 112) 2
                                                                          ]
                                                                      ],
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 2,
                                                                    .witness (mkRat 1 12) (mkRat 10 119) 2
                                                                  ],
                                                                .witness (mkRat 5 42) (mkRat 16 133) 1
                                                              ]
                                                          ],
                                                        .witness (mkRat 4 105) (mkRat 13 336) 1
                                                      ],
                                                    .witness (mkRat 43 210) (mkRat 8 39) 1
                                                  ],
                                                .witness (mkRat 22 357) (mkRat 13 210) 2
                                              ],
                                            .witness (mkRat 17 112) (mkRat 16 105) 1
                                          ]
                                      ],
                                    .witness (mkRat 38 357) (mkRat 3 28) 1,
                                    .witness (mkRat 38 357) (mkRat 3 28) 1
                                  ]
                              ],
                            .witness (mkRat 1 63) (mkRat 1 60) 2
                          ]
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 11 [
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 1,
                    .witness (mkRat 197 399) (mkRat 83 168) 1,
                    .witness (mkRat 64 399) (mkRat 9 56) 1
                  ]
              ],
            .witness (mkRat 1 84) (mkRat 5 399) 1,
            .witness (mkRat 1 84) (mkRat 5 399) 1
          ],
        .split 2 [
            .split 5 [
                .split 11 [
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .split 9 [
                                    .split 14 [
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 92 189) (mkRat 19 39) 2
                                      ],
                                    .witness (mkRat 17 56) (mkRat 83 273) 2,
                                    .witness (mkRat 17 56) (mkRat 83 273) 2
                                  ]
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 10 357) (mkRat 1 35) 1,
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ],
                            .split 10 [
                                .witness (mkRat 32 105) (mkRat 109 357) 2,
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .witness (mkRat 8 273) (mkRat 5 168) 1,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 32 105) (mkRat 109 357) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 2,
                        .witness (mkRat 1 18) (mkRat 20 357) 2
                      ],
                    .split 17 [
                        .split 12 [
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ],
                            .split 10 [
                                .split 9 [
                                    .witness (mkRat 8 273) (mkRat 5 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 92 189) (mkRat 19 39) 1,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ],
                                    .witness (mkRat 8 273) (mkRat 5 168) 2
                                  ],
                                .witness (mkRat 43 119) (mkRat 38 105) 2,
                                .witness (mkRat 43 119) (mkRat 38 105) 2
                              ],
                            .split 10 [
                                .witness (mkRat 10 357) (mkRat 1 35) 2,
                                .split 9 [
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .witness (mkRat 33 91) (mkRat 61 168) 2,
                                    .split 14 [
                                        .witness (mkRat 29 189) (mkRat 2 13) 2,
                                        .witness (mkRat 7 39) (mkRat 34 189) 2,
                                        .witness (mkRat 29 189) (mkRat 2 13) 2
                                      ]
                                  ],
                                .witness (mkRat 10 357) (mkRat 1 35) 2
                              ]
                          ],
                        .witness (mkRat 1 18) (mkRat 20 357) 1,
                        .witness (mkRat 1 18) (mkRat 20 357) 1
                      ]
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ],
                .split 3 [
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 64 399) (mkRat 9 56) 2,
                    .witness (mkRat 197 399) (mkRat 83 168) 1
                  ]
              ],
            .witness (mkRat 1 84) (mkRat 5 399) 1,
            .witness (mkRat 1 84) (mkRat 5 399) 1
          ]
      ]
  ]


theorem certTree_K5_d3_valid_73 : checkTightCertTree 5 3 73 certTree_K5_d3 = true := by
  decide

theorem certTree_K5_d3_valid_91 : checkTightCertTree 5 3 91 certTree_K5_d3 = true := by
  decide

/-- Full unconditional `k = 6` (`K = 5, N = 6`) tight-orbit theorem via `TightCertTree` directly. -/
theorem hypTightH_5_ge91_trees : ∀ Q ≥ 91, HypTightH 5 Q :=
  hypTightH_5_of_trees certTree_K5_d2_valid certTree_K5_d3_valid_91

theorem certTree_K17_d2_1621_valid :
    checkTightCertTree 17 2 1621 certTree_K17_d2_1621 = true := by
  decide

/-- Exact minimal-`Q₀` diagonal-lift theorem for `k = 18` (`K = 17, d = 2, Q₀ = 1621`). -/
theorem diagLift_17_2_ge1621 {Q : ℕ} (hQ : 1621 ≤ Q) {m : Fin 17 → ℤ}
    (hm : WitnessFreeLift 17 Q 2 m) : DiagLift 17 2 m :=
  diagLift_of_checkTightCertTree (by decide : 2 ∣ 18) certTree_K17_d2_1621_valid hQ hm

theorem certTree_K17_d2_5000_valid :
    checkTightCertTree 17 2 5000 certTree_K17_d2_5000 = true := by
  decide

theorem certTree_K17_d3_5000_valid :
    checkTightCertTree 17 3 5000 certTree_K17_d3_5000 = true := by
  decide

theorem stepTree_K17_3_9_j0_5000_valid :
    checkTightStepTree 17 3 3 0 5000 stepTree_K17_3_9_j0_5000 = true := by
  decide

theorem stepTree_K17_3_9_j1_5000_valid :
    checkTightStepTree 17 3 3 1 5000 stepTree_K17_3_9_j1_5000 = true := by
  decide

theorem stepTree_K17_3_9_j2_5000_valid :
    checkTightStepTree 17 3 3 2 5000 stepTree_K17_3_9_j2_5000 = true := by
  decide

/-- Embedded 3-branch step-lift selector for `K = 17, 3 → 9, Q₀ = 5000`. -/
def stepTrees_K17_3_9_5000 : Fin 3 → TightCertTree 17
  | ⟨0, _⟩ => stepTree_K17_3_9_j0_5000
  | ⟨1, _⟩ => stepTree_K17_3_9_j1_5000
  | ⟨2, _⟩ => stepTree_K17_3_9_j2_5000

theorem stepTrees_K17_3_9_5000_valid :
    ∀ j0 : Fin 3, checkTightStepTree 17 3 3 j0.1 5000 (stepTrees_K17_3_9_5000 j0) = true := by
  intro j0
  fin_cases j0
  · exact stepTree_K17_3_9_j0_5000_valid
  · exact stepTree_K17_3_9_j1_5000_valid
  · exact stepTree_K17_3_9_j2_5000_valid

/-- Full unconditional `k = 18` (`K = 17, N = 18`) tight-orbit theorem for all `Q ≥ 5000`
via pure kernel `by decide` (`d = 2`, `d = 3`, and `3 → 9` step lift). -/
theorem hypTightH_17_ge5000 : ∀ Q ≥ 5000, HypTightH 17 Q :=
  hypTightH_17_of_stepTrees stepTrees_K17_3_9_5000
    certTree_K17_d2_5000_valid certTree_K17_d3_5000_valid stepTrees_K17_3_9_5000_valid

/-- Every primitive tight lift of `k = 18` (`K = 17, N = 18`) modulo any `Q ≥ 5000`
(coprime to `18` or not) has `HasLR v`. -/
theorem hasLR_tightLift17_ge5000 {Q : ℕ} (hQ : 5000 ≤ Q) {v : Fin 17 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 17 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_17_ge5000 Q hQ) hgcd hlift

theorem certTree_K19_d2_1901_valid :
    checkTightCertTree 19 2 1901 certTree_K19_d2_1901 = true := by
  decide

theorem stepTree_K19_2_4_j0_1901_valid :
    checkTightStepTree 19 2 2 0 1901 stepTree_K19_2_4_j0_1901 = true := by
  decide

theorem stepTree_K19_2_4_j1_1901_valid :
    checkTightStepTree 19 2 2 1 1901 stepTree_K19_2_4_j1_1901 = true := by
  decide

/-- Embedded 2-branch step-lift selector for `K = 19, 2 → 4, Q₀ = 1901`. -/
def stepTrees_K19_2_4_1901 : Fin 2 → TightCertTree 19
  | ⟨0, _⟩ => stepTree_K19_2_4_j0_1901
  | ⟨1, _⟩ => stepTree_K19_2_4_j1_1901

theorem stepTrees_K19_2_4_1901_valid :
    ∀ j0 : Fin 2, checkTightStepTree 19 2 2 j0.1 1901 (stepTrees_K19_2_4_1901 j0) = true := by
  intro j0
  fin_cases j0
  · exact stepTree_K19_2_4_j0_1901_valid
  · exact stepTree_K19_2_4_j1_1901_valid

/-- Exact minimal-`Q₀` diagonal-lift theorem for `k = 20` (`K = 19, d = 2, Q₀ = 1901`). -/
theorem diagLift_19_2_ge1901 {Q : ℕ} (hQ : 1901 ≤ Q) {m : Fin 19 → ℤ}
    (hm : WitnessFreeLift 19 Q 2 m) : DiagLift 19 2 m :=
  diagLift_of_checkTightCertTree (by decide : 2 ∣ 20) certTree_K19_d2_1901_valid hQ hm

/-- Exact minimal-`Q₀` diagonal-lift theorem for `k = 20` (`K = 19, d = 4, Q₀ = 1901`)
via the `2 → 4` step lift. -/
theorem diagLift_19_4_ge1901 {Q : ℕ} (hQ : 1901 ≤ Q) {m : Fin 19 → ℤ}
    (hm : WitnessFreeLift 19 Q 4 m) : DiagLift 19 4 m :=
  diagLift_mul_of_stepTrees (by decide) (by decide : 2 * 2 ∣ 20) (by decide) (by decide)
    certTree_K19_d2_1901_valid stepTrees_K19_2_4_1901 stepTrees_K19_2_4_1901_valid hQ hm

theorem certTree_K20_d3_4000_valid :
    checkTightCertTree 20 3 4000 certTree_K20_d3_4000 = true := by
  decide

/-- Diagonal-lift theorem for `k = 21` (`K = 20, d = 3, Q₀ = 4000`). -/
theorem diagLift_20_3_ge4000 {Q : ℕ} (hQ : 4000 ≤ Q) {m : Fin 20 → ℤ}
    (hm : WitnessFreeLift 20 Q 3 m) : DiagLift 20 3 m :=
  diagLift_of_checkTightCertTree (by decide : 3 ∣ 21) certTree_K20_d3_4000_valid hQ hm

end LonelyRunner.CompositeTight
