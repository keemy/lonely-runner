module

public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.LinPatternsBound
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Wilson

@[expose] public section

/-!
# Tight-orbit elimination at level `(n+1)p` (Sungkawichai–Trakulthongchai Prop 4.1 / 4.4)

The canonical tuple `(1,…,n)` (and its signed / unit-scaled orbit modulo `p`) is improper
at every level not divisible by `n+1`. Idea B kills every lift of that orbit at level
`(n+1)p` without enumerating the `(n+1)^{n-1}` fiber — mandatory for `k = 19`.

This file currently lands:

* `tightIdx` / `tightGoodUnits`: the Prop 4.1 setup over `𝔽_K`;
* `prop41`: Sungkawichai–Trakulthongchai Prop 4.1 (polynomial method);
* `linPatterns p K`: linear patterns `a · (1,…,n)` (mod `K`) as discrete slopes
  `π_r(i) = K · ((r i) % p) / p` (`linPatterns_of_mul_lt` for `p > (K-1)K`;
  sub-threshold primes by `native_decide` shards);
* GCD / no-zero cases of `isProper` at level `n+1`, which do not need Prop 4.1;
* the few-exception arithmetic `e * 2 < n+1` at `d = n+1`;
* `tightPi` / `tightT` / `tightC`: CRT time / combined-digit defs;
* `tight_lift_residue` / `hasTimeWitness_of_tightC`: if every combined digit
  lies in `{1,…,K-2}`, time `T` is a gap witness;
* `tight_lifts_extProper`: canonical residue `u i % p = i+1` is ext-proper
  at level `K` (gcd / no-zero / few-exception / Prop 4.1 + `linPatterns`).

Orbit normalisation: `not_isExtImproper_of_tightOrbit` / `tight_orbit_extProper`
reduce a signed unit-permutation of `c·(1,…,n)` to the canonical residue via
`unitScale` (CRT `a ≡ c⁻¹ (mod p)`, `a ≡ 1 (mod K)`) + `signFlip` + `comp_perm`.
`linPatterns_of_mul_lt` covers `p > nK`; `K = 19` extras 331, 337 are shards.
Mandatory for `k = 19` (`K = 19`).
-/

namespace LonelyRunner

open scoped BigOperators
open Polynomial

/-- Index `i ↦ i+1` as an element of `ℤ/Kℤ` (nonzero for `i : Fin (K-1)`). -/
def tightIdx {K : ℕ} (i : Fin (K - 1)) : ZMod K :=
  (i.val + 1 : ℕ)

theorem tightIdx_ne_zero {K : ℕ} [Fact K.Prime] (hK : 2 ≤ K) (i : Fin (K - 1)) :
    tightIdx (K := K) i ≠ 0 := by
  have hi : i.val + 1 < K := by
    have := i.isLt
    omega
  unfold tightIdx
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi h

/-- Units `m` for which `v + m · (1,…,n)` has no zero coordinate. -/
noncomputable def tightGoodUnits {K : ℕ} [Fintype (ZMod K)ˣ]
    (v : Fin (K - 1) → ZMod K) : Finset (ZMod K)ˣ :=
  Finset.univ.filter fun m : (ZMod K)ˣ =>
    ∀ i : Fin (K - 1), v i + (m : ZMod K) * tightIdx i ≠ 0

/-- If no coordinate is divisible by `n+1`, time `T = p` is already a gap witness
at level `n+1`. -/
theorem hasTimeWitness_of_no_zero_mod_succ {n p : ℕ} {u : Fin n → ℕ}
    (hn : 1 ≤ n) (hp : 0 < p) (hne : ∀ i, ¬ (n + 1) ∣ u i) :
    hasTimeWitness (n + 1) p u := by
  have hq : 0 < (n + 1) * p := Nat.mul_pos (Nat.succ_pos n) hp
  refine ⟨p, ?_, fun i => ?_⟩
  · calc
      p = 1 * p := (one_mul p).symm
      _ < (n + 1) * p := Nat.mul_lt_mul_of_pos_right (by omega) hp
  · have hcast : ((p : ℝ) * (u i : ℝ) / ((n + 1) * p : ℕ)) =
        (((p * u i : ℕ) : ℝ) / ((n + 1) * p : ℕ)) := by push_cast; rfl
    rw [hcast, le_distToInt_nat_div_iff n p (u i) ((n + 1) * p) hq]
    unfold distToIntNat
    have hmod : (p * u i) % ((n + 1) * p) = p * (u i % (n + 1)) := by
      rw [mul_comm (n + 1) p]
      exact Nat.mul_mod_mul_left p (u i) (n + 1)
    rw [hmod]
    have hr0 : u i % (n + 1) ≠ 0 := fun h => hne i (Nat.dvd_of_mod_eq_zero h)
    have hpos : 0 < u i % (n + 1) := Nat.pos_of_ne_zero hr0
    have hmin : p ≤ min (p * (u i % (n + 1))) ((n + 1) * p - p * (u i % (n + 1))) := by
      apply le_min
      · exact Nat.le_mul_of_pos_right p hpos
      · have : p * (u i % (n + 1)) + p ≤ (n + 1) * p := by
          calc
            p * (u i % (n + 1)) + p = ((u i % (n + 1)) + 1) * p := by ring
            _ ≤ (n + 1) * p := Nat.mul_le_mul_right p (by
              have : u i % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
              omega)
        omega
    exact Nat.mul_le_mul_left (n + 1) hmin

/-- If `n+1` divides every coordinate, the GCD obstruction fires at level `n+1`. -/
theorem isProper_of_all_dvd_succ {n p : ℕ} {u : Fin n → ℕ}
    (hn : 1 ≤ n) (hdiv : ∀ i, (n + 1) ∣ u i) :
    isProper (n + 1) p u := by
  refine Or.inl ⟨⟨0, by omega⟩, ?_⟩
  have hg : (n + 1) ∣ gcdExcept u ⟨0, by omega⟩ := by
    refine Finset.dvd_gcd ?_
    intro j _
    exact hdiv j
  have hd : (n + 1) ∣ Nat.gcd (gcdExcept u ⟨0, by omega⟩) ((n + 1) * p) :=
    Nat.dvd_gcd hg (dvd_mul_right _ _)
  intro h
  rw [h] at hd
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 1) (by omega : 1 < n + 1)) hd

/-- Few-exception arithmetic at `d = n+1`: the bound is `e * 2 < n+1`. -/
theorem few_except_succ_bound {n e : ℕ} (hn : 1 ≤ n)
    (_he1 : 1 ≤ e) (_he2 : e < n)
    (he : e * 2 < n + 1) :
    e * ((2 * (n + 1) - 1) / (n + 1) + 1) < n + 1 := by
  have hdiv : (2 * (n + 1) - 1) / (n + 1) = 1 := by
    have : 2 * (n + 1) - 1 = n + (n + 1) := by omega
    rw [this, Nat.add_div_right n (by omega), Nat.div_eq_of_lt (by omega)]
  simpa [hdiv] using he

/-! ### Prop 4.1 (polynomial method over `𝔽_K`) -/

/-- Uses the ambient `Fintype (ZMod K)ˣ` instance (avoids `ZMod.card_units` diamonds). -/
theorem card_units_zmod {K : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ] :
    Fintype.card (ZMod K)ˣ = K - 1 := by
  rw [ZMod.card_units_eq_totient K, Nat.totient_prime (Fact.out : Nat.Prime K)]

theorem prod_tightIdx {K : ℕ} [Fact K.Prime] (hK : 2 ≤ K) :
    ∏ i : Fin (K - 1), tightIdx (K := K) i = -1 := by
  have hprod :
      ∏ i : Fin (K - 1), tightIdx (K := K) i = ∏ x ∈ Finset.Ico 1 K, (x : ZMod K) := by
    refine Finset.prod_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Ico]
      have := i.isLt
      omega
    · intro a b _ _ h
      exact Fin.ext (Nat.succ_injective h)
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      refine ⟨⟨b - 1, ?_⟩, Finset.mem_univ _, ?_⟩
      · omega
      · simp [Nat.sub_add_cancel hb'.1]
    · intro i _; rfl
  rw [hprod, ZMod.prod_Ico_one_prime]

theorem card_nonzero_coords_le {K : ℕ} [Fact K.Prime]
    (v : Fin (K - 1) → ZMod K) (hv0 : ∃ i, v i = 0) :
    (Finset.univ.filter fun i : Fin (K - 1) => v i ≠ 0).card ≤ K - 2 := by
  obtain ⟨j, hj⟩ := hv0
  have hsub :
      (Finset.univ.filter fun i : Fin (K - 1) => v i ≠ 0) ⊆ Finset.univ.erase j := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hji
    subst hji
    exact hv hj
  have hle := Finset.card_le_card hsub
  have hjmem : j ∈ (Finset.univ : Finset (Fin (K - 1))) := Finset.mem_univ j
  have hcard : (Finset.univ.erase j).card = K - 2 := by
    rw [Finset.card_erase_of_mem hjmem, Finset.card_univ, Fintype.card_fin]
    omega
  exact hle.trans_eq hcard

theorem tightGoodUnits_card_pos {K : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (v : Fin (K - 1) → ZMod K) (hv0 : ∃ i, v i = 0) :
    0 < (tightGoodUnits v).card := by
  classical
  let S := Finset.univ.filter fun i : Fin (K - 1) => v i ≠ 0
  let bad := (Finset.univ : Finset (ZMod K)ˣ).filter fun m : (ZMod K)ˣ =>
    ∃ i : Fin (K - 1), v i + (m : ZMod K) * tightIdx (K := K) i = 0
  have hG : tightGoodUnits v =
      (Finset.univ : Finset (ZMod K)ˣ).filter fun m : (ZMod K)ˣ =>
        ∀ i : Fin (K - 1), v i + (m : ZMod K) * tightIdx (K := K) i ≠ 0 := rfl
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod K)ˣ))
    (p := fun m : (ZMod K)ˣ =>
      ∀ i : Fin (K - 1), v i + (m : ZMod K) * tightIdx (K := K) i ≠ 0)
  have hbad_eq : bad = (Finset.univ : Finset (ZMod K)ˣ).filter fun m : (ZMod K)ˣ =>
      ¬ ∀ i : Fin (K - 1), v i + (m : ZMod K) * tightIdx (K := K) i ≠ 0 := by
    ext m
    simp only [bad, Finset.mem_filter, not_forall, not_ne_iff]
  have hSle := card_nonzero_coords_le (K := K) v hv0
  let f : {i // i ∈ S} → (ZMod K)ˣ := fun p =>
    Units.mk0 (-v p.1 * (tightIdx (K := K) p.1)⁻¹)
      (mul_ne_zero (neg_ne_zero.mpr (Finset.mem_filter.mp p.2).2)
        (inv_ne_zero (tightIdx_ne_zero (by omega : 2 ≤ K) p.1)))
  have hsub : bad ⊆ S.attach.image f := by
    intro m hm
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hm).2
    have hidx := tightIdx_ne_zero (by omega : 2 ≤ K) i
    have hvne : v i ≠ 0 := by
      intro hz
      rw [hz, zero_add] at hi
      rcases mul_eq_zero.mp hi with hm0 | hidx0
      · exact Units.ne_zero m hm0
      · exact hidx hidx0
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvne⟩
    refine Finset.mem_image.mpr ⟨⟨i, hiS⟩, Finset.mem_attach _ _, ?_⟩
    apply Units.ext
    simp only [f, Units.val_mk0]
    have hmul : (m : ZMod K) * tightIdx (K := K) i = -v i :=
      eq_neg_of_add_eq_zero_right hi
    calc -v i * (tightIdx (K := K) i)⁻¹
        = (m : ZMod K) * tightIdx (K := K) i * (tightIdx (K := K) i)⁻¹ := by rw [hmul]
      _ = (m : ZMod K) := mul_inv_cancel_right₀ hidx _
  have hbad_le : bad.card ≤ S.card :=
    (Finset.card_le_card hsub).trans <|
      (Finset.card_image_le).trans_eq Finset.card_attach
  have hsum : (tightGoodUnits v).card + bad.card = K - 1 := by
    rw [hG, hbad_eq]
    have := hpart
    simp only [Finset.card_univ] at this
    rwa [card_units_zmod] at this
  have hbad_le' : bad.card ≤ K - 2 := by
    have : S.card ≤ K - 2 := by simpa [S] using hSle
    exact hbad_le.trans this
  have hGeq : (tightGoodUnits v).card = K - 1 - bad.card := Nat.eq_sub_of_add_eq hsum
  have hpos : 0 < K - 1 - bad.card := Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hbad_le' (by omega))
  rwa [← hGeq] at hpos

theorem eval_one_sub_X_sub_C_pow {K : ℕ} [Fact K.Prime] (x a : ZMod K) :
    (1 - (X - C a) ^ (K - 1) : (ZMod K)[X]).eval x = if x = a then 1 else 0 := by
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
  rw [ZMod.pow_card_sub_one]
  by_cases h : x = a
  · subst h; simp
  · simp [h, sub_eq_zero]

theorem good_unit_vals_surjective {K : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (v : Fin (K - 1) → ZMod K)
    (hfail : ∀ s r : (ZMod K)ˣ, ∃ i : Fin (K - 1),
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i = 0 ∨
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i = -1)
    {m : (ZMod K)ˣ} (hm : m ∈ tightGoodUnits v) :
    Function.Surjective fun i : Fin (K - 1) =>
      Units.mk0 (v i + (m : ZMod K) * tightIdx i) ((Finset.mem_filter.mp hm).2 i) := by
  intro u
  let s : (ZMod K)ˣ := -u⁻¹
  obtain ⟨i, hi⟩ := hfail s (s * m)
  have hval0 : v i + (m : ZMod K) * tightIdx i ≠ 0 := (Finset.mem_filter.mp hm).2 i
  have hsval :
      (s : ZMod K) * v i + ((s * m : (ZMod K)ˣ) : ZMod K) * tightIdx i =
        (s : ZMod K) * (v i + (m : ZMod K) * tightIdx i) := by
    simp [mul_add, Units.val_mul, mul_assoc]
  have hne0 : (s : ZMod K) * (v i + (m : ZMod K) * tightIdx i) ≠ 0 :=
    mul_ne_zero (Units.ne_zero s) hval0
  rcases hi with h0 | hm1
  · exact (hne0 (hsval ▸ h0)).elim
  · refine ⟨i, ?_⟩
    apply Units.ext
    simp only [Units.val_mk0]
    have hprod : (s : ZMod K) * (v i + (m : ZMod K) * tightIdx i) = -1 := by
      rw [← hsval, hm1]
    have hval :
        v i + (m : ZMod K) * tightIdx i = - (s : ZMod K)⁻¹ := by
      calc
        v i + (m : ZMod K) * tightIdx i
          = (s : ZMod K)⁻¹ * ((s : ZMod K) * (v i + (m : ZMod K) * tightIdx i)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero s), one_mul]
        _ = (s : ZMod K)⁻¹ * (-1) := by rw [hprod]
        _ = - (s : ZMod K)⁻¹ := by ring
    have hscoe : (s : ZMod K) = - (u : ZMod K)⁻¹ := by
      simp only [s, Units.val_neg, Units.val_inv_eq_inv_val]
    rw [hval, hscoe, inv_neg, inv_inv, neg_neg]

/-- Sungkawichai–Trakulthongchai Prop 4.1: every nonzero `v` with a zero coordinate is
hit by a pair of units so that `s v + r (1,…,n)` avoids `{0,-1}`. -/
theorem prop41 {K : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ] (hK : 3 ≤ K)
    (v : Fin (K - 1) → ZMod K)
    (hv0 : ∃ i, v i = 0) (hvne : ∃ i, v i ≠ 0) :
    ∃ s r : (ZMod K)ˣ, ∀ i : Fin (K - 1),
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i ≠ 0 ∧
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i ≠ -1 := by
  classical
  let G := tightGoodUnits v
  have hGpos := tightGoodUnits_card_pos hK v hv0
  by_contra hneg
  simp only [not_exists, not_forall] at hneg
  have hfail : ∀ s r : (ZMod K)ˣ, ∃ i : Fin (K - 1),
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i = 0 ∨
      (s : ZMod K) * v i + (r : ZMod K) * tightIdx i = -1 := by
    intro s r
    obtain ⟨i, hi⟩ := hneg s r
    exact ⟨i, by simpa [not_not] using (not_and_or.mp hi)⟩
  have hidx0 {i : Fin (K - 1)} : tightIdx (K := K) i ≠ 0 :=
    tightIdx_ne_zero (by omega : 2 ≤ K) i
  have hprod_val {m : (ZMod K)ˣ} (hm : m ∈ G) :
      ∏ i : Fin (K - 1), (v i + (m : ZMod K) * tightIdx i) = -1 := by
    have hsurj := good_unit_vals_surjective v hfail hm
    have hcard : Fintype.card (Fin (K - 1)) = Fintype.card (ZMod K)ˣ := by
      rw [Fintype.card_fin, card_units_zmod]
    have hbij := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩
    have hprod := hbij.prod_comp (fun u : (ZMod K)ˣ => (u : ZMod K))
    simp only [Units.val_mk0] at hprod
    rw [hprod]
    have hmap := map_prod (Units.coeHom (ZMod K)) (fun u : (ZMod K)ˣ => u) Finset.univ
    change ∏ u : (ZMod K)ˣ, Units.coeHom (ZMod K) u = -1
    rw [← hmap, FiniteField.prod_univ_units_id_eq_neg_one]
    simp [Units.coeHom_apply, Units.val_neg, Units.val_one]
  let P : (ZMod K)[X] := ∏ i : Fin (K - 1), (X + C (v i * (tightIdx (K := K) i)⁻¹))
  let Q : (ZMod K)[X] := ∑ m ∈ G, (1 - (X - C (m : ZMod K)) ^ (K - 1))
  have hfac (x : ZMod K) (i : Fin (K - 1)) :
      x + v i * (tightIdx (K := K) i)⁻¹ =
        (tightIdx (K := K) i)⁻¹ * (v i + x * tightIdx i) := by
    calc
      x + v i * (tightIdx (K := K) i)⁻¹
        = x * ((tightIdx (K := K) i)⁻¹ * tightIdx i) +
            v i * (tightIdx (K := K) i)⁻¹ := by
          rw [inv_mul_cancel₀ hidx0, mul_one]
      _ = (tightIdx (K := K) i)⁻¹ * (x * tightIdx i) +
            (tightIdx (K := K) i)⁻¹ * v i := by ring
      _ = (tightIdx (K := K) i)⁻¹ * (v i + x * tightIdx i) := by ring
  have hPfact (x : ZMod K) :
      P.eval x = (∏ i : Fin (K - 1), (tightIdx (K := K) i)⁻¹) *
        ∏ i : Fin (K - 1), (v i + x * tightIdx i) := by
    simp only [P, eval_prod, eval_add, eval_X, eval_C]
    simp_rw [hfac x, Finset.prod_mul_distrib]
  have hinvprod :
      ∏ i : Fin (K - 1), (tightIdx (K := K) i)⁻¹ =
        (∏ i : Fin (K - 1), tightIdx (K := K) i)⁻¹ := by
    have hmul :
        (∏ i : Fin (K - 1), tightIdx (K := K) i) *
          (∏ i : Fin (K - 1), (tightIdx (K := K) i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ hidx0
    exact eq_inv_of_mul_eq_one_right hmul
  have hP0 : P.eval 0 = 0 := by
    obtain ⟨j, hj⟩ := hv0
    rw [hPfact]
    refine mul_eq_zero.mpr (Or.inr ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hPgood {m : (ZMod K)ˣ} (hm : m ∈ G) : P.eval (m : ZMod K) = 1 := by
    rw [hPfact, hinvprod, prod_tightIdx (by omega : 2 ≤ K), hprod_val hm]
    simp
  have hPbad {x : ZMod K} (hx : x ≠ 0) (hnot : Units.mk0 x hx ∉ G) : P.eval x = 0 := by
    rw [hPfact]
    refine mul_eq_zero.mpr (Or.inr ?_)
    have hnot' : ¬ ∀ i : Fin (K - 1),
        v i + (Units.mk0 x hx : ZMod K) * tightIdx i ≠ 0 := by
      simpa [G, tightGoodUnits, Finset.mem_filter] using hnot
    simp only [not_forall, Units.val_mk0] at hnot'
    obtain ⟨i, hi⟩ := hnot'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)
  have hQeval (x : ZMod K) :
      Q.eval x = if ∃ m ∈ G, x = (m : ZMod K) then 1 else 0 := by
    have hsum : Q.eval x = ∑ m ∈ G, (1 - (X - C (m : ZMod K)) ^ (K - 1)).eval x := by
      simp only [Q]
      induction G using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
    rw [hsum]
    simp_rw [eval_one_sub_X_sub_C_pow]
    by_cases hx : x = 0
    · subst hx
      have hne : ∀ m ∈ G, ¬ ((0 : ZMod K) = (m : ZMod K)) :=
        fun m _ h => Units.ne_zero m h.symm
      have hsum0 : (∑ m ∈ G, (if (0 : ZMod K) = (m : ZMod K) then (1 : ZMod K) else 0)) = 0 :=
        Finset.sum_eq_zero fun m hm => by simp [hne m hm]
      have hex : ¬ ∃ m ∈ G, (0 : ZMod K) = (m : ZMod K) := fun ⟨m, hm, h0⟩ => hne m hm h0
      simp [hsum0, hex]
    · let u := Units.mk0 x hx
      have hiff : ∀ m : (ZMod K)ˣ, x = (m : ZMod K) ↔ m = u := by
        intro m
        constructor
        · intro h; apply Units.ext; simp [u, h]
        · intro h; simp [u, h]
      simp_rw [hiff]
      by_cases huG : u ∈ G
      · have hsum1 : (∑ m ∈ G, if m = u then (1 : ZMod K) else 0) = 1 := by
          rw [Finset.sum_ite_eq']
          simp [huG]
        have hex : ∃ m ∈ G, m = u := ⟨u, huG, rfl⟩
        have hite : (if ∃ m ∈ G, m = u then (1 : ZMod K) else 0) = 1 := ite_eq_left hex
        exact hsum1.trans hite.symm
      · have hsum0 : (∑ m ∈ G, if m = u then (1 : ZMod K) else 0) = 0 := by
          rw [Finset.sum_ite_eq']
          simp [huG]
        have hex : ¬ ∃ m ∈ G, m = u := fun ⟨m, hm, heq⟩ => huG (heq ▸ hm)
        have hite : (if ∃ m ∈ G, m = u then (1 : ZMod K) else 0) = 0 := ite_eq_right hex
        exact hsum0.trans hite.symm
  have hPeval (x : ZMod K) : P.eval x = Q.eval x := by
    rw [hQeval]
    by_cases hx : x = 0
    · subst hx
      have hex : ¬ ∃ m ∈ G, (0 : ZMod K) = (m : ZMod K) :=
        fun ⟨m, _, h0⟩ => Units.ne_zero m h0.symm
      simp [hP0, hex]
    · by_cases hu : Units.mk0 x hx ∈ G
      · have hex : ∃ m ∈ G, x = (m : ZMod K) := ⟨Units.mk0 x hx, hu, by simp⟩
        have hx' : x = (Units.mk0 x hx : ZMod K) := by simp
        have hite : (if ∃ m ∈ G, x = (m : ZMod K) then (1 : ZMod K) else 0) = 1 := ite_eq_left hex
        rw [hite, hx']
        exact hPgood hu
      · have hex : ¬ ∃ m ∈ G, x = (m : ZMod K) := by
          intro ⟨m, hm, heq⟩
          refine hu ?_
          convert hm
          exact Units.ext (by simp [heq])
        simp [hPbad hx hu, hex]
  have hPmon : ∀ i ∈ (Finset.univ : Finset (Fin (K - 1))),
      (X + C (v i * (tightIdx (K := K) i)⁻¹) : (ZMod K)[X]).Monic :=
    fun i _ => monic_X_add_C _
  have hPdeg : P.natDegree = K - 1 := by
    simp only [P]
    rw [natDegree_prod_of_monic (s := (Finset.univ : Finset (Fin (K - 1))))
      (f := fun i => (X + C (v i * (tightIdx (K := K) i)⁻¹) : (ZMod K)[X])) hPmon]
    have hdeg1 : ∀ i ∈ (Finset.univ : Finset (Fin (K - 1))),
        (X + C (v i * (tightIdx (K := K) i)⁻¹) : (ZMod K)[X]).natDegree = 1 :=
      fun i _ => natDegree_X_add_C _
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, nsmul_one,
      Finset.card_univ, Fintype.card_fin, Nat.cast_id]
  have hPmonic : P.Monic := monic_prod_of_monic _ _ hPmon
  have hPcoeff : P.coeff (K - 1) = 1 := by
    have := hPmonic.leadingCoeff
    rwa [leadingCoeff, hPdeg] at this
  have hQdeg_le : Q.natDegree ≤ K - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro m _
    refine (natDegree_sub_le _ _).trans ?_
    apply max_le
    · simp only [natDegree_one]; omega
    · rw [sub_eq_add_neg, ← map_neg C, natDegree_pow_X_add_C]
  have hQcoeff : Q.coeff (K - 1) = - (G.card : ZMod K) := by
    simp only [Q]
    rw [finsetSum_coeff]
    have hterm : ∀ m ∈ G,
        (1 - (X - C (m : ZMod K)) ^ (K - 1) : (ZMod K)[X]).coeff (K - 1) = -1 := by
      intro m _
      rw [coeff_sub, coeff_one]
      have hK1 : K - 1 ≠ 0 := by omega
      simp [hK1]
      have hdeg : ((X - C (m : ZMod K)) ^ (K - 1)).natDegree = K - 1 := by
        rw [sub_eq_add_neg, ← map_neg C, natDegree_pow_X_add_C]
      have hlc : ((X - C (m : ZMod K)) ^ (K - 1)).leadingCoeff = 1 := by
        rw [sub_eq_add_neg, ← map_neg C, leadingCoeff_pow_X_add_C]
      rw [← hdeg] at hlc
      simpa [leadingCoeff] using hlc
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hGle : G.card ≤ K - 1 := by
    have := G.card_le_univ
    rwa [card_units_zmod] at this
  have hGcard_ne : (G.card : ZMod K) ≠ 0 := by
    intro h
    have hdvd : K ∣ G.card := (ZMod.natCast_eq_zero_iff G.card K).mp h
    exact Nat.not_dvd_of_pos_of_lt hGpos (Nat.lt_of_le_of_lt hGle (by omega)) hdvd
  have hQdeg : Q.natDegree = K - 1 :=
    le_antisymm hQdeg_le
      (le_natDegree_of_ne_zero (by rw [hQcoeff]; exact neg_ne_zero.mpr hGcard_ne))
  have hEQ : P = Q :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q Function.injective_id
      (fun x => hPeval x)
      (by
        rw [ZMod.card K, hPdeg, hQdeg, max_self]
        omega)
  have hcardG : G.card = K - 1 := by
    have h1 : P.coeff (K - 1) = Q.coeff (K - 1) := by rw [hEQ]
    rw [hPcoeff, hQcoeff] at h1
    have hK1 : ((K - 1 : ℕ) : ZMod K) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, ZMod.natCast_self, zero_sub]
    have hcast : (G.card : ZMod K) = ((K - 1 : ℕ) : ZMod K) := by
      have : (G.card : ZMod K) = -1 := (neg_eq_iff_eq_neg.mp h1.symm)
      rw [this, hK1]
    have hlt1 : G.card < K := Nat.lt_of_le_of_lt hGle (by omega)
    have hlt2 : K - 1 < K := by omega
    have hmod := (ZMod.natCast_eq_natCast_iff' G.card (K - 1) K).mp hcast
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  have hGuniv : G = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_units_zmod]
    exact hcardG
  obtain ⟨i, hvi⟩ := hvne
  let m : (ZMod K)ˣ :=
    Units.mk0 (-v i * (tightIdx (K := K) i)⁻¹)
      (mul_ne_zero (neg_ne_zero.mpr hvi) (inv_ne_zero hidx0))
  have hbad : m ∉ G := by
    intro hm
    have hgood := (Finset.mem_filter.mp hm).2 i
    simp only [m, Units.val_mk0] at hgood
    have hz : v i + (-v i * (tightIdx (K := K) i)⁻¹) * tightIdx i = 0 := by
      rw [mul_assoc, inv_mul_cancel₀ hidx0, mul_one, add_neg_cancel]
    exact hgood hz
  exact hbad (hGuniv ▸ Finset.mem_univ m)

/-! ### CRT time residue for a tight-orbit lift (idea B, step 3) -/

/-- Discrete slope `π_r(v) = K · ((r · v) % p) / p`. -/
def tightPi (K p r v : ℕ) : ℕ :=
  K * ((r * v) % p) / p

/-- CRT time `T = (s p + r K) % (K p)`. -/
def tightT (K p s r : ℕ) : ℕ :=
  (s * p + r * K) % (K * p)

/-- Combined `K`-digit `C = (s · (u % K) + π_r(u % p)) % K`. -/
def tightC (K p s r u : ℕ) : ℕ :=
  (s * (u % K) + tightPi K p r (u % p)) % K

/-! ### CRT residue arithmetic (idea B, step 3)

`Nat.div_add_mod m n` is `n * (m / n) + m % n = m`. Freeze the quotient and remainder
before `ring` / `rw`, or those tactics rewrite `u` inside `u / K` and `u % K`.
-/

theorem mul_p_mod_Kp (K p s u : ℕ) :
    (s * p * u) % (K * p) = (s * p * (u % K)) % (K * p) := by
  let uq := u / K
  let ur := u % K
  have hu : u = K * uq + ur := (Nat.div_add_mod u K).symm
  have hdecomp : s * p * u = s * p * ur + s * uq * (K * p) := by
    calc
      s * p * u = s * p * (K * uq + ur) := by rw [hu]
      _ = s * p * (K * uq) + s * p * ur := by ring
      _ = s * uq * (K * p) + s * p * ur := by ring
      _ = s * p * ur + s * uq * (K * p) := by ring
  rw [hdecomp, Nat.add_mul_mod_self_right]

theorem mul_K_mod_Kp (K p r u : ℕ) :
    (r * K * u) % (K * p) = (r * K * (u % p)) % (K * p) := by
  let uq := u / p
  let ur := u % p
  have hu : u = p * uq + ur := (Nat.div_add_mod u p).symm
  have hdecomp : r * K * u = r * K * ur + r * uq * (K * p) := by
    calc
      r * K * u = r * K * (p * uq + ur) := by rw [hu]
      _ = r * K * (p * uq) + r * K * ur := by ring
      _ = r * uq * (K * p) + r * K * ur := by ring
      _ = r * K * ur + r * uq * (K * p) := by ring
  rw [hdecomp, Nat.add_mul_mod_self_right]

theorem tightT_mul_mod (K p s r u : ℕ) (_hK : 0 < K) (_hp : 0 < p) :
    (tightT K p s r * u) % (K * p) =
      (s * p * (u % K) + r * K * (u % p)) % (K * p) := by
  unfold tightT
  have hmod :
      ((s * p + r * K) % (K * p) * u) % (K * p) =
        ((s * p + r * K) * u) % (K * p) := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod]
  have hsum : (s * p + r * K) * u = s * p * u + r * K * u := by ring
  rw [hsum, Nat.add_mod, mul_p_mod_Kp, mul_K_mod_Kp, ← Nat.add_mod]

/-- If the combined digit lies in `{1,…,K-2}`, then
`T u ≡ p C + ρ (mod K p)` with `0 ≤ ρ < p`, hence
`p ≤ (T u) % (K p) < (K-1) p`. -/
theorem tight_lift_residue {K p s r u : ℕ}
    (hK : 3 ≤ K) (hp : 0 < p)
    (hC1 : 1 ≤ tightC K p s r u)
    (hC2 : tightC K p s r u ≤ K - 2) :
    p ≤ (tightT K p s r * u) % (K * p) ∧
      (tightT K p s r * u) % (K * p) < (K - 1) * p := by
  have hKpos : 0 < K := by omega
  let uK := u % K
  let up := u % p
  let rdiv := r * up / p
  let rho := r * up % p
  let pi := K * rho / p
  let rem := K * rho % p
  let C0 := s * uK + pi
  let Cdiv := C0 / K
  let C := C0 % K
  have hCdef : tightC K p s r u = C := by
    unfold tightC tightPi
    change (s * uK + K * ((r * up) % p) / p) % K = C
    simp [uK, up, rho, pi, C0, C]
  have hrem_lt : rem < p := Nat.mod_lt _ hp
  have hdiv : K * rho = p * pi + rem :=
    (Nat.div_add_mod (K * rho) p).symm
  have hrho : r * up = p * rdiv + rho :=
    (Nat.div_add_mod (r * up) p).symm
  have hrKup : r * K * up = rdiv * (K * p) + K * rho := by
    calc
      r * K * up = K * (r * up) := by ring
      _ = K * (p * rdiv + rho) := by rw [hrho]
      _ = K * (p * rdiv) + K * rho := by ring
      _ = rdiv * (K * p) + K * rho := by ring
  have hsum :
      s * p * uK + r * K * up =
        s * p * uK + K * rho + rdiv * (K * p) := by
    rw [hrKup]; ring
  have hsum2 : s * p * uK + K * rho = p * C0 + rem := by
    simp only [C0]
    rw [hdiv]
    ring
  have hC0 : C0 = K * Cdiv + C := (Nat.div_add_mod C0 K).symm
  have hsum3 : p * C0 + rem = p * C + rem + Cdiv * (K * p) := by
    calc
      p * C0 + rem = p * (K * Cdiv + C) + rem := by rw [hC0]
      _ = p * (K * Cdiv) + p * C + rem := by ring
      _ = Cdiv * (K * p) + p * C + rem := by ring
      _ = p * C + rem + Cdiv * (K * p) := by ring
  have hmod1 :
      (s * p * uK + r * K * up) % (K * p) = (p * C0 + rem) % (K * p) := by
    rw [hsum, Nat.add_mul_mod_self_right, hsum2]
  have hmod2 : (p * C0 + rem) % (K * p) = (p * C + rem) % (K * p) := by
    rw [hsum3, Nat.add_mul_mod_self_right]
  have hT :
      (tightT K p s r * u) % (K * p) =
        (s * p * uK + r * K * up) % (K * p) :=
    tightT_mul_mod K p s r u hKpos hp
  have hTeq : (tightT K p s r * u) % (K * p) = (p * C + rem) % (K * p) := by
    rw [hT, hmod1, hmod2]
  have hCle : C ≤ K - 2 := hCdef ▸ hC2
  have hCge : 1 ≤ C := hCdef ▸ hC1
  have hpc_ge : p ≤ p * C := Nat.le_mul_of_pos_right p hCge
  have hpc_le : p * C ≤ p * (K - 2) := Nat.mul_le_mul_left p hCle
  have hrem_le : rem ≤ p - 1 := Nat.le_pred_of_lt hrem_lt
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt hp
  have hsucc : Nat.succ (K - 2) = K - 1 := by omega
  have hbound : p * (K - 2) + (p - 1) = (K - 1) * p - 1 := by
    have hsplit : p * (K - 2) + (p - 1) = p * (K - 2) + p - 1 :=
      (Nat.add_sub_assoc hp1 (p * (K - 2))).symm
    have hmul : p * (K - 2) + p = p * (K - 1) := by
      rw [← Nat.mul_succ, hsucc]
    have hcomm : p * (K - 1) = (K - 1) * p := Nat.mul_comm _ _
    rw [hsplit, hmul, hcomm]
  have hsum_le : p * C + rem ≤ (K - 1) * p - 1 := by
    have : p * C + rem ≤ p * (K - 2) + (p - 1) := Nat.add_le_add hpc_le hrem_le
    rwa [hbound] at this
  have hKp_pos : 0 < (K - 1) * p :=
    Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : 1 < 3) hK)) hp
  have hsum_lt : p * C + rem < (K - 1) * p :=
    Nat.lt_of_le_pred hKp_pos hsum_le
  have hsum_ge : p ≤ p * C + rem := le_trans hpc_ge (Nat.le_add_right _ _)
  have hsum_lt_q : p * C + rem < K * p :=
    lt_of_lt_of_le hsum_lt (Nat.mul_le_mul_right p (Nat.sub_le K 1))
  have hmod_id : (p * C + rem) % (K * p) = p * C + rem :=
    Nat.mod_eq_of_lt hsum_lt_q
  rw [hTeq, hmod_id]
  exact ⟨hsum_ge, hsum_lt⟩

theorem hasTimeWitness_of_tightC {n p s r : ℕ} {u : Fin n → ℕ}
    (hn : 2 ≤ n) (hp : 0 < p)
    (hC1 : ∀ i, 1 ≤ tightC (n + 1) p s r (u i))
    (hC2 : ∀ i, tightC (n + 1) p s r (u i) ≤ n - 1) :
    hasTimeWitness (n + 1) p u := by
  have hK : 3 ≤ n + 1 := by omega
  have hq : 0 < (n + 1) * p := Nat.mul_pos (by omega) hp
  refine ⟨tightT (n + 1) p s r, Nat.mod_lt _ hq, fun i => ?_⟩
  have hcast : ((tightT (n + 1) p s r : ℝ) * (u i : ℝ) / ((n + 1) * p : ℕ)) =
      (((tightT (n + 1) p s r * u i : ℕ) : ℝ) / ((n + 1) * p : ℕ)) := by
    push_cast; rfl
  rw [hcast, le_distToInt_nat_div_iff n (tightT (n + 1) p s r) (u i)
    ((n + 1) * p) hq]
  unfold distToIntNat
  have hC2' : tightC (n + 1) p s r (u i) ≤ (n + 1) - 2 := by
    have h : n - 1 = (n + 1) - 2 := by omega
    rw [← h]
    exact hC2 i
  have hres := tight_lift_residue (K := n + 1) (p := p) (s := s) (r := r)
    (u := u i) hK hp (hC1 i) hC2'
  have hlt : (tightT (n + 1) p s r * u i) % ((n + 1) * p) < n * p := by
    have hmul : (n + 1 - 1) * p = n * p := by rw [Nat.add_sub_cancel]
    rw [← hmul]
    exact hres.2
  have hmin :
      p ≤ min ((tightT (n + 1) p s r * u i) % ((n + 1) * p))
        ((n + 1) * p - (tightT (n + 1) p s r * u i) % ((n + 1) * p)) := by
    apply le_min
    · exact hres.1
    · set rem := (tightT (n + 1) p s r * u i) % ((n + 1) * p)
      have hadd : rem + p ≤ n * p + p :=
        Nat.add_le_add_right (Nat.le_of_lt hlt) p
      have hnp : n * p + p = (n + 1) * p := by ring
      have : rem + p ≤ (n + 1) * p := hnp ▸ hadd
      exact Nat.le_sub_of_add_le (add_comm rem p ▸ this)
  exact Nat.mul_le_mul_left (n + 1) hmin

theorem linPatterns_spec {p K : ℕ} (h : linPatterns p K = true) :
    ∀ a < K, ∃ r < p, ∀ i < K - 1,
      tightPi K p r (i + 1) = a * (i + 1) % K := by
  unfold linPatterns at h
  intro a ha
  have hall := List.all_eq_true.mp h
  have hany := hall a (List.mem_range.mpr ha)
  obtain ⟨r, hrMem, hr⟩ := List.any_eq_true.mp hany
  refine ⟨r, List.mem_range.mp hrMem, fun i hi => ?_⟩
  have hdec := (List.all_eq_true.mp hr) i (List.mem_range.mpr hi)
  simpa [tightPi, decide_eq_true_eq] using hdec

theorem hasFewExceptionPrime_of_succ {n p : ℕ} {u : Fin n → ℕ}
    (hn : 1 ≤ n) (hK : Nat.Prime (n + 1))
    (h1 : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ (n + 1) ∣ u i).card)
    (h2 : (Finset.univ.filter fun i : Fin n => ¬ (n + 1) ∣ u i).card < n)
    (he : (Finset.univ.filter fun i : Fin n => ¬ (n + 1) ∣ u i).card * 2 < n + 1) :
    hasFewExceptionPrime n (n + 1) p u :=
  ⟨n + 1, hK, dvd_mul_right _ _, h1, h2,
    few_except_succ_bound hn h1 h2 he⟩

theorem zmod_val_mid {K : ℕ} [NeZero K] (hK : 2 ≤ K) {x : ZMod K}
    (h0 : x ≠ 0) (h1 : x ≠ -1) :
    1 ≤ x.val ∧ x.val ≤ K - 2 := by
  have hne0 : x.val ≠ 0 := fun hz => h0 ((ZMod.val_eq_zero x).mp hz)
  have hneg : ((K - 1 : ℕ) : ZMod K) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hne1 : x.val ≠ K - 1 := by
    intro h
    have hx : (x.val : ZMod K) = x := ZMod.natCast_zmod_val x
    exact h1 (hx.symm.trans (h ▸ hneg))
  have hlt : x.val < K := ZMod.val_lt x
  omega

theorem add_mod_of_mod_right (a b n : ℕ) :
    (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Canonical tight-orbit lifts (`u i ≡ i+1 (mod p)`) are ext-proper at level `K`. -/
theorem tight_lifts_extProper {K p : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hp : 0 < p) (hlin : linPatterns p K = true)
    {u : Fin (K - 1) → ℕ}
    (htight : ∀ i, u i % p = i.val + 1) :
    isExtProper K p u := by
  have hn : 1 ≤ K - 1 := by omega
  have hn2 : 2 ≤ K - 1 := by omega
  have hKK : K - 1 + 1 = K := Nat.sub_add_cancel (by omega : 1 ≤ K)
  have hallK : ∀ i : Fin (K - 1), (K - 1 + 1) ∣ u i ↔ K ∣ u i := fun i => by
    rw [hKK]
  by_cases hall : ∀ i : Fin (K - 1), K ∣ u i
  · have hall' : ∀ i, (K - 1 + 1) ∣ u i := fun i => (hallK i).mpr (hall i)
    have hprop := isProper_of_all_dvd_succ (n := K - 1) (p := p) hn hall'
    rw [hKK] at hprop
    exact Or.inl hprop
  by_cases hnone : ∀ i : Fin (K - 1), ¬ K ∣ u i
  · have hnone' : ∀ i, ¬ (K - 1 + 1) ∣ u i := fun i => by
      rw [hKK]; exact hnone i
    have htw := hasTimeWitness_of_no_zero_mod_succ (n := K - 1) hn hp hnone'
    rw [hKK] at htw
    exact Or.inl (Or.inr htw)
  push Not at hall
  push Not at hnone
  obtain ⟨j0, hj0⟩ := hnone
  obtain ⟨i1, hi1⟩ := hall
  let E := Finset.univ.filter fun i : Fin (K - 1) => ¬ K ∣ u i
  have hEeq :
      (Finset.univ.filter fun i : Fin (K - 1) => ¬ (K - 1 + 1) ∣ u i) = E := by
    ext i; simp [E, hKK]
  have h1 : 1 ≤ E.card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩)
  have h2 : E.card < K - 1 := by
    have hsub : E ⊆ Finset.univ.erase j0 := by
      intro i hi
      have hne : ¬ K ∣ u i := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hji
      subst hji
      exact hne hj0
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.univ.erase j0).card = K - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      omega
    have : E.card ≤ K - 2 := hle.trans_eq hcard
    omega
  by_cases hfew : E.card * 2 < K
  · have hP : Nat.Prime (K - 1 + 1) := by rw [hKK]; exact Fact.out
    have hfew' : E.card * 2 < K - 1 + 1 := by rw [hKK]; exact hfew
    have hfewP := hasFewExceptionPrime_of_succ (n := K - 1) (p := p) hn hP
      (by rwa [hEeq]) (by rwa [hEeq]) (by rwa [hEeq])
    rw [hKK] at hfewP
    exact Or.inr hfewP
  · let v : Fin (K - 1) → ZMod K := fun i => (u i : ZMod K)
    have hv0 : ∃ i, v i = 0 := by
      refine ⟨j0, ?_⟩
      simpa [v, ZMod.natCast_eq_zero_iff] using hj0
    have hvne : ∃ i, v i ≠ 0 := by
      refine ⟨i1, ?_⟩
      simpa [v, ZMod.natCast_eq_zero_iff] using hi1
    obtain ⟨sU, rU, hs⟩ := prop41 hK v hv0 hvne
    let sN := (sU : ZMod K).val
    let rK := (rU : ZMod K).val
    have hsN : (sN : ZMod K) = (sU : ZMod K) :=
      ZMod.natCast_zmod_val (sU : ZMod K)
    have hrK : (rK : ZMod K) = (rU : ZMod K) :=
      ZMod.natCast_zmod_val (rU : ZMod K)
    have hrKlt : rK < K := ZMod.val_lt _
    obtain ⟨rP, _hrPlt, hπ⟩ := linPatterns_spec hlin rK hrKlt
    have hCeq : ∀ i, tightC K p sN rP (u i) =
        ((sU : ZMod K) * v i + (rU : ZMod K) * tightIdx i).val := by
      intro i
      have hπi : tightPi K p rP (i.val + 1) = rK * (i.val + 1) % K :=
        hπ i.val (by have := i.isLt; omega)
      have hnat : tightC K p sN rP (u i) =
          (sN * (u i % K) + rK * (i.val + 1)) % K := by
        unfold tightC
        rw [htight i, hπi, add_mod_of_mod_right]
      have hx :
          (sU : ZMod K) * v i + (rU : ZMod K) * tightIdx i =
            ((sN * (u i % K) + rK * (i.val + 1) : ℕ) : ZMod K) := by
        simp only [v, tightIdx]
        rw [← hsN, ← hrK]
        rw [Nat.cast_add (sN * (u i % K)), Nat.cast_mul sN, Nat.cast_mul rK,
          ZMod.natCast_mod (u i) K]
      rw [hnat, hx, ZMod.val_natCast]
    have hC1 : ∀ i, 1 ≤ tightC K p sN rP (u i) := fun i => by
      rw [hCeq]
      exact (zmod_val_mid (by omega : 2 ≤ K) (hs i).1 (hs i).2).1
    have hC2 : ∀ i, tightC K p sN rP (u i) ≤ (K - 1) - 1 := fun i => by
      rw [hCeq]
      have : K - 1 - 1 = K - 2 := by omega
      rw [this]
      exact (zmod_val_mid (by omega : 2 ≤ K) (hs i).1 (hs i).2).2
    have hC1' : ∀ i, 1 ≤ tightC (K - 1 + 1) p sN rP (u i) := fun i => by
      simpa [hKK] using hC1 i
    have hC2' : ∀ i, tightC (K - 1 + 1) p sN rP (u i) ≤ (K - 1) - 1 := fun i => by
      simpa [hKK] using hC2 i
    have htw := hasTimeWitness_of_tightC (n := K - 1) hn2 hp hC1' hC2'
    rw [hKK] at htw
    exact Or.inl (Or.inr htw)

/-! ### Orbit normalisation (idea B, step 5) -/

theorem mul_neg_mod {a r p : ℕ} (hp : 0 < p) (hr : r ≤ p) (hne : (a * r) % p ≠ 0) :
    (a * (p - r)) % p = p - (a * r) % p := by
  have hsum : a * (p - r) + a * r = a * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  have hmod : ((a * (p - r)) % p + (a * r) % p) % p = 0 := by
    rw [← Nat.add_mod, hsum, Nat.mul_comm a p, Nat.mul_mod_right]
  set s1 := (a * (p - r)) % p
  set s2 := (a * r) % p
  have hlt1 : s1 < p := Nat.mod_lt _ hp
  have hlt2 : s2 < p := Nat.mod_lt _ hp
  have hpos : 0 < s2 := Nat.pos_of_ne_zero hne
  have hsum_lt : s1 + s2 < p + p := Nat.add_lt_add hlt1 hlt2
  have hsum_pos : 0 < s1 + s2 := by omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk1 : k = 1 := by
    have hkpos : 0 < k := by
      have : 0 < p * k := by rwa [← hk]
      exact Nat.pos_of_mul_pos_left this
    have hklt : k < 2 := by
      have : p * k < p * 2 := by
        rw [← hk, Nat.mul_two]
        exact hsum_lt
      exact (Nat.mul_lt_mul_left hp).mp this
    omega
  have hsum_eq : s1 + s2 = p := by rw [hk, hk1, mul_one]
  omega

/-- Signed residue `± c·k (mod p)`. -/
def tightSignedRes (p c k : ℕ) (neg : Bool) : ℕ :=
  let r := c * k % p
  if neg then (p - r) % p else r

theorem unitScale_mod_p {n ell p a : ℕ} (u : Fin n → ℕ) (i : Fin n) :
    unitScale ell p a u i % p = (a * (u i % p)) % p := by
  unfold unitScale
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell), Nat.mul_mod_mod]

/-- A signed permutation of `c·(1,…,n)` modulo `p` cannot be ext-improper at level `K`. -/
theorem not_isExtImproper_of_tightOrbit {K p : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hp : Nat.Prime p) (hKp : K < p) (hcop : Nat.Coprime K p)
    (hlin : linPatterns p K = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin (K - 1))} {ε : Fin (K - 1) → Bool}
    {u : Fin (K - 1) → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i))
    (hu : isExtImproper K p u) : False := by
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨a, ha_cop, ha_one⟩ :=
    exists_unit_mul_mod_eq_one (ell := K) (p := p) (x := c) hp1 hcop hc
  let u1 := unitScale K p a u
  have hu1 : isExtImproper K p u1 :=
    isExtImproper_unitScale (by omega : 0 < K) hp.pos ha_cop hu
  let flip : Fin (K - 1) → Bool := fun j => ε (σ.symm j)
  let u2 := signFlip K p flip u1
  have hu2 : isExtImproper K p u2 := isExtImproper_signFlip flip hu1
  let u3 := u2 ∘ σ
  have hu3 : isExtImproper K p u3 := isExtImproper_comp_perm σ hu2
  have htight : ∀ i, u3 i % p = i.val + 1 := by
    intro i
    have hi : i.val + 1 < p := by
      have := i.isLt
      omega
    have hflip : flip (σ i) = ε i := by simp [flip]
    have hr0 : c * (i.val + 1) % p ≠ 0 := by
      intro h
      have hd := Nat.dvd_of_mod_eq_zero h
      rcases hp.dvd_mul.mp hd with hdc | hik
      · exact hp.not_dvd_one (hc.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdc)
      · have : i.val + 1 = 0 := Nat.eq_zero_of_dvd_of_lt hik hi
        omega
    have hscale : (a * (c * (i.val + 1) % p)) % p = i.val + 1 := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, ha_one, Nat.one_mul,
        Nat.mod_mod, Nat.mod_eq_of_lt hi]
    have hsf : signFlip K p flip u1 (σ i) % p =
        if flip (σ i) then p - u1 (σ i) % p else u1 (σ i) % p := by
      unfold signFlip
      split_ifs with hf
      · exact sub_mod_prime (hu1.1 (σ i))
      · rfl
    change signFlip K p flip u1 (σ i) % p = i.val + 1
    rw [hsf, hflip, unitScale_mod_p u (σ i), horbit i]
    cases hε : ε i
    · simp only [tightSignedRes, Bool.false_eq_true, ↓reduceIte]
      exact hscale
    · simp only [tightSignedRes, ↓reduceIte]
      set r := c * (i.val + 1) % p
      have hrlt : r < p := Nat.mod_lt _ hp.pos
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hrmod : (p - r) % p = p - r := Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hrpos)
      have hane : (a * r) % p ≠ 0 := by
        have : (a * r) % p = i.val + 1 := hscale
        omega
      rw [hrmod, mul_neg_mod hp.pos (Nat.le_of_lt hrlt) hane]
      have : (a * r) % p = i.val + 1 := hscale
      rw [this]
      omega
  have hprop : isExtProper K p u3 :=
    tight_lifts_extProper hK hp.pos hlin htight
  exact hu3.2 hprop

/-- Residues in the signed unit-orbit of `(1,…,n)` are ext-proper at level `K`. -/
theorem tight_orbit_extProper {K p : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hp : Nat.Prime p) (hKp : K < p) (hcop : Nat.Coprime K p)
    (hlin : linPatterns p K = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin (K - 1))} {ε : Fin (K - 1) → Bool}
    {u : Fin (K - 1) → ℕ}
    (hB : ∀ i, inB K p (u i))
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    isExtProper K p u := by
  by_contra hnp
  exact not_isExtImproper_of_tightOrbit hK hp hKp hcop hlin hc horbit ⟨hB, hnp⟩

/-- Smoke: n = 4, K = 5, p = 23 is above `n K = 20`, so Lemma 4.3 applies. -/
example : linPatterns 23 5 = true :=
  linPatterns_of_mul_lt (by omega) (by omega)

end LonelyRunner

