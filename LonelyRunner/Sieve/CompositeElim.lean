module

public import LonelyRunner.Sieve.Lifting
public import LonelyRunner.Sieve.PrimeGate
public import LonelyRunner.Sieve.Symmetry
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Few-Exception Prime Shifts, Extended Properness, and CRT Level Factoring

Formalizes the frontier sieve elimination tools of Allikvere (`arXiv:2609.02604`) §4.4
(Lemmas 4.5, 4.6, Proposition 4.7) for arbitrary `n ≥ 3`:

* `hasLR_of_few_exceptions` (Allikvere Lemma 4.6): if a prime `d` divides all speeds except
  `e` exceptions (`1 ≤ e < n`) satisfying `e * ((2 * d - 1) / (n + 1) + 1) < d`, and
  `LonelyRunnerPosInt (n - e) (1 / (n - e + 1))` holds, then `HasLR v`.
* `hasFewExceptionPrime`, `isExtProper`, `isExtImproper`: extends `(n, ℓ, p)`-properness with
  the few-exception shift criterion (which depends only on residues modulo `ℓp`).
* `dvd_speedProd_of_not_hasLR_of_no_extImproper`: prime gate for `isExtImproper`.
* `isExtImproper_comp_perm`, `isExtImproper_signFlip`, `isExtImproper_unitScale`,
  `exists_canonical_extImproper_primePow`: full orbit normalization for `isExtImproper`.
* `isImproper_of_dvd_level`, `isExtImproper_of_dvd_level`, `crt_lift_factors_improper`
  (Allikvere Lemma 4.5): composite levels `ℓ = f₁ * f₂` factor along divisors and CRT.
* `hasTimeWitness_tight_tuple`: the tight orbit `(1, 2, …, n)` always has a witness at
  level `n + 1` (time `t = p`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Allikvere Lemma 4.6: Few-exception prime shift for arbitrary `n` -/

/-- Bad-shift bound for a single exception speed `v₀` coprime to `d`:
at most `(2 * d - 1) / (n + 1) + 1` shifts `q ∈ {0, …, d - 1}` can make
`distToInt (v₀ * (t₀ + q / d)) < 1 / (n + 1)`. -/
theorem card_bad_shifts_le {n d v₀ : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime v₀ d) (t₀ : ℝ) :
    ((Finset.range d).filter fun q : ℕ =>
      distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / (n + 1)).card ≤
      (2 * d - 1) / (n + 1) + 1 := by
  classical
  set B : Finset ℕ := (Finset.range d).filter fun q : ℕ =>
    distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / (n + 1)
  rcases B.eq_empty_or_nonempty with hB_emp | hB_ne
  · simp [hB_emp]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let z : ℕ → ℤ := fun q =>
    (d : ℤ) * round ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) - (q : ℤ) * (v₀ : ℤ)
  -- `z` is injective on `Finset.range d` because `Nat.Coprime v₀ d`.
  have hz_inj : Set.InjOn z (B : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁_lt : q₁ < d := Finset.mem_range.mp (Finset.mem_filter.mp hq₁).1
    have hq₂_lt : q₂ < d := Finset.mem_range.mp (Finset.mem_filter.mp hq₂).1
    wlog hle : q₂ ≤ q₁ generalizing q₁ q₂
    · exact (this hq₂ hq₁ heq.symm hq₂_lt hq₁_lt (by omega)).symm
    have hsub : ((q₁ - q₂ : ℕ) : ℤ) * (v₀ : ℤ) =
        (d : ℤ) * (round ((v₀ : ℝ) * (t₀ + (q₁ : ℝ) / d)) -
                   round ((v₀ : ℝ) * (t₀ + (q₂ : ℝ) / d))) := by
      have hcast : ((q₁ - q₂ : ℕ) : ℤ) = (q₁ : ℤ) - (q₂ : ℤ) := Nat.cast_sub hle
      dsimp only [z] at heq
      rw [hcast, sub_mul, mul_sub]
      linarith
    have hdvd_Z : (d : ℤ) ∣ (((q₁ - q₂) * v₀ : ℕ) : ℤ) := by
      refine ⟨round ((v₀ : ℝ) * (t₀ + (q₁ : ℝ) / d)) -
              round ((v₀ : ℝ) * (t₀ + (q₂ : ℝ) / d)), ?_⟩
      push_cast; exact hsub
    have hdvd_N : d ∣ (q₁ - q₂) * v₀ := Int.natCast_dvd_natCast.mp hdvd_Z
    have hdvd_q : d ∣ q₁ - q₂ := hcop.symm.dvd_of_dvd_mul_right hdvd_N
    rcases Nat.eq_zero_or_pos (q₁ - q₂) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd_q; omega
  -- Every `z q` for `q ∈ B` lies within `< d / (n + 1)` of `α = d * v₀ * t₀`.
  let α : ℝ := (d : ℝ) * (v₀ : ℝ) * t₀
  have hz_close : ∀ q ∈ B, |α - (z q : ℝ)| < (d : ℝ) / ((n : ℝ) + 1) := by
    intro q hq
    have hlt := (Finset.mem_filter.mp hq).2
    rw [distToInt_eq_abs_sub_round] at hlt
    have hdiff : α - (z q : ℝ) =
        (d : ℝ) * ((v₀ : ℝ) * (t₀ + (q : ℝ) / d) - (round ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) : ℝ)) := by
      dsimp only [α, z]
      push_cast
      field_simp [hd_ne]
      ring
    rw [hdiff, abs_mul, abs_of_pos hd_pos]
    calc (d : ℝ) * |(v₀ : ℝ) * (t₀ + (q : ℝ) / d) - round ((v₀ : ℝ) * (t₀ + (q : ℝ) / d))|
        < (d : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left hlt hd_pos
      _ = (d : ℝ) / ((n : ℝ) + 1) := by ring
  -- Bound `|B| = |Z| ≤ z_max - z_min + 1` using `Z ⊆ Icc z_min z_max`.
  set Z : Finset ℤ := B.image z
  have hZ_card : Z.card = B.card := Finset.card_image_of_injOn hz_inj
  have hZ_ne : Z.Nonempty := hB_ne.image z
  let zmin : ℤ := Z.min' hZ_ne
  let zmax : ℤ := Z.max' hZ_ne
  have hzmin_mem : zmin ∈ Z := Finset.min'_mem Z hZ_ne
  have hzmax_mem : zmax ∈ Z := Finset.max'_mem Z hZ_ne
  have hZ_sub : Z ⊆ Finset.Icc zmin zmax := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le Z x hx, Finset.le_max' Z x hx⟩
  have hcard_le_Icc : Z.card ≤ (Finset.Icc zmin zmax).card := Finset.card_le_card hZ_sub
  have hIcc_card : ((Finset.Icc zmin zmax).card : ℤ) = zmax + 1 - zmin := by
    rw [Int.card_Icc]
    have hle : zmin ≤ zmax := Finset.min'_le Z zmax hzmax_mem
    omega
  have hcard_le_R : (B.card : ℝ) - 1 ≤ (zmax : ℝ) - (zmin : ℝ) := by
    have h1 : (B.card : ℤ) ≤ zmax + 1 - zmin := by
      rw [← hZ_card, ← hIcc_card]
      exact_mod_cast hcard_le_Icc
    have h1R : (B.card : ℝ) ≤ (zmax : ℝ) + 1 - (zmin : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨qmin, hqminB, hqmin_eq⟩ := Finset.mem_image.mp hzmin_mem
  obtain ⟨qmax, hqmaxB, hqmax_eq⟩ := Finset.mem_image.mp hzmax_mem
  have hgap_lt : (zmax : ℝ) - (zmin : ℝ) < 2 * (d : ℝ) / ((n : ℝ) + 1) := by
    have h1 := hz_close qmin hqminB
    have h2 := hz_close qmax hqmaxB
    rw [hqmin_eq] at h1
    rw [hqmax_eq] at h2
    have habs : (zmax : ℝ) - (zmin : ℝ) ≤ |α - (zmin : ℝ)| + |α - (zmax : ℝ)| := by
      have htri := abs_sub_le (zmax : ℝ) α (zmin : ℝ)
      have hsym : |(zmax : ℝ) - α| = |α - (zmax : ℝ)| := abs_sub_comm _ _
      linarith [le_abs_self ((zmax : ℝ) - (zmin : ℝ))]
    have htwo : 2 * (d : ℝ) / ((n : ℝ) + 1) = (d : ℝ) / ((n : ℝ) + 1) + (d : ℝ) / ((n : ℝ) + 1) := by
      ring
    linarith
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
  have hlt_R : ((B.card - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) < 2 * (d : ℝ) := by
    have hcast : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
      rw [Nat.cast_sub hB_pos]; simp
    rw [hcast]
    have hlt2 : (B.card : ℝ) - 1 < 2 * (d : ℝ) / ((n : ℝ) + 1) := lt_of_le_of_lt hcard_le_R hgap_lt
    exact (lt_div_iff₀ hn1_pos).mp hlt2
  have hlt_N : (B.card - 1) * (n + 1) < 2 * d := by
    have hcast : (((B.card - 1) * (n + 1) : ℕ) : ℝ) < ((2 * d : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hle_div : B.card - 1 ≤ (2 * d - 1) / (n + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

/-- **Allikvere Lemma 4.6 (Few-exception prime shift for arbitrary `n`):**
Let `v : Fin n → ℕ` be injective positive speeds and `d` a prime. Let `e` be the number of
coordinates not divisible by `d`. If `1 ≤ e < n`, `e * ((2 * d - 1) / (n + 1) + 1) < d`, and
`LonelyRunnerPosInt (n - e) (1 / (n - e + 1))` holds, then `HasLR v`. -/
theorem hasLR_of_few_exceptions {n d : ℕ} (hd : Nat.Prime d)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (_he_pos : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card)
    (he_lt : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card < n)
    (hcount : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card *
      ((2 * d - 1) / (n + 1) + 1) < d)
    (Hsmall : LonelyRunnerPosInt
      (n - (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card)
      ((1 : ℝ) / ((n - (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card : ℕ) + 1))) :
    HasLR v := by
  classical
  set E : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ d ∣ v i
  set D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d ∣ v i
  have hDE_card : D.card + E.card = n := by
    have hdisj : Disjoint D E := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hunion : D ∪ E = Finset.univ := by
      ext i; simp only [D, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em (d ∣ v i)]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hD_card : D.card = n - E.card := by omega
  -- Apply `Hsmall` to the `n - E.card` speeds divisible by `d`.
  let φ : Fin (n - E.card) ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let w : Fin (n - E.card) → ℕ := fun j => v (φ j).1
  have hw_inj : Function.Injective w := fun j₁ j₂ h =>
    φ.injective (Subtype.ext (hinj h))
  have hw_pos : ∀ j, 0 < w j := fun j => hpos (φ j).1
  obtain ⟨t₀, ht₀_pos, ht₀_gap⟩ := Hsmall w hw_inj hw_pos
  have hD_gap : ∀ i ∈ D, (1 : ℝ) / (n + 1) ≤ distToInt ((v i : ℝ) * t₀) := by
    intro i hi
    have hle_gap : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (((n - E.card : ℕ) : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hle : n - E.card ≤ n := Nat.sub_le n E.card
      have hleR : ((n - E.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have hgi := ht₀_gap (φ.symm ⟨i, hi⟩)
    have hweq : w (φ.symm ⟨i, hi⟩) = v i := by
      dsimp only [w]; rw [Equiv.apply_symm_apply]
    rw [hweq] at hgi
    exact le_trans hle_gap hgi
  -- Union bound over bad shifts for the `E.card` exceptions.
  let B : Fin n → Finset ℕ := fun i =>
    (Finset.range d).filter fun q =>
      distToInt ((v i : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / (n + 1)
  have hB_bound : ∀ i ∈ E, (B i).card ≤ (2 * d - 1) / (n + 1) + 1 := by
    intro i hi
    have hndvd : ¬ d ∣ v i := (Finset.mem_filter.mp hi).2
    have hcop : Nat.Coprime (v i) d := (hd.coprime_iff_not_dvd.mpr hndvd).symm
    exact card_bad_shifts_le (by have := hd.two_le; omega) hcop t₀
  have hunion_lt : (E.biUnion B).card < (Finset.range d).card := by
    calc (E.biUnion B).card
        ≤ ∑ i ∈ E, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ E, ((2 * d - 1) / (n + 1) + 1) := Finset.sum_le_sum hB_bound
      _ = E.card * ((2 * d - 1) / (n + 1) + 1) := by simp
      _ < d := hcount
      _ = (Finset.range d).card := (Finset.card_range d).symm
  have hdiff_ne : (Finset.range d \ E.biUnion B).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => by
      have := Finset.card_le_card hsub; omega
  obtain ⟨q, hq_mem⟩ := hdiff_ne
  obtain ⟨hq_rng, hq_not⟩ := Finset.mem_sdiff.mp hq_mem
  refine ⟨t₀ + (q : ℝ) / d, by positivity, fun i => ?_⟩
  by_cases hdi : d ∣ v i
  · -- Speed `v i` is divisible by `d`, so shifting by `q / d` adds an integer.
    obtain ⟨m, hm⟩ := hdi
    have hshift : (v i : ℝ) * (t₀ + (q : ℝ) / d) = (v i : ℝ) * t₀ + ((m * q : ℕ) : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
      rw [hm]; push_cast; field_simp [hd_ne]
    rw [hshift, distToInt_add_natCast]
    exact hD_gap i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨m, hm⟩⟩)
  · -- Exception speed `i ∈ E`: `q ∉ B i`.
    have hiE : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
    have hq_not_Bi : q ∉ B i := fun h =>
      hq_not (Finset.mem_biUnion.mpr ⟨i, hiE, h⟩)
    by_contra hlt
    push Not at hlt
    exact hq_not_Bi (Finset.mem_filter.mpr ⟨hq_rng, hlt⟩)

/-! ### Extended properness & prime gate (Allikvere Lemma 2.2(ii) / Prop. 4.7) -/

/-- A residue tuple `v : Fin n → ℕ` at level `ℓp` admits a few-exception prime shift
(Allikvere Lemma 4.6) via some prime `d ∣ ℓp`. -/
def hasFewExceptionPrime (n ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  ∃ d : ℕ, Nat.Prime d ∧ d ∣ ell * p ∧
    1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card ∧
    (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card < n ∧
    (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card *
      ((2 * d - 1) / (n + 1) + 1) < d

/-- Extended `(n, ℓ, p)`-properness: either ordinary properness (GCD obstruction or grid
time witness) or a few-exception prime shift via a prime divisor `d ∣ ℓp`. -/
def isExtProper {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  isProper ell p v ∨ hasFewExceptionPrime n ell p v

/-- Extended `(n, ℓ, p)`-improperness: residues in `B(ℓ, p)` that are not extended-proper. -/
def isExtImproper {n : ℕ} (ell p : ℕ) (v : Fin n → ℕ) : Prop :=
  (∀ i, inB ell p (v i)) ∧ ¬ isExtProper ell p v

theorem isImproper_of_isExtImproper {n ell p : ℕ} {v : Fin n → ℕ}
    (h : isExtImproper ell p v) : isImproper ell p v :=
  ⟨h.1, fun hp => h.2 (Or.inl hp)⟩

/-- For `d ∣ q`, divisibility by `d` is invariant under reduction modulo `q`. -/
theorem dvd_mod_iff_of_dvd {d q x : ℕ} (hdq : d ∣ q) :
    d ∣ x % q ↔ d ∣ x := by
  have hdecomp : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
  constructor
  · intro h; rw [hdecomp]; exact Nat.dvd_add (hdq.mul_right _) h
  · intro h
    have hsub : x % q = x - q * (x / q) := by omega
    rw [hsub]; exact Nat.dvd_sub h (hdq.mul_right _)

/-- Extended properness lifts along `m = c * ℓ` (`I_ext(n, cℓ, p) ⊆ δ_{cℓ} I_ext(n, ℓ, p)`). -/
theorem isExtImproper_of_mod {n ell p c : ℕ} (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    {u : Fin n → ℕ} (h : isExtImproper (c * ell) p u) :
    isExtImproper ell p (fun i => u i % (ell * p)) := by
  have himp := isImproper_of_mod hell hp hc (isImproper_of_isExtImproper h)
  refine ⟨himp.1, ?_⟩
  rintro (hprop | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩)
  · exact himp.2 hprop
  · apply h.2
    right
    have hd_new : d ∣ (c * ell) * p := by
      have : ell * p ∣ (c * ell) * p := by rw [mul_assoc]; exact dvd_mul_left _ _
      exact hd_dvd.trans this
    have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i % (ell * p)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    refine ⟨d, hd_prime, hd_new, ?_, ?_, ?_⟩ <;> rw [hfilt_eq] <;> assumption

/-- **Extended Prime Gate (Allikvere Lemma 2.2(ii) / Prop. 4.7):**
If `n ≥ 3`, all smaller `LonelyRunnerPosInt m (1 / (m + 1))` hold for `m < n`, and there is
no `(n, ℓ, p)`-extended-improper tuple, then every injective positive counterexample has
`p ∣ speedProd v`. -/
theorem dvd_speedProd_of_not_hasLR_of_no_extImproper
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ p ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ n * speedProd v' := by
        have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)
  let r : Fin n → ℕ := fun i => v' i % (ell * p)
  have hB : ∀ i, inB ell p (r i) := fun i =>
    inB_of_mod hp hell fun hpdiv => hnd' (dvd_speedProd hpdiv)
  have hext : isExtProper ell p r := by
    have hni := hI r
    unfold isExtImproper at hni
    exact of_not_not ((not_and.mp hni) hB)
  rcases hext with (hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩
  · obtain ⟨i, hi⟩ := hgcd
    have hne := gcd_gcdExcept_mod_ne_one hi
    have hg2 := two_le_gcdExcept_of_gcd_ne_one hell hp hpos' (by omega) hne
    have Hn1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h := Hprev (n - 1) (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel (by omega)]
      simpa [hcast] using h
    exact hnot' (hasLR_of_gcdExcept_moving hn Hn1 hinj' hpos' hprim hg2)
  · have hwit' : hasTimeWitness ell p v' := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v' i) ell p] at this
    exact hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hp) hwit')
  · -- Few-exception prime shift transfers directly from `r = v' % (ell * p)` to `v'`!
    have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot' (hasLR_of_few_exceptions hd_prime hinj' hpos' h1 h2 h3
      (Hprev _ (by omega)))

/-! ### Orbit symmetries for `isExtImproper` -/

theorem hasFewExceptionPrime_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) :
    hasFewExceptionPrime n ell p (v ∘ σ) ↔ hasFewExceptionPrime n ell p v := by
  have hcard : ∀ d : ℕ,
      (Finset.univ.filter fun i : Fin n => ¬ d ∣ (v ∘ σ) i).card =
      (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card := fun d => by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp] using (Finset.mem_filter.mp hj).2⟩, Equiv.apply_symm_apply σ j⟩
  unfold hasFewExceptionPrime
  constructor
  · rintro ⟨d, hp, hd, h1, h2, h3⟩
    exact ⟨d, hp, hd, hcard d ▸ h1, hcard d ▸ h2, hcard d ▸ h3⟩
  · rintro ⟨d, hp, hd, h1, h2, h3⟩
    exact ⟨d, hp, hd, (hcard d).symm ▸ h1, (hcard d).symm ▸ h2, (hcard d).symm ▸ h3⟩

theorem isExtImproper_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (h : isExtImproper ell p v) :
    isExtImproper ell p (v ∘ σ) := by
  have himp := isImproper_comp_perm σ (isImproper_of_isExtImproper h)
  refine ⟨himp.1, ?_⟩
  rintro (hprop | hfew)
  · exact himp.2 hprop
  · exact h.2 (Or.inr ((hasFewExceptionPrime_comp_perm σ).mp hfew))

theorem isExtImproper_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (h : isExtImproper ell p v) :
    isExtImproper ell p (signFlip ell p flip v) := by
  have himp := isImproper_signFlip flip (isImproper_of_isExtImproper h)
  refine ⟨himp.1, ?_⟩
  rintro (hprop | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩)
  · exact himp.2 hprop
  · apply h.2; right
    have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ signFlip ell p flip v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold signFlip
      cases flip i
      · simp
      · simp only [↓reduceIte]
        have hle : v i ≤ ell * p := Nat.le_of_lt (h.1 i).1
        constructor
        · intro hnd hdv; exact hnd (Nat.dvd_sub hd_dvd hdv)
        · intro hnd hds
          have hsub : v i = ell * p - (ell * p - v i) := by omega
          exact hnd (hsub ▸ Nat.dvd_sub hd_dvd hds)
    rw [hfilt_eq] at h1 h2 h3
    exact ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩

theorem isExtImproper_unitScale {n ell p a : ℕ} (hell : 0 < ell) (hp : 0 < p)
    (hcop : Nat.Coprime a (ell * p)) {v : Fin n → ℕ} (h : isExtImproper ell p v) :
    isExtImproper ell p (unitScale ell p a v) := by
  have himp := isImproper_unitScale hell hp hcop (isImproper_of_isExtImproper h)
  refine ⟨himp.1, ?_⟩
  rintro (hprop | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩)
  · exact himp.2 hprop
  · apply h.2; right
    have hcop_ad : Nat.Coprime a d := hcop.coprime_dvd_right hd_dvd
    have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ unitScale ell p a v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold unitScale
      rw [dvd_mod_iff_of_dvd hd_dvd]
      exact ⟨fun hnd hdv => hnd (hdv.mul_left a),
        fun hnd hdav => hnd (hcop_ad.symm.dvd_of_dvd_mul_left hdav)⟩
    rw [hfilt_eq] at h1 h2 h3
    exact ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩

/-- **Canonical orbit theorem for `isExtImproper` with prime-power prefix:**
mirrors `Symmetry.exists_canonical_improper_primePow` for extended-improper tuples. -/
theorem exists_canonical_extImproper_primePow {n q k ell_rem p : ℕ}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (_hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (h : ∃ u : Fin n → ℕ, isExtImproper (q ^ k * ell_rem) p u) :
    ∃ u : Fin n → ℕ, isExtImproper (q ^ k * ell_rem) p u ∧
      u ⟨0, by omega⟩ % (q ^ k * p) = 1 ∧
      ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2 := by
  obtain ⟨u0, hu0⟩ := h
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have hell_pos : 0 < q ^ k * ell_rem := Nat.mul_pos hqk_pos hrem
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hex_cop : ∃ i0 : Fin n, Nat.Coprime (u0 i0) (q ^ k) := by
    cases k with
    | zero => exact ⟨⟨0, by omega⟩, by simp⟩
    | succ k' =>
      by_contra hall
      have hdvd_all : ∀ j : Fin n, q ∣ u0 j := by
        intro j; by_contra hndvd
        exact hall ⟨j, (hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (k' + 1)⟩
      have hdvd_ge : q ∣ gcdExcept u0 ⟨0, by omega⟩ :=
        Finset.dvd_gcd fun j _ => hdvd_all j
      have hdvd_lvl : q ∣ (q ^ (k' + 1) * ell_rem) * p :=
        ((dvd_pow_self q (Nat.succ_ne_zero k')).mul_right ell_rem).mul_right p
      have hdvd_gcd := Nat.dvd_gcd hdvd_ge hdvd_lvl
      have hgcd1 := (isImproper_iff.mp (isImproper_of_isExtImproper hu0)).2.1 ⟨0, by omega⟩
      rw [hgcd1] at hdvd_gcd
      exact hq.not_dvd_one hdvd_gcd
  obtain ⟨i0, hi0_cop⟩ := hex_cop
  let u_sw := u0 ∘ Equiv.swap ⟨0, by omega⟩ i0
  have hu_sw : isExtImproper (q ^ k * ell_rem) p u_sw :=
    isExtImproper_comp_perm (Equiv.swap ⟨0, by omega⟩ i0) hu0
  have hu_sw0_eq : u_sw ⟨0, by omega⟩ = u0 i0 := by simp [u_sw]
  have hcop_u0 : Nat.Coprime (u_sw ⟨0, by omega⟩) (q ^ k * p) :=
    (hu_sw0_eq ▸ hi0_cop).mul_right (hp.coprime_iff_not_dvd.mpr (hu_sw.1 ⟨0, by omega⟩).2).symm
  have hqkp_gt1 : 1 < q ^ k * p := by
    calc 1 < p := by omega
      _ = 1 * p := (one_mul p).symm
      _ ≤ q ^ k * p := Nat.mul_le_mul_right p hqk_pos
  obtain ⟨a, ha_cop', ha_one⟩ := exists_unit_mul_mod_eq_one hqkp_gt1 hcop_rem hcop_u0
  have hmul_eq : (q ^ k * ell_rem) * p = ell_rem * (q ^ k * p) := by ring
  have ha_cop : Nat.Coprime a ((q ^ k * ell_rem) * p) := by rw [hmul_eq]; exact ha_cop'
  let u1 := unitScale (q ^ k * ell_rem) p a u_sw
  have hu1 : isExtImproper (q ^ k * ell_rem) p u1 :=
    isExtImproper_unitScale hell_pos hp.pos ha_cop hu_sw
  have hu1_qkp : u1 ⟨0, by omega⟩ % (q ^ k * p) = 1 := by
    change ((a * u_sw ⟨0, by omega⟩) % ((q ^ k * ell_rem) * p)) % (q ^ k * p) = 1
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (q ^ k * p) ell_rem)]
    exact ha_one
  have hu1_zero : u1 ⟨0, by omega⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u1 ⟨0, by omega⟩) (dvd_mul_left p (q ^ k)), hu1_qkp,
        Nat.mod_eq_of_lt (by omega)]
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip (q ^ k * ell_rem) p flip u1
  have hu2 : isExtImproper (q ^ k * ell_rem) p u2 := isExtImproper_signFlip flip hu1
  refine ⟨u2, hu2, ?_, ?_⟩
  · have hflip0 : flip ⟨0, by omega⟩ = false := by
      simp only [flip, hu1_zero, decide_eq_false_iff_not]; omega
    change (if flip ⟨0, by omega⟩ then (q ^ k * ell_rem) * p - u1 ⟨0, by omega⟩
      else u1 ⟨0, by omega⟩) % (q ^ k * p) = 1
    simp [hflip0, hu1_qkp]
  · intro i
    have hBi := hu1.1 i
    have hrpos : 0 < u1 i % p := by
      by_contra h0
      exact hBi.2 (Nat.dvd_of_mod_eq_zero (by omega))
    have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
    change 1 ≤ (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ∧
      (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u1 i % p
    · have hfi : flip i = true := by simp [flip, hgt]
      simp only [hfi, ↓reduceIte]; rw [sub_mod_prime hBi]; omega
    · have hfi : flip i = false := by simp [flip, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Allikvere Lemma 4.5: Divisor projections & CRT factoring of composite levels -/

/-- Improperness descends to every positive divisor `f ∣ ell`. -/
theorem isImproper_of_dvd_level {n f ell p : ℕ} (hf : 0 < f) (hell : 0 < ell) (hp : 0 < p)
    (hdvd : f ∣ ell) {u : Fin n → ℕ} (hu : isImproper ell p u) :
    isImproper f p (fun i => u i % (f * p)) := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc : 0 < c := Nat.pos_of_mul_pos_left hell
  have hu' : isImproper (c * f) p u := by rwa [mul_comm]
  exact isImproper_of_mod hf hp hc hu'

/-- Extended improperness descends to every positive divisor `f ∣ ell`. -/
theorem isExtImproper_of_dvd_level {n f ell p : ℕ} (hf : 0 < f) (hell : 0 < ell) (hp : 0 < p)
    (hdvd : f ∣ ell) {u : Fin n → ℕ} (hu : isExtImproper ell p u) :
    isExtImproper f p (fun i => u i % (f * p)) := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc : 0 < c := Nat.pos_of_mul_pos_left hell
  have hu' : isExtImproper (c * f) p u := by rwa [mul_comm]
  exact isExtImproper_of_mod hf hp hc hu'

/-- **Allikvere Lemma 4.5 (CRT factoring of a composite level `f₁ * f₂`):**
If `Nat.Coprime f₁ f₂`, every extended-improper tuple `u` at level `f₁ * f₂` projects to
compatible extended-improper tuples at levels `f₁` and `f₂` (agreeing mod `p`), and is
uniquely determined by those projections modulo `(f₁ * f₂) * p`. -/
theorem crt_lift_factors_extImproper {n f₁ f₂ p : ℕ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hp : 0 < p) (hcop : Nat.Coprime f₁ f₂)
    {u : Fin n → ℕ} (hu : isExtImproper (f₁ * f₂) p u) :
    isExtImproper f₁ p (fun i => u i % (f₁ * p)) ∧
    isExtImproper f₂ p (fun i => u i % (f₂ * p)) ∧
    (∀ i : Fin n, (u i % (f₁ * p)) % p = (u i % (f₂ * p)) % p) ∧
    (∀ w : Fin n → ℕ, (∀ i, w i < (f₁ * f₂) * p) →
      (∀ i, w i % (f₁ * p) = u i % (f₁ * p)) →
      (∀ i, w i % (f₂ * p) = u i % (f₂ * p)) → w = u) := by
  have hell : 0 < f₁ * f₂ := Nat.mul_pos hf₁ hf₂
  refine ⟨isExtImproper_of_dvd_level hf₁ hell hp (dvd_mul_right f₁ f₂) hu,
    isExtImproper_of_dvd_level hf₂ hell hp (dvd_mul_left f₂ f₁) hu, ?_, ?_⟩
  · intro i
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p f₁), Nat.mod_mod_of_dvd _ (dvd_mul_left p f₂)]
  · intro w hw_lt h1 h2
    have hcrt_uniq : ∀ x y : ℕ, x < (f₁ * f₂) * p → y < (f₁ * f₂) * p →
        y ≤ x → x % (f₁ * p) = y % (f₁ * p) → x % (f₂ * p) = y % (f₂ * p) → x = y := by
      intro x y hx_lt _ hle hm1 hm2
      have hq_eq : Nat.lcm (f₁ * p) (f₂ * p) = (f₁ * f₂) * p := by
        rw [Nat.lcm_mul_right, hcop.lcm_eq_mul]
      have hd1 : f₁ * p ∣ x - y := by
        have hd_x := Nat.div_add_mod x (f₁ * p)
        have hd_y := Nat.div_add_mod y (f₁ * p)
        have hqle : y / (f₁ * p) ≤ x / (f₁ * p) := Nat.div_le_div_right hle
        have hsub : x - y = (f₁ * p) * (x / (f₁ * p) - y / (f₁ * p)) := by
          have hmul := Nat.mul_sub_left_distrib (f₁ * p) (x / (f₁ * p)) (y / (f₁ * p))
          omega
        rw [hsub]; exact dvd_mul_right _ _
      have hd2 : f₂ * p ∣ x - y := by
        have hd_x := Nat.div_add_mod x (f₂ * p)
        have hd_y := Nat.div_add_mod y (f₂ * p)
        have hqle : y / (f₂ * p) ≤ x / (f₂ * p) := Nat.div_le_div_right hle
        have hsub : x - y = (f₂ * p) * (x / (f₂ * p) - y / (f₂ * p)) := by
          have hmul := Nat.mul_sub_left_distrib (f₂ * p) (x / (f₂ * p)) (y / (f₂ * p))
          omega
        rw [hsub]; exact dvd_mul_right _ _
      have hdlcm : (f₁ * f₂) * p ∣ x - y := by
        rw [← hq_eq]; exact Nat.lcm_dvd hd1 hd2
      rcases Nat.eq_zero_or_pos (x - y) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdlcm; omega
    ext i
    rcases le_total (u i) (w i) with hle | hle
    · exact hcrt_uniq (w i) (u i) (hw_lt i) (hu.1 i).1 hle (h1 i) (h2 i)
    · exact (hcrt_uniq (u i) (w i) (hu.1 i).1 (hw_lt i) hle (h1 i).symm (h2 i).symm).symm

/-! ### Tight orbit elimination at level `n + 1` -/

/-- The canonical tight tuple `(1, 2, …, n)` always has grid witness `t = p` (`t / ((n+1)p) = 1/(n+1)`)
at level `n + 1` (for `1 ≤ n`), illustrating why lifting to a multiple of `n + 1` eliminates `(1, …, n)`. -/
theorem hasTimeWitness_tight_tuple {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) :
    hasTimeWitness (n + 1) p (fun i : Fin n => i.val + 1) := by
  have hq : 0 < (n + 1) * p := Nat.mul_pos (Nat.succ_pos n) hp
  refine ⟨p, ?_, fun i => ?_⟩
  · calc p = 1 * p := (one_mul p).symm
      _ < (n + 1) * p := Nat.mul_lt_mul_of_pos_right (by omega) hp
  · have hcast : ((p : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((n + 1) * p : ℕ)) =
        (((p * (i.val + 1) : ℕ) : ℝ) / ((n + 1) * p : ℕ)) := by push_cast; rfl
    rw [hcast, le_distToInt_nat_div_iff n p (i.val + 1) ((n + 1) * p) hq]
    unfold distToIntNat
    have hlt : p * (i.val + 1) < (n + 1) * p := by
      rw [mul_comm p (i.val + 1)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    rw [Nat.mod_eq_of_lt hlt]
    have hmin_ge : p ≤ min (p * (i.val + 1)) ((n + 1) * p - p * (i.val + 1)) := by
      apply le_min
      · exact Nat.le_mul_of_pos_right p (Nat.succ_pos i.val)
      · have hle : (i.val + 1) + 1 ≤ n + 1 := by omega
        have h1 : p * (i.val + 1) + p ≤ (n + 1) * p := by
          calc p * (i.val + 1) + p = ((i.val + 1) + 1) * p := by ring
            _ ≤ (n + 1) * p := Nat.mul_le_mul_right p hle
        omega
    exact Nat.mul_le_mul_left (n + 1) hmin_ge

end LonelyRunner
