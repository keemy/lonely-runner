module

public import LonelyRunner.Sieve.TightOrbitAssembly

@[expose] public section

/-!
# Toner Lemma C.3 (Weighted Shift) and Prop C.2 (Binary-Lift Tight-Orbit Kill)

Formalizes two frontier sieve tools for `k = 19` (`n = 18`):

* **Part A — Toner Lemma C.3 (`hasWeightedShift`, `isWExtProper`, `isWExtImproper`):**
  Generalizes `CompositeElim.hasFewExceptionPrime` from prime `d` to arbitrary composite
  divisors `d ∣ ℓ * p` (`d ≥ 2`) with weights `g_i = gcd(u_i, d)`:
  - `card_bad_shifts_weighted_le`: bad shifts `q ∈ {0, …, d - 1}` for an exception speed `v₀`
    number at most `g * ((2 * d' - 1) / (n + 1) + 1)`, where `g = gcd v₀ d` and `d' = d / g`.
  - `hasLR_of_weightedShift` and `dvd_speedProd_of_not_hasLR_of_no_wExtImproper`: prime gate
    for `isWExtImproper`.
  - Orbit invariances (`comp_perm`, `signFlip`, `unitScale`), level descent (`isWExtImproper_of_dvd_level`),
    level congruence (`isExtProper_congr_level`, `isWExtProper_congr_level`), and CRT factoring
    (`crt_lift_factors_wExtImproper`).

* **Part B — Toner Prop C.2 (Binary-Lift Tight-Orbit Kill for `K = 19`):**
  - `tight_lifts_extProper_coprime`: applies `TightOrbit.tight_lifts_extProper` and
    `LinPatternsBound.linPatterns_of_mul_lt` directly to composite moduli `M = 2^j * p > 342`.
  - `exists_unit_mul_mod_eq_one_composite`: composite-modulus unit inverse lifting.
  - `c2Cert` and `c2Cert_sound`: incremental binary-lift survivor verifier with `Nat`-bitmask
    DFS pruning and optional C.3 weighted-shift pruning (`useW : Bool`).
  - `c2_tight_orbit_kill` and `dvd_speedProd_nineteen_of_c2_stage`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Part A: Toner Lemma C.3 (Weighted Shift) -/

/-- For `d ∣ q`, `gcd (x % q) d = gcd x d`. -/
theorem gcd_mod_eq_of_dvd {x q d : ℕ} (hdq : d ∣ q) :
    Nat.gcd (x % q) d = Nat.gcd x d := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (x % q) d ∣ x % q := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (x % q) d ∣ q := (Nat.gcd_dvd_right _ _).trans hdq
    have hdecomp : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
    conv_rhs => rw [hdecomp]
    exact Nat.dvd_add (h2.mul_right _) h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd x d ∣ x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd x d ∣ q := (Nat.gcd_dvd_right _ _).trans hdq
    have hsub : x % q = x - q * (x / q) := by
      have hdecomp := Nat.div_add_mod x q
      omega
    rw [hsub]
    exact Nat.dvd_sub h1 (h2.mul_right _)

/-- For `d ∣ q` and `x ≤ q`, `gcd (q - x) d = gcd x d`. -/
theorem gcd_sub_eq_of_dvd {x q d : ℕ} (hdq : d ∣ q) (hxq : x ≤ q) :
    Nat.gcd (q - x) d = Nat.gcd x d := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (q - x) d ∣ q - x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (q - x) d ∣ q := (Nat.gcd_dvd_right _ _).trans hdq
    have hsub : x = q - (q - x) := by omega
    conv_rhs => rw [hsub]
    exact Nat.dvd_sub h2 h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd x d ∣ x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd x d ∣ q := (Nat.gcd_dvd_right _ _).trans hdq
    exact Nat.dvd_sub h2 h1

/-- For `d ∣ q` and `Nat.Coprime a q`, `gcd ((a * x) % q) d = gcd x d`. -/
theorem gcd_mul_mod_eq_of_coprime_dvd {a x q d : ℕ}
    (hcop : Nat.Coprime a q) (hdq : d ∣ q) :
    Nat.gcd ((a * x) % q) d = Nat.gcd x d := by
  rw [gcd_mod_eq_of_dvd hdq]
  have hcop_ad : Nat.Coprime a d := hcop.coprime_dvd_right hdq
  exact hcop_ad.gcd_mul_left_cancel x

/-- **Weighted bad-shift bound (Toner Lemma C.3, single exception speed):**
For `d ≥ 2`, `v₀ : ℕ` with `¬ (d ∣ v₀)`, `t₀ : ℝ`, letting `g := Nat.gcd v₀ d` and `d' := d / g`,
at most `g * ((2 * d' - 1) / (n + 1) + 1)` shifts `q ∈ {0, …, d - 1}` satisfy
`distToInt (v₀ * (t₀ + q / d)) < 1 / (n + 1)`. -/
theorem card_bad_shifts_weighted_le {n d v₀ : ℕ} (hd : 2 ≤ d) (_hndvd : ¬ d ∣ v₀) (t₀ : ℝ) :
    ((Finset.range d).filter fun q : ℕ =>
      distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / ((n : ℝ) + 1)).card ≤
      Nat.gcd v₀ d * ((2 * (d / Nat.gcd v₀ d) - 1) / (n + 1) + 1) := by
  classical
  set g : ℕ := Nat.gcd v₀ d
  set d' : ℕ := d / g
  set v₀' : ℕ := v₀ / g
  have hd_pos : 0 < d := by omega
  have hg_dvd_v : g ∣ v₀ := Nat.gcd_dvd_left v₀ d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right v₀ d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right v₀ hd_pos
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hg_dvd_d).symm
  have hv_eq : v₀ = g * v₀' := (Nat.mul_div_cancel' hg_dvd_v).symm
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  have hcop : Nat.Coprime v₀' d' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set k := Nat.gcd v₀' d'
    have hk_v : g * k ∣ v₀ := by
      rw [hv_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
    have hk_d : g * k ∣ d := by
      rw [hd_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    have hk_g : g * k ∣ g := Nat.dvd_gcd hk_v hk_d
    have hk_1 : k ∣ 1 := by
      have : g * k ∣ g * 1 := by simpa using hk_g
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    exact Nat.dvd_one.mp hk_1
  set B_sub : Finset ℕ := (Finset.range d').filter fun r : ℕ =>
    distToInt ((v₀' : ℝ) * ((g : ℝ) * t₀ + (r : ℝ) / d')) < (1 : ℝ) / ((n : ℝ) + 1)
  have hB_sub_le : B_sub.card ≤ (2 * d' - 1) / (n + 1) + 1 :=
    card_bad_shifts_le hd'_pos hcop ((g : ℝ) * t₀)
  have hdist_eq : ∀ q : ℕ,
      distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) =
        distToInt ((v₀' : ℝ) * ((g : ℝ) * t₀ + ((q % d' : ℕ) : ℝ) / d')) := by
    intro q
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have hd'R : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_decomp : q = d' * (q / d') + q % d' := (Nat.div_add_mod q d').symm
    have hv_cast : (v₀ : ℝ) = (g : ℝ) * (v₀' : ℝ) := by exact_mod_cast hv_eq
    have hd_cast : (d : ℝ) = (g : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq
    have hq_cast : (q : ℝ) = (d' : ℝ) * ((q / d' : ℕ) : ℝ) + ((q % d' : ℕ) : ℝ) := by
      exact_mod_cast hq_decomp
    have hlin : (v₀ : ℝ) * (t₀ + (q : ℝ) / d) =
        (v₀' : ℝ) * ((g : ℝ) * t₀ + ((q % d' : ℕ) : ℝ) / d') +
          (((v₀' * (q / d') : ℕ) : ℝ)) := by
      rw [hv_cast, hd_cast, hq_cast]
      push_cast
      field_simp [hgR, hd'R]
      ring
    rw [hlin, distToInt_add_natCast]
  set S : Finset ℕ := (Finset.range d).filter fun q : ℕ =>
    distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / ((n : ℝ) + 1)
  have hS_sub : S ⊆ (Finset.range g).biUnion fun a => B_sub.image fun r => a * d' + r := by
    intro q hq
    obtain ⟨hq_rng, hq_lt⟩ := Finset.mem_filter.mp hq
    have hq_d : q < g * d' := by rw [← hd_eq]; exact Finset.mem_range.mp hq_rng
    have hdiv_lt : q / d' < g :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < d')).mpr (mul_comm g d' ▸ hq_d)
    have hmod_lt : q % d' < d' := Nat.mod_lt q (by omega)
    refine Finset.mem_biUnion.mpr ⟨q / d', Finset.mem_range.mpr hdiv_lt, ?_⟩
    refine Finset.mem_image.mpr ⟨q % d', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, ?_⟩, ?_⟩
    · rwa [← hdist_eq q]
    · have hdecomp := (Nat.div_add_mod q d').symm
      rw [Nat.mul_comm] at hdecomp
      exact hdecomp.symm
  calc S.card
      ≤ ((Finset.range g).biUnion fun a => B_sub.image fun r => a * d' + r).card :=
          Finset.card_le_card hS_sub
    _ ≤ ∑ a ∈ Finset.range g, (B_sub.image fun r => a * d' + r).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Finset.range g, B_sub.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = g * B_sub.card := by simp
    _ ≤ g * ((2 * d' - 1) / (n + 1) + 1) := Nat.mul_le_mul_left g hB_sub_le

/-- **Toner Lemma C.3 (weighted shift criterion):**
A tuple `u : Fin n → ℕ` at level `ℓp` admits a weighted shift witness via some divisor
`d ∣ ℓp` (`d ≥ 2`) if at least one coordinate is divisible by `d` and the weighted sum of
bad-shift bounds over the exception coordinates `{i | ¬ d ∣ u i}` is strictly less than `d`. -/
def hasWeightedShift (n ell p : ℕ) (u : Fin n → ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ d ∣ ell * p ∧ (∃ i : Fin n, d ∣ u i) ∧
    ((Finset.univ.filter fun i : Fin n => ¬ d ∣ u i).sum fun i =>
      Nat.gcd (u i) d * ((2 * (d / Nat.gcd (u i) d) - 1) / (n + 1) + 1)) < d

/-- W-extended `(n, ℓ, p)`-properness: `isExtProper` or `hasWeightedShift`. -/
def isWExtProper {n : ℕ} (ell p : ℕ) (u : Fin n → ℕ) : Prop :=
  isExtProper ell p u ∨ hasWeightedShift n ell p u

/-- W-extended `(n, ℓ, p)`-improperness: residues in `B(ℓ, p)` that are not W-extended-proper. -/
def isWExtImproper {n : ℕ} (ell p : ℕ) (u : Fin n → ℕ) : Prop :=
  (∀ i, inB ell p (u i)) ∧ ¬ isWExtProper ell p u

theorem isExtImproper_of_isWExtImproper {n ell p : ℕ} {u : Fin n → ℕ}
    (h : isWExtImproper ell p u) : isExtImproper ell p u :=
  ⟨h.1, fun hp => h.2 (Or.inl hp)⟩

theorem isImproper_of_isWExtImproper {n ell p : ℕ} {u : Fin n → ℕ}
    (h : isWExtImproper ell p u) : isImproper ell p u :=
  isImproper_of_isExtImproper (isExtImproper_of_isWExtImproper h)

/-- **Toner Lemma C.3 (soundness for `HasLR`):**
If `v : Fin n → ℕ` has injective positive speeds, `d ≥ 2` divides at least one speed,
at least one speed is not divisible by `d`, the weighted bad-shift sum is `< d`, and
`LonelyRunnerPosInt (n - |E|) (1 / (n - |E| + 1))` holds, then `HasLR v`. -/
theorem hasLR_of_weightedShift {n d : ℕ} (hd : 2 ≤ d)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (_hD_ne : ∃ i : Fin n, d ∣ v i)
    (_hE_ne : ∃ i : Fin n, ¬ d ∣ v i)
    (hsum : ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
      Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) < d)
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
  let φ : Fin (n - E.card) ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let w : Fin (n - E.card) → ℕ := fun j => v (φ j).1
  have hw_inj : Function.Injective w := fun j₁ j₂ h =>
    φ.injective (Subtype.ext (hinj h))
  have hw_pos : ∀ j, 0 < w j := fun j => hpos (φ j).1
  obtain ⟨t₀, ht₀_pos, ht₀_gap⟩ := Hsmall w hw_inj hw_pos
  have hD_gap : ∀ i ∈ D, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v i : ℝ) * t₀) := by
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
  let B : Fin n → Finset ℕ := fun i =>
    (Finset.range d).filter fun q =>
      distToInt ((v i : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / ((n : ℝ) + 1)
  have hB_bound : ∀ i ∈ E,
      (B i).card ≤ Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1) := by
    intro i hi
    have hndvd : ¬ d ∣ v i := (Finset.mem_filter.mp hi).2
    exact card_bad_shifts_weighted_le hd hndvd t₀
  have hunion_lt : (E.biUnion B).card < (Finset.range d).card := by
    calc (E.biUnion B).card
        ≤ ∑ i ∈ E, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ E, Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1) :=
          Finset.sum_le_sum hB_bound
      _ < d := hsum
      _ = (Finset.range d).card := (Finset.card_range d).symm
  have hdiff_ne : (Finset.range d \ E.biUnion B).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => by
      have := Finset.card_le_card hsub; omega
  obtain ⟨q, hq_mem⟩ := hdiff_ne
  obtain ⟨hq_rng, hq_not⟩ := Finset.mem_sdiff.mp hq_mem
  refine ⟨t₀ + (q : ℝ) / d, by positivity, fun i => ?_⟩
  by_cases hdi : d ∣ v i
  · obtain ⟨m, hm⟩ := hdi
    have hshift : (v i : ℝ) * (t₀ + (q : ℝ) / d) = (v i : ℝ) * t₀ + ((m * q : ℕ) : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [hm]; push_cast; field_simp [hd_ne]
    rw [hshift, distToInt_add_natCast]
    exact hD_gap i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨m, hm⟩⟩)
  · have hiE : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
    have hq_not_Bi : q ∉ B i := fun h =>
      hq_not (Finset.mem_biUnion.mpr ⟨i, hiE, h⟩)
    by_contra hlt
    push Not at hlt
    exact hq_not_Bi (Finset.mem_filter.mpr ⟨hq_rng, hlt⟩)

/-- **W-Extended Prime Gate:**
If `n ≥ 3`, all smaller `LonelyRunnerPosInt m (1 / (m + 1))` hold for `m < n`, and there is
no `(n, ℓ, p)`-W-extended-improper tuple, then every injective positive counterexample has
`p ∣ speedProd v`. -/
theorem dvd_speedProd_of_not_hasLR_of_no_wExtImproper
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isWExtImproper ell p w)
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
  have hext : isWExtProper ell p r := by
    have hni := hI r
    unfold isWExtImproper at hni
    exact of_not_not ((not_and.mp hni) hB)
  rcases hext with ((hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩) |
      ⟨d, hd2, hd_dvd, ⟨i0, hi0⟩, hsum⟩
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
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot' (hasLR_of_few_exceptions hd_prime hinj' hpos' h1 h2 h3
      (Hprev _ (by omega)))
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    have hD_ne : ∃ i : Fin n, d ∣ v' i :=
      ⟨i0, (dvd_mod_iff_of_dvd hd_dvd).mp hi0⟩
    have hE_ne : ∃ i : Fin n, ¬ d ∣ v' i := by
      by_contra hall
      push Not at hall
      have hd_g : d ∣ speedGcd v' := Finset.dvd_gcd fun i _ => hall i
      rw [hprim] at hd_g
      have := Nat.le_of_dvd (by omega) hd_g
      omega
    have hsum' : ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i).sum fun i =>
        Nat.gcd (v' i) d * ((2 * (d / Nat.gcd (v' i) d) - 1) / (n + 1) + 1)) < d := by
      rw [hfilt_eq]
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum
      have hgcd_eq : Nat.gcd (v' i) d = Nat.gcd (r i) d :=
        (gcd_mod_eq_of_dvd hd_dvd).symm
      rw [hgcd_eq]
    have hE_pos : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v' i).card := by
      obtain ⟨j0, hj0⟩ := hE_ne
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩)
    exact hnot' (hasLR_of_weightedShift hd2 hinj' hpos' hD_ne hE_ne hsum'
      (Hprev _ (by omega)))

/-! ### Orbit symmetries, level descent, congruence, and CRT factoring for `isWExtImproper` -/

theorem hasWeightedShift_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) :
    hasWeightedShift n ell p (v ∘ σ) ↔ hasWeightedShift n ell p v := by
  have hiff : ∀ d : ℕ,
      ((∃ i : Fin n, d ∣ (v ∘ σ) i) ↔ (∃ i : Fin n, d ∣ v i)) ∧
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ (v ∘ σ) i).sum fun i =>
        Nat.gcd ((v ∘ σ) i) d * ((2 * (d / Nat.gcd ((v ∘ σ) i) d) - 1) / (n + 1) + 1)) =
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
        Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) := by
    intro d
    refine ⟨⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩, ?_⟩
    refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp] using (Finset.mem_filter.mp hj).2⟩, Equiv.apply_symm_apply σ j⟩
    · intro i _
      rfl
  unfold hasWeightedShift
  constructor
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d).1.mp hex, (hiff d).2 ▸ hsum⟩
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d).1.mpr hex, (hiff d).2.symm ▸ hsum⟩

theorem hasWeightedShift_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (hle : ∀ i, v i ≤ ell * p) :
    hasWeightedShift n ell p (signFlip ell p flip v) ↔ hasWeightedShift n ell p v := by
  have hiff : ∀ d : ℕ, d ∣ ell * p →
      ((∃ i : Fin n, d ∣ signFlip ell p flip v i) ↔ (∃ i : Fin n, d ∣ v i)) ∧
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ signFlip ell p flip v i).sum fun i =>
        Nat.gcd (signFlip ell p flip v i) d *
          ((2 * (d / Nat.gcd (signFlip ell p flip v i) d) - 1) / (n + 1) + 1)) =
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
        Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) := by
    intro d hd_dvd
    have hdvd_iff : ∀ i : Fin n, d ∣ signFlip ell p flip v i ↔ d ∣ v i := by
      intro i
      unfold signFlip
      cases flip i
      · rfl
      · simp only [↓reduceIte]
        constructor
        · intro h
          have hsub : v i = ell * p - (ell * p - v i) := by have := hle i; omega
          rw [hsub]; exact Nat.dvd_sub hd_dvd h
        · intro h
          exact Nat.dvd_sub hd_dvd h
    have hgcd_eq : ∀ i : Fin n, Nat.gcd (signFlip ell p flip v i) d = Nat.gcd (v i) d := by
      intro i
      unfold signFlip
      cases flip i
      · rfl
      · simp only [↓reduceIte]
        exact gcd_sub_eq_of_dvd hd_dvd (hle i)
    refine ⟨⟨fun ⟨i, hi⟩ => ⟨i, (hdvd_iff i).mp hi⟩,
             fun ⟨i, hi⟩ => ⟨i, (hdvd_iff i).mpr hi⟩⟩, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n => ¬ d ∣ signFlip ell p flip v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdvd_iff i]
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgcd_eq i]
  unfold hasWeightedShift
  constructor
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d hd_dvd).1.mp hex, (hiff d hd_dvd).2 ▸ hsum⟩
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d hd_dvd).1.mpr hex, (hiff d hd_dvd).2.symm ▸ hsum⟩

theorem hasWeightedShift_unitScale {n ell p a : ℕ}
    (hcop : Nat.Coprime a (ell * p)) {v : Fin n → ℕ} :
    hasWeightedShift n ell p (unitScale ell p a v) ↔ hasWeightedShift n ell p v := by
  have hiff : ∀ d : ℕ, d ∣ ell * p →
      ((∃ i : Fin n, d ∣ unitScale ell p a v i) ↔ (∃ i : Fin n, d ∣ v i)) ∧
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ unitScale ell p a v i).sum fun i =>
        Nat.gcd (unitScale ell p a v i) d *
          ((2 * (d / Nat.gcd (unitScale ell p a v i) d) - 1) / (n + 1) + 1)) =
      ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
        Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) := by
    intro d hd_dvd
    have hcop_ad : Nat.Coprime a d := hcop.coprime_dvd_right hd_dvd
    have hdvd_iff : ∀ i : Fin n, d ∣ unitScale ell p a v i ↔ d ∣ v i := by
      intro i
      unfold unitScale
      rw [dvd_mod_iff_of_dvd hd_dvd]
      exact ⟨fun h => hcop_ad.symm.dvd_of_dvd_mul_left h, fun h => h.mul_left a⟩
    have hgcd_eq : ∀ i : Fin n, Nat.gcd (unitScale ell p a v i) d = Nat.gcd (v i) d := by
      intro i
      unfold unitScale
      exact gcd_mul_mod_eq_of_coprime_dvd hcop hd_dvd
    refine ⟨⟨fun ⟨i, hi⟩ => ⟨i, (hdvd_iff i).mp hi⟩,
             fun ⟨i, hi⟩ => ⟨i, (hdvd_iff i).mpr hi⟩⟩, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n => ¬ d ∣ unitScale ell p a v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdvd_iff i]
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgcd_eq i]
  unfold hasWeightedShift
  constructor
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d hd_dvd).1.mp hex, (hiff d hd_dvd).2 ▸ hsum⟩
  · rintro ⟨d, hd2, hd_dvd, hex, hsum⟩
    exact ⟨d, hd2, hd_dvd, (hiff d hd_dvd).1.mpr hex, (hiff d hd_dvd).2.symm ▸ hsum⟩

theorem isWExtImproper_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (h : isWExtImproper ell p v) :
    isWExtImproper ell p (v ∘ σ) := by
  have hext := isExtImproper_comp_perm σ (isExtImproper_of_isWExtImproper h)
  refine ⟨hext.1, ?_⟩
  rintro (hep | hws)
  · exact hext.2 hep
  · exact h.2 (Or.inr ((hasWeightedShift_comp_perm σ).mp hws))

theorem isWExtImproper_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (h : isWExtImproper ell p v) :
    isWExtImproper ell p (signFlip ell p flip v) := by
  have hext := isExtImproper_signFlip flip (isExtImproper_of_isWExtImproper h)
  refine ⟨hext.1, ?_⟩
  rintro (hep | hws)
  · exact hext.2 hep
  · exact h.2 (Or.inr ((hasWeightedShift_signFlip flip (fun i => Nat.le_of_lt (h.1 i).1)).mp hws))

theorem isWExtImproper_unitScale {n ell p a : ℕ} (hell : 0 < ell) (hp : 0 < p)
    (hcop : Nat.Coprime a (ell * p)) {v : Fin n → ℕ} (h : isWExtImproper ell p v) :
    isWExtImproper ell p (unitScale ell p a v) := by
  have hext := isExtImproper_unitScale hell hp hcop (isExtImproper_of_isWExtImproper h)
  refine ⟨hext.1, ?_⟩
  rintro (hep | hws)
  · exact hext.2 hep
  · exact h.2 (Or.inr ((hasWeightedShift_unitScale hcop).mp hws))

/-- W-extended improperness descends along positive divisors `f ∣ ell`. -/
theorem isWExtImproper_of_dvd_level {n f ell p : ℕ} (hf : 0 < f) (hell : 0 < ell) (hp : 0 < p)
    (hdvd : f ∣ ell) {u : Fin n → ℕ} (hu : isWExtImproper ell p u) :
    isWExtImproper f p (fun i => u i % (f * p)) := by
  have hext := isExtImproper_of_dvd_level hf hell hp hdvd (isExtImproper_of_isWExtImproper hu)
  refine ⟨hext.1, ?_⟩
  rintro (hep | ⟨d, hd2, hd_fp, ⟨i0, hi0⟩, hsum⟩)
  · exact hext.2 hep
  · apply hu.2; right
    have hfp_ellp : f * p ∣ ell * p := Nat.mul_dvd_mul_right hdvd p
    have hd_ellp : d ∣ ell * p := hd_fp.trans hfp_ellp
    have hfilt : (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i % (f * p)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dvd_mod_iff_of_dvd hd_fp).not.symm
    refine ⟨d, hd2, hd_ellp, ⟨i0, (dvd_mod_iff_of_dvd hd_fp).mp hi0⟩, ?_⟩
    rw [hfilt]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum
    rw [gcd_mod_eq_of_dvd hd_fp]

/-- `isExtProper` depends only on the product `ell * p`. -/
theorem isExtProper_congr_level {n ell₁ p₁ ell₂ p₂ : ℕ}
    (h : ell₁ * p₁ = ell₂ * p₂) {v : Fin n → ℕ} :
    isExtProper ell₁ p₁ v ↔ isExtProper ell₂ p₂ v := by
  unfold isExtProper isProper hasTimeWitness hasFewExceptionPrime
  rw [h]

/-- `isWExtProper` depends only on the product `ell * p`. -/
theorem isWExtProper_congr_level {n ell₁ p₁ ell₂ p₂ : ℕ}
    (h : ell₁ * p₁ = ell₂ * p₂) {v : Fin n → ℕ} :
    isWExtProper ell₁ p₁ v ↔ isWExtProper ell₂ p₂ v := by
  unfold isWExtProper hasWeightedShift
  rw [isExtProper_congr_level h, h]

/-- **CRT factoring for `isWExtImproper`:**
If `Nat.Coprime f₁ f₂`, every W-extended-improper tuple `u` at level `f₁ * f₂` projects to
compatible W-extended-improper tuples at levels `f₁` and `f₂` (agreeing mod `p`), and is
uniquely determined by those projections modulo `(f₁ * f₂) * p`. -/
theorem crt_lift_factors_wExtImproper {n f₁ f₂ p : ℕ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hp : 0 < p) (hcop : Nat.Coprime f₁ f₂)
    {u : Fin n → ℕ} (hu : isWExtImproper (f₁ * f₂) p u) :
    isWExtImproper f₁ p (fun i => u i % (f₁ * p)) ∧
    isWExtImproper f₂ p (fun i => u i % (f₂ * p)) ∧
    (∀ i : Fin n, (u i % (f₁ * p)) % p = (u i % (f₂ * p)) % p) ∧
    (∀ w : Fin n → ℕ, (∀ i, w i < (f₁ * f₂) * p) →
      (∀ i, w i % (f₁ * p) = u i % (f₁ * p)) →
      (∀ i, w i % (f₂ * p) = u i % (f₂ * p)) → w = u) := by
  have hell : 0 < f₁ * f₂ := Nat.mul_pos hf₁ hf₂
  obtain ⟨_, _, hmodp, huniq⟩ :=
    crt_lift_factors_extImproper hf₁ hf₂ hp hcop (isExtImproper_of_isWExtImproper hu)
  exact ⟨isWExtImproper_of_dvd_level hf₁ hell hp (dvd_mul_right f₁ f₂) hu,
    isWExtImproper_of_dvd_level hf₂ hell hp (dvd_mul_left f₂ f₁) hu,
    hmodp, huniq⟩

/-! ### Part B: Toner Prop C.2 (Binary-Lift Tight-Orbit Kill for `K = 19`) -/

/-- `TightOrbit.tight_lifts_extProper` applies directly to any composite modulus `M > (K - 1) * K`
since `LinPatternsBound.linPatterns_of_mul_lt` needs no primality. -/
theorem tight_lifts_extProper_coprime {K M : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hM : (K - 1) * K < M)
    {u : Fin (K - 1) → ℕ} (htight : ∀ i, u i % M = i.val + 1) :
    isExtProper K M u :=
  tight_lifts_extProper hK (Nat.zero_lt_of_lt hM) (linPatterns_of_mul_lt (by omega) hM) htight

/-- Strip all factors shared with `M` from `ell`, leaving a divisor `L ∣ ell` with
`Nat.Coprime L M` such that every prime dividing `ell` either divides `M` or divides `L`. -/
def stripGcd (M : ℕ) (ell : ℕ) : ℕ :=
  if ell = 0 then 1
  else if Nat.gcd ell M ≤ 1 then ell
  else stripGcd M (ell / Nat.gcd ell M)
termination_by ell
decreasing_by
  rename_i h0 _
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)

theorem stripGcd_coprime (M ell : ℕ) : Nat.Coprime (stripGcd M ell) M := by
  induction ell using Nat.strong_induction_on with
  | ind ell ih =>
    unfold stripGcd
    by_cases h0 : ell = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hg : Nat.gcd ell M ≤ 1
      · simp only [hg, ↓reduceIte]
        exact Nat.coprime_iff_gcd_eq_one.mpr (by
          have hpos : 0 < Nat.gcd ell M :=
            Nat.gcd_pos_of_pos_left M (Nat.pos_of_ne_zero h0)
          omega)
      · simp only [hg, ↓reduceIte]
        exact ih (ell / Nat.gcd ell M)
          (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega))

theorem stripGcd_prime_dvd {M ell q : ℕ} (hq : Nat.Prime q) (hell : 0 < ell)
    (hq_ell : q ∣ ell) (hq_nM : ¬ q ∣ M) : q ∣ stripGcd M ell := by
  induction ell using Nat.strong_induction_on with
  | ind ell ih =>
    unfold stripGcd
    have h0 : ell ≠ 0 := Nat.ne_of_gt hell
    simp only [h0, ↓reduceIte]
    by_cases hg : Nat.gcd ell M ≤ 1
    · simp only [hg, ↓reduceIte]
      exact hq_ell
    · simp only [hg, ↓reduceIte]
      set g := Nat.gcd ell M
      have hg_gt1 : 1 < g := by omega
      have hq_ng : ¬ q ∣ g := fun h => hq_nM (h.trans (Nat.gcd_dvd_right ell M))
      have hmul : g * (ell / g) = ell := Nat.mul_div_cancel' (Nat.gcd_dvd_left ell M)
      have hq_div : q ∣ ell / g := by
        have hq_mul : q ∣ g * (ell / g) := by rwa [hmul]
        exact (hq.dvd_mul.mp hq_mul).resolve_left hq_ng
      have hdiv_pos : 0 < ell / g := by
        rcases Nat.eq_zero_or_pos (ell / g) with hz | hp
        · rw [hz, mul_zero] at hmul; omega
        · exact hp
      exact ih (ell / g) (Nat.div_lt_self hell hg_gt1) hdiv_pos hq_div

/-- **Composite-modulus unit inverse lifting:**
For `M ≥ 2`, `ell ≥ 1`, and `B` with `Nat.Coprime B M`, there exists `c` such that
`Nat.Coprime c (ell * M)` and `(c * B) % M = 1`. -/
theorem exists_unit_mul_mod_eq_one_composite {M ell B : ℕ}
    (hM : 2 ≤ M) (hell : 1 ≤ ell) (hcop : Nat.Coprime B M) :
    ∃ c : ℕ, Nat.Coprime c (ell * M) ∧ (c * B) % M = 1 := by
  obtain ⟨invB, hinv_cop, hinv_mod⟩ :=
    exists_unit_mul_mod_eq_one (ell := 1) (p := M) (x := B) hM (Nat.coprime_one_left M) hcop
  rw [Nat.one_mul] at hinv_cop
  let L := stripGcd M ell
  have hLM : Nat.Coprime L M := stripGcd_coprime M ell
  let cr := Nat.chineseRemainder hLM 1 invB
  refine ⟨cr.val, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hg_pos : 0 < Nat.gcd cr.val (ell * M) :=
      Nat.gcd_pos_of_pos_right cr.val (Nat.mul_pos hell (by omega))
    have hg_ge2 : 2 ≤ Nat.gcd cr.val (ell * M) := by omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd cr.val (ell * M) ≠ 1)
    have hq_c : q ∣ cr.val := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq_eM : q ∣ ell * M := hq_dvd.trans (Nat.gcd_dvd_right _ _)
    by_cases hq_M : q ∣ M
    · have hmod_M : cr.val % M = invB % M := cr.property.2
      have hq_cM : q ∣ cr.val % M := (Nat.dvd_mod_iff hq_M).mpr hq_c
      rw [hmod_M] at hq_cM
      have hq_invB : q ∣ invB := (Nat.dvd_mod_iff hq_M).mp hq_cM
      have hq_gcd : q ∣ Nat.gcd invB M := Nat.dvd_gcd hq_invB hq_M
      rw [hinv_cop.gcd_eq_one] at hq_gcd
      exact hq_prime.not_dvd_one hq_gcd
    · have hq_ell : q ∣ ell := (hq_prime.dvd_mul.mp hq_eM).resolve_right hq_M
      have hq_L : q ∣ L := stripGcd_prime_dvd hq_prime hell hq_ell hq_M
      have hmod_L : cr.val % L = 1 % L := cr.property.1
      have hq_cL : q ∣ cr.val % L := (Nat.dvd_mod_iff hq_L).mpr hq_c
      rw [hmod_L] at hq_cL
      have hq_1 : q ∣ 1 := (Nat.dvd_mod_iff hq_L).mp hq_cL
      exact hq_prime.not_dvd_one hq_1
  · have hmod_M : cr.val % M = invB % M := cr.property.2
    rw [Nat.mul_mod, hmod_M, ← Nat.mul_mod, hinv_mod]

/-! ### Stage-parameterized improperness helpers -/

/-- Stage-parameterized improperness: `isWExtImproper` when `useW = true`,
`isExtImproper` when `useW = false`. -/
def isStageImproper (useW : Bool) {n : ℕ} (ell p : ℕ) (u : Fin n → ℕ) : Prop :=
  if useW then isWExtImproper ell p u else isExtImproper ell p u

/-- Stage-parameterized properness: `isWExtProper` when `useW = true`,
`isExtProper` when `useW = false`. -/
def isStageProper (useW : Bool) {n : ℕ} (ell p : ℕ) (u : Fin n → ℕ) : Prop :=
  if useW then isWExtProper ell p u else isExtProper ell p u

theorem isStageImproper_of_dvd_level {useW : Bool} {n f ell p : ℕ}
    (hf : 0 < f) (hell : 0 < ell) (hp : 0 < p) (hdvd : f ∣ ell)
    {u : Fin n → ℕ} (hu : isStageImproper useW ell p u) :
    isStageImproper useW f p (fun i => u i % (f * p)) := by
  cases useW
  · exact isExtImproper_of_dvd_level hf hell hp hdvd hu
  · exact isWExtImproper_of_dvd_level hf hell hp hdvd hu

theorem isStageImproper_unitScale {useW : Bool} {n ell p a : ℕ}
    (hell : 0 < ell) (hp : 0 < p) (hcop : Nat.Coprime a (ell * p))
    {v : Fin n → ℕ} (h : isStageImproper useW ell p v) :
    isStageImproper useW ell p (unitScale ell p a v) := by
  cases useW
  · exact isExtImproper_unitScale hell hp hcop h
  · exact isWExtImproper_unitScale hell hp hcop h

theorem isStageImproper_signFlip {useW : Bool} {n ell p : ℕ}
    (flip : Fin n → Bool) {v : Fin n → ℕ} (h : isStageImproper useW ell p v) :
    isStageImproper useW ell p (signFlip ell p flip v) := by
  cases useW
  · exact isExtImproper_signFlip flip h
  · exact isWExtImproper_signFlip flip h

theorem isStageImproper_comp_perm {useW : Bool} {n ell p : ℕ}
    (σ : Equiv.Perm (Fin n)) {v : Fin n → ℕ} (h : isStageImproper useW ell p v) :
    isStageImproper useW ell p (v ∘ σ) := by
  cases useW
  · exact isExtImproper_comp_perm σ h
  · exact isWExtImproper_comp_perm σ h

theorem isStageProper_congr_level {useW : Bool} {n ell₁ p₁ ell₂ p₂ : ℕ}
    (h : ell₁ * p₁ = ell₂ * p₂) {v : Fin n → ℕ} :
    isStageProper useW ell₁ p₁ v ↔ isStageProper useW ell₂ p₂ v := by
  cases useW
  · exact isExtProper_congr_level h
  · exact isWExtProper_congr_level h

theorem not_isStageImproper_of_proper {useW : Bool} {n ell p : ℕ} {v : Fin n → ℕ}
    (h : isStageProper useW ell p v) : ¬ isStageImproper useW ell p v := by
  cases useW
  · intro hv; exact hv.2 h
  · intro hv; exact hv.2 h

theorem isStageProper_of_extProper {useW : Bool} {n ell p : ℕ} {v : Fin n → ℕ}
    (h : isExtProper ell p v) : isStageProper useW ell p v := by
  cases useW
  · exact h
  · exact Or.inl h

theorem isImproper_of_isStageImproper {useW : Bool} {n ell p : ℕ} {v : Fin n → ℕ}
    (h : isStageImproper useW ell p v) : isImproper ell p v := by
  cases useW
  · exact isImproper_of_isExtImproper h
  · exact isImproper_of_isWExtImproper h

/-! ### Executable binary-lift tight-orbit checker `c2Cert` -/

/-- `badMaskAux K M x n acc` sets bit `t < n` in `acc` iff `K * min ((t * x) % M) (M - (t * x) % M) < M`. -/
def badMaskAux (K M x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc =>
    let y := (t * x) % M
    let acc' := if K * min y (M - y) < M then acc ||| (1 <<< t) else acc
    badMaskAux K M x t acc'

/-- Bitmask of times `t ∈ {0, …, M - 1}` that are bad for speed `x` at gap `1 / K`. -/
def badMask (K M x : ℕ) : ℕ :=
  badMaskAux K M x M 0

theorem testBit_shiftLeft_one (n t : ℕ) : (1 <<< n).testBit t = decide (n = t) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem testBit_badMaskAux (K M x n acc t : ℕ) :
    (badMaskAux K M x n acc).testBit t =
      (acc.testBit t ||
        (decide (t < n) && decide (K * min ((t * x) % M) (M - (t * x) % M) < M))) := by
  induction n generalizing acc with
  | zero => simp [badMaskAux]
  | succ n ih =>
    simp only [badMaskAux]
    split_ifs with hlt
    · rw [ih, Nat.testBit_or, testBit_shiftLeft_one]
      by_cases htn : t = n
      · subst htn; simp [hlt]
      · have hne : n ≠ t := Ne.symm htn
        have hlt_iff : t < n + 1 ↔ t < n := by omega
        simp [hne, hlt_iff]
    · rw [ih]
      by_cases htn : t = n
      · subst htn; simp [hlt]
      · have hlt_iff : t < n + 1 ↔ t < n := by omega
        simp [hlt_iff]

theorem testBit_badMask (K M x t : ℕ) :
    (badMask K M x).testBit t =
      (decide (t < M) && decide (K * min ((t * x) % M) (M - (t * x) % M) < M)) := by
  unfold badMask
  rw [testBit_badMaskAux, Nat.zero_testBit, Bool.false_or]

theorem testBit_badMask_ge {K M x t : ℕ} (ht : M ≤ t) :
    (badMask K M x).testBit t = false := by
  rw [testBit_badMask]
  simp [Nat.not_lt_of_ge ht]

/-- Suffix OR-masks for a list of `(m0, m1)` bitmask pairs. -/
def mkSuffix : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (m0, m1) :: rest =>
    let s := mkSuffix rest
    (m0 ||| m1 ||| s.headD 0) :: s

theorem testBit_mkSuffix_ge {M : ℕ} {opts : List (ℕ × ℕ)}
    (hge : ∀ p ∈ opts, ∀ t, M ≤ t → p.1.testBit t = false ∧ p.2.testBit t = false)
    {t : ℕ} (ht : M ≤ t) :
    ((mkSuffix opts).headD 0).testBit t = false := by
  induction opts with
  | nil => simp [mkSuffix]
  | cons p rest ih =>
    simp only [mkSuffix, List.headD_cons]
    have hp := hge p (by simp) t ht
    have hrest := ih (fun q hq => hge q (by simp [hq]))
    rw [Nat.testBit_or, Nat.testBit_or, hp.1, hp.2, hrest]
    rfl

/-- GCD obstruction check for a tuple at modulus `M` (when `2 ∣ M`). -/
def isGcdObstruction (M : ℕ) (w : List ℕ) : Bool :=
  decide (M % 2 == 0) &&
  decide (w.countP (fun x => x % 2 != 0) ≤ 1)

/-- Weighted-shift check at a single divisor `d`. -/
def weightedShiftCheckD (n d : ℕ) (w : List ℕ) : Bool :=
  w.any (fun x => decide (x % d == 0)) &&
  decide (((w.map fun x =>
    if x % d == 0 then 0
    else
      let g := Nat.gcd x d
      g * ((2 * (d / g) - 1) / (n + 1) + 1)).sum) < d)

/-- Weighted-shift check across powers of 2 `d = 4, 8, … ≤ L`. -/
def isWeightedShiftBoolAux (n d L : ℕ) (w : List ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if L < d then false
    else if weightedShiftCheckD n d w then true
    else isWeightedShiftBoolAux n (2 * d) L w fuel

def isWeightedShiftBool (n L : ℕ) (w : List ℕ) : Bool :=
  isWeightedShiftBoolAux n 4 L w L

/-- Leaf kill predicate: GCD obstruction, or (if `useW`) weighted shift at level `L`. -/
def isKilled (L M : ℕ) (useW : Bool) (w : List ℕ) : Bool :=
  isGcdObstruction M w || (useW && isWeightedShiftBool 18 L w)

/-- Bitmask-pruned DFS over binary lifts `base[i] + {0, half}`. -/
def dfsLift (fullMask half : ℕ) (useW : Bool) (L M : ℕ) :
    List ℕ → List (ℕ × ℕ) → List ℕ → ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], _, _, cov, revAcc, acc =>
    if cov == fullMask then
      let w := revAcc.reverse
      if isKilled L M useW w then acc else w :: acc
    else acc
  | x :: xs, (m0, m1) :: os, s_cur :: ss, cov, revAcc, acc =>
    if (cov ||| s_cur) != fullMask then acc
    else
      let acc1 := dfsLift fullMask half useW L M xs os ss (cov ||| m0) (x :: revAcc) acc
      dfsLift fullMask half useW L M xs os ss (cov ||| m1) ((x + half) :: revAcc) acc1
  | _, _, _, _, _, acc => acc

/-- One binary-lift step from level `2^m` to `2^(m+1)`. -/
def c2Step (p m : ℕ) (useW : Bool) (cur : List (List ℕ)) : List (List ℕ) :=
  let L := 2 ^ m
  let half := L * p
  let M := 2 * half
  let full := (1 <<< M) - 1
  cur.foldl (fun acc base =>
    let opts := base.map fun x => (badMask 19 M x, badMask 19 M (x + half))
    let suf := mkSuffix opts
    dfsLift full half useW (2 * L) M base opts suf 0 [] acc
  ) []

/-- Incremental survivor list `S_m` at level `2^m` (`S_0 = [[1, …, 18]]`). -/
def c2Stages (p : ℕ) (useW : Bool) : ℕ → List (List ℕ)
  | 0 => [List.range' 1 18]
  | m + 1 => c2Step p m useW (c2Stages p useW m)

/-- Check that `w` has the form `B * (i + 1) mod (L * p)` with `Nat.Coprime B L` and `B % p = 1`. -/
def isUnitMult18 (L p : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => false
  | B :: _ =>
    decide (Nat.gcd B L == 1) &&
    decide (B % p == 1) &&
    (List.finRange 18).all fun i => decide (w.getD i.val 0 == (B * (i.val + 1)) % (L * p))

/-- **Executable C.2 certificate:** verifies `18 < p` and that every non-excluded improper
lift of `[1, …, 18]` to level `2^j` is a unit multiple `B * (1, …, 18) mod (2^j * p)`
with `Nat.Coprime B (2^j * p)` and `B % p = 1`. -/
def c2Cert (p j : ℕ) (useW : Bool) : Bool :=
  decide (18 < p) &&
  (c2Stages p useW j).all (isUnitMult18 (2 ^ j) p)

/-! ### Soundness of `c2Cert` -/

theorem testBit_fullMask (M t : ℕ) : ((1 <<< M) - 1).testBit t = decide (t < M) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

theorem isGcdObstruction_sound {M : ℕ} {u : Fin 18 → ℕ}
    (h : isGcdObstruction M ((List.finRange 18).map u) = true) :
    ∃ i : Fin 18, Nat.gcd (gcdExcept u i) M ≠ 1 := by
  unfold isGcdObstruction at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hM2, hcnt⟩ := h
  have h2M : 2 ∣ M := Nat.dvd_of_mod_eq_zero hM2
  set O : Finset (Fin 18) := Finset.univ.filter fun i : Fin 18 => ¬ 2 ∣ u i
  have hO_card : O.card ≤ 1 := by
    have hcount : ((List.finRange 18).map u).countP (fun x => x % 2 != 0) =
        (List.finRange 18).countP (fun i => u i % 2 != 0) := by
      rw [List.countP_map]; rfl
    have hO_eq : O.card = (List.finRange 18).countP (fun i => u i % 2 != 0) := by
      have hfin : O = ((List.finRange 18).filter fun i => u i % 2 != 0).toFinset := by
        ext i
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
      rw [hfin, List.toFinset_card_of_nodup ((List.nodup_finRange 18).filter _),
        ← List.countP_eq_length_filter]
    rw [hO_eq, ← hcount]
    exact hcnt
  have hex : ∃ i₀ : Fin 18, ∀ j : Fin 18, j ≠ i₀ → 2 ∣ u j := by
    by_cases h0 : O.card = 0
    · refine ⟨⟨0, by omega⟩, fun j _ => ?_⟩
      by_contra hnd
      have hj : j ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩
      have hpos : 0 < O.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    · have h1 : O.card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨i₀, fun j hj => ?_⟩
      by_contra hnd
      have hjO : j ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩
      rw [hi₀, Finset.mem_singleton] at hjO
      exact hj hjO
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_⟩
  have hd_ge : 2 ∣ gcdExcept u i₀ := by
    refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    exact hi₀ j hj.1
  have hd_gcd : 2 ∣ Nat.gcd (gcdExcept u i₀) M := Nat.dvd_gcd hd_ge h2M
  intro h1
  rw [h1] at hd_gcd
  omega

theorem sum_map_finRange (g : Fin 18 → ℕ) :
    ((List.finRange 18).map g).sum = ∑ i : Fin 18, g i := by
  have hnodup : (List.finRange 18).Nodup := List.nodup_finRange 18
  have huniv : (List.finRange 18).toFinset = Finset.univ := by
    ext i; simp
  rw [← huniv, List.sum_toFinset g hnodup]

theorem weightedShiftCheckD_sound {d L p : ℕ} (hd : 2 ≤ d) (hdL : d ∣ L)
    {u : Fin 18 → ℕ}
    (h : weightedShiftCheckD 18 d ((List.finRange 18).map u) = true) :
    hasWeightedShift 18 L p u := by
  unfold weightedShiftCheckD at h
  simp only [Bool.and_eq_true, List.any_map, List.any_eq_true, List.mem_finRange,
    true_and, Function.comp_apply, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨i₀, hi₀⟩, hsum_lt⟩ := h
  have hd_dvd : d ∣ L * p := hdL.mul_right p
  have hi₀_dvd : d ∣ u i₀ := Nat.dvd_of_mod_eq_zero hi₀
  have hsum_eq :
      (((List.finRange 18).map u).map fun x =>
        if x % d = 0 then 0
        else
          let g := Nat.gcd x d
          g * ((2 * (d / g) - 1) / (18 + 1) + 1)).sum =
      (Finset.univ.filter fun i : Fin 18 => ¬ d ∣ u i).sum fun i =>
        Nat.gcd (u i) d * ((2 * (d / Nat.gcd (u i) d) - 1) / (18 + 1) + 1) := by
    rw [List.map_map, sum_map_finRange]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hdi : d ∣ u i
    · have hm : u i % d = 0 := Nat.mod_eq_zero_of_dvd hdi
      simp [hdi, hm]
    · have hm : u i % d ≠ 0 := fun h0 => hdi (Nat.dvd_of_mod_eq_zero h0)
      simp [hdi, hm]
  rw [hsum_eq] at hsum_lt
  exact ⟨d, hd, hd_dvd, ⟨i₀, hi₀_dvd⟩, hsum_lt⟩

theorem isWeightedShiftBoolAux_sound {d L p fuel : ℕ}
    (hd : 2 ≤ d) (hd_pow : ∃ k, d = 2 ^ k) (hL_pow : ∃ m, L = 2 ^ m)
    {u : Fin 18 → ℕ}
    (h : isWeightedShiftBoolAux 18 d L ((List.finRange 18).map u) fuel = true) :
    hasWeightedShift 18 L p u := by
  induction fuel generalizing d with
  | zero => simp [isWeightedShiftBoolAux] at h
  | succ fuel ih =>
    unfold isWeightedShiftBoolAux at h
    split_ifs at h with hlt hchk
    · have hd_le : d ≤ L := Nat.le_of_not_lt hlt
      obtain ⟨k, rfl⟩ := hd_pow
      obtain ⟨m, rfl⟩ := hL_pow
      have hkm : k ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hd_le
      exact weightedShiftCheckD_sound hd (Nat.pow_dvd_pow 2 hkm) hchk
    · obtain ⟨k, rfl⟩ := hd_pow
      refine ih (by omega) ⟨k + 1, by ring⟩ h

theorem isWeightedShiftBool_sound {m p : ℕ} {u : Fin 18 → ℕ}
    (h : isWeightedShiftBool 18 (2 ^ m) ((List.finRange 18).map u) = true) :
    hasWeightedShift 18 (2 ^ m) p u :=
  isWeightedShiftBoolAux_sound (by omega) ⟨2, rfl⟩ ⟨m, rfl⟩ h

theorem isKilled_sound {m p : ℕ} {useW : Bool} {u : Fin 18 → ℕ}
    (h : isKilled (2 ^ m) (2 ^ m * p) useW ((List.finRange 18).map u) = true) :
    isStageProper useW (2 ^ m) p u := by
  unfold isKilled at h
  rw [Bool.or_eq_true] at h
  rcases h with hgcd | hws
  · exact isStageProper_of_extProper (Or.inl (Or.inl (isGcdObstruction_sound hgcd)))
  · cases useW
    · simp at hws
    · simp only [Bool.true_and] at hws
      exact Or.inr (isWeightedShiftBool_sound hws)

theorem subset_dfsLift {fullMask half : ℕ} {useW : Bool} {L M : ℕ}
    (base_rem : List ℕ) (opts_rem : List (ℕ × ℕ)) (suf_rem : List ℕ)
    (cov : ℕ) (revAcc : List ℕ) (acc : List (List ℕ)) :
    ∀ x ∈ acc, x ∈ dfsLift fullMask half useW L M base_rem opts_rem suf_rem cov revAcc acc := by
  induction base_rem generalizing opts_rem suf_rem cov revAcc acc with
  | nil =>
    intro z hz
    cases opts_rem <;> cases suf_rem <;> simp only [dfsLift]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
  | cons x xs ih =>
    intro z hz
    cases opts_rem with
    | nil => simp [dfsLift, hz]
    | cons p os =>
      cases suf_rem with
      | nil => simp [dfsLift, hz]
      | cons s ss =>
        simp only [dfsLift]
        split_ifs
        · exact hz
        · exact ih os ss (cov ||| p.2) ((x + half) :: revAcc)
            (dfsLift fullMask half useW L M xs os ss (cov ||| p.1) (x :: revAcc) acc) z
            (ih os ss (cov ||| p.1) (x :: revAcc) acc z hz)

theorem mem_dfsLift {half : ℕ} {useW : Bool} {L M : ℕ}
    (base_rem tail : List ℕ) (cov : ℕ) (revAcc : List ℕ) (acc : List (List ℕ))
    (hlen : tail.length = base_rem.length)
    (hlift : ∀ k (hk : k < tail.length),
      tail[k] = base_rem[k]'(hlen ▸ hk) ∨ tail[k] = base_rem[k]'(hlen ▸ hk) + half)
    (hcov_ge : ∀ t, M ≤ t → cov.testBit t = false)
    (hcov_lt : ∀ t, t < M → cov.testBit t = true ∨
      ∃ (k : ℕ) (hk : k < tail.length), (badMask 19 M tail[k]).testBit t = true)
    (hnotkill : isKilled L M useW (revAcc.reverse ++ tail) = false) :
    revAcc.reverse ++ tail ∈
      dfsLift ((1 <<< M) - 1) half useW L M base_rem
        (base_rem.map fun x => (badMask 19 M x, badMask 19 M (x + half)))
        (mkSuffix (base_rem.map fun x => (badMask 19 M x, badMask 19 M (x + half))))
        cov revAcc acc := by
  induction base_rem generalizing tail cov revAcc acc with
  | nil =>
    cases tail with
    | nil =>
      simp only [dfsLift, List.append_nil]
      have hcov_eq : cov = (1 <<< M) - 1 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [testBit_fullMask]
        by_cases ht : t < M
        · simp only [ht, decide_true]
          rcases hcov_lt t ht with h1 | ⟨k, hk, _⟩
          · exact h1
          · simp at hk
        · have hge : M ≤ t := Nat.le_of_not_lt ht
          simp only [ht, decide_false]
          exact hcov_ge t hge
      have hnotkill' : isKilled L M useW revAcc.reverse = false := by
        simpa using hnotkill
      simp [hcov_eq, hnotkill']
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases tail with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = xs.length := by simpa using hlen
      simp only [List.map_cons, mkSuffix, dfsLift]
      set opts_xs := xs.map fun z => (badMask 19 M z, badMask 19 M (z + half))
      set suf_xs := mkSuffix opts_xs
      set s_cur := badMask 19 M x ||| badMask 19 M (x + half) ||| suf_xs.headD 0
      have hge_opts : ∀ q ∈ opts_xs, ∀ t, M ≤ t →
          q.1.testBit t = false ∧ q.2.testBit t = false := by
        intro q hq t ht
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨testBit_badMask_ge ht, testBit_badMask_ge ht⟩
      have hs_cur_ge : ∀ t, M ≤ t → s_cur.testBit t = false := by
        intro t ht
        dsimp only [s_cur]
        rw [Nat.testBit_or, Nat.testBit_or, testBit_badMask_ge ht, testBit_badMask_ge ht,
          testBit_mkSuffix_ge hge_opts ht]
        rfl
      have htail_in_scur : ∀ (base : List ℕ) (tl : List ℕ) (hl : tl.length = base.length),
          (∀ k (hk : k < tl.length),
            tl[k] = base[k]'(hl ▸ hk) ∨ tl[k] = base[k]'(hl ▸ hk) + half) →
          ∀ t k (hk : k < tl.length),
            (badMask 19 M tl[k]).testBit t = true →
            ((mkSuffix (base.map fun z =>
              (badMask 19 M z, badMask 19 M (z + half)))).headD 0).testBit t = true := by
        intro base
        induction base with
        | nil =>
          intro tl hl _ t k hk
          cases tl with
          | nil => simp at hk
          | cons _ _ => simp at hl
        | cons b bs ihb =>
          intro tl hl hlf t k hk hbit
          cases tl with
          | nil => simp at hl
          | cons u us =>
            have hl' : us.length = bs.length := by simpa using hl
            change ((badMask 19 M b ||| badMask 19 M (b + half) |||
              (mkSuffix (bs.map fun z => (badMask 19 M z, badMask 19 M (z + half)))).headD 0)).testBit t = true
            rw [Nat.testBit_or, Nat.testBit_or]
            cases k with
            | zero =>
              have hu := hlf 0 (by simp)
              simp only [List.getElem_cons_zero] at hu hbit
              rcases hu with rfl | rfl
              · simp [hbit]
              · simp [hbit]
            | succ k' =>
              have hk' : k' < us.length := by simpa using hk
              have hus : ∀ j (hj : j < us.length),
                  us[j] = bs[j]'(hl' ▸ hj) ∨ us[j] = bs[j]'(hl' ▸ hj) + half := fun j hj =>
                hlf (j + 1) (by simpa using hj)
              have ih_res := ihb us hl' hus t k' hk' (by simpa using hbit)
              rw [ih_res]
              simp
      have hnot_prune : cov ||| s_cur = (1 <<< M) - 1 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [testBit_fullMask, Nat.testBit_or]
        by_cases ht : t < M
        · simp only [ht, decide_true]
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · simp [h1]
          · have hs_bit := htail_in_scur (x :: xs) (y :: ys) hlen hlift t k hk hbit
            change s_cur.testBit t = true at hs_bit
            rw [hs_bit]
            simp
        · have hge : M ≤ t := Nat.le_of_not_lt ht
          simp only [ht, decide_false]
          rw [hcov_ge t hge, hs_cur_ge t hge]
          rfl
      have hcond_false : ((cov ||| s_cur) != (1 <<< M) - 1) = false := by
        simp [hnot_prune]
      rw [hcond_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlift_ys : ∀ k (hk : k < ys.length),
          ys[k] = xs[k]'(hlen' ▸ hk) ∨ ys[k] = xs[k]'(hlen' ▸ hk) + half :=
        fun k hk => hlift (k + 1) (by simpa using hk)
      have hhy := hlift 0 (by simp)
      simp only [List.getElem_cons_zero] at hhy
      have happend : ∀ z, (z :: revAcc).reverse ++ ys = revAcc.reverse ++ z :: ys := by
        intro z; simp [List.reverse_cons]
      rcases hhy with rfl | rfl
      · refine subset_dfsLift xs opts_xs suf_xs (cov ||| badMask 19 M (y + half))
          ((y + half) :: revAcc) _ _ ?_
        rw [← happend y]
        refine ih ys (cov ||| badMask 19 M y) (y :: revAcc) acc hlen' hlift_ys ?_ ?_ ?_
        · intro t ht
          rw [Nat.testBit_or, hcov_ge t ht, testBit_badMask_ge ht]; rfl
        · intro t ht
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · left; rw [Nat.testBit_or, h1]; rfl
          · cases k with
            | zero =>
              left; rw [Nat.testBit_or]; simp at hbit; simp [hbit]
            | succ k' =>
              right; exact ⟨k', by simpa using hk, by simpa using hbit⟩
        · simpa [happend y] using hnotkill
      · rw [← happend (x + half)]
        refine ih ys (cov ||| badMask 19 M (x + half)) ((x + half) :: revAcc) _
          hlen' hlift_ys ?_ ?_ ?_
        · intro t ht
          rw [Nat.testBit_or, hcov_ge t ht, testBit_badMask_ge ht]; rfl
        · intro t ht
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · left; rw [Nat.testBit_or, h1]; rfl
          · cases k with
            | zero =>
              left; rw [Nat.testBit_or]; simp at hbit; simp [hbit]
            | succ k' =>
              right; exact ⟨k', by simpa using hk, by simpa using hbit⟩
        · simpa [happend (x + half)] using hnotkill

theorem mem_c2Stages_of_stageImproper {p : ℕ} {useW : Bool} (hp : 18 < p) :
    ∀ m (u : Fin 18 → ℕ),
      isStageImproper useW (2 ^ m) p u →
      (∀ i : Fin 18, u i % p = i.val + 1) →
      (List.finRange 18).map u ∈ c2Stages p useW m := by
  intro m
  induction m with
  | zero =>
    intro u hu hu_p
    have himp := isImproper_of_isStageImproper hu
    have hu_eq : ∀ i : Fin 18, u i = i.val + 1 := by
      intro i
      have hlt : u i < p := by simpa using (himp.1 i).1
      rw [← hu_p i, Nat.mod_eq_of_lt hlt]
    have hmap : (List.finRange 18).map u = List.range' 1 18 := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [hu_eq ⟨i, by simpa using h1⟩, add_comm]
    rw [hmap, c2Stages]
    simp
  | succ m ih =>
    intro u hu hu_p
    have hm_pos : 0 < 2 ^ m := pow_pos (by omega) m
    have hm1_pos : 0 < 2 ^ (m + 1) := pow_pos (by omega) (m + 1)
    have hp_pos : 0 < p := by omega
    have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ m)
    let v : Fin 18 → ℕ := fun i => u i % (2 ^ m * p)
    have hv : isStageImproper useW (2 ^ m) p v :=
      isStageImproper_of_dvd_level hm_pos hm1_pos hp_pos hdvd hu
    have hv_p : ∀ i : Fin 18, v i % p = i.val + 1 := by
      intro i
      dsimp only [v]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ m)), hu_p i]
    have hv_mem : (List.finRange 18).map v ∈ c2Stages p useW m := ih v hv hv_p
    change (List.finRange 18).map u ∈ c2Step p m useW (c2Stages p useW m)
    unfold c2Step
    set L := 2 ^ m
    set half := L * p
    set M := 2 * half
    have hM_eq : M = 2 ^ (m + 1) * p := by
      dsimp only [M, half, L]
      ring
    have h2L_eq : 2 * L = 2 ^ (m + 1) := by
      dsimp only [L]; ring
    have hnot_tw : ¬ hasTimeWitness (2 ^ (m + 1)) p u :=
      (isImproper_iff.mp (isImproper_of_isStageImproper hu)).2.2
    have hcov_lt : ∀ t, t < M → (0 : ℕ).testBit t = true ∨
        ∃ (k : ℕ) (hk : k < ((List.finRange 18).map u).length),
          (badMask 19 M ((List.finRange 18).map u)[k]).testBit t = true := by
      intro t ht
      right
      have ht_lvl : t < 2 ^ (m + 1) * p := hM_eq ▸ ht
      have hbad : ∃ i : Fin 18,
          distToInt ((t : ℝ) * u i / (2 ^ (m + 1) * p : ℕ)) < (1 : ℝ) / ((18 : ℕ) + 1) := by
        by_contra hall
        push Not at hall
        exact hnot_tw ⟨t, ht_lvl, fun i => by simpa using hall i⟩
      obtain ⟨i, hi⟩ := hbad
      have hM_pos : 0 < M := by rw [hM_eq]; exact Nat.mul_pos hm1_pos hp_pos
      have hcast : ((t : ℝ) * (u i : ℝ) / (2 ^ (m + 1) * p : ℕ)) =
          (((t * u i : ℕ) : ℝ) / (M : ℕ)) := by
        rw [hM_eq]; push_cast; rfl
      rw [hcast] at hi
      have hnot_le : ¬ ((1 : ℝ) / ((18 : ℕ) + 1) ≤ distToInt (((t * u i : ℕ) : ℝ) / (M : ℕ))) := by
        simpa using not_le_of_gt hi
      rw [le_distToInt_nat_div_iff 18 t (u i) M hM_pos] at hnot_le
      have hdist_lt : 19 * min ((t * u i) % M) (M - (t * u i) % M) < M := by
        unfold distToIntNat at hnot_le; omega
      refine ⟨i.val, by simp [i.isLt], ?_⟩
      simp only [List.getElem_map, List.getElem_finRange]
      rw [testBit_badMask]
      simp [ht, hdist_lt]
    have hnot_kill : isKilled (2 * L) M useW ([] ++ (List.finRange 18).map u) = false := by
      simp only [List.nil_append]
      rw [h2L_eq, hM_eq]
      by_contra hkill
      have hkill_true : isKilled (2 ^ (m + 1)) (2 ^ (m + 1) * p) useW ((List.finRange 18).map u) = true := by
        cases hres : isKilled (2 ^ (m + 1)) (2 ^ (m + 1) * p) useW ((List.finRange 18).map u) <;>
          simp_all
      exact not_isStageImproper_of_proper (isKilled_sound hkill_true) hu
    have hlen : ((List.finRange 18).map u).length = ((List.finRange 18).map v).length := by simp
    have hlift : ∀ k (hk : k < ((List.finRange 18).map u).length),
        ((List.finRange 18).map u)[k] = ((List.finRange 18).map v)[k]'(hlen ▸ hk) ∨
        ((List.finRange 18).map u)[k] = ((List.finRange 18).map v)[k]'(hlen ▸ hk) + half := by
      intro k hk
      have hk18 : k < 18 := by simpa using hk
      let i : Fin 18 := ⟨k, hk18⟩
      simp only [List.getElem_map, List.getElem_finRange]
      change u i = v i ∨ u i = v i + half
      have hu_lt : u i < 2 * half := by
        have hlt := ((isImproper_of_isStageImproper hu).1 i).1
        rw [← hM_eq] at hlt
        exact hlt
      have hq_lt : u i / half < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm_pos hp_pos)).mpr (Nat.mul_comm 2 half ▸ hu_lt)
      have hdecomp : u i = half * (u i / half) + v i := (Nat.div_add_mod (u i) half).symm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with h0 | h1
      · have hzero : u i / half = 0 := Nat.lt_one_iff.mp h0
        left; rw [hdecomp, hzero, mul_zero, zero_add]
      · right; rw [hdecomp, h1, mul_one, add_comm]
    -- Show membership in `foldl` from `hv_mem`.
    let stepFn := fun (acc : List (List ℕ)) (base : List ℕ) =>
      let opts := base.map fun x => (badMask 19 M x, badMask 19 M (x + half))
      let suf := mkSuffix opts
      dfsLift ((1 <<< M) - 1) half useW (2 * L) M base opts suf 0 [] acc
    have hfold_mono : ∀ (l : List (List ℕ)) (init : List (List ℕ)),
        ∀ z ∈ init, z ∈ l.foldl stepFn init := by
      intro l
      induction l with
      | nil => intro init z hz; exact hz
      | cons b bs ihb =>
        intro init z hz
        apply ihb
        exact subset_dfsLift b _ _ 0 [] init z hz
    have hfold_mem : ∀ (l : List (List ℕ)) (init : List (List ℕ)),
        (List.finRange 18).map v ∈ l →
        (List.finRange 18).map u ∈ l.foldl stepFn init := by
      intro l
      induction l with
      | nil => intro _ hmem; simp at hmem
      | cons b bs ihb =>
        intro init hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem_bs
        · dsimp only [List.foldl_cons]
          apply hfold_mono bs (stepFn init ((List.finRange 18).map v))
          simpa [stepFn] using mem_dfsLift ((List.finRange 18).map v) ((List.finRange 18).map u)
            0 [] init hlen hlift (fun _ _ => Nat.zero_testBit _) hcov_lt hnot_kill
        · exact ihb (stepFn init b) hmem_bs
    exact hfold_mem (c2Stages p useW m) [] hv_mem

theorem c2Cert_sound {p j : ℕ} {useW : Bool} (hp : 18 < p)
    (hcert : c2Cert p j useW = true) :
    ∀ u : Fin 18 → ℕ,
      isStageImproper useW (2 ^ j) p u →
      (∀ i : Fin 18, u i % p = i.val + 1) →
      ∃ B : ℕ, Nat.Coprime B (2 ^ j * p) ∧ B % p = 1 ∧
        ∀ i : Fin 18, u i = (B * (i.val + 1)) % (2 ^ j * p) := by
  intro u hu hu_p
  unfold c2Cert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have hmem := mem_c2Stages_of_stageImproper hp j u hu hu_p
  have hum := hcert.2 ((List.finRange 18).map u) hmem
  have hcons : (List.finRange 18).map u = u ⟨0, by omega⟩ :: ((List.finRange 18).tail.map u) := by
    have hfr : List.finRange 18 = ⟨0, Nat.zero_lt_succ 17⟩ :: (List.finRange 18).tail := by
      decide
    conv_lhs => rw [hfr, List.map_cons]
  rw [hcons] at hum
  unfold isUnitMult18 at hum
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hum
  obtain ⟨⟨hgcdL, hBp⟩, hcoords⟩ := hum
  refine ⟨u ⟨0, by omega⟩, ?_, hBp, fun i => ?_⟩
  · have hcopL : Nat.Coprime (u ⟨0, by omega⟩) (2 ^ j) := Nat.coprime_iff_gcd_eq_one.mpr hgcdL
    have hcop_p : Nat.Coprime (u ⟨0, by omega⟩) p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : Nat.gcd (u ⟨0, by omega⟩) p ∣ u ⟨0, by omega⟩ % p :=
        (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)
      rw [hBp] at hdvd
      exact Nat.dvd_one.mp hdvd
    exact hcopL.mul_right hcop_p
  · have hci := hcoords i
    rw [← hcons] at hci
    have hget : ((List.finRange 18).map u).getD i.val 0 = u i := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rwa [hget] at hci

/-- Normalize any tight-orbit improper tuple mod `p` to `u₃ i % p = i + 1` at arbitrary level `ell`. -/
theorem normalize_tightOrbit_stage {useW : Bool} {ell p c : ℕ}
    (hell : 0 < ell) (hp : Nat.Prime p) (hp19 : 18 < p)
    (hcop_ell : Nat.Coprime ell p) (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin 18)} {ε : Fin 18 → Bool} {u : Fin 18 → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i))
    (hu : isStageImproper useW ell p u) :
    ∃ u' : Fin 18 → ℕ, isStageImproper useW ell p u' ∧
      ∀ i : Fin 18, u' i % p = i.val + 1 := by
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨a, ha_cop, ha_one⟩ :=
    exists_unit_mul_mod_eq_one (ell := ell) (p := p) (x := c) hp1 hcop_ell hc
  let u1 := unitScale ell p a u
  have hu1 : isStageImproper useW ell p u1 :=
    isStageImproper_unitScale hell hp.pos ha_cop hu
  let flip : Fin 18 → Bool := fun j => ε (σ.symm j)
  let u2 := signFlip ell p flip u1
  have hu2 : isStageImproper useW ell p u2 := isStageImproper_signFlip flip hu1
  let u3 := u2 ∘ σ
  have hu3 : isStageImproper useW ell p u3 := isStageImproper_comp_perm σ hu2
  refine ⟨u3, hu3, fun i => ?_⟩
  have hi : i.val + 1 < p := by have := i.isLt; omega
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
  have hu1_B : ∀ j, inB ell p (u1 j) := (isImproper_of_isStageImproper hu1).1
  have hsf : signFlip ell p flip u1 (σ i) % p =
      if flip (σ i) then p - u1 (σ i) % p else u1 (σ i) % p := by
    unfold signFlip
    split_ifs with hf
    · exact sub_mod_prime (hu1_B (σ i))
    · rfl
  change signFlip ell p flip u1 (σ i) % p = i.val + 1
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

/-- **Toner Prop C.2 (Binary-Lift Tight-Orbit Kill for `K = 19`):**
If `p` is prime with `19 < p`, `342 < 2^j * p`, and `c2Cert p j useW = true`, then no tuple
in the tight orbit modulo `p` can be `isStageImproper useW (2^j * 19) p`. -/
theorem c2_tight_orbit_kill {useW : Bool} {p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 342 < 2 ^ j * p)
    (hcert : c2Cert p j useW = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin 18)} {ε : Fin 18 → Bool} {u : Fin 18 → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isStageImproper useW (2 ^ j * 19) p u := by
  intro hu
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hell_pos : 0 < 2 ^ j * 19 := Nat.mul_pos h2j_pos (by omega)
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  have hcop19 : Nat.Coprime 19 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  have hcop_ell : Nat.Coprime (2 ^ j * 19) p := (hcop2.pow_left j).mul_left hcop19
  -- Step 1: normalize mod `p`.
  obtain ⟨u3, hu3, hu3_p⟩ :=
    normalize_tightOrbit_stage hell_pos hp (by omega) hcop_ell hc horbit hu
  -- Step 2: descend to level `2^j`.
  let v : Fin 18 → ℕ := fun i => u3 i % (2 ^ j * p)
  have hv : isStageImproper useW (2 ^ j) p v :=
    isStageImproper_of_dvd_level h2j_pos hell_pos hp.pos (dvd_mul_right (2 ^ j) 19) hu3
  have hv_p : ∀ i : Fin 18, v i % p = i.val + 1 := fun i => by
    dsimp only [v]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ j)), hu3_p i]
  -- Step 3: apply `c2Cert_sound` to express `v` as `B * (1..18) mod (2^j * p)`.
  obtain ⟨B, hB_cop, _hB_p, hB_eq⟩ := c2Cert_sound (by omega) hcert v hv hv_p
  -- Step 4: rescale `u3` by `a ≡ B⁻¹ (mod 2^j * p)` so `u4 i % (2^j * p) = i + 1`.
  obtain ⟨a, ha_cop, ha_inv⟩ :=
    exists_unit_mul_mod_eq_one_composite (M := 2 ^ j * p) (ell := 19) (B := B)
      (by omega) (by omega) hB_cop
  have hmul_eq : (2 ^ j * 19) * p = 19 * (2 ^ j * p) := by ring
  have ha_cop' : Nat.Coprime a ((2 ^ j * 19) * p) := by rwa [hmul_eq]
  let u4 := unitScale (2 ^ j * 19) p a u3
  have hu4 : isStageImproper useW (2 ^ j * 19) p u4 :=
    isStageImproper_unitScale hell_pos hp.pos ha_cop' hu3
  have hu4_mod : ∀ i : Fin 18, u4 i % (2 ^ j * p) = i.val + 1 := by
    intro i
    have hi : i.val + 1 < 2 ^ j * p := by have := i.isLt; omega
    dsimp only [u4, unitScale]
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (2 ^ j * p) 19)]
    rw [Nat.mul_mod, show u3 i % (2 ^ j * p) = (B * (i.val + 1)) % (2 ^ j * p) from hB_eq i]
    rw [← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (a * B), ha_inv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hi]
  -- Step 5: apply `tight_lifts_extProper_coprime` at level `19`, modulus `2^j * p`, and transport.
  have hprop_19 : isExtProper 19 (2 ^ j * p) u4 :=
    tight_lifts_extProper_coprime (K := 19) (M := 2 ^ j * p) (by omega) hj hu4_mod
  have hprop_stage : isStageProper useW (2 ^ j * 19) p u4 :=
    (isStageProper_congr_level hmul_eq).mpr (isStageProper_of_extProper hprop_19)
  exact not_isStageImproper_of_proper hprop_stage hu4

/-- `c2_tight_orbit_kill` specialized to `isExtImproper` (`useW = false`). -/
theorem c2_tight_orbit_kill_ext {p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 342 < 2 ^ j * p)
    (hcert : c2Cert p j false = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin 18)} {ε : Fin 18 → Bool} {u : Fin 18 → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isExtImproper (2 ^ j * 19) p u :=
  c2_tight_orbit_kill (useW := false) hp hp19 hj hcert hc horbit

/-- `c2_tight_orbit_kill` specialized to `isWExtImproper` (`useW = true`). -/
theorem c2_tight_orbit_kill_wExt {p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 342 < 2 ^ j * p)
    (hcert : c2Cert p j true = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin 18)} {ε : Fin 18 → Bool} {u : Fin 18 → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isWExtImproper (2 ^ j * 19) p u :=
  c2_tight_orbit_kill (useW := true) hp hp19 hj hcert hc horbit

/-- **Stage-1 tight-orbit + C.2 emptiness:**
If every stage-improper tuple at level `ell` lies in the `K = 19` tight orbit mod `p`,
and `c2Cert p j useW = true` with `2^j * p > 342`, then level `Nat.lcm ell (2^j) * 19`
has no stage-improper tuples. -/
theorem no_stageImproper_nineteen_of_c2_stage {useW : Bool} {ell p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 342 < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2Cert p j useW = true)
    (hstage : ∀ u : Fin 18 → ℕ,
      isStageImproper useW ell p u → inTightOrbit 19 p u)
    (u : Fin 18 → ℕ) :
    ¬ isStageImproper useW (Nat.lcm ell (2 ^ j) * 19) p u := by
  intro hu
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hlcm_pos : 0 < Nat.lcm ell (2 ^ j) := Nat.lcm_pos hell h2j_pos
  have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * 19 := Nat.mul_pos hlcm_pos (by omega)
  have hdvd_ell : ell ∣ Nat.lcm ell (2 ^ j) * 19 :=
    (Nat.dvd_lcm_left ell (2 ^ j)).trans (dvd_mul_right _ _)
  let u_ell : Fin 18 → ℕ := fun i => u i % (ell * p)
  have hu_ell : isStageImproper useW ell p u_ell :=
    isStageImproper_of_dvd_level hell hfull_pos hp.pos hdvd_ell hu
  obtain ⟨c, σ, ε, hc, horb⟩ := hstage u_ell hu_ell
  have hdvd_c2 : 2 ^ j * 19 ∣ Nat.lcm ell (2 ^ j) * 19 :=
    Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ell (2 ^ j)) 19
  have hc2_pos : 0 < 2 ^ j * 19 := Nat.mul_pos h2j_pos (by omega)
  let u_c2 : Fin 18 → ℕ := fun i => u i % ((2 ^ j * 19) * p)
  have hu_c2 : isStageImproper useW (2 ^ j * 19) p u_c2 :=
    isStageImproper_of_dvd_level hc2_pos hfull_pos hp.pos hdvd_c2 hu
  have horb_c2 : ∀ i : Fin 18, u_c2 (σ i) % p = tightSignedRes p c (i.val + 1) (ε i) := by
    intro i
    have h1 : u_c2 (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p (2 ^ j * 19))
    have h2 : u_ell (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p ell)
    rw [h1, ← h2, horb i]
  exact c2_tight_orbit_kill hp hp19 hj hcert hc horb_c2 hu_c2

/-- **k=19 C.2 Prime Gate:**
If every `isStageImproper useW ell p` tuple at level `ell` lies in the tight orbit mod `p`,
and `c2Cert p j useW = true` with `2^j * p > 342`, then every injective positive
counterexample `v : Fin 18 → ℕ` satisfies `p ∣ speedProd v`. -/
theorem dvd_speedProd_nineteen_of_c2_stage {useW : Bool} {ell p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 342 < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2Cert p j useW = true)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin 18 → ℕ,
      isStageImproper useW ell p u → inTightOrbit 19 p u)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * 19 :=
    Nat.mul_pos (Nat.lcm_pos hell h2j_pos) (by omega)
  have hno := no_stageImproper_nineteen_of_c2_stage hp hp19 hj hell hcert hstage
  cases useW
  · exact dvd_speedProd_of_not_hasLR_of_no_extImproper (by omega) hfull_pos hp.pos hprev
      hno hinj hpos hce
  · exact dvd_speedProd_of_not_hasLR_of_no_wExtImproper (by omega) hfull_pos hp.pos hprev
      hno hinj hpos hce

/-! ### Smoke test (`p = 317, j = 1`) -/

/-- Smoke test: `c2Cert 317 1 false = true` (kills `k = 19` tight orbit at `p = 317`
via a single binary lift `2 * 317 = 634 > 342` without weighted shift). -/
example : c2Cert 317 1 false = true := by native_decide

end LonelyRunner
