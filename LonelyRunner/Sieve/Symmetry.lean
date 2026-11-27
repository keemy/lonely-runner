module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Orbit symmetries of `(n, ℓ, p)`-improper tuples

Proves that `isImproper ell p` is invariant under:
1. Coordinate permutations (`v ∘ σ` for `σ : Equiv.Perm (Fin n)`),
2. Coordinate-wise sign flips (`v i ↦ ℓp - v i` on any subset of coordinates),
3. Global unit scaling (`v i ↦ (a * v i) % (ℓp)` for `Nat.Coprime a (ℓ * p)`).

Combining these gives the canonical orbit theorem (`exists_canonical_improper`):
for an odd prime `p` coprime to `ell`, any nonempty `I(n, ell, p)` contains a tuple `u`
whose level-1 reduction satisfies `u 0 % p = 1` and `1 ≤ u i % p ≤ (p - 1) / 2` for all `i`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Modular symmetries of `distToIntNat` -/

/-- `distToIntNat` depends only on `a % q`. -/
theorem distToIntNat_mod (a q : ℕ) :
    distToIntNat (a % q) q = distToIntNat a q := by
  unfold distToIntNat
  rw [Nat.mod_mod]

/-- Negating a speed modulo `q` preserves `distToIntNat (t * ·) q`. -/
theorem distToIntNat_neg_mod (t v q : ℕ) (hq : 0 < q) (hv : v < q) :
    distToIntNat (t * (q - v)) q = distToIntNat (t * v) q := by
  unfold distToIntNat
  set r := (t * v) % q
  have hrlt : r < q := Nat.mod_lt _ hq
  have hsum : t * (q - v) + t * v = t * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hv)]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hdvd1 : q ∣ t * v := Nat.dvd_of_mod_eq_zero hr0
    have hdvd2 : q ∣ t * q := dvd_mul_left q t
    have hdvd3 : q ∣ t * (q - v) := by
      have hsub : t * (q - v) = t * q - t * v := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvd2 hdvd1
    have hmod : (t * (q - v)) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd3
    rw [hmod, hr0]
  · have hdiv : t * v = q * (t * v / q) + r := (Nat.div_add_mod (t * v) q).symm
    have hlt_tq : t * v < t * q := by
      have htpos : 0 < t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this
        simp [r] at hrpos
      exact Nat.mul_lt_mul_of_pos_left hv htpos
    have hk_lt : t * v / q < t := by
      have : q * (t * v / q) < q * t := by
        calc q * (t * v / q) ≤ q * (t * v / q) + r := Nat.le_add_right _ _
          _ = t * v := hdiv.symm
          _ < t * q := hlt_tq
          _ = q * t := Nat.mul_comm t q
      exact Nat.lt_of_mul_lt_mul_left this
    have hneg_eq : t * (q - v) = (q - r) + q * (t - 1 - t * v / q) := by
      have h1 : q * (t - 1 - t * v / q) + q * (t * v / q) + q = t * q := by
        have hstep : (t - 1 - t * v / q) + (t * v / q) + 1 = t := by omega
        calc q * (t - 1 - t * v / q) + q * (t * v / q) + q
            = q * ((t - 1 - t * v / q) + (t * v / q) + 1) := by ring
          _ = q * t := by rw [hstep]
          _ = t * q := Nat.mul_comm q t
      omega
    have hmod : (t * (q - v)) % q = q - r := by
      rw [hneg_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsub : q - (q - r) = r := by omega
    rw [hsub, min_comm]

/-- Negating the grid time modulo `q` preserves `distToIntNat (· * v) q`. -/
theorem distToIntNat_symm_time (t v q : ℕ) (hq : 0 < q) (ht : t < q) :
    distToIntNat ((q - t) * v) q = distToIntNat (t * v) q := by
  rw [Nat.mul_comm (q - t) v, Nat.mul_comm t v]
  exact distToIntNat_neg_mod v t q hq ht

/-- Moving a unit multiplier from speed to time modulo `q` preserves `distToIntNat`. -/
theorem distToIntNat_mul_unit (a t v q : ℕ) :
    distToIntNat (t * ((a * v) % q)) q = distToIntNat (((t * a) % q) * v) q := by
  rw [← distToIntNat_mod (t * ((a * v) % q)) q,
      ← distToIntNat_mod (((t * a) % q) * v) q]
  congr 1
  calc (t * ((a * v) % q)) % q
      = (t * (a * v)) % q := by rw [Nat.mul_mod_mod]
    _ = ((t * a) * v) % q := by rw [Nat.mul_assoc]
    _ = (((t * a) % q) * v) % q := by rw [Nat.mod_mul_mod]

/-! ### 1. Coordinate permutation symmetry -/

theorem gcdExcept_comp_perm {n : ℕ} (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    gcdExcept (v ∘ σ) i = gcdExcept v (σ i) := by
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have hne : σ.symm j ≠ i := fun h => hj.1 (by simpa using congrArg σ h)
    have hd := gcdExcept_dvd (v := v ∘ σ) hne
    simpa [Function.comp] using hd
  · refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have hne : σ j ≠ σ i := fun h => hj.1 (σ.injective h)
    exact gcdExcept_dvd (v := v) hne

theorem isGcdCoprime_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (h : isGcdCoprime ell p v) :
    isGcdCoprime ell p (v ∘ σ) := by
  intro i
  rw [gcdExcept_comp_perm]
  exact h (σ i)

theorem hasTimeWitness_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) :
    hasTimeWitness ell p (v ∘ σ) ↔ hasTimeWitness ell p v := by
  constructor
  · rintro ⟨t, ht, hd⟩
    refine ⟨t, ht, fun i => ?_⟩
    simpa [Function.comp] using hd (σ.symm i)
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, ht, fun i => hd (σ i)⟩

/-- Coordinate permutations preserve `(n, ℓ, p)`-improperness. -/
theorem isImproper_comp_perm {n ell p : ℕ} {v : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (h : isImproper ell p v) :
    isImproper ell p (v ∘ σ) := by
  rw [isImproper_iff] at h ⊢
  exact ⟨fun i => h.1 (σ i), isGcdCoprime_comp_perm σ h.2.1,
    mt (hasTimeWitness_comp_perm σ).mp h.2.2⟩

/-! ### 2. Coordinate-wise sign-flip symmetry -/

/-- Flip selected coordinates of `v` via `x ↦ ℓp - x`. -/
def signFlip {n : ℕ} (ell p : ℕ) (flip : Fin n → Bool) (v : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if flip i then ell * p - v i else v i

theorem inB_sub {ell p x : ℕ} (hx : inB ell p x) : inB ell p (ell * p - x) := by
  obtain ⟨hlt, hndvd⟩ := hx
  have hxpos : 0 < x := by
    by_contra h0
    have : x = 0 := by omega
    subst this
    exact hndvd (dvd_zero p)
  refine ⟨by omega, fun hdvd => hndvd ?_⟩
  have hsub : x = ell * p - (ell * p - x) := by omega
  rw [hsub]
  exact Nat.dvd_sub (dvd_mul_left p ell) hdvd

theorem inB_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (hB : ∀ i, inB ell p (v i)) : ∀ i, inB ell p (signFlip ell p flip v i) := by
  intro i
  unfold signFlip
  cases flip i
  · simpa using hB i
  · simpa using inB_sub (hB i)

theorem gcd_gcdExcept_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (hle : ∀ j, v j ≤ ell * p) (i : Fin n) :
    Nat.gcd (gcdExcept (signFlip ell p flip v) i) (ell * p) =
      Nat.gcd (gcdExcept v i) (ell * p) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have hd_q : Nat.gcd (gcdExcept (signFlip ell p flip v) i) (ell * p) ∣ ell * p :=
      Nat.gcd_dvd_right _ _
    have hd_sf : Nat.gcd (gcdExcept (signFlip ell p flip v) i) (ell * p) ∣
        signFlip ell p flip v j :=
      (Nat.gcd_dvd_left _ _).trans (gcdExcept_dvd hj.1)
    dsimp only [signFlip] at hd_sf
    cases hfi : flip j
    · simpa [hfi] using hd_sf
    · simp only [hfi, ↓reduceIte] at hd_sf
      have hsub : v j = ell * p - (ell * p - v j) := by
        have := hle j
        omega
      rw [hsub]
      exact Nat.dvd_sub hd_q hd_sf
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have hd_q : Nat.gcd (gcdExcept v i) (ell * p) ∣ ell * p :=
      Nat.gcd_dvd_right _ _
    have hd_v : Nat.gcd (gcdExcept v i) (ell * p) ∣ v j :=
      (Nat.gcd_dvd_left _ _).trans (gcdExcept_dvd hj.1)
    unfold signFlip
    cases flip j
    · simpa using hd_v
    · simpa using Nat.dvd_sub hd_q hd_v

theorem hasTimeWitness_signFlip {n ell p : ℕ} (hq : 0 < ell * p)
    (flip : Fin n → Bool) {v : Fin n → ℕ} (hlt : ∀ i, v i < ell * p) :
    hasTimeWitness ell p (signFlip ell p flip v) ↔ hasTimeWitness ell p v := by
  have hcoord : ∀ (t : ℕ) (i : Fin n),
      ((1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * (signFlip ell p flip v i : ℕ) / (ell * p : ℕ))) ↔
      ((1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * (v i : ℕ) / (ell * p : ℕ))) := by
    intro t i
    have hcast1 : ((t : ℝ) * (signFlip ell p flip v i : ℕ) / (ell * p : ℕ)) =
        (((t * signFlip ell p flip v i : ℕ) : ℝ) / (ell * p : ℕ)) := by push_cast; rfl
    have hcast2 : ((t : ℝ) * (v i : ℕ) / (ell * p : ℕ)) =
        (((t * v i : ℕ) : ℝ) / (ell * p : ℕ)) := by push_cast; rfl
    rw [hcast1, hcast2, le_distToInt_nat_div_iff _ _ _ _ hq,
        le_distToInt_nat_div_iff _ _ _ _ hq]
    unfold signFlip
    cases flip i
    · rfl
    · simp only [↓reduceIte]
      rw [distToIntNat_neg_mod t (v i) (ell * p) hq (hlt i)]
  constructor
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, ht, fun i => (hcoord t i).mp (hd i)⟩
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, ht, fun i => (hcoord t i).mpr (hd i)⟩

/-- Coordinate-wise sign flips preserve `(n, ℓ, p)`-improperness. -/
theorem isImproper_signFlip {n ell p : ℕ} (flip : Fin n → Bool) {v : Fin n → ℕ}
    (h : isImproper ell p v) :
    isImproper ell p (signFlip ell p flip v) := by
  rw [isImproper_iff] at h ⊢
  obtain ⟨hB, hgcd, htw⟩ := h
  rcases Nat.eq_zero_or_pos (ell * p) with hq0 | hq
  · refine ⟨inB_signFlip flip hB, ?_, ?_⟩
    · intro i
      rw [gcd_gcdExcept_signFlip flip (fun j => Nat.le_of_lt (hB j).1)]
      exact hgcd i
    · rintro ⟨t, ht, _⟩
      omega
  · refine ⟨inB_signFlip flip hB, ?_, ?_⟩
    · intro i
      rw [gcd_gcdExcept_signFlip flip (fun j => Nat.le_of_lt (hB j).1)]
      exact hgcd i
    · exact mt (hasTimeWitness_signFlip hq flip (fun i => (hB i).1)).mp htw

/-! ### 3. Global unit-scaling symmetry -/

/-- Scale every coordinate of `v` by `a` modulo `ℓp`. -/
def unitScale {n : ℕ} (ell p a : ℕ) (v : Fin n → ℕ) : Fin n → ℕ :=
  fun i => (a * v i) % (ell * p)

theorem inB_unitScale {ell p a x : ℕ} (hell : 0 < ell) (hp : 0 < p)
    (hcop : Nat.Coprime a (ell * p)) (hx : inB ell p x) :
    inB ell p ((a * x) % (ell * p)) := by
  refine ⟨Nat.mod_lt _ (Nat.mul_pos hell hp), fun hdvd => hx.2 ?_⟩
  have hpa : Nat.Coprime a p := hcop.coprime_dvd_right (dvd_mul_left p ell)
  have hax : p ∣ a * x := by
    have hdecomp : a * x = ell * p * (a * x / (ell * p)) + (a * x) % (ell * p) :=
      (Nat.div_add_mod (a * x) (ell * p)).symm
    rw [hdecomp]
    exact Nat.dvd_add ((dvd_mul_left p ell).mul_right _) hdvd
  exact hpa.symm.dvd_of_dvd_mul_left hax

theorem isGcdCoprime_unitScale {n ell p a : ℕ} {v : Fin n → ℕ}
    (hcop : Nat.Coprime a (ell * p)) (hgcd : isGcdCoprime ell p v) :
    isGcdCoprime ell p (unitScale ell p a v) := by
  intro i
  set d := Nat.gcd (gcdExcept (unitScale ell p a v) i) (ell * p)
  have hd_q : d ∣ ell * p := Nat.gcd_dvd_right _ _
  have hd_a : Nat.Coprime a d := hcop.coprime_dvd_right hd_q
  have hd_v : d ∣ gcdExcept v i := by
    refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have hd_u : d ∣ (a * v j) % (ell * p) :=
      (Nat.gcd_dvd_left _ _).trans (gcdExcept_dvd hj.1)
    have hd_av : d ∣ a * v j := by
      have hdecomp : a * v j = ell * p * (a * v j / (ell * p)) + (a * v j) % (ell * p) :=
        (Nat.div_add_mod (a * v j) (ell * p)).symm
      rw [hdecomp]
      exact Nat.dvd_add (hd_q.mul_right _) hd_u
    exact hd_a.symm.dvd_of_dvd_mul_left hd_av
  have hd1 : d ∣ Nat.gcd (gcdExcept v i) (ell * p) := Nat.dvd_gcd hd_v hd_q
  rw [hgcd i] at hd1
  exact Nat.dvd_one.mp hd1

theorem hasTimeWitness_of_unitScale {n ell p a : ℕ} (hq : 0 < ell * p)
    {v : Fin n → ℕ} (h : hasTimeWitness ell p (unitScale ell p a v)) :
    hasTimeWitness ell p v := by
  obtain ⟨t, _, hd⟩ := h
  refine ⟨(t * a) % (ell * p), Nat.mod_lt _ hq, fun i => ?_⟩
  have hi := hd i
  have hcast1 : ((t : ℝ) * (unitScale ell p a v i : ℕ) / (ell * p : ℕ)) =
      (((t * ((a * v i) % (ell * p)) : ℕ) : ℝ) / (ell * p : ℕ)) := by
    unfold unitScale; push_cast; rfl
  have hcast2 : ((((t * a) % (ell * p) : ℕ) : ℝ) * (v i : ℕ) / (ell * p : ℕ)) =
      (((((t * a) % (ell * p)) * v i : ℕ) : ℝ) / (ell * p : ℕ)) := by
    push_cast; rfl
  rw [hcast1, le_distToInt_nat_div_iff _ _ _ _ hq] at hi
  rw [hcast2, le_distToInt_nat_div_iff _ _ _ _ hq, ← distToIntNat_mul_unit a t (v i) (ell * p)]
  exact hi

/-- Scaling by any unit modulo `ℓp` preserves `(n, ℓ, p)`-improperness. -/
theorem isImproper_unitScale {n ell p a : ℕ} (hell : 0 < ell) (hp : 0 < p)
    (hcop : Nat.Coprime a (ell * p)) {v : Fin n → ℕ} (h : isImproper ell p v) :
    isImproper ell p (unitScale ell p a v) := by
  rw [isImproper_iff] at h ⊢
  refine ⟨fun i => inB_unitScale hell hp hcop (h.1 i),
    isGcdCoprime_unitScale hcop h.2.1,
    mt (hasTimeWitness_of_unitScale (Nat.mul_pos hell hp)) h.2.2⟩

/-! ### 4. Canonical orbit representative at level `ℓ` -/

/-- Existence of a unit `a` modulo `ℓp` satisfying `(a * x) % p = 1`, when `gcd(ℓ, p) = 1`
and `gcd(x, p) = 1`. -/
theorem exists_unit_mul_mod_eq_one {ell p x : ℕ} (hp1 : 1 < p)
    (hcop_ell : Nat.Coprime ell p) (hcop_x : Nat.Coprime x p) :
    ∃ a : ℕ, Nat.Coprime a (ell * p) ∧ (a * x) % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  let invX : ℕ := ((ZMod.unitOfCoprime x hcop_x)⁻¹ : (ZMod p)ˣ).val.val
  have hinv_zmod : ((invX : ZMod p) * (x : ZMod p)) = 1 := by
    have h1 : (invX : ZMod p) = ((ZMod.unitOfCoprime x hcop_x)⁻¹ : (ZMod p)ˣ).val :=
      ZMod.natCast_zmod_val _
    have h2 : (x : ZMod p) = (ZMod.unitOfCoprime x hcop_x : (ZMod p)ˣ).val := rfl
    rw [h1, h2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv_mod : invX * x ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_mul] using hinv_zmod
  let cr := Nat.chineseRemainder hcop_ell 1 invX
  refine ⟨cr.val, ?_, ?_⟩
  · have hmod_ell : cr.val ≡ 1 [MOD ell] := cr.property.1
    have hmod_p : cr.val * x ≡ 1 [MOD p] := (cr.property.2.mul_right x).trans hinv_mod
    have hcop_a_ell : Nat.Coprime cr.val ell := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd cr.val ell ∣ 1 := by
        have h1 : Nat.gcd cr.val ell ∣ cr.val := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd cr.val ell ∣ ell := Nat.gcd_dvd_right _ _
        have h3 : cr.val % ell = 1 % ell := hmod_ell
        have h4 : Nat.gcd cr.val ell ∣ cr.val % ell := (Nat.dvd_mod_iff h2).mpr h1
        rw [h3] at h4
        exact (Nat.dvd_mod_iff h2).mp h4
      exact Nat.dvd_one.mp hd
    have hcop_a_p : Nat.Coprime cr.val p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd cr.val p ∣ 1 := by
        have h1 : Nat.gcd cr.val p ∣ cr.val * x := (Nat.gcd_dvd_left _ _).mul_right x
        have h2 : Nat.gcd cr.val p ∣ p := Nat.gcd_dvd_right _ _
        have h3 : (cr.val * x) % p = 1 % p := hmod_p
        have h4 : Nat.gcd cr.val p ∣ (cr.val * x) % p := (Nat.dvd_mod_iff h2).mpr h1
        rw [h3] at h4
        exact (Nat.dvd_mod_iff h2).mp h4
      exact Nat.dvd_one.mp hd
    exact hcop_a_ell.mul_right hcop_a_p
  · have hmod_p : cr.val * x ≡ 1 [MOD p] := (cr.property.2.mul_right x).trans hinv_mod
    change (cr.val * x) % p = 1 % p at hmod_p
    rw [hmod_p, Nat.mod_eq_of_lt hp1]

/-- For `x ∈ B(ℓ, p)`, flipping `x ↦ ℓp - x` replaces `x % p` with `p - x % p`. -/
theorem sub_mod_prime {ell p x : ℕ} (hx : inB ell p x) :
    (ell * p - x) % p = p - x % p := by
  obtain ⟨hlt, hndvd⟩ := hx
  have hppos : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    subst this
    simp at hlt
  set r := x % p
  have hrpos : 0 < r := by
    by_contra hr0
    have : x % p = 0 := by omega
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have hrlt : r < p := Nat.mod_lt x hppos
  have hdiv : x = p * (x / p) + r := (Nat.div_add_mod x p).symm
  have hqlt : x / p < ell := by
    have : p * (x / p) < p * ell := by
      calc p * (x / p) ≤ p * (x / p) + r := Nat.le_add_right _ _
        _ = x := hdiv.symm
        _ < ell * p := hlt
        _ = p * ell := Nat.mul_comm ell p
    exact Nat.lt_of_mul_lt_mul_left this
  have heq : ell * p - x = (p - r) + p * (ell - 1 - x / p) := by
    have h1 : p * (ell - 1 - x / p) + p * (x / p) + p = ell * p := by
      have hstep : (ell - 1 - x / p) + (x / p) + 1 = ell := by omega
      calc p * (ell - 1 - x / p) + p * (x / p) + p
          = p * ((ell - 1 - x / p) + (x / p) + 1) := by ring
        _ = p * ell := by rw [hstep]
        _ = ell * p := Nat.mul_comm p ell
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Canonical orbit theorem:** for an odd prime `p` coprime to `ℓ`, if `I(n, ℓ, p)` is
nonempty then it contains a tuple `u` whose mod-`p` residues satisfy `u 0 % p = 1` and
`1 ≤ u i % p ≤ (p - 1) / 2` for every coordinate `i`. -/
theorem exists_canonical_improper {n ell p : ℕ} (hn : 0 < n) (hell : 0 < ell)
    (hp : Nat.Prime p) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (h : ∃ u : Fin n → ℕ, isImproper ell p u) :
    ∃ u : Fin n → ℕ, isImproper ell p u ∧
      u ⟨0, hn⟩ % p = 1 ∧
      ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2 := by
  obtain ⟨u0, hu0⟩ := h
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hcop_u0 : Nat.Coprime (u0 ⟨0, hn⟩) p :=
    (hp.coprime_iff_not_dvd.mpr (hu0.1 ⟨0, hn⟩).2).symm
  obtain ⟨a, ha_cop, ha_one⟩ := exists_unit_mul_mod_eq_one (by omega) hcop hcop_u0
  let u1 := unitScale ell p a u0
  have hu1 : isImproper ell p u1 := isImproper_unitScale hell hp.pos ha_cop hu0
  have hu1_zero : u1 ⟨0, hn⟩ % p = 1 := by
    change ((a * u0 ⟨0, hn⟩) % (ell * p)) % p = 1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell)]
    exact ha_one
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip ell p flip u1
  have hu2 : isImproper ell p u2 := isImproper_signFlip flip hu1
  refine ⟨u2, hu2, ?_, ?_⟩
  · have hflip0 : flip ⟨0, hn⟩ = false := by
      simp only [flip, hu1_zero, decide_eq_false_iff_not]
      omega
    change (if flip ⟨0, hn⟩ then ell * p - u1 ⟨0, hn⟩ else u1 ⟨0, hn⟩) % p = 1
    simp [hflip0, hu1_zero]
  · intro i
    have hBi := hu1.1 i
    have hrpos : 0 < u1 i % p := by
      by_contra h0
      have : u1 i % p = 0 := by omega
      exact hBi.2 (Nat.dvd_of_mod_eq_zero this)
    have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
    change 1 ≤ (if flip i then ell * p - u1 i else u1 i) % p ∧
      (if flip i then ell * p - u1 i else u1 i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u1 i % p
    · have hfi : flip i = true := by simp [flip, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]
      omega
    · have hfi : flip i = false := by simp [flip, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Strong canonical orbit theorem with prime-power prefix:** when `ℓ = q^k * ell_rem`
with `q` prime, `p` odd prime, `gcd(q^k, p) = 1`, `gcd(ell_rem, q^k * p) = 1`, and `2 ≤ n`,
any nonempty `I(n, ℓ, p)` contains a tuple `u` whose first coordinate satisfies
`u 0 % (q^k * p) = 1` (fixing `a 0 = 0` through the entire `q^k` lifting prefix) while every
coordinate satisfies `1 ≤ u i % p ≤ (p - 1) / 2`. -/
theorem exists_canonical_improper_primePow {n q k ell_rem p : ℕ}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (h : ∃ u : Fin n → ℕ, isImproper (q ^ k * ell_rem) p u) :
    ∃ u : Fin n → ℕ, isImproper (q ^ k * ell_rem) p u ∧
      u ⟨0, by omega⟩ % (q ^ k * p) = 1 ∧
      ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2 := by
  obtain ⟨u0, hu0⟩ := h
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have hell_pos : 0 < q ^ k * ell_rem := Nat.mul_pos hqk_pos hrem
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  -- Find an index `i0` with `Nat.Coprime (u0 i0) (q ^ k)`.
  have hex_cop : ∃ i0 : Fin n, Nat.Coprime (u0 i0) (q ^ k) := by
    cases k with
    | zero => exact ⟨⟨0, by omega⟩, by simp⟩
    | succ k' =>
      by_contra hall
      have hdvd_all : ∀ j : Fin n, q ∣ u0 j := by
        intro j
        by_contra hndvd
        have hcop_q : Nat.Coprime (u0 j) q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
        exact hall ⟨j, hcop_q.pow_right (k' + 1)⟩
      have hdvd_ge : q ∣ gcdExcept u0 ⟨0, by omega⟩ :=
        Finset.dvd_gcd fun j _ => hdvd_all j
      have hdvd_lvl : q ∣ (q ^ (k' + 1) * ell_rem) * p :=
        ((dvd_pow_self q (Nat.succ_ne_zero k')).mul_right ell_rem).mul_right p
      have hdvd_gcd : q ∣ Nat.gcd (gcdExcept u0 ⟨0, by omega⟩) ((q ^ (k' + 1) * ell_rem) * p) :=
        Nat.dvd_gcd hdvd_ge hdvd_lvl
      have hgcd1 : Nat.gcd (gcdExcept u0 ⟨0, by omega⟩) ((q ^ (k' + 1) * ell_rem) * p) = 1 :=
        (isImproper_iff.mp hu0).2.1 ⟨0, by omega⟩
      rw [hgcd1] at hdvd_gcd
      exact hq.not_dvd_one hdvd_gcd
  obtain ⟨i0, hi0_cop⟩ := hex_cop
  let u_sw := u0 ∘ Equiv.swap ⟨0, by omega⟩ i0
  have hu_sw : isImproper (q ^ k * ell_rem) p u_sw :=
    isImproper_comp_perm (Equiv.swap ⟨0, by omega⟩ i0) hu0
  have hu_sw0_eq : u_sw ⟨0, by omega⟩ = u0 i0 := by
    simp [u_sw]
  have hcop_u0_qk : Nat.Coprime (u_sw ⟨0, by omega⟩) (q ^ k) := by
    rw [hu_sw0_eq]; exact hi0_cop
  have hcop_u0_p : Nat.Coprime (u_sw ⟨0, by omega⟩) p :=
    (hp.coprime_iff_not_dvd.mpr (hu_sw.1 ⟨0, by omega⟩).2).symm
  have hcop_u0 : Nat.Coprime (u_sw ⟨0, by omega⟩) (q ^ k * p) :=
    hcop_u0_qk.mul_right hcop_u0_p
  have hqkp_gt1 : 1 < q ^ k * p := by
    calc 1 < p := by omega
      _ = 1 * p := (one_mul p).symm
      _ ≤ q ^ k * p := Nat.mul_le_mul_right p hqk_pos
  obtain ⟨a, ha_cop', ha_one⟩ := exists_unit_mul_mod_eq_one hqkp_gt1 hcop_rem hcop_u0
  have hmul_eq : (q ^ k * ell_rem) * p = ell_rem * (q ^ k * p) := by ring
  have ha_cop : Nat.Coprime a ((q ^ k * ell_rem) * p) := by
    rw [hmul_eq]; exact ha_cop'
  let u1 := unitScale (q ^ k * ell_rem) p a u_sw
  have hu1 : isImproper (q ^ k * ell_rem) p u1 :=
    isImproper_unitScale hell_pos hp.pos ha_cop hu_sw
  have hu1_qkp : u1 ⟨0, by omega⟩ % (q ^ k * p) = 1 := by
    change ((a * u_sw ⟨0, by omega⟩) % ((q ^ k * ell_rem) * p)) % (q ^ k * p) = 1
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (q ^ k * p) ell_rem)]
    exact ha_one
  have hu1_zero : u1 ⟨0, by omega⟩ % p = 1 := by
    have hdvd : p ∣ q ^ k * p := dvd_mul_left p (q ^ k)
    rw [← Nat.mod_mod_of_dvd (u1 ⟨0, by omega⟩) hdvd, hu1_qkp, Nat.mod_eq_of_lt (by omega)]
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip (q ^ k * ell_rem) p flip u1
  have hu2 : isImproper (q ^ k * ell_rem) p u2 := isImproper_signFlip flip hu1
  refine ⟨u2, hu2, ?_, ?_⟩
  · have hflip0 : flip ⟨0, by omega⟩ = false := by
      simp only [flip, hu1_zero, decide_eq_false_iff_not]
      omega
    change (if flip ⟨0, by omega⟩ then (q ^ k * ell_rem) * p - u1 ⟨0, by omega⟩
      else u1 ⟨0, by omega⟩) % (q ^ k * p) = 1
    simp [hflip0, hu1_qkp]
  · intro i
    have hBi := hu1.1 i
    have hrpos : 0 < u1 i % p := by
      by_contra h0
      have : u1 i % p = 0 := by omega
      exact hBi.2 (Nat.dvd_of_mod_eq_zero this)
    have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
    change 1 ≤ (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ∧
      (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u1 i % p
    · have hfi : flip i = true := by simp [flip, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]
      omega
    · have hfi : flip i = false := by simp [flip, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]
      omega

end LonelyRunner
