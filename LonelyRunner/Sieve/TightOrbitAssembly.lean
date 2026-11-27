module

public import LonelyRunner.Sieve.TightOrbit
public import LonelyRunner.Sieve.LinPatternsNineteen
public import Mathlib.Data.Nat.Prime.Basic
public meta import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Idea B assembly splice

If every ext-improper tuple at a level `ell` coprime to `K` lies in the signed
unit-orbit of `(1,…,K-1)` modulo `p`, CRT + `tight_orbit_extProper` empty the
combined level `ell * K` without enumerating the `K^{n-1}` fiber.

Used at `k = 19` (`K = 19`, `linPatterns_nineteen`) and at `k = 11` for
`p > 110` (`linPatterns_of_mul_lt`).
-/

namespace LonelyRunner

open scoped BigOperators

instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Residues of `u` modulo `p` lie in the signed unit-orbit of `(1,…,n)`.
Indexed by `n` so `Fin n` is defeq (unlike `Fin ((n+1)-1)`). -/
def inTightOrbitOf {n : ℕ} (p : ℕ) (u : Fin n → ℕ) : Prop :=
  ∃ (c : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    Nat.Coprime c p ∧
      ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)

/-- Residues of `u` modulo `p` lie in the signed unit-orbit of `(1,…,K-1)`. -/
def inTightOrbit (K p : ℕ) (u : Fin (K - 1) → ℕ) : Prop :=
  inTightOrbitOf (n := K - 1) p u

theorem inTightOrbit_congr_mod_p {K p : ℕ} {u v : Fin (K - 1) → ℕ}
    (h : ∀ i, u i % p = v i % p) (hu : inTightOrbit K p u) :
    inTightOrbit K p v := by
  obtain ⟨c, σ, ε, hc, horb⟩ := hu
  refine ⟨c, σ, ε, hc, fun i => ?_⟩
  rw [← h (σ i), horb i]

/-- If `u ∘ σ` is in the tight orbit, so is `u`. -/
theorem inTightOrbitOf_of_comp {n p : ℕ} {σ : Equiv.Perm (Fin n)}
    {u : Fin n → ℕ} (h : inTightOrbitOf p (u ∘ σ)) :
    inTightOrbitOf p u := by
  obtain ⟨c, τ, ε, hc, horb⟩ := h
  refine ⟨c, τ.trans σ, ε, hc, fun i => ?_⟩
  simpa [Function.comp] using horb i

theorem inTightOrbit_of_comp {K p : ℕ} {σ : Equiv.Perm (Fin (K - 1))}
    {u : Fin (K - 1) → ℕ} (h : inTightOrbit K p (u ∘ σ)) :
    inTightOrbit K p u :=
  inTightOrbitOf_of_comp h

theorem inTightOrbitOf_congr_mod_p {n p : ℕ} {u v : Fin n → ℕ}
    (h : ∀ i, u i % p = v i % p) (hu : inTightOrbitOf p u) :
    inTightOrbitOf p v := by
  obtain ⟨c, σ, ε, hc, horb⟩ := hu
  refine ⟨c, σ, ε, hc, fun i => ?_⟩
  rw [← h (σ i), horb i]

theorem signFlip_mod_p {n ell p : ℕ} {flip : Fin n → Bool} {u : Fin n → ℕ}
    (hB : ∀ i, inB ell p (u i)) (i : Fin n) :
    signFlip ell p flip u i % p =
      if flip i then p - u i % p else u i % p := by
  unfold signFlip
  split_ifs with hf
  · exact sub_mod_prime (hB i)
  · rfl

theorem tightSignedRes_not {p c k : ℕ} (neg : Bool) (hp : 0 < p) :
    tightSignedRes p c k (!neg) = (p - tightSignedRes p c k neg) % p := by
  cases neg
  · simp [tightSignedRes]
  · simp only [tightSignedRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set r := c * k % p
    have hrlt : r < p := Nat.mod_lt _ hp
    by_cases hz : r = 0
    · simp [hz]
    · have hpr : (p - r) % p = p - r :=
        Nat.mod_eq_of_lt (Nat.sub_lt hp (Nat.pos_of_ne_zero hz))
      rw [hpr, Nat.sub_sub_self (Nat.le_of_lt hrlt), Nat.mod_eq_of_lt hrlt]

theorem mul_tightSignedRes {p a c k : ℕ} (neg : Bool) (hp : 0 < p)
    (hcop : Nat.Coprime a p) :
    (a * tightSignedRes p c k neg) % p = tightSignedRes p (a * c) k neg := by
  cases neg
  · simp only [tightSignedRes, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mul_mod_mod, Nat.mul_assoc]
  · simp only [tightSignedRes, ↓reduceIte]
    set r := c * k % p
    have hrlt : r < p := Nat.mod_lt _ hp
    by_cases hz : r = 0
    · have hpr : (p - r) % p = 0 := by simp [hz]
      have hac : (a * c * k) % p = 0 := by
        have hr0 : c * k % p = 0 := hz
        rw [Nat.mul_assoc a c k, Nat.mul_mod, hr0, Nat.mul_zero, Nat.zero_mod]
      rw [hpr, Nat.mul_zero, Nat.zero_mod, hac, Nat.sub_zero, Nat.mod_self]
    · have hpr : (p - r) % p = p - r :=
        Nat.mod_eq_of_lt (Nat.sub_lt hp (Nat.pos_of_ne_zero hz))
      have hane : (a * r) % p ≠ 0 := by
        intro h0
        have hd := Nat.dvd_of_mod_eq_zero h0
        have hr0 : p ∣ r := hcop.symm.dvd_of_dvd_mul_left hd
        have : r = 0 := Nat.eq_zero_of_dvd_of_lt hr0 hrlt
        exact hz this
      rw [hpr, mul_neg_mod hp (Nat.le_of_lt hrlt) hane]
      have hmul : (a * r) % p = (a * c * k) % p := by
        rw [Nat.mul_mod_mod, Nat.mul_assoc]
      rw [hmul]
      have hpos' : 0 < (a * c * k) % p := by
        rw [← hmul]; exact Nat.pos_of_ne_zero hane
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hp hpos')]

/-- Sign-flipping coordinates preserves the tight-orbit property (backwards). -/
theorem inTightOrbitOf_of_signFlip {n ell p : ℕ} {flip : Fin n → Bool}
    {u : Fin n → ℕ} (hp : 0 < p) (hB : ∀ i, inB ell p (u i))
    (h : inTightOrbitOf p (signFlip ell p flip u)) :
    inTightOrbitOf p u := by
  obtain ⟨c, σ, ε, hc, horb⟩ := h
  refine ⟨c, σ, fun i => if flip (σ i) then !(ε i) else ε i, hc, fun i => ?_⟩
  have hsf := signFlip_mod_p (flip := flip) hB (σ i)
  have hBσ := hB (σ i)
  have hrpos : 0 < u (σ i) % p := by
    by_contra h0
    exact hBσ.2 (Nat.dvd_of_mod_eq_zero (by omega))
  have hrlt : u (σ i) % p < p := Nat.mod_lt _ hp
  by_cases hfl : flip (σ i)
  · simp only [hfl, ↓reduceIte] at hsf ⊢
    have hneg : p - u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i) := by
      rw [← hsf, horb i]
    have hsfpos : 0 < tightSignedRes p c (i.val + 1) (ε i) := by
      rw [← hneg]; omega
    have : u (σ i) % p = p - tightSignedRes p c (i.val + 1) (ε i) := by omega
    rw [this, ← Nat.mod_eq_of_lt (by omega : p - tightSignedRes p c (i.val + 1) (ε i) < p),
      tightSignedRes_not (ε i) hp]
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hsf ⊢
    rw [← hsf, horb i]

/-- Unit-scaling coordinates preserves the tight-orbit property (backwards). -/
theorem inTightOrbitOf_of_unitScale {n ell p a : ℕ} {u : Fin n → ℕ}
    (hp1 : 1 < p) (hcop : Nat.Coprime a (ell * p))
    (h : inTightOrbitOf p (unitScale ell p a u)) :
    inTightOrbitOf p u := by
  obtain ⟨c, σ, ε, hc, horb⟩ := h
  have hcop_a : Nat.Coprime a p := hcop.coprime_dvd_right (dvd_mul_left p ell)
  obtain ⟨ainv, hainv_cop, hainv⟩ :=
    exists_unit_mul_mod_eq_one (ell := 1) hp1 (Nat.coprime_one_left _) hcop_a
  have hainv_p : Nat.Coprime ainv p := by
    rwa [Nat.one_mul] at hainv_cop
  refine ⟨ainv * c, σ, ε, Nat.coprime_mul_iff_left.mpr ⟨hainv_p, hc⟩, fun i => ?_⟩
  have hsc := unitScale_mod_p (n := n) (ell := ell) (p := p) (a := a) u (σ i)
  have : (ainv * (unitScale ell p a u (σ i) % p)) % p = u (σ i) % p := by
    rw [hsc, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hainv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_mod]
  rw [← this, horb i, mul_tightSignedRes (ε i) (by omega) hainv_p]

theorem coprime_of_primes_lt {K p : ℕ} (hK : Nat.Prime K) (hp : Nat.Prime p)
    (hKp : K < p) : Nat.Coprime K p :=
  (Nat.coprime_primes hK hp).mpr (ne_of_lt hKp)

/-- Tight-orbit residues cannot be ext-improper at level `K`. -/
theorem not_isExtImproper_of_inTightOrbit {K p : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hp : Nat.Prime p) (hKp : K < p)
    (hlin : linPatterns p K = true)
    {u : Fin (K - 1) → ℕ} (horbit : inTightOrbit K p u)
    (hu : isExtImproper K p u) : False := by
  obtain ⟨c, σ, ε, hc, horb⟩ := horbit
  exact not_isExtImproper_of_tightOrbit hK hp hKp
    (coprime_of_primes_lt Fact.out hp hKp) hlin hc horb hu

/-- **CRT splice.** Stage-1 survivors at `ell` (coprime to `K`) in the tight orbit
imply `I_ext(K-1, ell·K, p) = ∅`. -/
theorem no_extImproper_mul_of_tight_stage {K ell p : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hp : Nat.Prime p) (hKp : K < p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell K)
    (hlin : linPatterns p K = true)
    (hstage : ∀ u : Fin (K - 1) → ℕ,
      isExtImproper ell p u → inTightOrbit K p u)
    (u : Fin (K - 1) → ℕ) :
    ¬ isExtImproper (ell * K) p u := by
  intro hu
  have hKpos : 0 < K := Nat.lt_of_lt_of_le (by omega : 0 < 3) hK
  obtain ⟨hu_ell, hu_K, hres, _⟩ :=
    crt_lift_factors_extImproper hell hKpos hp.pos hcopEll hu
  obtain ⟨c, σ, ε, hc, horb⟩ := hstage (fun i => u i % (ell * p)) hu_ell
  have horbitK : ∀ i,
      (u (σ i) % (K * p)) % p = tightSignedRes p c (i.val + 1) (ε i) := by
    intro i
    have h1 : (u (σ i) % (ell * p)) % p = tightSignedRes p c (i.val + 1) (ε i) :=
      horb i
    have h2 : (u (σ i) % (ell * p)) % p = (u (σ i) % (K * p)) % p := hres (σ i)
    exact h2.symm.trans h1
  exact not_isExtImproper_of_tightOrbit hK hp hKp
    (coprime_of_primes_lt Fact.out hp hKp) hlin hc horbitK hu_K

/-- Prime-gate form: stage-1 tight-orbit certificate ⇒ `p ∣ speedProd v`. -/
theorem dvd_speedProd_of_tight_stage {K ell p : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 4 ≤ K) (hp : Nat.Prime p) (hKp : K < p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell K)
    (hlin : linPatterns p K = true)
    (hprev : ∀ m < K - 1, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin (K - 1) → ℕ,
      isExtImproper ell p u → inTightOrbit K p u)
    {v : Fin (K - 1) → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hK3 : 3 ≤ K := Nat.le_trans (by omega : 3 ≤ 4) hK
  have hn : 3 ≤ K - 1 := by omega
  have hellK : 0 < ell * K :=
    Nat.mul_pos hell (Nat.lt_of_lt_of_le (by omega : 0 < 4) hK)
  exact dvd_speedProd_of_not_hasLR_of_no_extImproper hn hellK hp.pos hprev
    (no_extImproper_mul_of_tight_stage hK3 hp hKp hell hcopEll hlin hstage)
    hinj hpos hce

/-! ### `k = 19` (`K = 19`, `n = 18`) -/

theorem not_prime_332_to_342_except_337 {n : ℕ}
    (hlo : 332 ≤ n) (hhi : n ≤ 342) (hne : n ≠ 337) : ¬ Nat.Prime n := by
  have hlt : n - 332 < 11 := by omega
  have heq : 332 + (n - 332) = n := Nat.add_sub_of_le hlo
  have hgap : ∀ k < 11, 332 + k ≠ 337 → ¬ Nat.Prime (332 + k) := by
    native_decide
  have := hgap (n - 332) hlt (by rwa [heq])
  rwa [heq] at this

/-- `linPatterns p 19` for every prime `p ≥ 331` (shards 331, 337; Lemma 4.3 above 342). -/
theorem linPatterns_nineteen_of_prime_ge {p : ℕ}
    (hp : Nat.Prime p) (hge : 331 ≤ p) :
    linPatterns p 19 = true := by
  by_cases h331 : p = 331
  · rw [h331]; exact linPatterns_19_331
  · by_cases h337 : p = 337
    · rw [h337]; exact linPatterns_19_337
    · have h332 : 332 ≤ p :=
        Nat.succ_le_of_lt (lt_of_le_of_ne hge (Ne.symm h331))
      by_cases hhi : p ≤ 342
      · exact absurd hp (not_prime_332_to_342_except_337 h332 hhi h337)
      · exact linPatterns_nineteen_of_gt (Nat.lt_of_not_ge hhi)

theorem no_extImproper_nineteen_of_tight_stage {ell p : ℕ}
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell 19)
    (hstage : ∀ u : Fin 18 → ℕ,
      isExtImproper ell p u → inTightOrbit 19 p u)
    (u : Fin 18 → ℕ) :
    ¬ isExtImproper (ell * 19) p u :=
  no_extImproper_mul_of_tight_stage (K := 19) (by omega) hp hKp hell hcopEll
    (linPatterns_nineteen_of_prime_ge hp hge) hstage u

/-- k=19 prime gate: skip the `19^{17}` lift once stage-1 survivors are the tight orbit. -/
theorem dvd_speedProd_nineteen_of_tight_stage {ell p : ℕ}
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell 19)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin 18 → ℕ,
      isExtImproper ell p u → inTightOrbit 19 p u)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage (K := 19) (by omega) hp hKp hell hcopEll
    (linPatterns_nineteen_of_prime_ge hp hge) hprev hstage hinj hpos hce

/-- Smoke: canonical `(1,…,18)` is ext-proper at level 19 for `p = 347`. -/
theorem canonical_eighteen_extProper_347 :
    isExtProper 19 347 (fun i : Fin 18 => i.val + 1) :=
  tight_lifts_extProper (K := 19) (by omega) (by omega)
    (linPatterns_nineteen_of_gt (by omega)) fun i =>
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ i.isLt) (by omega : 19 < 347))

/-! ### `k = 11` (`K = 11`, `n = 10`), inclusion `p > 110` -/

theorem linPatterns_eleven_of_gt {p : ℕ} (hp : 10 * 11 < p) :
    linPatterns p 11 = true :=
  linPatterns_of_mul_lt (by omega) (by omega)

theorem no_extImproper_eleven_of_tight_stage {ell p : ℕ}
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell 11)
    (hstage : ∀ u : Fin 10 → ℕ,
      isExtImproper ell p u → inTightOrbit 11 p u)
    (u : Fin 10 → ℕ) :
    ¬ isExtImproper (ell * 11) p u :=
  no_extImproper_mul_of_tight_stage (K := 11) (by omega) hp
    (Nat.lt_trans (by omega : 11 < 110) hpgt) hell hcopEll
    (linPatterns_eleven_of_gt hpgt) hstage u

/-- k=11 prime gate for `p > 110`: skip the `×11` lift. -/
theorem dvd_speedProd_eleven_of_tight_stage {ell p : ℕ}
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell 11)
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin 10 → ℕ,
      isExtImproper ell p u → inTightOrbit 11 p u)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage (K := 11) (by omega) hp
    (Nat.lt_trans (by omega : 11 < 110) hpgt) hell hcopEll
    (linPatterns_eleven_of_gt hpgt) hprev hstage hinj hpos hce

end LonelyRunner
