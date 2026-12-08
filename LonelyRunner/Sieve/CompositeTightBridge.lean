module

public import LonelyRunner.Sieve.RustTightLiftLog
public import LonelyRunner.Sieve.CompositeTightLow
public import LonelyRunner.Sieve.CompositeTightOrbit
public import LonelyRunner.Sieve.CompositeTightK14
public import LonelyRunner.Sieve.CompositeTightK15
public import LonelyRunner.Sieve.CompositeTightK18
public import LonelyRunner.Sieve.CompositeTightK20
public import LonelyRunner.Sieve.CompositeTightK21
public import LonelyRunner.Sieve.CompositeElim

@[expose] public section

/-!
# Composite-`K` Tight-Lift Bridge (`CompositeTightBridge`)

Connects tight-only rust searches recorded in `rustTightLiftLog` (`tools/emit_rust_trust.py
--mode tight-lift`) to the composite-`K` pure-kernel tight-lift theorems in
`CompositeTightLow`, `CompositeTightOrbit`, `CompositeTightK14`, `CompositeTightK15`,
`CompositeTightK18`, `CompositeTightK20`, and `CompositeTightK21`
(`hasLR_tightLift11_ge505`, `hasLR_tightLift13_ge771`, `hasLR_tightLift14_ge901`,
`hasLR_tightLift15_ge881`, `hasLR_tightLift17_ge1621` / `hasLR_tightLift17_ge5000`,
`hasLR_tightLift19_ge1901`, `hasLR_tightLift20_ge7141`), avoiding the `[2, 2, ...]`-times-`K`
lift explosion across all composite `k = n + 1 ∈ {12, 14, 15, 16, 18, 20, 21}`.

`rustTightLiftLog_sound` is the single trusted axiom for this path: it asserts that
every `(n, ell, p)` in `rustTightLiftLog` has all `I_ext(n, ell, p)` survivors satisfying
`isTightLiftMod (ell * p) u` (i.e. `CompositeTight.IsTightLift n (ell * p) (fun i => (u i : ℤ))`).
-/

namespace LonelyRunner

open scoped BigOperators

/-- Tight-lift predicate for `u : Fin n → ℕ` modulo `Q`, bridging to
`LonelyRunner.CompositeTight.IsTightLift`. -/
def isTightLiftMod {n : ℕ} (Q : ℕ) (u : Fin n → ℕ) : Prop :=
  CompositeTight.IsTightLift n Q (fun i => (u i : ℤ))

/-- **TRUSTED rust tight-lift search.** If `(n, ell, p)` is in `rustTightLiftLog`,
every `I_ext(n, ell, p)` tuple satisfies `isTightLiftMod (ell * p) u`. -/
public axiom rustTightLiftLog_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustTightLiftLog) :
    ∀ u : Fin n → ℕ, isExtImproper ell p u → isTightLiftMod (ell * p) u

/-- `CompositeTight.IsTightLift` is invariant under coordinatewise congruence modulo `Q`. -/
theorem isTightLift_congr_mod {n Q : ℕ} {w w' : Fin n → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (Q : ℤ)])
    (hw : CompositeTight.IsTightLift n Q w) :
    CompositeTight.IsTightLift n Q w' := by
  obtain ⟨b, b', ε, σ, hbb', hε, hmod⟩ := hw
  exact ⟨b, b', ε, σ, hbb', hε, fun i => (h i).symm.trans (hmod i)⟩

/-- `isTightLiftMod Q` lifts from residue representatives `fun i => v i % Q` back to `v`. -/
theorem isTightLiftMod_of_mod {n Q : ℕ} {v : Fin n → ℕ}
    (h : isTightLiftMod Q (fun i => v i % Q)) :
    isTightLiftMod Q v := by
  refine isTightLift_congr_mod (fun i => ?_) h
  show ((v i % Q : ℕ) : ℤ) % (Q : ℤ) = (v i : ℤ) % (Q : ℤ)
  rw [Int.natCast_emod, Int.emod_emod]

/-- If `v'` is primitive with `¬ HasLR v'` and `¬ p ∣ speedProd v'`, then its residue tuple
`fun i => v' i % (ell * p)` is `(n, ell, p)`-extended-improper. -/
theorem isExtImproper_mod_of_not_hasLR {n ell p : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v' : Fin n → ℕ} (hinj' : Function.Injective v') (hpos' : ∀ i, 0 < v' i)
    (hprim : speedGcd v' = 1) (hnot' : ¬ HasLR v') (hnd' : ¬ p ∣ speedProd v') :
    isExtImproper ell p (fun i => v' i % (ell * p)) := by
  let r : Fin n → ℕ := fun i => v' i % (ell * p)
  have hB : ∀ i, inB ell p (r i) := fun i =>
    inB_of_mod hp hell fun hpdiv => hnd' (dvd_speedProd hpdiv)
  refine ⟨hB, fun hext => ?_⟩
  rcases hext with (hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩
  · obtain ⟨i, hi⟩ := hgcd
    have hne := gcd_gcdExcept_mod_ne_one hi
    have hg2 := two_le_gcdExcept_of_gcd_ne_one hell hp hpos' (by omega) hne
    have Hn1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h := hprev (n - 1) (by omega)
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
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot' (hasLR_of_few_exceptions hd_prime hinj' hpos' h1 h2 h3
      (hprev _ (by omega)))

/-- Composite-`K` prime gate from a `rustTightLiftLog` entry and a tight-lift `HasLR`
theorem at modulus `ell * p`. -/
theorem dvd_speedProd_of_composite_tight_lift {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ rustTightLiftLog)
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hTL : ∀ v : Fin n → ℕ, speedGcd v = 1 → isTightLiftMod (ell * p) v → HasLR v)
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ p ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ n * speedProd v' := by
        have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)
  have hextImp : isExtImproper ell p (fun i => v' i % (ell * p)) :=
    isExtImproper_mod_of_not_hasLR hn hell hp.pos hprev hinj' hpos' hprim hnot' hnd'
  exact hnot' (hTL v' hprim (isTightLiftMod_of_mod (rustTightLiftLog_sound hlog _ hextImp)))

/-- `k = 12` (`n = 11`, `K = 12` composite) prime gate from a tight-only rust lift entry
when `505 ≤ ell * p`. -/
theorem dvd_speedProd_twelve_of_rustTightLift {ell p : ℕ}
    (hlog : (11, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 505 ≤ ell * p)
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 11 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift11_ge505 hQ hgcd htl)
    hinj hpos hce

/-- `k = 14` (`n = 13`, `K = 14` composite) prime gate from a tight-only rust lift entry
when `771 ≤ ell * p` (exact minimal `Q₀ = 771`). -/
theorem dvd_speedProd_fourteen_of_rustTightLift {ell p : ℕ}
    (hlog : (13, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 771 ≤ ell * p)
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift13_ge771 hQ hgcd htl)
    hinj hpos hce

/-- `k = 15` (`n = 14`, `K = 15` composite) prime gate from a tight-only rust lift entry
when `901 ≤ ell * p` (exact minimal `Q₀ = 901`). -/
theorem dvd_speedProd_fifteen_of_rustTightLift {ell p : ℕ}
    (hlog : (14, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 901 ≤ ell * p)
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift14_ge901 hQ hgcd htl)
    hinj hpos hce

/-- `k = 16` (`n = 15`, `K = 16` composite) prime gate from a tight-only rust lift entry
when `881 ≤ ell * p`. -/
theorem dvd_speedProd_sixteen_of_rustTightLift {ell p : ℕ}
    (hlog : (15, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 881 ≤ ell * p)
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift15_ge881 hQ hgcd htl)
    hinj hpos hce

/-- `k = 18` (`n = 17`, `K = 18` composite) prime gate from a tight-only rust lift entry
when `5000 ≤ ell * p` (legacy signature preserved; see `dvd_speedProd_eighteen_ge1621_of_rustTightLift`
for the exact minimal `Q₀ = 1621` version). -/
theorem dvd_speedProd_eighteen_of_rustTightLift {ell p : ℕ}
    (hlog : (17, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 5000 ≤ ell * p)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift17_ge5000 hQ hgcd htl)
    hinj hpos hce

/-- `k = 18` (`n = 17`, `K = 18` composite) prime gate from a tight-only rust lift entry
sharpened to the exact minimal threshold `1621 ≤ ell * p`. -/
theorem dvd_speedProd_eighteen_ge1621_of_rustTightLift {ell p : ℕ}
    (hlog : (17, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 1621 ≤ ell * p)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift17_ge1621 hQ hgcd htl)
    hinj hpos hce

/-- `k = 20` (`n = 19`, `K = 20` composite) prime gate from a tight-only rust lift entry
when `1901 ≤ ell * p`. -/
theorem dvd_speedProd_twenty_of_rustTightLift {ell p : ℕ}
    (hlog : (19, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 1901 ≤ ell * p)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift19_ge1901 hQ hgcd htl)
    hinj hpos hce

/-- `k = 21` (`n = 20`, `K = 21` composite) prime gate from a tight-only rust lift entry
when `7141 ≤ ell * p`. -/
theorem dvd_speedProd_twentyOne_of_rustTightLift {ell p : ℕ}
    (hlog : (20, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 7141 ≤ ell * p)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift20_ge7141 hQ hgcd htl)
    hinj hpos hce

end LonelyRunner
