module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.PrimeGate
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Prime-power extra divisibility (`PrimePowerGate`)

The classical and extended prime gates (`dvd_speedProd_of_not_hasLR_of_no_improper`,
`dvd_speedProd_of_not_hasLR_of_no_extImproper`) do **not** require the modulus `p` to
be prime. Instantiating them at `p = q ^ e` yields `q ^ e ∣ speedProd v` for every
injective positive counterexample, which is a strictly stronger contribution to
`extSieveLcm` than `baseLcm n` whenever `e` exceeds the `q`-adic valuation of
`lcm(2, …, n+1)` (namely `max { k | q ^ k ≤ n + 1 }`).

Typical extra moduli are the first powers strictly above `n+1`:
`16, 25, 27, 49, 121, …`. `posInt_of_primeDivs` already accepts these in `ms`.
Emptiness of `I_ext(n, ell, q ^ e)` is a computational gate (FastSieve / orbit-CRT),
not proved here.

Hermite/KZ `flagB` / `flagK` tightening is L1 (`ZonotopeKannan`) and is not spliced
in this file.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Gates at a (possibly composite) modulus `p = q ^ e` -/

/-- Prime-power form of the extended gate: `p` may be `q ^ e`. -/
theorem dvd_speedProd_of_no_extImproper_pow
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_extImproper hn hell hp Hprev hI hinj hpos hnot

/-- Prime-power form of Rosenfeld's original gate: `p` may be `q ^ e`. -/
theorem dvd_speedProd_of_no_improper_pow
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (H : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n))
    (hI : ∀ w : Fin n → ℕ, ¬ isImproper ell p w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_improper hn hell hp H hI hinj hpos hnot

/-- Specialized to `p = q ^ e`. -/
theorem dvd_speedProd_of_no_extImproper_prime_pow
    {n ell q e : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtImproper ell (q ^ e) w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : q ^ e ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_pow hn hell (Nat.pow_pos hq) Hprev hI hinj hpos hnot

/-! ### `baseLcm` vs extra powers -/

/-- Every `j ∈ {2, …, n+1}` divides `baseLcm n`. -/
theorem dvd_baseLcm_of_mem_Icc {n j : ℕ} (h2 : 2 ≤ j) (hle : j ≤ n + 1) :
    j ∣ baseLcm n := by
  unfold baseLcm
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h2, hle⟩)

/-- In particular every prime power `q ^ e ≤ n + 1` (with `q ^ e ≥ 2`) already
divides `baseLcm n`. Extra divisibility requires `q ^ e > n + 1`. -/
theorem pow_dvd_baseLcm_of_le {n q e : ℕ} (h2 : 2 ≤ q ^ e) (hle : q ^ e ≤ n + 1) :
    q ^ e ∣ baseLcm n :=
  dvd_baseLcm_of_mem_Icc h2 hle

/-- If `gcd(q ^ e, M) = q ^ e₀` with `e₀ ≤ e`, then
`lcm(q ^ e, M) = q ^ (e - e₀) * M`. This is the extra factor contributed by a
prime-power gate on top of a modulus `M` already divisible by `q ^ e₀`
(e.g. `M = baseLcm n`). -/
theorem lcm_pow_of_gcd_eq_pow {q e e0 M : ℕ}
    (hq : 0 < q) (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) M = q ^ e0) :
    Nat.lcm (q ^ e) M = q ^ (e - e0) * M := by
  have hpos : 0 < q ^ e0 := Nat.pow_pos hq
  have h := Nat.gcd_mul_lcm (q ^ e) M
  rw [hg] at h
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    q ^ e0 * Nat.lcm (q ^ e) M = q ^ e * M := h
    _ = q ^ (e0 + (e - e0)) * M := by rw [Nat.add_sub_of_le he]
    _ = q ^ e0 * q ^ (e - e0) * M := by rw [pow_add]
    _ = q ^ e0 * (q ^ (e - e0) * M) := by rw [mul_assoc]

/-! ### First extra prime powers for `n = 10..18` (`k = 11..19`)

For each prime `q ≤ n+1`, the next power `q^{e+1}` with `e = max { k | q^k ≤ n+1 }`.
The extra factor in `lcm(extra, baseLcm n)` is exactly `∏_{q ≤ n+1} q`. -/

def extraPrimePowersTen : List ℕ := [16, 25, 27, 49, 121]

def extraPrimePowersEleven : List ℕ := extraPrimePowersTen

def extraPrimePowersTwelve : List ℕ := [16, 25, 27, 49, 121, 169]

def extraPrimePowersThirteen : List ℕ := extraPrimePowersTwelve

def extraPrimePowersFourteen : List ℕ := extraPrimePowersTwelve

def extraPrimePowersFifteen : List ℕ := [25, 27, 32, 49, 121, 169]

def extraPrimePowersSixteen : List ℕ := [25, 27, 32, 49, 121, 169, 289]

def extraPrimePowersSeventeen : List ℕ := extraPrimePowersSixteen

def extraPrimePowersEighteen : List ℕ := [25, 27, 32, 49, 121, 169, 289, 361]

theorem extraPrimePowersTen_pos {m : ℕ} (hm : m ∈ extraPrimePowersTen) : 1 < m := by
  simp [extraPrimePowersTen] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega

theorem extraPrimePowersTen_pow {m : ℕ} (hm : m ∈ extraPrimePowersTen) :
    ∃ q e, Nat.Prime q ∧ 0 < e ∧ m = q ^ e ∧ 11 < m := by
  simp [extraPrimePowersTen] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 4, by decide, by omega, rfl, by omega⟩
  · exact ⟨5, 2, by decide, by omega, rfl, by omega⟩
  · exact ⟨3, 3, by decide, by omega, rfl, by omega⟩
  · exact ⟨7, 2, by decide, by omega, rfl, by omega⟩
  · exact ⟨11, 2, by decide, by omega, rfl, by omega⟩

/-- Concrete extra factor for `n = 10`: `lcm(16,25,27,49,121, baseLcm 10) = 2310 * baseLcm 10`.
(`2310 = 2·3·5·7·11`.) Unfolded so it does not depend on a `baseLcm` evaluation theorem. -/
theorem lcm_extraPrimePowersTen_base :
    extraPrimePowersTen.foldl Nat.lcm (baseLcm 10) = 2310 * baseLcm 10 := by
  unfold extraPrimePowersTen baseLcm
  decide

/-- `n = 11`: same extras as `n = 10` (`2310 = 2·3·5·7·11`). -/
theorem lcm_extraPrimePowersEleven_base :
    extraPrimePowersEleven.foldl Nat.lcm (baseLcm 11) = 2310 * baseLcm 11 := by
  unfold extraPrimePowersEleven extraPrimePowersTen baseLcm
  decide

/-- `n = 12`: extras include `13²`; extra factor `30030 = 2·3·5·7·11·13`. -/
theorem lcm_extraPrimePowersTwelve_base :
    extraPrimePowersTwelve.foldl Nat.lcm (baseLcm 12) = 30030 * baseLcm 12 := by
  unfold extraPrimePowersTwelve baseLcm
  decide

theorem lcm_extraPrimePowersThirteen_base :
    extraPrimePowersThirteen.foldl Nat.lcm (baseLcm 13) = 30030 * baseLcm 13 := by
  unfold extraPrimePowersThirteen extraPrimePowersTwelve baseLcm
  decide

theorem lcm_extraPrimePowersFourteen_base :
    extraPrimePowersFourteen.foldl Nat.lcm (baseLcm 14) = 30030 * baseLcm 14 := by
  unfold extraPrimePowersFourteen extraPrimePowersTwelve baseLcm
  decide

/-- `n = 15`: extras start at `2⁵`; extra factor still `30030`. -/
theorem lcm_extraPrimePowersFifteen_base :
    extraPrimePowersFifteen.foldl Nat.lcm (baseLcm 15) = 30030 * baseLcm 15 := by
  unfold extraPrimePowersFifteen baseLcm
  decide

/-- `n = 16`: extras include `17²`; extra factor `510510 = 2·3·5·7·11·13·17`. -/
theorem lcm_extraPrimePowersSixteen_base :
    extraPrimePowersSixteen.foldl Nat.lcm (baseLcm 16) = 510510 * baseLcm 16 := by
  unfold extraPrimePowersSixteen baseLcm
  decide

theorem lcm_extraPrimePowersSeventeen_base :
    extraPrimePowersSeventeen.foldl Nat.lcm (baseLcm 17) = 510510 * baseLcm 17 := by
  unfold extraPrimePowersSeventeen extraPrimePowersSixteen baseLcm
  decide

/-- `n = 18`: extras include `19²`; extra factor `9699690 = 2·3·5·7·11·13·17·19`. -/
theorem lcm_extraPrimePowersEighteen_base :
    extraPrimePowersEighteen.foldl Nat.lcm (baseLcm 18) = 9699690 * baseLcm 18 := by
  unfold extraPrimePowersEighteen baseLcm
  decide

end LonelyRunner
