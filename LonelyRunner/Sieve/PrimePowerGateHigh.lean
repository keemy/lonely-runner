module

public import LonelyRunner.Sieve.PrimePowerGate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High Prime-Power Divisibility Glue (`PrimePowerGateHigh`)

Pure-kernel `lcm` and `Real.log` glue theorems extending
`LonelyRunner.Sieve.PrimePowerGate` with the Wave 11 high prime-power gates:

* **Even powers of 2:** `2^6 = 64`, `2^7 = 128`, `2^8 = 256`, `2^9 = 512`
* **Higher powers of 3:** `3^4 = 81`, `3^5 = 243`, `3^6 = 729`
* **Fourth power of 5:** `5^4 = 625` (both over `v_5(D) = 1` and upgrading `5^3 = 125`)
* **Square of 23:** `23^2 = 529` (both coprime over `baseLcm n` and upgrading prime `23`)

Structure:
1. Public `baseLcm n` evaluations for `n = 11..20` (`k = 12..21`) and coprime-multiplier
   `Nat.gcd` transfer lemmas.
2. Composable individual prime-power add-on lemmas on top of any proven divisor
   `D ∣ speedProd v` (`2^6..2^9`, `3^4..3^6`, `5^4`, `23^2`), so any subset of gates can be
   chained onto `baseLcm n` or any existing suite (`no7`, `q2_7c`, `5c_7c`).
3. Standalone `baseLcm n` theorems for `3^4 = 81` (`k = 12`) and `3^5 = 243` (`k = 12..21`),
   plus `2^8 = 256`, `2^9 = 512`, `3^6 = 729`, `5^4 = 625`, `23^2 = 529`.
4. Combined high prime-power suite `lcm`, `Real.log`, and end-to-end assembly theorems
   `log_speedProd_k{12..21}_of_ppGates_high` (plus practical Wave 11 high-power-only suites).

All proofs are pure-kernel (`0` `sorry`, `0` `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner

/-! ### Exact `baseLcm n` values for `n = 11..20` (`k = 12..21`) -/

theorem highBaseLcm_11 : baseLcm 11 = 27720 := by unfold baseLcm; decide
theorem highBaseLcm_12 : baseLcm 12 = 360360 := by unfold baseLcm; decide
theorem highBaseLcm_13 : baseLcm 13 = 360360 := by unfold baseLcm; decide
theorem highBaseLcm_14 : baseLcm 14 = 360360 := by unfold baseLcm; decide
theorem highBaseLcm_15 : baseLcm 15 = 720720 := by unfold baseLcm; decide
theorem highBaseLcm_16 : baseLcm 16 = 12252240 := by unfold baseLcm; decide
theorem highBaseLcm_17 : baseLcm 17 = 12252240 := by unfold baseLcm; decide
theorem highBaseLcm_18 : baseLcm 18 = 232792560 := by unfold baseLcm; decide
theorem highBaseLcm_19 : baseLcm 19 = 232792560 := ppBaseLcm_nineteen
theorem highBaseLcm_20 : baseLcm 20 = 232792560 := ppBaseLcm_twenty

/-! ### Generic composable add-on helpers -/

/-- Multiplying a base modulus `B` by a factor `C` coprime to `q` preserves `gcd(q ^ e, ·)`. -/
theorem gcd_pow_mul_left_of_coprime {q e C B : ℕ} (hcop : Nat.Coprime q C) :
    Nat.gcd (q ^ e) (C * B) = Nat.gcd (q ^ e) B := by
  have hcop_pow : Nat.Coprime (q ^ e) C := hcop.pow_left e
  simpa [Nat.gcd_comm] using (Nat.Coprime.gcd_mul_left_cancel B hcop_pow.symm)

/-- Multiplier form of `log_speedProd_ge_add_primePow`: given `D ∣ speedProd v` with
`gcd(q^e, D) = q^e0`, an empty `(n, ell, q^e)`-extended-improper set yields
`q ^ (e - e0) * D ∣ speedProd v` and boosts `Real.log (D : ℝ)` by `(e - e0) * Real.log q`. -/
theorem log_speedProd_add_primePow_mul
    {n ell q e e0 D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)
    (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) D = q ^ e0)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    q ^ (e - e0) * D ∣ speedProd v ∧
      Real.log (D : ℝ) + ((e - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_ge_add_primePow hn hell hq hD he hg Hprev hI hinj hpos hnot hD_dvd
  rw [lcm_pow_of_gcd_eq_pow hq he hg] at h
  exact h

/-- Chaining helper: propagates an existing log lower bound `L ≤ Real.log D` through an
additional prime-power gate `q ^ e`. -/
theorem log_speedProd_chain_primePow
    {n ell q e e0 D : ℕ} {L : ℝ} (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)
    (he : e0 ≤ e) (hg : Nat.gcd (q ^ e) D = q ^ e0)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q e w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) (hL : L ≤ Real.log (D : ℝ)) :
    q ^ (e - e0) * D ∣ speedProd v ∧
      L + ((e - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) := by
  obtain ⟨hdvd, hlog⟩ :=
    log_speedProd_add_primePow_mul hn hell hq hD he hg Hprev hI hinj hpos hnot hD_dvd
  exact ⟨hdvd, by linarith⟩

/-- Public `foldl Nat.lcm` assembly helper matching `PrimePowerGate`'s private version. -/
theorem log_speedProd_of_foldl_pp_high {n C : ℕ} {ms : List ℕ} {rhs : ℝ}
    (hC : 0 < C) (hb : 0 < baseLcm n)
    (hlcm : ms.foldl Nat.lcm (baseLcm n) = C * baseLcm n)
    (hlog : Real.log ((ms.foldl Nat.lcm (baseLcm n) : ℕ) : ℝ) = rhs)
    {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v)
    (hms : ∀ m ∈ ms, m ∣ speedProd v) :
    C * baseLcm n ∣ speedProd v ∧ rhs ≤ Real.log (speedProd v : ℝ) := by
  have hdvd : ms.foldl Nat.lcm (baseLcm n) ∣ speedProd v :=
    foldl_lcm_dvd_of_dvd (baseLcm_dvd_speedProd_of_not_hasLR hnot) hms
  have hDpos : 0 < ms.foldl Nat.lcm (baseLcm n) := by rw [hlcm]; exact Nat.mul_pos hC hb
  refine ⟨hlcm ▸ hdvd, ?_⟩
  rw [← hlog]
  exact log_le_log_speedProd_of_dvd hDpos hpos hdvd

/-! ### Individual high prime-power add-on lemmas (`2^6..2^9`, `3^4..3^6`, `5^4`, `23^2`) -/

/-- Add `2^6 = 64` to a modulus `D` with `v_2(D) = 3` (`k = 12..15`): `×8`, `+3 ln 2`. -/
theorem log_speedProd_add_pp64_v2_3
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 64 D = 8)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 6 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    8 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 3 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 6) (e0 := 3)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^6 = 64` to a modulus `D` with `v_2(D) = 4` (`k = 16..21`): `×4`, `+2 ln 2`. -/
theorem log_speedProd_add_pp64_v2_4
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 64 D = 16)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 6 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    4 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 2 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 6) (e0 := 4)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^7 = 128` to a modulus `D` with `v_2(D) = 3` (`k = 12..15`): `×16`, `+4 ln 2`. -/
theorem log_speedProd_add_pp128_v2_3
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 128 D = 8)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 7 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    16 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 4 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 7) (e0 := 3)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^7 = 128` to a modulus `D` with `v_2(D) = 4` (`k = 16..21`): `×8`, `+3 ln 2`. -/
theorem log_speedProd_add_pp128_v2_4
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 128 D = 16)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 7 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    8 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 3 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 7) (e0 := 4)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^8 = 256` to a modulus `D` with `v_2(D) = 3` (`k = 12..15`): `×32`, `+5 ln 2`. -/
theorem log_speedProd_add_pp256_v2_3
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 256 D = 8)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 8 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    32 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 5 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 8) (e0 := 3)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^8 = 256` to a modulus `D` with `v_2(D) = 4` (`k = 16..21`): `×16`, `+4 ln 2`. -/
theorem log_speedProd_add_pp256_v2_4
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 256 D = 16)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 8 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    16 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 4 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 8) (e0 := 4)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^9 = 512` to a modulus `D` with `v_2(D) = 3` (`k = 12..15`): `×64`, `+6 ln 2`. -/
theorem log_speedProd_add_pp512_v2_3
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 512 D = 8)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 9 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    64 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 6 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 9) (e0 := 3)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `2^9 = 512` to a modulus `D` with `v_2(D) = 4` (`k = 16..21`): `×32`, `+5 ln 2`. -/
theorem log_speedProd_add_pp512_v2_4
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 512 D = 16)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 2 9 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    32 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 5 * Real.log 2 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 2) (e := 9) (e0 := 4)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `3^4 = 81` to a modulus `D` with `v_3(D) = 2` (all `k = 12..21`): `×9`, `+2 ln 3`. -/
theorem log_speedProd_add_pp81_v3_2
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 81 D = 9)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 3 4 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    9 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 2 * Real.log 3 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 3) (e := 4) (e0 := 2)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `3^5 = 243` to a modulus `D` with `v_3(D) = 2` (all `k = 12..21`): `×27`, `+3 ln 3`. -/
theorem log_speedProd_add_pp243_v3_2
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 243 D = 9)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    27 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 3) (e := 5) (e0 := 2)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `3^6 = 729` to a modulus `D` with `v_3(D) = 2` (all `k = 12..21`): `×81`, `+4 ln 3`. -/
theorem log_speedProd_add_pp729_v3_2
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 729 D = 9)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 3 6 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    81 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 4 * Real.log 3 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 3) (e := 6) (e0 := 2)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `5^4 = 625` to a modulus `D` with `v_5(D) = 1` (all `k = 12..21` base / `q2_7c`):
`×125`, `+3 ln 5` (`≈ +4.8283` nats). -/
theorem log_speedProd_add_pp625_v5_1
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 625 D = 5)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 5 4 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    125 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 3 * Real.log 5 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 5) (e := 4) (e0 := 1)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Upgrade a modulus `D` with `v_5(D) = 3` (e.g. `5c_7c` containing `5^3 = 125`) to `5^4 = 625`:
`×5`, `+ln 5` (`≈ +1.6094` nats). -/
theorem log_speedProd_add_pp625_over_pp125
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 625 D = 125)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 5 4 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    5 * D ∣ speedProd v ∧ Real.log (D : ℝ) + Real.log 5 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 5) (e := 4) (e0 := 3)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Add `23^2 = 529` to any modulus `D` coprime to `23` (all `k = 12..21` base & `q ≤ 19` suites):
`×529`, `+2 ln 23` (`≈ +6.2710` nats). -/
theorem log_speedProd_add_pp529_coprime
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hcop : Nat.Coprime 529 D)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 23 2 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    529 * D ∣ speedProd v ∧ Real.log (D : ℝ) + 2 * Real.log 23 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_ge_add_coprime_primePow (q := 23) (e := 2)
    hn hell (by omega) hD hcop Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-- Upgrade a modulus `D` already divisible by prime `23` (`gcd(529, D) = 23`) to `23^2 = 529`:
`×23`, `+ln 23` (`≈ +3.1355` nats). -/
theorem log_speedProd_add_pp529_over_p23
    {n ell D : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hD : 0 < D) (hg : Nat.gcd 529 D = 23)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell 23 2 w)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    23 * D ∣ speedProd v ∧ Real.log (D : ℝ) + Real.log 23 ≤ Real.log (speedProd v : ℝ) := by
  have h := log_speedProd_add_primePow_mul (q := 23) (e := 2) (e0 := 1)
    hn hell (by omega) hD (by omega) hg Hprev hI hinj hpos hnot hD_dvd
  simpa using h

/-! ### Standalone `3^4 = 81` & `3^5 = 243` certificates over `baseLcm n` (`k = 12..21`) -/

/-- `k = 12` (`n = 11`), standalone `3^4 = 81` gate over `baseLcm 11 = 27720`:
`9 * baseLcm 11 = 249480 ∣ speedProd v` (`+2 ln 3 ≈ +2.1972` nats). -/
theorem log_speedProd_k12_of_pp81
    (Hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell 3 4 w)
    {v : Fin 11 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    9 * baseLcm 11 ∣ speedProd v ∧
      Real.log (baseLcm 11 : ℝ) + 2 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp81_v3_2 (by omega) hell (by rw [highBaseLcm_11]; omega)
    (by rw [highBaseLcm_11]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 12` (`n = 11`), standalone `3^5 = 243` gate over `baseLcm 11 = 27720`:
`27 * baseLcm 11 = 748440 ∣ speedProd v` (`+3 ln 3 ≈ +3.2958` nats). -/
theorem log_speedProd_k12_of_pp243
    (Hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 11 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 11 ∣ speedProd v ∧
      Real.log (baseLcm 11 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_11]; omega)
    (by rw [highBaseLcm_11]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 13` (`n = 12`), standalone `3^5 = 243` gate over `baseLcm 12 = 360360` (`+3 ln 3`). -/
theorem log_speedProd_k13_of_pp243
    (Hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 12 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 12 ∣ speedProd v ∧
      Real.log (baseLcm 12 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_12]; omega)
    (by rw [highBaseLcm_12]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 14` (`n = 13`), standalone `3^5 = 243` gate over `baseLcm 13 = 360360` (`+3 ln 3`). -/
theorem log_speedProd_k14_of_pp243
    (Hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 13 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 13 ∣ speedProd v ∧
      Real.log (baseLcm 13 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_13]; omega)
    (by rw [highBaseLcm_13]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 15` (`n = 14`), standalone `3^5 = 243` gate over `baseLcm 14 = 360360` (`+3 ln 3`). -/
theorem log_speedProd_k15_of_pp243
    (Hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 14 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 14 ∣ speedProd v ∧
      Real.log (baseLcm 14 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_14]; omega)
    (by rw [highBaseLcm_14]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 16` (`n = 15`), standalone `3^5 = 243` gate over `baseLcm 15 = 720720` (`+3 ln 3`). -/
theorem log_speedProd_k16_of_pp243
    (Hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 15 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 15 ∣ speedProd v ∧
      Real.log (baseLcm 15 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_15]; omega)
    (by rw [highBaseLcm_15]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 17` (`n = 16`), standalone `3^5 = 243` gate over `baseLcm 16 = 12252240` (`+3 ln 3`). -/
theorem log_speedProd_k17_of_pp243
    (Hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 16 ∣ speedProd v ∧
      Real.log (baseLcm 16 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_16]; omega)
    (by rw [highBaseLcm_16]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 18` (`n = 17`), standalone `3^5 = 243` gate over `baseLcm 17 = 12252240` (`+3 ln 3`). -/
theorem log_speedProd_k18_of_pp243
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 17 ∣ speedProd v ∧
      Real.log (baseLcm 17 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_17]; omega)
    (by rw [highBaseLcm_17]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 19` (`n = 18`), standalone `3^5 = 243` gate over `baseLcm 18 = 232792560` (`+3 ln 3`). -/
theorem log_speedProd_k19_of_pp243
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 18 ∣ speedProd v ∧
      Real.log (baseLcm 18 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_18]; omega)
    (by rw [highBaseLcm_18]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 20` (`n = 19`), standalone `3^5 = 243` gate over `baseLcm 19 = 232792560` (`+3 ln 3`). -/
theorem log_speedProd_k20_of_pp243
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_19]; omega)
    (by rw [highBaseLcm_19]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-- `k = 21` (`n = 20`), standalone `3^5 = 243` gate over `baseLcm 20 = 232792560` (`+3 ln 3`). -/
theorem log_speedProd_k21_of_pp243
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell : ℕ} (hell : 0 < ell)
    (hI : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell 3 5 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    27 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) + 3 * Real.log 3 ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_pp243_v3_2 (by omega) hell (by rw [highBaseLcm_20]; omega)
    (by rw [highBaseLcm_20]; decide) Hprev hI hinj hpos hnot
    (baseLcm_dvd_speedProd_of_not_hasLR hnot)

/-! ### High Prime-Power Suites for `k = 12..21` (`n = 11..20`) -/

def highPPGatesK12 : List ℕ := [128, 243, 125, 343, 121]
def highPPGatesK13 : List ℕ := [256, 243, 125, 343, 121, 169]
def highPPGatesK14 : List ℕ := highPPGatesK13
def highPPGatesK15 : List ℕ := highPPGatesK13
def highPPGatesK16 : List ℕ := highPPGatesK13
def highPPGatesK17 : List ℕ := [256, 243, 125, 343, 121, 169, 289]
def highPPGatesK18 : List ℕ := [256, 243, 625, 343, 121, 169, 289, 529]
def highPPGatesK19 : List ℕ := [512, 729, 625, 343, 121, 169, 289, 361, 529]
def highPPGatesK20 : List ℕ := highPPGatesK19
def highPPGatesK21 : List ℕ := highPPGatesK19

/-- Wave 11 high-power-only suite for `k = 18`: `[2^8 = 256, 3^5 = 243, 5^4 = 625, 23^2 = 529]`. -/
def w11OnlyPPGatesK18 : List ℕ := [256, 243, 625, 529]

/-- Wave 11 high-power-only suite for `k = 19..21`: `[2^9 = 512, 3^6 = 729, 5^4 = 625, 23^2 = 529]`. -/
def w11OnlyPPGatesK19 : List ℕ := [512, 729, 625, 529]

/-! #### Exact `lcm` identities for `k = 12..21` high suites -/

theorem lcm_highPPGatesK12_base :
    highPPGatesK12.foldl Nat.lcm (baseLcm 11) = 5821200 * baseLcm 11 := by
  rw [highBaseLcm_11]; unfold highPPGatesK12; decide

theorem lcm_highPPGatesK13_base :
    highPPGatesK13.foldl Nat.lcm (baseLcm 12) = 151351200 * baseLcm 12 := by
  rw [highBaseLcm_12]; unfold highPPGatesK13; decide

theorem lcm_highPPGatesK14_base :
    highPPGatesK14.foldl Nat.lcm (baseLcm 13) = 151351200 * baseLcm 13 := by
  rw [highBaseLcm_13]; unfold highPPGatesK14 highPPGatesK13; decide

theorem lcm_highPPGatesK15_base :
    highPPGatesK15.foldl Nat.lcm (baseLcm 14) = 151351200 * baseLcm 14 := by
  rw [highBaseLcm_14]; unfold highPPGatesK15 highPPGatesK13; decide

theorem lcm_highPPGatesK16_base :
    highPPGatesK16.foldl Nat.lcm (baseLcm 15) = 75675600 * baseLcm 15 := by
  rw [highBaseLcm_15]; unfold highPPGatesK16 highPPGatesK13; decide

theorem lcm_highPPGatesK17_base :
    highPPGatesK17.foldl Nat.lcm (baseLcm 16) = 1286485200 * baseLcm 16 := by
  rw [highBaseLcm_16]; unfold highPPGatesK17; decide

theorem lcm_highPPGatesK18_base :
    highPPGatesK18.foldl Nat.lcm (baseLcm 17) = 3402753354000 * baseLcm 17 := by
  rw [highBaseLcm_17]; unfold highPPGatesK18; decide

theorem lcm_highPPGatesK19_base :
    highPPGatesK19.foldl Nat.lcm (baseLcm 18) = 387913882356000 * baseLcm 18 := by
  rw [highBaseLcm_18]; unfold highPPGatesK19; decide

theorem lcm_highPPGatesK20_base :
    highPPGatesK20.foldl Nat.lcm (baseLcm 19) = 387913882356000 * baseLcm 19 := by
  rw [highBaseLcm_19]; unfold highPPGatesK20 highPPGatesK19; decide

theorem lcm_highPPGatesK21_base :
    highPPGatesK21.foldl Nat.lcm (baseLcm 20) = 387913882356000 * baseLcm 20 := by
  rw [highBaseLcm_20]; unfold highPPGatesK21 highPPGatesK19; decide

theorem lcm_w11OnlyPPGatesK18_base :
    w11OnlyPPGatesK18.foldl Nat.lcm (baseLcm 17) = 28566000 * baseLcm 17 := by
  rw [highBaseLcm_17]; unfold w11OnlyPPGatesK18; decide

theorem lcm_w11OnlyPPGatesK19_base :
    w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 18) = 171396000 * baseLcm 18 := by
  rw [highBaseLcm_18]; unfold w11OnlyPPGatesK19; decide

theorem lcm_w11OnlyPPGatesK20_base :
    w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 19) = 171396000 * baseLcm 19 := by
  rw [highBaseLcm_19]; unfold w11OnlyPPGatesK19; decide

theorem lcm_w11OnlyPPGatesK21_base :
    w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 20) = 171396000 * baseLcm 20 := by
  rw [highBaseLcm_20]; unfold w11OnlyPPGatesK19; decide

/-! #### Exact `Real.log` bonus identities for high prime-power extra factors -/

private theorem log_5821200 :
    Real.log (5821200 : ℝ) =
      4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 := by
  have h : (5821200 : ℝ) = (2 : ℝ) ^ 4 * ((3 : ℝ) ^ 3 * ((5 : ℝ) ^ 2 * ((7 : ℝ) ^ 2 * 11))) := by
    norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  ring

private theorem log_75675600 :
    Real.log (75675600 : ℝ) =
      4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 := by
  have h : (75675600 : ℝ) = 5821200 * 13 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_5821200]

private theorem log_151351200 :
    Real.log (151351200 : ℝ) =
      5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 := by
  have h : (151351200 : ℝ) = 2 * 75675600 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_75675600]
  ring

private theorem log_1286485200 :
    Real.log (1286485200 : ℝ) =
      4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 + Real.log 17 := by
  have h : (1286485200 : ℝ) = 75675600 * 17 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), log_75675600]

private theorem log_3402753354000 :
    Real.log (3402753354000 : ℝ) =
      4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 + Real.log 17 + 2 * Real.log 23 := by
  have h : (3402753354000 : ℝ) = 1286485200 * (5 * (23 : ℝ) ^ 2) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, log_1286485200]
  norm_num
  ring

private theorem log_387913882356000 :
    Real.log (387913882356000 : ℝ) =
      5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 := by
  have h : (387913882356000 : ℝ) = 3402753354000 * (2 * (3 * 19)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), log_3402753354000]
  ring

private theorem log_28566000 :
    Real.log (28566000 : ℝ) =
      4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  have h : (28566000 : ℝ) = (2 : ℝ) ^ 4 * ((3 : ℝ) ^ 3 * ((5 : ℝ) ^ 3 * (23 : ℝ) ^ 2)) := by
    norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  ring

private theorem log_171396000 :
    Real.log (171396000 : ℝ) =
      5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  have h : (171396000 : ℝ) = 28566000 * (2 * 3) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    log_28566000]
  ring

theorem log_lcm_highPPGatesK12_base :
    Real.log ((highPPGatesK12.foldl Nat.lcm (baseLcm 11) : ℕ) : ℝ) =
      Real.log (baseLcm 11 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 := by
  rw [lcm_highPPGatesK12_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_11]; norm_num), log_5821200]
  ring

theorem log_lcm_highPPGatesK13_base :
    Real.log ((highPPGatesK13.foldl Nat.lcm (baseLcm 12) : ℕ) : ℝ) =
      Real.log (baseLcm 12 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 := by
  rw [lcm_highPPGatesK13_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_12]; norm_num), log_151351200]
  ring

theorem log_lcm_highPPGatesK14_base :
    Real.log ((highPPGatesK14.foldl Nat.lcm (baseLcm 13) : ℕ) : ℝ) =
      Real.log (baseLcm 13 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 := by
  rw [lcm_highPPGatesK14_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_13]; norm_num), log_151351200]
  ring

theorem log_lcm_highPPGatesK15_base :
    Real.log ((highPPGatesK15.foldl Nat.lcm (baseLcm 14) : ℕ) : ℝ) =
      Real.log (baseLcm 14 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 := by
  rw [lcm_highPPGatesK15_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_14]; norm_num), log_151351200]
  ring

theorem log_lcm_highPPGatesK16_base :
    Real.log ((highPPGatesK16.foldl Nat.lcm (baseLcm 15) : ℕ) : ℝ) =
      Real.log (baseLcm 15 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 := by
  rw [lcm_highPPGatesK16_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_15]; norm_num), log_75675600]
  ring

theorem log_lcm_highPPGatesK17_base :
    Real.log ((highPPGatesK17.foldl Nat.lcm (baseLcm 16) : ℕ) : ℝ) =
      Real.log (baseLcm 16 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 := by
  rw [lcm_highPPGatesK17_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_16]; norm_num), log_1286485200]
  ring

theorem log_lcm_highPPGatesK18_base :
    Real.log ((highPPGatesK18.foldl Nat.lcm (baseLcm 17) : ℕ) : ℝ) =
      Real.log (baseLcm 17 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + 2 * Real.log 23 := by
  rw [lcm_highPPGatesK18_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_17]; norm_num), log_3402753354000]
  ring

theorem log_lcm_highPPGatesK19_base :
    Real.log ((highPPGatesK19.foldl Nat.lcm (baseLcm 18) : ℕ) : ℝ) =
      Real.log (baseLcm 18 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 := by
  rw [lcm_highPPGatesK19_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_18]; norm_num), log_387913882356000]
  ring

theorem log_lcm_highPPGatesK20_base :
    Real.log ((highPPGatesK20.foldl Nat.lcm (baseLcm 19) : ℕ) : ℝ) =
      Real.log (baseLcm 19 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 := by
  rw [lcm_highPPGatesK20_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_19]; norm_num), log_387913882356000]
  ring

theorem log_lcm_highPPGatesK21_base :
    Real.log ((highPPGatesK21.foldl Nat.lcm (baseLcm 20) : ℕ) : ℝ) =
      Real.log (baseLcm 20 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 := by
  rw [lcm_highPPGatesK21_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_20]; norm_num), log_387913882356000]
  ring

theorem log_lcm_w11OnlyPPGatesK18_base :
    Real.log ((w11OnlyPPGatesK18.foldl Nat.lcm (baseLcm 17) : ℕ) : ℝ) =
      Real.log (baseLcm 17 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  rw [lcm_w11OnlyPPGatesK18_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_17]; norm_num), log_28566000]
  ring

theorem log_lcm_w11OnlyPPGatesK19_base :
    Real.log ((w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 18) : ℕ) : ℝ) =
      Real.log (baseLcm 18 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  rw [lcm_w11OnlyPPGatesK19_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_18]; norm_num), log_171396000]
  ring

theorem log_lcm_w11OnlyPPGatesK20_base :
    Real.log ((w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 19) : ℕ) : ℝ) =
      Real.log (baseLcm 19 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  rw [lcm_w11OnlyPPGatesK20_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_19]; norm_num), log_171396000]
  ring

theorem log_lcm_w11OnlyPPGatesK21_base :
    Real.log ((w11OnlyPPGatesK19.foldl Nat.lcm (baseLcm 20) : ℕ) : ℝ) =
      Real.log (baseLcm 20 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 := by
  rw [lcm_w11OnlyPPGatesK21_base, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by rw [highBaseLcm_20]; norm_num), log_171396000]
  ring

/-! #### End-to-end `k = 12..21` high prime-power `ln D` assembly theorems -/

/-- `k = 12` (`n = 11`), high suite (`[2^7, 3^5, 5^3, 7^3, 11^2]`, `+15.5770` nats). -/
theorem log_speedProd_k12_of_ppGates_high
    (Hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (hI2 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell2 2 7 w)
    (hI3 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 11 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    {v : Fin 11 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    5821200 * baseLcm 11 ∣ speedProd v ∧
      Real.log (baseLcm 11 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 + Real.log 11 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_11]; omega)
    lcm_highPPGatesK12_base log_lcm_highPPGatesK12_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK12, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot

/-- `k = 13` (`n = 12`), high suite (`[2^8, 3^5, 5^3, 7^3, 11^2, 13^2]`, `+18.8351` nats). -/
theorem log_speedProd_k13_of_ppGates_high
    (Hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13)
    (hI2 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 12 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 12 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    151351200 * baseLcm 12 ∣ speedProd v ∧
      Real.log (baseLcm 12 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_12]; omega)
    lcm_highPPGatesK13_base log_lcm_highPPGatesK13_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK13, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 14` (`n = 13`), high suite (`[2^8, 3^5, 5^3, 7^3, 11^2, 13^2]`, `+18.8351` nats). -/
theorem log_speedProd_k14_of_ppGates_high
    (Hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13)
    (hI2 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 13 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 13 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    151351200 * baseLcm 13 ∣ speedProd v ∧
      Real.log (baseLcm 13 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_13]; omega)
    lcm_highPPGatesK14_base log_lcm_highPPGatesK14_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK14, highPPGatesK13, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 15` (`n = 14`), high suite (`[2^8, 3^5, 5^3, 7^3, 11^2, 13^2]`, `+18.8351` nats). -/
theorem log_speedProd_k15_of_ppGates_high
    (Hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13)
    (hI2 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 14 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 14 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    151351200 * baseLcm 14 ∣ speedProd v ∧
      Real.log (baseLcm 14 : ℝ) +
        5 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_14]; omega)
    lcm_highPPGatesK15_base log_lcm_highPPGatesK15_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK15, highPPGatesK13, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 16` (`n = 15`), high suite (`[2^8, 3^5, 5^3, 7^3, 11^2, 13^2]`, `+18.1420` nats). -/
theorem log_speedProd_k16_of_ppGates_high
    (Hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13)
    (hI2 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 15 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    {v : Fin 15 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    75675600 * baseLcm 15 ∣ speedProd v ∧
      Real.log (baseLcm 15 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_15]; omega)
    lcm_highPPGatesK16_base log_lcm_highPPGatesK16_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK16, highPPGatesK13, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot

/-- `k = 17` (`n = 16`), high suite (`[2^8, 3^5, 5^3, 7^3, 11^2, 13^2, 17^2]`, `+20.9752` nats). -/
theorem log_speedProd_k17_of_ppGates_high
    (Hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 ell17 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13) (h17 : 0 < ell17)
    (hI2 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell5 5 3 w)
    (hI7 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    1286485200 * baseLcm 16 ∣ speedProd v ∧
      Real.log (baseLcm 16 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_16]; omega)
    lcm_highPPGatesK17_base log_lcm_highPPGatesK17_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK17, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot

/-- `k = 18` (`n = 17`), high suite (`[2^8, 3^5, 5^4, 7^3, 11^2, 13^2, 17^2, 23^2]`, `+28.8556` nats). -/
theorem log_speedProd_k18_of_ppGates_high
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 ell17 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13) (h17 : 0 < ell17) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI7 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI23 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    3402753354000 * baseLcm 17 ∣ speedProd v ∧
      Real.log (baseLcm 17 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_17]; omega)
    lcm_highPPGatesK18_base log_lcm_highPPGatesK18_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK18, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 19` (`n = 18`), high suite (`[2^9, 3^6, 5^4, 7^3, 11^2, 13^2, 17^2, 19^2, 23^2]`, `+33.5918` nats). -/
theorem log_speedProd_k19_of_ppGates_high
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 ell17 ell19 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI7 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    (hI23 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    387913882356000 * baseLcm 18 ∣ speedProd v ∧
      Real.log (baseLcm 18 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_18]; omega)
    lcm_highPPGatesK19_base log_lcm_highPPGatesK19_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 20` (`n = 19`), high suite (`[2^9, 3^6, 5^4, 7^3, 11^2, 13^2, 17^2, 19^2, 23^2]`, `+33.5918` nats). -/
theorem log_speedProd_k20_of_ppGates_high
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 ell17 ell19 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI7 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    (hI23 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    387913882356000 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_19]; omega)
    lcm_highPPGatesK20_base log_lcm_highPPGatesK20_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK20, highPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 21` (`n = 20`), high suite (`[2^9, 3^6, 5^4, 7^3, 11^2, 13^2, 17^2, 19^2, 23^2]`, `+33.5918` nats). -/
theorem log_speedProd_k21_of_ppGates_high
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell7 ell11 ell13 ell17 ell19 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h7 : 0 < ell7) (h11 : 0 < ell11)
    (h13 : 0 < ell13) (h17 : 0 < ell17) (h19 : 0 < ell19) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI7 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell7 7 3 w)
    (hI11 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell11 11 2 w)
    (hI13 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell13 13 2 w)
    (hI17 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell17 17 2 w)
    (hI19 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell19 19 2 w)
    (hI23 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    387913882356000 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 7 +
          Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_20]; omega)
    lcm_highPPGatesK21_base log_lcm_highPPGatesK21_base hpos hnot ?_
  intro m hm
  simp only [highPPGatesK21, highPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h7 (by omega) Hprev hI7 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h11 (by omega) Hprev hI11 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h13 (by omega) Hprev hI13 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h17 (by omega) Hprev hI17 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h19 (by omega) Hprev hI19 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-! #### Wave 11 high-power-only suites (`2^e, 3^e, 5^4, 23^2` without coprime-obstructed `q^2`) -/

/-- `k = 18` (`n = 17`), Wave 11 high-power-only suite (`[2^8, 3^5, 5^4, 23^2]`, `+17.1677` nats). -/
theorem log_speedProd_k18_of_ppGates_w11
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell2 2 8 w)
    (hI3 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell3 3 5 w)
    (hI5 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI23 : ∀ w : Fin 17 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    28566000 * baseLcm 17 ∣ speedProd v ∧
      Real.log (baseLcm 17 : ℝ) +
        4 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_17]; omega)
    lcm_w11OnlyPPGatesK18_base log_lcm_w11OnlyPPGatesK18_base hpos hnot ?_
  intro m hm
  simp only [w11OnlyPPGatesK18, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 19` (`n = 18`), Wave 11 high-power-only suite (`[2^9, 3^6, 5^4, 23^2]`, `+18.9595` nats). -/
theorem log_speedProd_k19_of_ppGates_w11
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI23 : ∀ w : Fin 18 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    171396000 * baseLcm 18 ∣ speedProd v ∧
      Real.log (baseLcm 18 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_18]; omega)
    lcm_w11OnlyPPGatesK19_base log_lcm_w11OnlyPPGatesK19_base hpos hnot ?_
  intro m hm
  simp only [w11OnlyPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 20` (`n = 19`), Wave 11 high-power-only suite (`[2^9, 3^6, 5^4, 23^2]`, `+18.9595` nats). -/
theorem log_speedProd_k20_of_ppGates_w11
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI23 : ∀ w : Fin 19 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    171396000 * baseLcm 19 ∣ speedProd v ∧
      Real.log (baseLcm 19 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_19]; omega)
    lcm_w11OnlyPPGatesK20_base log_lcm_w11OnlyPPGatesK20_base hpos hnot ?_
  intro m hm
  simp only [w11OnlyPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

/-- `k = 21` (`n = 20`), Wave 11 high-power-only suite (`[2^9, 3^6, 5^4, 23^2]`, `+18.9595` nats). -/
theorem log_speedProd_k21_of_ppGates_w11
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {ell2 ell3 ell5 ell23 : ℕ}
    (h2 : 0 < ell2) (h3 : 0 < ell3) (h5 : 0 < ell5) (h23 : 0 < ell23)
    (hI2 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell2 2 9 w)
    (hI3 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell3 3 6 w)
    (hI5 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell5 5 4 w)
    (hI23 : ∀ w : Fin 20 → ℕ, ¬ isExtPrimePowImproper ell23 23 2 w)
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hnot : ¬ HasLR v) :
    171396000 * baseLcm 20 ∣ speedProd v ∧
      Real.log (baseLcm 20 : ℝ) +
        5 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 + 2 * Real.log 23 ≤
        Real.log (speedProd v : ℝ) := by
  refine log_speedProd_of_foldl_pp_high (by omega) (by rw [highBaseLcm_20]; omega)
    lcm_w11OnlyPPGatesK21_base log_lcm_w11OnlyPPGatesK21_base hpos hnot ?_
  intro m hm
  simp only [w11OnlyPPGatesK19, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h2 (by omega) Hprev hI2 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h3 (by omega) Hprev hI3 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h5 (by omega) Hprev hI5 hinj hpos hnot
  · exact dvd_speedProd_of_no_extPrimePowImproper (by omega) h23 (by omega) Hprev hI23 hinj hpos hnot

end LonelyRunner
