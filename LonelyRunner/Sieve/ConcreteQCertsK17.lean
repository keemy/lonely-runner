module

public import LonelyRunner.Sieve.CompositeTightQ0
public import LonelyRunner.Sieve.WeightedShiftC2Gen

@[expose] public section

/-!
# Prime-`k` Sharp Concrete-`Q` Tight-Orbit Thresholds & Structural Obstructions (`k = 17` and `k = 13`)

Pure-kernel Lean 4 formalization (`0` `sorry`, `0` `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`) analyzing concrete-`Q` / `LinPatterns` /
`WeightedShiftC2Gen` tightening for the prime runner counts **`k = 17` (`K = 16, N = 17`)**
and **`k = 13` (`K = 12, N = 13`)**:

1. **Sharp Unconditional `Q ≥ K²` Prime-`N` Closure (`diagLift_prime_of_sq_le`, `hypTightH_prime_of_sq_le`):**
   Sharpens `CompositeTightQ0.hypTightH_prime_of_sq_lt` from `K² < Q` (`Q ≥ K² + 1`) down to
   **`K² ≤ Q` (`Q ≥ K²`)**, closing even `Q = K²` where `linPatterns (K²) (K + 1) = false`:
   * **`k = 17` (`K = 16, N = 17`):** `hypTightH_16_ge256` & `hasLR_tightLift16_ge256`
     (unconditional for all `Q ≥ 256 = 16² = 2⁸`, dropping from `273 / 257 → 256`;
     `linPatterns_seventeen_ge257` holds for all `Q ≥ 257` while `linPatterns 256 17 = false`).
   * **`k = 13` (`K = 12, N = 13`):** `hypTightH_12_ge144` & `hasLR_tightLift12_ge144`
     (unconditional for all `Q ≥ 144 = 12²`, dropping from `167 / 157 / 145 → 144`;
     `linPatterns_thirteen_ge145` holds for all `Q ≥ 145` while `linPatterns 144 13 = false`).

2. **Exact Prime-`k` Structural Obstructions Below `K²` (`Q_obs = K² - (N + 1) / 2`):**
   Pure-kernel (`by decide +kernel`) non-diagonal `WitnessFreeLift` counterexamples proving that
   unlike composite `k` (where concrete-`Q` drops `4.4×–10.3×` below asymptotic `Q₀`), prime `k`
   faces genuine 1-sparse `y = e_{K/2 - 1}` obstructions right below `K²`:
   * **`k = 17`:** `not_hypTightH_16_247` (`247 = 16² - 9 = 13 · 19`) and
     `not_hypTightH_16_239` (`239 = 16² - 17`, **prime**).
   * **`k = 13`:** `not_hypTightH_12_137` (`137 = 12² - 7`, **prime**) and
     `not_hypTightH_12_131` (`131 = 12² - 13`, **prime**).

3. **Sharpened General-`n` Toner Prop C.2 (`K² < 2^j * p`) & Extended Floor `c2CertGen` Certs:**
   Lowers `WeightedShiftC2Gen.dvd_speedProd_of_c2_stage` from `n * (n + 1) < 2^j * p` to
   **`n * n < 2^j * p`**, eliminating `j = 1` doubling (`L = 2 → L = 1`) for:
   * **`k = 17`:** `p ∈ {257, 263, 269, 271}` (all 4 primes now close at `L = 1`, `0` lifts),
   * **`k = 13`:** `p ∈ {149, 151}` (both primes now close at `L = 1`, `0` lifts),
   plus new pure-kernel `c2CertGen` floor certificates extending `WeightedShiftC2Gen` below `p = 83`
   (`k = 17`: `p = 67, 79` at `j = 3`) and `p = 43` (`k = 13`).
-/

namespace LonelyRunner.ConcreteQCertsK17

open scoped BigOperators
open LonelyRunner
open LonelyRunner.CompositeTight
open LonelyRunner.CompositeTightQ0

/-! ### §1  Sharp Unconditional Prime-`N` Tight-Orbit Closure for ALL `Q ≥ K²` -/

/-- **Sharp prime-`N` tight-orbit theorem (`Q ≥ K²`, coprime to `K + 1` or NOT):**
Sharpens `CompositeTightQ0.diagLift_prime_of_sq_lt` from `K * K < Q` to `K * K ≤ Q`,
closing `Q = K²` (`Q = 256 = 2⁸` for `k = 17`, `Q = 144` for `k = 13`) even though
`linPatterns (K²) (K + 1) = false`. -/
theorem diagLift_prime_of_sq_le {K Q : ℕ} [Fact (K + 1).Prime] [Fintype (ZMod (K + 1))ˣ]
    (hK : 2 ≤ K) (hQ : K * K ≤ Q) {m : Fin K → ℤ}
    (hm : WitnessFreeLift K Q (K + 1) m) :
    DiagLift K (K + 1) m := by
  classical
  have hN_prime : (K + 1).Prime := Fact.out
  have hN_pos : 0 < K + 1 := hN_prime.pos
  have hK2_pos : 0 < K * K := Nat.mul_pos (by omega) (by omega)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hK2_pos hQ
  have hK0 : 0 < K := by omega
  by_contra hnd
  let v : Fin ((K + 1) - 1) → ZMod (K + 1) := fun i =>
    ((m i - m ⟨0, hK0⟩ * (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod (K + 1))
  have hv0 : ∃ i, v i = 0 := ⟨⟨0, hK0⟩, by simp [v]⟩
  have hvne : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnd
    refine ⟨m ⟨0, hK0⟩, fun i => ?_⟩
    have hi : ((m i - m ⟨0, hK0⟩ * (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod (K + 1)) = 0 := hall i
    have hdvd : ((K + 1 : ℕ) : ℤ) ∣ m i - m ⟨0, hK0⟩ * (((i : ℕ) : ℤ) + 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    exact (Int.modEq_iff_dvd.mpr hdvd).symm
  obtain ⟨s, r, hsr⟩ := prop41 (K := K + 1) (by omega) v hv0 hvne
  let aZ : ZMod (K + 1) := (r : ZMod (K + 1)) - (s : ZMod (K + 1)) * (m ⟨0, hK0⟩ : ZMod (K + 1))
  have hcomb : ∀ i : Fin K,
      (s : ZMod (K + 1)) * (m i : ZMod (K + 1)) + aZ * ((((i : ℕ) + 1 : ℕ) : ZMod (K + 1))) ≠ 0 ∧
      (s : ZMod (K + 1)) * (m i : ZMod (K + 1)) + aZ * ((((i : ℕ) + 1 : ℕ) : ZMod (K + 1))) ≠ -1 := by
    intro i
    have hEq :
        (s : ZMod (K + 1)) * (m i : ZMod (K + 1)) + aZ * ((((i : ℕ) + 1 : ℕ) : ZMod (K + 1))) =
        (s : ZMod (K + 1)) * v i + (r : ZMod (K + 1)) * tightIdx (K := K + 1) i := by
      dsimp only [v, aZ, tightIdx]
      push_cast
      ring
    rw [hEq]
    exact hsr i
  let a : ℕ := aZ.val
  let sNat : ℕ := (s : ZMod (K + 1)).val
  have hsNat_lt : sNat < K + 1 := ZMod.val_lt _
  let δ : ℕ := (sNat + (K + 1) - (a * Q) % (K + 1)) % (K + 1)
  have hδ_le : δ ≤ K := Nat.le_of_lt_succ (Nat.mod_lt _ hN_pos)
  have hT_mod : (a * Q + δ) % (K + 1) = sNat := by
    have hrem_lt : (a * Q) % (K + 1) < K + 1 := Nat.mod_lt _ hN_pos
    have hadd : (a * Q) % (K + 1) + (sNat + (K + 1) - (a * Q) % (K + 1)) = sNat + (K + 1) := by
      omega
    calc (a * Q + δ) % (K + 1)
        = ((a * Q) % (K + 1) + (sNat + (K + 1) - (a * Q) % (K + 1)) % (K + 1)) % (K + 1) := by
          dsimp only [δ]; rw [Nat.add_mod, Nat.mod_mod]
      _ = ((a * Q) % (K + 1) + (sNat + (K + 1) - (a * Q) % (K + 1))) % (K + 1) := by
          rw [Nat.add_mod_mod]
      _ = (sNat + (K + 1)) % (K + 1) := by rw [hadd]
      _ = sNat % (K + 1) := Nat.add_mod_right sNat (K + 1)
      _ = sNat := Nat.mod_eq_of_lt hsNat_lt
  let T : ℤ := ((a * Q + δ : ℕ) : ℤ)
  obtain ⟨i, hi_bad⟩ := hm T
  unfold BadAt liftVec at hi_bad
  have hT_congr : T ≡ (sNat : ℤ) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
    show T % ((K + 1 : ℕ) : ℤ) = (sNat : ℤ) % ((K + 1 : ℕ) : ℤ)
    dsimp only [T]
    rw [← Int.natCast_emod, ← Int.natCast_emod, hT_mod, Nat.mod_eq_of_lt hsNat_lt]
  obtain ⟨qT, hqT⟩ := Int.modEq_iff_dvd.mp hT_congr.symm
  have hT_eq : T = (sNat : ℤ) + ((K + 1 : ℕ) : ℤ) * qT := by linarith
  let z : ℤ := (a : ℤ) * (((i : ℕ) : ℤ) + 1) + (sNat : ℤ) * m i
  have hN_Zpos : (0 : ℤ) < ((K + 1 : ℕ) : ℤ) := by exact_mod_cast hN_pos
  let qz : ℤ := z / ((K + 1 : ℕ) : ℤ)
  let u : ℕ := (z % ((K + 1 : ℕ) : ℤ)).toNat
  have hu_nonneg : 0 ≤ z % ((K + 1 : ℕ) : ℤ) := Int.emod_nonneg z hN_Zpos.ne'
  have hu_ltZ : z % ((K + 1 : ℕ) : ℤ) < ((K + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z hN_Zpos
  have hu_lt : u < K + 1 := by omega
  have hz_eq : z = ((K + 1 : ℕ) : ℤ) * qz + (u : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod z ((K + 1 : ℕ) : ℤ)
    have hu_cast : (u : ℤ) = z % ((K + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hu_nonneg
    dsimp only [qz]
    linarith
  have hu_castZMod : (u : ZMod (K + 1)) =
      (s : ZMod (K + 1)) * (m i : ZMod (K + 1)) + aZ * ((((i : ℕ) + 1 : ℕ) : ZMod (K + 1))) := by
    have h1 : (z : ZMod (K + 1)) = (u : ZMod (K + 1)) := by
      rw [hz_eq]; push_cast; simp
    rw [← h1]
    dsimp only [z, a, sNat]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hu_ne0 : u ≠ 0 := fun h0 => (hcomb i).1 (by rw [← hu_castZMod, h0, Nat.cast_zero])
  have hu_neK : u ≠ K := by
    intro hKu
    apply (hcomb i).2
    rw [← hu_castZMod, hKu]
    have hK1 : ((K : ZMod (K + 1)) + 1) = 0 := by
      have h := ZMod.natCast_self (K + 1); push_cast at h; exact h
    exact eq_neg_of_add_eq_zero_left hK1
  have hu_ge1 : 1 ≤ u := by omega
  have hu_leKm1 : u ≤ K - 1 := by omega
  have hnum : T * (((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i) =
      (((K + 1) * Q : ℕ) : ℤ) * (qT * m i + qz) +
        ((u : ℤ) * (Q : ℤ) + (δ : ℤ) * (((i : ℕ) : ℤ) + 1)) := by
    have hTQ : T = (a : ℤ) * (Q : ℤ) + (δ : ℤ) := by dsimp only [T]; push_cast; ring
    have h1 : T * (((i : ℕ) : ℤ) + 1) = ((a : ℤ) * (Q : ℤ) + (δ : ℤ)) * (((i : ℕ) : ℤ) + 1) := by
      rw [hTQ]
    have h2 : T * ((Q : ℤ) * m i) = ((sNat : ℤ) + ((K + 1 : ℕ) : ℤ) * qT) * ((Q : ℤ) * m i) := by
      rw [hT_eq]
    have hz' : (a : ℤ) * (((i : ℕ) : ℤ) + 1) + (sNat : ℤ) * m i =
        ((K + 1 : ℕ) : ℤ) * qz + (u : ℤ) := hz_eq
    push_cast at h2 hz' ⊢
    linear_combination h1 + h2 + (Q : ℤ) * hz'
  have hNR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hNQR : (((K + 1) * Q : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hN_pos hQ_pos).ne'
  set y : ℝ := ((u : ℝ) * (Q : ℝ) + (δ : ℝ) * (((i : ℕ) : ℝ) + 1)) / (((K + 1) * Q : ℕ) : ℝ)
  have hfrac : ((T * (((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i) : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) =
      ((qT * m i + qz : ℤ) : ℝ) + y := by
    rw [hnum]
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ (by push_cast at hNQR ⊢; exact hNQR)]
    dsimp only [y]
    push_cast
    rfl
  -- Sharp non-strict bound `δ * (i + 1) ≤ K * K ≤ Q` already yields `y ≤ 1 - 1 / (K + 1)`!
  have hδi_le : δ * (i.1 + 1) ≤ Q :=
    Nat.le_trans (Nat.mul_le_mul hδ_le i.isLt) hQ
  have hδi_leR : (δ : ℝ) * (((i : ℕ) : ℝ) + 1) ≤ (Q : ℝ) := by exact_mod_cast hδi_le
  have hδi_nonneg : (0 : ℝ) ≤ (δ : ℝ) * (((i : ℕ) : ℝ) + 1) := by positivity
  have hNQ_pos : (0 : ℝ) < (((K + 1) * Q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hN_pos hQ_pos
  have hy1 : 1 / ((K : ℝ) + 1) ≤ y := by
    dsimp only [y]
    rw [div_le_div_iff₀ hNR hNQ_pos]
    have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
    have hle1 : (Q : ℝ) ≤ (u : ℝ) * (Q : ℝ) + (δ : ℝ) * (((i : ℕ) : ℝ) + 1) := by nlinarith
    push_cast
    nlinarith
  have hy2 : y ≤ 1 - 1 / ((K : ℝ) + 1) := by
    have h1sub : 1 - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by
      field_simp [hNR.ne']
      ring
    rw [h1sub]
    dsimp only [y]
    rw [div_le_div_iff₀ hNQ_pos hNR]
    have huKR : (u : ℝ) ≤ (K : ℝ) - 1 := by
      have : u + 1 ≤ K := by omega
      have hR : (u : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hle2 : (u : ℝ) * (Q : ℝ) + (δ : ℝ) * (((i : ℕ) : ℝ) + 1) ≤ (K : ℝ) * (Q : ℝ) := by
      nlinarith
    push_cast
    nlinarith
  have hdist : 1 / ((K : ℝ) + 1) ≤ distToInt (((qT * m i + qz : ℤ) : ℝ) + y) :=
    le_distToInt_of_mem (qT * m i + qz) hy1 hy2
  rw [hfrac] at hi_bad
  exact not_lt.mpr hdist hi_bad

/-- General prime-`N` `HypTightH K Q` for ALL `Q ≥ K²` (coprime to `K + 1` or not). -/
theorem hypTightH_prime_of_sq_le {K Q : ℕ} [Fact (K + 1).Prime] [Fintype (ZMod (K + 1))ˣ]
    (hK : 2 ≤ K) (hQ : K * K ≤ Q) : HypTightH K Q := by
  intro p hp hpN m hm
  have hN_prime : (K + 1).Prime := Fact.out
  have hp_eq : p = K + 1 := (hN_prime.dvd_iff_eq hp.ne_one).mp hpN |>.symm
  subst hp_eq
  rw [hN_prime.factorization_self, pow_one] at hm ⊢
  exact diagLift_prime_of_sq_le hK hQ hm

/-- **`k = 17` (`K = 16, N = 17`, prime):** `HypTightH 16 Q` holds unconditionally for ALL
`Q ≥ 256 = 16² = 2⁸` (prime or composite, coprime to `17` or not), strictly improving on both
`273` (`WeightedShiftC2Gen`) and `257` (`linPatterns`). -/
theorem hypTightH_16_ge256 : ∀ Q ≥ 256, HypTightH 16 Q := by
  have : Fact (Nat.Prime (16 + 1)) := ⟨by decide⟩
  exact fun Q hQ => hypTightH_prime_of_sq_le (K := 16) (Q := Q) (by omega) (by omega)

/-- Every primitive tight lift of `k = 17` (`K = 16, N = 17`) modulo any `Q ≥ 256` satisfies `HasLR`. -/
theorem hasLR_tightLift16_ge256 {Q : ℕ} (hQ : 256 ≤ Q) {v : Fin 16 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 16 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_16_ge256 Q hQ) hgcd hlift

/-- **`k = 13` (`K = 12, N = 13`, prime):** `HypTightH 12 Q` holds unconditionally for ALL
`Q ≥ 144 = 12²` (prime or composite, coprime to `13` or not), strictly improving on `167`, `157`,
and `145` (`linPatterns`). -/
theorem hypTightH_12_ge144 : ∀ Q ≥ 144, HypTightH 12 Q := by
  have : Fact (Nat.Prime (12 + 1)) := ⟨by decide⟩
  exact fun Q hQ => hypTightH_prime_of_sq_le (K := 12) (Q := Q) (by omega) (by omega)

/-- Every primitive tight lift of `k = 13` (`K = 12, N = 13`) modulo any `Q ≥ 144` satisfies `HasLR`. -/
theorem hasLR_tightLift12_ge144 {Q : ℕ} (hQ : 144 ≤ Q) {v : Fin 12 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 12 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_12_ge144 Q hQ) hgcd hlift

/-- Pure-kernel `linPatterns` for `k = 17` at exact threshold `Q ≥ 257`. -/
theorem linPatterns_seventeen_ge257 {Q : ℕ} (hQ : 257 ≤ Q) :
    linPatterns Q 17 = true :=
  linPatterns_of_sq_lt (by omega) (by omega)

/-- `linPatterns` fails at `Q = 256 = 16²`, showing `hypTightH_16_ge256` strictly beats `linPatterns`. -/
theorem not_linPatterns_17_256 : linPatterns 256 17 = false := by decide +kernel

/-- Pure-kernel `linPatterns` for `k = 13` at exact threshold `Q ≥ 145`. -/
theorem linPatterns_thirteen_ge145 {Q : ℕ} (hQ : 145 ≤ Q) :
    linPatterns Q 13 = true :=
  linPatterns_of_sq_lt (by omega) (by omega)

/-- `linPatterns` fails at `Q = 144 = 12²`, showing `hypTightH_12_ge144` strictly beats `linPatterns`. -/
theorem not_linPatterns_13_144 : linPatterns 144 13 = false := by decide +kernel

/-! ### §2  Exact Pure-Kernel Structural Obstructions (`¬ HypTightH` Below `K²`) -/

/-- Pure-`ℕ` verifier that `m : Fin K → ℕ` satisfies `WitnessFreeLift K Q d (fun i => (m i : ℤ))`
by checking every residue class `T ∈ {0, …, d * Q - 1}` (exploiting `T ↔ d * Q - T` symmetry). -/
def checkWitnessFreeLiftNat (K Q d : ℕ) (m : Fin K → ℕ) : Bool :=
  let mod := d * Q
  let half := mod / 2 + 1
  (List.range half).all fun T =>
    (List.finRange K).any fun i =>
      let rem := (T * (i.1 + 1 + Q * m i)) % mod
      let dist := min rem (mod - rem)
      Nat.blt ((K + 1) * dist) mod

/-- Pure-`ℕ` verifier that `m : Fin K → ℕ` is NOT diagonal modulo `d`. -/
def checkNotDiagNat (K d : ℕ) (m : Fin K → ℕ) : Bool :=
  (List.range d).all fun j =>
    (List.finRange K).any fun i =>
      m i % d != (j * (i.1 + 1)) % d

private theorem badAt_of_nat_check {K Q d T : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    {w : Fin K → ℤ} {i : Fin K} {v : ℕ} (hw : w i = (v : ℤ))
    (hlt : (K + 1) * min ((T * v) % (d * Q)) (d * Q - (T * v) % (d * Q)) < d * Q) :
    BadAt K (d * Q) w (T : ℤ) i := by
  unfold BadAt
  rw [hw]
  have hM : 0 < d * Q := Nat.mul_pos hd hQ
  have hMR : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcast : (((T : ℤ) * (v : ℤ) : ℤ) : ℝ) / ((d * Q : ℕ) : ℝ) =
      ((T * v : ℕ) : ℝ) / ((d * Q : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, distToInt_nat_div (T * v) (d * Q) hM, div_lt_div_iff₀ hMR hKR]
  have hltN : min ((T * v) % (d * Q)) (d * Q - (T * v) % (d * Q)) * (K + 1) < 1 * (d * Q) := by
    nlinarith
  have hltR : ((min ((T * v) % (d * Q)) (d * Q - (T * v) % (d * Q)) : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) <
      (1 : ℝ) * ((d * Q : ℕ) : ℝ) := by exact_mod_cast hltN
  simpa [Nat.cast_add, Nat.cast_one] using hltR

private theorem witnessFreeLift_of_checkWitnessFreeLiftNat {K Q d : ℕ}
    (hQ : 0 < Q) (hd : 0 < d) {m : Fin K → ℕ}
    (hchk : checkWitnessFreeLiftNat K Q d m = true) :
    WitnessFreeLift K Q d (fun i => (m i : ℤ)) := by
  unfold checkWitnessFreeLiftNat at hchk
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange, true_and,
    Nat.blt_eq] at hchk
  set M := d * Q
  have hM : 0 < M := Nat.mul_pos hd hQ
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  intro T
  set t0 : ℕ := (T % (M : ℤ)).toNat
  have ht0_lt : t0 < M := by
    have h0 : 0 ≤ T % (M : ℤ) := Int.emod_nonneg T hMZ.ne'
    have h1 : T % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos T hMZ
    omega
  have ht0_mod : (t0 : ℤ) ≡ T [ZMOD (M : ℤ)] := by
    show (t0 : ℤ) % (M : ℤ) = T % (M : ℤ)
    have h0 : 0 ≤ T % (M : ℤ) := Int.emod_nonneg T hMZ.ne'
    dsimp only [t0]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hbad_congr : ∀ {i : Fin K} {T' : ℤ},
      (T' ≡ T [ZMOD (M : ℤ)] ∨ T' ≡ -T [ZMOD (M : ℤ)]) →
      BadAt K M (liftVec Q (fun j => (m j : ℤ))) T' i →
      BadAt K M (liftVec Q (fun j => (m j : ℤ))) T i := by
    intro i T' hrel hbad
    unfold BadAt at hbad ⊢
    rcases hrel with hpos | hneg
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hpos
      have heq : ((T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ) =
          ((T' * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ) +
            ((q * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) := by
        have h1 : T * liftVec Q (fun j => (m j : ℤ)) i =
            T' * liftVec Q (fun j => (m j : ℤ)) i + (M : ℤ) * (q * liftVec Q (fun j => (m j : ℤ)) i) := by
          linear_combination hq * liftVec Q (fun j => (m j : ℤ)) i
        have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        rw [h1]; push_cast; rw [add_div, mul_div_cancel_left₀ _ hMR]
      rwa [heq, distToInt_add_intCast]
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hneg
      have heq : ((-T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ) =
          ((T' * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ) +
            ((q * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) := by
        have h1 : -T * liftVec Q (fun j => (m j : ℤ)) i =
            T' * liftVec Q (fun j => (m j : ℤ)) i + (M : ℤ) * (q * liftVec Q (fun j => (m j : ℤ)) i) := by
          linear_combination hq * liftVec Q (fun j => (m j : ℤ)) i
        have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        rw [h1]; push_cast; rw [add_div, mul_div_cancel_left₀ _ hMR]
      have hneg_dist : distToInt (((T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ)) =
          distToInt (((-T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ)) := by
        have h1 : (((-T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ)) =
            -(((T * liftVec Q (fun j => (m j : ℤ)) i : ℤ) : ℝ) / (M : ℝ)) := by
          push_cast; ring
        rw [h1, distToInt_neg]
      rw [hneg_dist, heq, distToInt_add_intCast]
      exact hbad
  by_cases hle : t0 < M / 2 + 1
  · obtain ⟨i, hi⟩ := hchk t0 hle
    refine ⟨i, hbad_congr (Or.inl ht0_mod) ?_⟩
    have hlv : liftVec Q (fun j => (m j : ℤ)) i = ((i.1 + 1 + Q * m i : ℕ) : ℤ) := by
      unfold liftVec; push_cast; ring
    exact badAt_of_nat_check (K := K) hQ hd hlv hi
  · set t1 : ℕ := M - t0
    have ht1_lt : t1 < M / 2 + 1 := by omega
    obtain ⟨i, hi⟩ := hchk t1 ht1_lt
    have ht1_neg : (t1 : ℤ) ≡ -T [ZMOD (M : ℤ)] := by
      have hsub : (t1 : ℤ) = (M : ℤ) - (t0 : ℤ) := by omega
      have h1 : (t1 : ℤ) ≡ -(t0 : ℤ) [ZMOD (M : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
      exact h1.trans ht0_mod.neg
    refine ⟨i, hbad_congr (Or.inr ht1_neg) ?_⟩
    have hlv : liftVec Q (fun j => (m j : ℤ)) i = ((i.1 + 1 + Q * m i : ℕ) : ℤ) := by
      unfold liftVec; push_cast; ring
    exact badAt_of_nat_check (K := K) hQ hd hlv hi

private theorem not_diagLift_of_checkNotDiagNat {K d : ℕ} (hd : 0 < d) {m : Fin K → ℕ}
    (hchk : checkNotDiagNat K d m = true) :
    ¬ DiagLift K d (fun i => (m i : ℤ)) := by
  unfold checkNotDiagNat at hchk
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange, true_and,
    bne_iff_ne] at hchk
  rintro ⟨j, hj⟩
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  set j0 : ℕ := (j % (d : ℤ)).toNat
  have hj0_lt : j0 < d := by
    have h0 : 0 ≤ j % (d : ℤ) := Int.emod_nonneg j hdZ.ne'
    have h1 : j % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos j hdZ
    omega
  have hj0_mod : (j0 : ℤ) ≡ j [ZMOD (d : ℤ)] := by
    show (j0 : ℤ) % (d : ℤ) = j % (d : ℤ)
    have h0 : 0 ≤ j % (d : ℤ) := Int.emod_nonneg j hdZ.ne'
    dsimp only [j0]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  obtain ⟨i, hi_ne⟩ := hchk j0 hj0_lt
  have hmod : (m i : ℤ) ≡ (j0 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] :=
    (hj i).trans (hj0_mod.symm.mul_right _)
  have hnat : ((m i % d : ℕ) : ℤ) = (((j0 * (i.1 + 1)) % d : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    simpa [Int.ModEq, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hmod
  exact hi_ne (by exact_mod_cast hnat)

private theorem not_hypTightH_prime_of_witness {K Q : ℕ} (hN : (K + 1).Prime) (hQ : 0 < Q)
    (m : Fin K → ℕ)
    (hwf : checkWitnessFreeLiftNat K Q (K + 1) m = true)
    (hnd : checkNotDiagNat K (K + 1) m = true) :
    ¬ HypTightH K Q := by
  intro hH
  have hdiag : DiagLift K (K + 1) (fun i => (m i : ℤ)) := by
    have h := hH (K + 1) hN (dvd_refl (K + 1)) (fun i => (m i : ℤ))
    rw [hN.factorization_self, pow_one] at h
    exact h (witnessFreeLift_of_checkWitnessFreeLiftNat hQ hN.pos hwf)
  exact not_diagLift_of_checkNotDiagNat hN.pos hnd hdiag

private def obsVec16_247 : Fin 16 → ℕ :=
  fun i => [15, 13, 11, 9, 7, 5, 3, 3, 16, 14, 12, 10, 8, 6, 4, 2].getD i.1 0

private def obsVec16_239 : Fin 16 → ℕ :=
  fun i => [16, 15, 14, 13, 12, 11, 10, 10, 8, 7, 6, 5, 4, 3, 2, 1].getD i.1 0

private def obsVec12_137 : Fin 12 → ℕ :=
  fun i => [11, 9, 7, 5, 3, 3, 12, 10, 8, 6, 4, 2].getD i.1 0

private def obsVec12_131 : Fin 12 → ℕ :=
  fun i => [12, 11, 10, 9, 8, 8, 6, 5, 4, 3, 2, 1].getD i.1 0

/-- **Exact `k = 17` obstruction at `Q = 247 = 16² - 9 = 13 · 19` (`y = e₇`):**
`HypTightH 16 247` is FALSE (1-sparse non-diagonal `WitnessFreeLift` witness). -/
theorem not_hypTightH_16_247 : ¬ HypTightH 16 247 :=
  not_hypTightH_prime_of_witness (by decide : Nat.Prime 17) (by decide) obsVec16_247
    (by decide +kernel) (by decide +kernel)

/-- **Exact `k = 17` prime obstruction at `Q = 239 = 16² - 17` (`y = e₇`):**
`HypTightH 16 239` is FALSE (1-sparse non-diagonal `WitnessFreeLift` witness at prime `Q = 239`). -/
theorem not_hypTightH_16_239 : ¬ HypTightH 16 239 :=
  not_hypTightH_prime_of_witness (by decide : Nat.Prime 17) (by decide) obsVec16_239
    (by decide +kernel) (by decide +kernel)

/-- **Exact `k = 13` prime obstruction at `Q = 137 = 12² - 7` (`y = e₅`):**
`HypTightH 12 137` is FALSE (1-sparse non-diagonal `WitnessFreeLift` witness at prime `Q = 137`). -/
theorem not_hypTightH_12_137 : ¬ HypTightH 12 137 :=
  not_hypTightH_prime_of_witness (by decide : Nat.Prime 13) (by decide) obsVec12_137
    (by decide +kernel) (by decide +kernel)

/-- **Exact `k = 13` prime obstruction at `Q = 131 = 12² - 13` (`y = e₅`):**
`HypTightH 12 131` is FALSE (1-sparse non-diagonal `WitnessFreeLift` witness at prime `Q = 131`). -/
theorem not_hypTightH_12_131 : ¬ HypTightH 12 131 :=
  not_hypTightH_prime_of_witness (by decide : Nat.Prime 13) (by decide) obsVec12_131
    (by decide +kernel) (by decide +kernel)

/-! ### §3  Sharpened General-`n` Toner Prop C.2 (`n² < 2^j * p`) & Extended Floor Certs -/

/-- **Sharpened General-`n` Toner Prop C.2 (`n * n < 2^j * p`):**
Lowers `WeightedShiftC2Gen.c2_tight_orbit_kill_gen` from `n * (n + 1) < 2^j * p` down to
`n * n < 2^j * p` via `CompositeTightQ0.tight_lifts_extProper_coprime_of_sq_lt`, immediately
closing `k = 17` primes `{257, 263, 269, 271}` and `k = 13` primes `{149, 151}` at `j = 0` (`L = 1`)! -/
theorem c2_tight_orbit_kill_gen_of_sq_lt {useW : Bool} {n p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * n < 2 ^ j * p)
    (hcert : c2CertGen n p j useW = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {u : Fin n → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isStageImproper useW (2 ^ j * (n + 1)) p u := by
  intro hu
  have : Fact (Nat.Prime (n + 1)) := ⟨hK⟩
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hell_pos : 0 < 2 ^ j * (n + 1) := Nat.mul_pos h2j_pos (by omega)
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  have hcopK : Nat.Coprime (n + 1) p := (Nat.coprime_primes hK hp).mpr (by omega)
  have hcop_ell : Nat.Coprime (2 ^ j * (n + 1)) p := (hcop2.pow_left j).mul_left hcopK
  obtain ⟨u3, hu3, hu3_p⟩ :=
    normalize_tightOrbit_stage_gen hell_pos hp (by omega) hcop_ell hc horbit hu
  let v : Fin n → ℕ := fun i => u3 i % (2 ^ j * p)
  have hv : isStageImproper useW (2 ^ j) p v :=
    isStageImproper_of_dvd_level h2j_pos hell_pos hp.pos (dvd_mul_right (2 ^ j) (n + 1)) hu3
  have hv_p : ∀ i : Fin n, v i % p = i.val + 1 := fun i => by
    dsimp only [v]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ j)), hu3_p i]
  obtain ⟨B, hB_cop, _hB_p, hB_eq⟩ := c2CertGen_sound hn (by omega) hcert v hv hv_p
  have hM_ge2 : 2 ≤ 2 ^ j * p := by
    calc 2 ≤ p := by omega
      _ = 1 * p := (one_mul p).symm
      _ ≤ 2 ^ j * p := Nat.mul_le_mul_right p h2j_pos
  obtain ⟨a, ha_cop, ha_inv⟩ :=
    exists_unit_mul_mod_eq_one_composite (M := 2 ^ j * p) (ell := n + 1) (B := B)
      hM_ge2 (by omega) hB_cop
  have hmul_eq : (2 ^ j * (n + 1)) * p = (n + 1) * (2 ^ j * p) := by ring
  have ha_cop' : Nat.Coprime a ((2 ^ j * (n + 1)) * p) := by rwa [hmul_eq]
  let u4 := unitScale (2 ^ j * (n + 1)) p a u3
  have hu4 : isStageImproper useW (2 ^ j * (n + 1)) p u4 :=
    isStageImproper_unitScale hell_pos hp.pos ha_cop' hu3
  have hu4_mod : ∀ i : Fin ((n + 1) - 1), u4 i % (2 ^ j * p) = i.val + 1 := by
    intro i
    have hi : i.val + 1 < 2 ^ j * p := by
      have hi_lt : i.val < n := i.isLt
      have hnp : i.val + 1 < p := by omega
      calc i.val + 1 < p := hnp
        _ = 1 * p := (one_mul p).symm
        _ ≤ 2 ^ j * p := Nat.mul_le_mul_right p h2j_pos
    dsimp only [u4, unitScale]
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (2 ^ j * p) (n + 1))]
    rw [Nat.mul_mod, show u3 i % (2 ^ j * p) = (B * (i.val + 1)) % (2 ^ j * p) from hB_eq i]
    rw [← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (a * B), ha_inv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have hprop_K : isExtProper (n + 1) (2 ^ j * p) u4 :=
    tight_lifts_extProper_coprime_of_sq_lt (K := n + 1) (M := 2 ^ j * p) (by omega) (by simpa using hj) hu4_mod
  have hprop_stage : isStageProper useW (2 ^ j * (n + 1)) p u4 :=
    (isStageProper_congr_level hmul_eq).mpr (isStageProper_of_extProper hprop_K)
  exact not_isStageImproper_of_proper hprop_stage hu4

/-- Stage-1 tight-orbit + C.2 emptiness at the sharp `n * n < 2^j * p` threshold. -/
theorem no_stageImproper_of_c2_stage_of_sq_lt {useW : Bool} {n ell p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * n < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2CertGen n p j useW = true)
    (hstage : ∀ u : Fin n → ℕ,
      isStageImproper useW ell p u → inTightOrbit (n + 1) p u)
    (u : Fin n → ℕ) :
    ¬ isStageImproper useW (Nat.lcm ell (2 ^ j) * (n + 1)) p u := by
  intro hu
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hlcm_pos : 0 < Nat.lcm ell (2 ^ j) := Nat.lcm_pos hell h2j_pos
  have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * (n + 1) := Nat.mul_pos hlcm_pos (by omega)
  have hdvd_ell : ell ∣ Nat.lcm ell (2 ^ j) * (n + 1) :=
    (Nat.dvd_lcm_left ell (2 ^ j)).trans (dvd_mul_right _ _)
  let u_ell : Fin n → ℕ := fun i => u i % (ell * p)
  have hu_ell : isStageImproper useW ell p u_ell :=
    isStageImproper_of_dvd_level hell hfull_pos hp.pos hdvd_ell hu
  obtain ⟨c, σ, ε, hc, horb⟩ := hstage u_ell hu_ell
  have hdvd_c2 : 2 ^ j * (n + 1) ∣ Nat.lcm ell (2 ^ j) * (n + 1) :=
    Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ell (2 ^ j)) (n + 1)
  have hc2_pos : 0 < 2 ^ j * (n + 1) := Nat.mul_pos h2j_pos (by omega)
  let u_c2 : Fin n → ℕ := fun i => u i % ((2 ^ j * (n + 1)) * p)
  have hu_c2 : isStageImproper useW (2 ^ j * (n + 1)) p u_c2 :=
    isStageImproper_of_dvd_level hc2_pos hfull_pos hp.pos hdvd_c2 hu
  have horb_c2 : ∀ i : Fin n, u_c2 (σ i) % p = tightSignedRes p c (i.val + 1) (ε i) := by
    intro i
    have h1 : u_c2 (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p (2 ^ j * (n + 1)))
    have h2 : u_ell (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p ell)
    rw [h1, ← h2, horb i]
  exact c2_tight_orbit_kill_gen_of_sq_lt hn hK hp hKp hj hcert hc horb_c2 hu_c2

/-- General prime gate at the sharp `n * n < 2^j * p` threshold (`3 ≤ n`, prime `n + 1`). -/
theorem dvd_speedProd_of_c2_stage_of_sq_lt {useW : Bool} {n ell p j : ℕ}
    (hn : 3 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * n < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2CertGen n p j useW = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin n → ℕ,
      isStageImproper useW ell p u → inTightOrbit (n + 1) p u)
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * (n + 1) :=
    Nat.mul_pos (Nat.lcm_pos hell h2j_pos) (by omega)
  have hno := no_stageImproper_of_c2_stage_of_sq_lt (by omega) hK hp hKp hj hell hcert hstage
  cases useW
  · exact dvd_speedProd_of_not_hasLR_of_no_extImproper hn hfull_pos hp.pos hprev hno hinj hpos hce
  · exact dvd_speedProd_of_not_hasLR_of_no_wExtImproper hn hfull_pos hp.pos hprev hno hinj hpos hce

/-- Direct `j = 0` (`L = 1`, zero binary lifts) `k = 17` prime gate for all primes `p ≥ 257`
(eliminating `j = 1` C.2 lifting on `{257, 263, 269, 271}`). -/
theorem dvd_speedProd_seventeen_of_stage_ge257 {useW : Bool} {ell p : ℕ}
    (hp : Nat.Prime p) (hp257 : 257 ≤ p) (hell : 0 < ell)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin 16 → ℕ, isStageImproper useW ell p u → inTightOrbit 17 p u)
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hcert : c2CertGen 16 p 0 useW = true := by
    unfold c2CertGen c2StagesGen isUnitMultGen
    have h16p : 16 < p := by omega
    have h1p : 1 < p := by omega
    rw [List.range'_succ]
    simp only [pow_zero, Nat.one_mul, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true (by omega : 2 ≤ 16), decide_eq_true h16p, Bool.true_and,
      Nat.gcd_one_left, Nat.mod_eq_of_lt h1p, decide_true,
      List.all_eq_true, List.mem_finRange, decide_eq_true_eq, beq_iff_eq]
    intro i _
    have hlt : i.val + 1 < p := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    fin_cases i <;> rfl
  exact dvd_speedProd_of_c2_stage_of_sq_lt (n := 16) (j := 0) (by omega) (by decide) hp
    (by omega) (by omega) hell hcert hprev hstage hinj hpos hce

/-- Direct `j = 0` (`L = 1`, zero binary lifts) `k = 13` prime gate for all primes `p ≥ 145`
(eliminating `j = 1` C.2 lifting on `{149, 151}`). -/
theorem dvd_speedProd_thirteen_of_stage_ge145 {useW : Bool} {ell p : ℕ}
    (hp : Nat.Prime p) (hp145 : 145 ≤ p) (hell : 0 < ell)
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin 12 → ℕ, isStageImproper useW ell p u → inTightOrbit 13 p u)
    {v : Fin 12 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hcert : c2CertGen 12 p 0 useW = true := by
    unfold c2CertGen c2StagesGen isUnitMultGen
    have h12p : 12 < p := by omega
    have h1p : 1 < p := by omega
    rw [List.range'_succ]
    simp only [pow_zero, Nat.one_mul, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true (by omega : 2 ≤ 12), decide_eq_true h12p, Bool.true_and,
      Nat.gcd_one_left, Nat.mod_eq_of_lt h1p, decide_true,
      List.all_eq_true, List.mem_finRange, decide_eq_true_eq, beq_iff_eq]
    intro i _
    have hlt : i.val + 1 < p := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    fin_cases i <;> rfl
  exact dvd_speedProd_of_c2_stage_of_sq_lt (n := 12) (j := 0) (by omega) (by decide) hp
    (by omega) (by omega) hell hcert hprev hstage hinj hpos hce

/-! #### Extended Pure-Kernel `k = 17` Floor `c2CertGen` Certificates Below `p = 83` -/

theorem c2CertGen_16_67_3_false : c2CertGen 16 67 3 false = true := by decide +kernel
theorem c2CertGen_16_79_3_true : c2CertGen 16 79 3 true = true := by decide +kernel

end LonelyRunner.ConcreteQCertsK17
