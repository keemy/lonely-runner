module

public import LonelyRunner.Sieve.CompositeTightOrbit
public import LonelyRunner.Sieve.WeightedShiftC2

@[expose] public section

/-!
# Tight-Orbit Threshold (`Q₀`) Improvements (`CompositeTightQ0`)

Pure-kernel Lean 4 theorems (zero `sorry`, zero `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`) tightening the tight-orbit thresholds `Q₀`:

1. **`k = 19` (`K = 18, N = 19` prime) — Exact Minimal `Q₀ = 325` (`18² + 1`):**
   * `linPatterns_of_sq_lt`: generalizes `LinPatternsBound.linPatterns_of_mul_lt` from
     `(K - 1) * K < p` to the exact threshold `(K - 1) * (K - 1) < p` (pure `ℕ` arithmetic).
   * `linPatterns_nineteen_ge325`: `∀ Q ≥ 325, linPatterns Q 19 = true`, eliminating the
     `native_decide` shards for `p = 331, 337` and covering composite moduli `325 ≤ Q ≤ 342`.
   * `tight_lifts_extProper_coprime_of_sq_lt`, `c2_tight_orbit_kill_ge325`,
     `no_stageImproper_nineteen_of_c2_stage_ge325`, and
     `dvd_speedProd_nineteen_of_c2_stage_ge325`: lowers Toner Prop C.2 (`WeightedShiftC2`)
     from `2^j * p > 342` to `2^j * p ≥ 325` (saving 1 doubling level for 6 primes:
     `41, 83, 163, 167, 331, 337`).
   * `hypTightH_prime_of_sq_lt` & `hypTightH_18_ge325` & `hasLR_tightLift18_ge325`:
     Silver's `tight_18_325` via `𝔽₁₉` polynomial method (`prop41`) + direct grid time
     `T = a * Q + ((s - a * Q) % (K + 1))`, proving unconditional `HypTightH 18 Q` and
     `HasLR v` for EVERY primitive tight lift modulo ANY `Q ≥ 325` (coprime to `19` or not).

2. **`k = 21` (`K = 20, N = 21 = 3 · 7`) — Exact Minimal `d = 3` at `Q₀ = 2311` (`4000 → 2311`):**
   * `diagLift_20_3_ge2311`: pure-kernel `635`-node `×6`-normalized `TightMaskTree` closing
     `d = 3` at exact minimal `Q₀ = 2311` (`1.73×` reduction from `4000`).
   * `hypTightH_20_of_d7_ge2311` & `hasLR_tightLift20_of_d7_ge2311`: parametric `k = 21`
     closure at exact minimal `Q₀ = 2311` (`3.09×` reduction from `7141`, saving 1–2 doubling
     levels) combining `diagLift_20_3_ge2311` with any `d = 7` closure at `Q₀ = 2311`.
-/

namespace LonelyRunner.CompositeTightQ0

open scoped BigOperators
open LonelyRunner
open LonelyRunner.CompositeTight

/-! ### §1  Sharp Constructive `linPatterns` for `p > (K - 1)²` (`k = 19, Q₀ = 325`) -/

/-- `⌈a * p / K⌉ < p` holds whenever `a < K` and `K - 1 < p`. -/
theorem ceilDiv_lt_of_pred_lt {a p K : ℕ} (hK : 2 ≤ K) (hp : K - 1 < p) (ha : a < K) :
    (a * p + K - 1) / K < p := by
  have hKpos : 0 < K := by omega
  have hK1 : 1 ≤ K := by omega
  have hK1eq : K - 1 + 1 = K := Nat.sub_add_cancel hK1
  rw [Nat.div_lt_iff_lt_mul hKpos]
  have heq : a * p + K - 1 = a * p + (K - 1) := Nat.add_sub_assoc hK1 (a * p)
  rw [heq]
  have hap : a * p + (K - 1) ≤ (K - 1) * p + (K - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.le_pred_of_lt ha)) _
  have hmul : (K - 1) * p + p = K * p := by
    calc (K - 1) * p + p
        = (K - 1) * p + 1 * p := by rw [Nat.one_mul]
      _ = (K - 1 + 1) * p := (Nat.add_mul (K - 1) 1 p).symm
      _ = K * p := by rw [hK1eq]
  have hbound : (K - 1) * p + (K - 1) < p * K := by
    rw [Nat.mul_comm p K, ← hmul]
    exact Nat.add_lt_add_left hp _
  exact Nat.lt_of_le_of_lt hap hbound

/-- Discrete slope of the ceil representative `r = ⌈a * p / K⌉` equals the linear pattern
once `p > (K - 1)²` (sharpening `LinPatternsBound.linPattern_ceil` from `(K - 1) * K < p`). -/
theorem linPattern_ceil_of_sq_lt {p K a j : ℕ} (hK : 2 ≤ K) (hp : (K - 1) * (K - 1) < p)
    (_ha : a < K) (_hj0 : 0 < j) (hj : j ≤ K - 1) :
    K * ((((a * p + K - 1) / K) * j) % p) / p = a * j % K := by
  have hKpos : 0 < K := by omega
  have hK1le : 1 ≤ K := by omega
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK1le
  have hppos : 0 < p := Nat.zero_lt_of_lt hp
  let r := (a * p + K - 1) / K
  have hge : a * p ≤ K * r := le_mul_ceilDiv (a * p) K hKpos
  have hle : K * r ≤ a * p + K - 1 := Nat.mul_div_le (a * p + K - 1) K
  let δ := K * r - a * p
  have hδle : δ ≤ K - 1 := by
    have heq : a * p + K - 1 = a * p + (K - 1) := Nat.add_sub_assoc hK1le (a * p)
    have : K * r ≤ a * p + (K - 1) := by rwa [heq] at hle
    exact Nat.sub_le_iff_le_add.mpr (by rwa [Nat.add_comm])
  have hδK : K * r = a * p + δ := by
    rw [Nat.add_comm, Nat.sub_add_cancel hge]
  let q := a * j / K
  let u := a * j % K
  have haj : a * j = K * q + u := (Nat.div_add_mod (a * j) K).symm
  have hu : u < K := Nat.mod_lt _ hKpos
  have hapj : a * p * j = a * j * p := by
    rw [Nat.mul_assoc, Nat.mul_comm p j, ← Nat.mul_assoc]
  have hexpand : r * j * K = K * (p * q) + u * p + δ * j := by
    have h1 : r * j * K = (a * p + δ) * j := by
      rw [Nat.mul_right_comm r j K, Nat.mul_comm r K, hδK]
    rw [h1, Nat.add_mul, hapj, haj, Nat.add_mul, mul_comm_assoc_pq]
  have hrj_ge : p * q ≤ r * j := by
    have hKpq : K * (p * q) ≤ r * j * K := by
      rw [hexpand]
      exact Nat.le_trans (Nat.le_add_right (K * (p * q)) (u * p))
        (Nat.le_add_right (K * (p * q) + u * p) (δ * j))
    have : K * (p * q) ≤ K * (r * j) := by
      rwa [Nat.mul_comm (r * j) K] at hKpq
    exact (Nat.mul_le_mul_left_iff hKpos).mp this
  let w := r * j - p * q
  have hrjw : r * j = p * q + w := by
    rw [Nat.add_comm]
    exact (Nat.sub_add_cancel hrj_ge).symm
  have hKw : K * w = u * p + δ * j := by
    have hL : r * j * K = K * (p * q) + K * w := by
      rw [hrjw, Nat.add_mul, Nat.mul_comm (p * q), Nat.mul_comm w]
    have hR : r * j * K = K * (p * q) + (u * p + δ * j) := by
      rw [hexpand, Nat.add_assoc]
    exact Nat.add_left_cancel (by rw [← hL, hR])
  have hsum_lt : u * p + δ * j < p * K := by
    have h1 : u * p ≤ (K - 1) * p := Nat.mul_le_mul_right p (Nat.le_pred_of_lt hu)
    have h2 : δ * j ≤ (K - 1) * (K - 1) := Nat.mul_le_mul hδle hj
    have hmul : (K - 1) * p + p = K * p := by
      calc (K - 1) * p + p
          = (K - 1) * p + 1 * p := by rw [Nat.one_mul]
        _ = (K - 1 + 1) * p := (Nat.add_mul (K - 1) 1 p).symm
        _ = K * p := by rw [hK1]
    have hmid : (K - 1) * p + (K - 1) * (K - 1) < p * K := by
      calc (K - 1) * p + (K - 1) * (K - 1)
          < (K - 1) * p + p := Nat.add_lt_add_left hp _
        _ = K * p := hmul
        _ = p * K := Nat.mul_comm _ _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) hmid
  have hwlt : w < p := by
    have : K * w < K * p := by
      rw [hKw]
      exact Nat.lt_of_lt_of_eq hsum_lt (Nat.mul_comm p K)
    exact (Nat.mul_lt_mul_left hKpos).mp this
  have hdiv : r * j / p = q :=
    Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm q p]) (by
      have heq : r * j = q * p + w := by rw [hrjw, Nat.mul_comm p q]
      have : q * p + w < (q + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hwlt _
      rwa [heq])
  have hmod : r * j % p = w := by
    have hdecomp : r * j = p * (r * j / p) + r * j % p :=
      (Nat.div_add_mod (r * j) p).symm
    rw [hdiv] at hdecomp
    exact Nat.add_left_cancel (by rw [← hdecomp, hrjw])
  have hδj : δ * j < p := Nat.lt_of_le_of_lt (Nat.mul_le_mul hδle hj) hp
  have : K * (r * j % p) / p = u := by
    rw [hmod, hKw, Nat.mul_comm u p, Nat.mul_add_div hppos, Nat.div_eq_of_lt hδj,
      Nat.add_zero]
  simpa [r, u] using this

/-- **Sharp Lemma 4.3 (constructive, pure kernel):** every linear pattern appears as a discrete
slope once `p > (K - 1)²` (for `K ≥ 2`). -/
theorem linPatterns_of_sq_lt {p K : ℕ} (hK : 2 ≤ K) (hp : (K - 1) * (K - 1) < p) :
    linPatterns p K = true := by
  unfold linPatterns
  have hpred_lt : K - 1 < p := by
    have h1 : K - 1 ≤ (K - 1) * (K - 1) := Nat.le_mul_of_pos_right (K - 1) (by omega)
    exact Nat.lt_of_le_of_lt h1 hp
  refine List.all_eq_true.mpr fun a ha => ?_
  have haK : a < K := List.mem_range.mp ha
  refine List.any_eq_true.mpr ?_
  let r := (a * p + K - 1) / K
  have hrlt : r < p := ceilDiv_lt_of_pred_lt hK hpred_lt haK
  refine ⟨r, List.mem_range.mpr hrlt, ?_⟩
  refine List.all_eq_true.mpr fun i hi => ?_
  have hiK : i < K - 1 := List.mem_range.mp hi
  have heq : K * ((r * (i + 1)) % p) / p = a * (i + 1) % K :=
    linPattern_ceil_of_sq_lt hK hp haK (Nat.succ_pos i) (Nat.succ_le_of_lt hiK)
  simpa [r, decide_eq_true_eq] using heq

/-- Pure-kernel `linPatterns` for `k = 19` (`K = 19`) at exact minimal threshold **`Q₀ = 325`**
(eliminating `native_decide` shards for `p = 331, 337` and covering all `Q ≥ 325`). -/
theorem linPatterns_nineteen_ge325 {Q : ℕ} (hQ : 325 ≤ Q) :
    linPatterns Q 19 = true :=
  linPatterns_of_sq_lt (by omega) (by omega)

/-! ### §2  Sharpened Toner Prop C.2 for `k = 19` (`Q₀ = 325`, saving 1 doubling level for 6 primes) -/

/-- `tight_lifts_extProper` at the sharp `(K - 1)² < M` threshold. -/
theorem tight_lifts_extProper_coprime_of_sq_lt {K M : ℕ} [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 3 ≤ K) (hM : (K - 1) * (K - 1) < M)
    {u : Fin (K - 1) → ℕ} (htight : ∀ i, u i % M = i.val + 1) :
    isExtProper K M u :=
  tight_lifts_extProper hK (Nat.zero_lt_of_lt hM) (linPatterns_of_sq_lt (by omega) hM) htight

/-- **Sharpened Toner Prop C.2 (`k = 19, Q₀ = 325`):**
Lowers `WeightedShiftC2.c2_tight_orbit_kill` from `342 < 2^j * p` to **`325 ≤ 2^j * p`**,
saving 1 doubling level for `p ∈ {41, 83, 163, 167, 331, 337}`. -/
theorem c2_tight_orbit_kill_ge325 {useW : Bool} {p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 325 ≤ 2 ^ j * p)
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
  obtain ⟨u3, hu3, hu3_p⟩ :=
    normalize_tightOrbit_stage hell_pos hp (by omega) hcop_ell hc horbit hu
  let v : Fin 18 → ℕ := fun i => u3 i % (2 ^ j * p)
  have hv : isStageImproper useW (2 ^ j) p v :=
    isStageImproper_of_dvd_level h2j_pos hell_pos hp.pos (dvd_mul_right (2 ^ j) 19) hu3
  have hv_p : ∀ i : Fin 18, v i % p = i.val + 1 := fun i => by
    dsimp only [v]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ j)), hu3_p i]
  obtain ⟨B, hB_cop, _hB_p, hB_eq⟩ := c2Cert_sound (by omega) hcert v hv hv_p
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
  have hprop_19 : isExtProper 19 (2 ^ j * p) u4 :=
    tight_lifts_extProper_coprime_of_sq_lt (K := 19) (M := 2 ^ j * p) (by omega) (by omega) hu4_mod
  have hprop_stage : isStageProper useW (2 ^ j * 19) p u4 :=
    (isStageProper_congr_level hmul_eq).mpr (isStageProper_of_extProper hprop_19)
  exact not_isStageImproper_of_proper hprop_stage hu4

/-- Stage-1 tight-orbit + C.2 emptiness at the sharp `325 ≤ 2^j * p` threshold. -/
theorem no_stageImproper_nineteen_of_c2_stage_ge325 {useW : Bool} {ell p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 325 ≤ 2 ^ j * p)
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
  exact c2_tight_orbit_kill_ge325 hp hp19 hj hcert hc horb_c2 hu_c2

/-- **`k = 19` C.2 Prime Gate at `Q₀ = 325`:**
Lowers `WeightedShiftC2.dvd_speedProd_nineteen_of_c2_stage` from `342 < 2^j * p` to `325 ≤ 2^j * p`. -/
theorem dvd_speedProd_nineteen_of_c2_stage_ge325 {useW : Bool} {ell p j : ℕ}
    (hp : Nat.Prime p) (hp19 : 19 < p) (hj : 325 ≤ 2 ^ j * p)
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
  have hno := no_stageImproper_nineteen_of_c2_stage_ge325 hp hp19 hj hell hcert hstage
  cases useW
  · exact dvd_speedProd_of_not_hasLR_of_no_extImproper (by omega) hfull_pos hp.pos hprev
      hno hinj hpos hce
  · exact dvd_speedProd_of_not_hasLR_of_no_wExtImproper (by omega) hfull_pos hp.pos hprev
      hno hinj hpos hce

/-! ### §3  Silver's `tight_18_325`: Unconditional Prime-`N` `HypTightH K Q` for ALL `Q > K²` -/

/-- **General prime-`N` tight-orbit theorem (`Q > K²`, coprime to `K + 1` or NOT):**
For any prime `N = K + 1 ≥ 3` and ANY modulus `Q > K²` (prime or composite, with no coprimality
assumption `Nat.Coprime Q (K + 1)`), every witness-free lift `m : Fin K → ℤ` at level `K + 1`
over `Q` is diagonal (`DiagLift K (K + 1) m`).

Proved in pure kernel Lean directly from `LonelyRunner.prop41` (`𝔽_N` polynomial method)
using the grid time `T = a * Q + δ` with `δ ∈ {0, …, K}` chosen so `T ≡ s (mod K + 1)`. -/
theorem diagLift_prime_of_sq_lt {K Q : ℕ} [Fact (K + 1).Prime] [Fintype (ZMod (K + 1))ˣ]
    (hK : 2 ≤ K) (hQ : K * K < Q) {m : Fin K → ℤ}
    (hm : WitnessFreeLift K Q (K + 1) m) :
    DiagLift K (K + 1) m := by
  classical
  have hN_prime : (K + 1).Prime := Fact.out
  have hN_pos : 0 < K + 1 := hN_prime.pos
  have hQ_pos : 0 < Q := Nat.zero_lt_of_lt hQ
  have hK0 : 0 < K := by omega
  by_contra hnd
  -- Shift `m` by `m 0 * (i + 1)` in `ZMod (K + 1)` so coordinate 0 vanishes.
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
  -- Apply `prop41` over `𝔽_{K+1}` to obtain units `s, r` avoiding `{0, -1}`.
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
  -- Choose `T = a * Q + δ` with `0 ≤ δ ≤ K` and `T ≡ sNat [MOD K + 1]`.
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
  -- `WitnessFreeLift` gives a bad coordinate `i` at grid time `T`.
  obtain ⟨i, hi_bad⟩ := hm T
  unfold BadAt liftVec at hi_bad
  -- Decompose `T * ((i + 1) + Q * m i)` modulo `(K + 1) * Q`.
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
  -- Show `1 ≤ u ≤ K - 1` from `hcomb i`.
  have hu_castZMod : (u : ZMod (K + 1)) =
      (s : ZMod (K + 1)) * (m i : ZMod (K + 1)) + aZ * ((((i : ℕ) + 1 : ℕ) : ZMod (K + 1))) := by
    have h1 : (z : ZMod (K + 1)) = (u : ZMod (K + 1)) := by
      rw [hz_eq]
      push_cast
      simp
    rw [← h1]
    dsimp only [z, a, sNat]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hu_ne0 : u ≠ 0 := by
    intro h0
    apply (hcomb i).1
    rw [← hu_castZMod, h0, Nat.cast_zero]
  have hu_neK : u ≠ K := by
    intro hKu
    apply (hcomb i).2
    rw [← hu_castZMod, hKu]
    have hK1 : ((K : ZMod (K + 1)) + 1) = 0 := by
      have h := ZMod.natCast_self (K + 1)
      push_cast at h
      exact h
    exact eq_neg_of_add_eq_zero_left hK1
  have hu_ge1 : 1 ≤ u := by omega
  have hu_leKm1 : u ≤ K - 1 := by omega
  -- Exact identity for the rational fraction inside `distToInt`.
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
    have : 0 < (K + 1) * Q := Nat.mul_pos hN_pos hQ_pos
    exact_mod_cast this.ne'
  set y : ℝ := ((u : ℝ) * (Q : ℝ) + (δ : ℝ) * (((i : ℕ) : ℝ) + 1)) / (((K + 1) * Q : ℕ) : ℝ)
  have hfrac : ((T * (((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i) : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) =
      ((qT * m i + qz : ℤ) : ℝ) + y := by
    rw [hnum]
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ (by push_cast at hNQR ⊢; exact hNQR)]
    dsimp only [y]
    push_cast
    rfl
  -- Bound `1 / (K + 1) ≤ y ≤ 1 - 1 / (K + 1)` using `δ * (i + 1) ≤ K * K < Q`.
  have hδi_lt : δ * (i.1 + 1) < Q := by
    have hi_le : i.1 + 1 ≤ K := i.isLt
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hδ_le hi_le) hQ
  have hδi_ltR : (δ : ℝ) * (((i : ℕ) : ℝ) + 1) < (Q : ℝ) := by
    exact_mod_cast hδi_lt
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

/-- **General prime-`N` `HypTightH K Q` for all `Q > K²` (coprime to `K + 1` or not).** -/
theorem hypTightH_prime_of_sq_lt {K Q : ℕ} [Fact (K + 1).Prime] [Fintype (ZMod (K + 1))ˣ]
    (hK : 2 ≤ K) (hQ : K * K < Q) : HypTightH K Q := by
  intro p hp hpN m hm
  have hN_prime : (K + 1).Prime := Fact.out
  have hp_eq : p = K + 1 := (hN_prime.dvd_iff_eq hp.ne_one).mp hpN |>.symm
  subst hp_eq
  rw [hN_prime.factorization_self, pow_one] at hm ⊢
  exact diagLift_prime_of_sq_lt hK hQ hm

/-- **Silver's `tight_18_325` (`k = 19, K = 18, N = 19`, exact minimal `Q₀ = 325`):**
`HypTightH 18 Q` holds unconditionally for every `Q ≥ 325` (prime or composite, coprime to
`19` or not) in pure kernel Lean (zero `decide`, zero `native_decide`). -/
theorem hypTightH_18_ge325 : ∀ Q ≥ 325, HypTightH 18 Q := by
  have : Fact (Nat.Prime (18 + 1)) := fact_prime_nineteen
  exact fun Q hQ => hypTightH_prime_of_sq_lt (K := 18) (Q := Q) (by omega) (by omega)

/-- Every primitive tight lift of `k = 19` (`K = 18, N = 19`) modulo any `Q ≥ 325`
(coprime to `19` or not) satisfies `LonelyRunner.HasLR v`. -/
theorem hasLR_tightLift18_ge325 {Q : ℕ} (hQ : 325 ≤ Q) {v : Fin 18 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 18 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_18_ge325 Q hQ) hgcd hlift

/-! ### §4  Exact Minimal `k = 21, d = 3, Q₀ = 2311` (`4000 → 2311`) & Parametric `k = 21` Closure -/

private theorem factor_21_q0 {p : ℕ} (hp : p.Prime) (hp21 : p ∣ 21) :
    (p = 3 ∧ (21 : ℕ).factorization p = 1) ∨ (p = 7 ∧ (21 : ℕ).factorization p = 1) := by
  have h21 : 3 ^ 1 * 7 ^ 1 = 21 := by decide
  have hp_mul : p ∣ 3 ^ 1 * 7 ^ 1 := h21.symm ▸ hp21
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 3 := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (7 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h21, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]
  · have hEq : p = 7 := ((by decide : Nat.Prime 7).dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (3 : ℕ).factorization 7 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h21, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [(by decide : Nat.Prime 7).factorization_self, h0]


/-- `×6`-normalized `TightMaskTree` for `K = 20, d = 3, Q₀ = 2311` (635 nodes, exact minimal `Q₀`,
down from `4000`). -/
def normMaskTrees_20_3_2311 : Fin 19 → TightMaskTree 20
  | ⟨0, _⟩ =>
    .splitMask 2 6
      (.witness (mkRat 128 399) (mkRat 9 28) 2)
      (.splitMask 5 3
        (.splitMask 11 5
          (.splitMask 17 6
            (.witness (mkRat 1 18) (mkRat 20 357) 1)
            (.splitMask 10 3
              (.splitMask 12 6
                (.witness (mkRat 32 105) (mkRat 109 357) 1)
                (.splitMask 10 2
                  (.witness (mkRat 43 119) (mkRat 38 105) 2)
                  (.splitMask 9 6
                    (.witness (mkRat 17 56) (mkRat 83 273) 1)
                    (.splitMask 13 6
                      (.splitMask 14 5
                        (.witness (mkRat 5 14) (mkRat 143 399) 2)
                        (.splitMask 11 1
                          (.witness (mkRat 5 14) (mkRat 143 399) 1)
                          (.splitMask 16 3
                            (.witness (mkRat 58 119) (mkRat 41 84) 1)
                            (.splitMask 6 6
                              (.witness (mkRat 3 7) (mkRat 181 420) 2)
                              (.splitMask 13 2
                                (.witness (mkRat 33 140) (mkRat 5 21) 1)
                                (.witness (mkRat 33 140) (mkRat 5 21) 2))))))
                      (.splitMask 6 3
                        (.splitMask 19 6
                          (.witness (mkRat 1 21) (mkRat 1 20) 1)
                          (.splitMask 16 6
                            (.witness (mkRat 33 140) (mkRat 5 21) 2)
                            (.splitMask 3 6
                              (.witness (mkRat 5 21) (mkRat 101 420) 2)
                              (.splitMask 18 6
                                (.witness (mkRat 19 60) (mkRat 20 63) 2)
                                (.splitMask 4 6
                                  (.witness (mkRat 20 51) (mkRat 11 28) 1)
                                  (.splitMask 14 6
                                    (.witness (mkRat 2 15) (mkRat 15 112) 2)
                                    (.witness (mkRat 58 119) (mkRat 41 84) 1)))))))
                        (.splitMask 16 6
                          (.witness (mkRat 33 140) (mkRat 5 21) 1)
                          (.splitMask 3 6
                            (.witness (mkRat 5 21) (mkRat 101 420) 1)
                            (.splitMask 4 6
                              (.witness (mkRat 20 51) (mkRat 11 28) 1)
                              (.splitMask 15 6
                                (.witness (mkRat 25 399) (mkRat 4 63) 1)
                                (.splitMask 8 5
                                  (.witness (mkRat 10 21) (mkRat 67 140) 2)
                                  (.witness (mkRat 34 231) (mkRat 31 210) 1)))))))))))
              (.splitMask 12 3
                (.witness (mkRat 43 119) (mkRat 38 105) 2)
                (.splitMask 11 1
                  (.witness (mkRat 32 105) (mkRat 109 357) 2)
                  (.splitMask 9 3
                    (.witness (mkRat 33 91) (mkRat 61 168) 2)
                    (.splitMask 13 3
                      (.splitMask 14 5
                        (.witness (mkRat 41 133) (mkRat 13 42) 1)
                        (.splitMask 16 5
                          (.witness (mkRat 55 357) (mkRat 13 84) 1)
                          (.splitMask 7 6
                            (.witness (mkRat 5 42) (mkRat 16 133) 2)
                            (.splitMask 13 2
                              (.witness (mkRat 85 399) (mkRat 3 14) 2)
                              (.witness (mkRat 19 42) (mkRat 181 399) 2)))))
                      (.splitMask 6 3
                        (.splitMask 19 6
                          (.witness (mkRat 1 21) (mkRat 1 20) 1)
                          (.splitMask 3 5
                            (.witness (mkRat 13 140) (mkRat 2 21) 2)
                            (.splitMask 16 3
                              (.witness (mkRat 2 21) (mkRat 41 420) 2)
                              (.witness (mkRat 33 140) (mkRat 5 21) 2))))
                        (.splitMask 3 5
                          (.witness (mkRat 179 420) (mkRat 3 7) 1)
                          (.splitMask 16 5
                            (.witness (mkRat 3 7) (mkRat 181 420) 2)
                            (.splitMask 8 5
                              (.witness (mkRat 1 13) (mkRat 13 168) 1)
                              (.witness (mkRat 16 39) (mkRat 23 56) 2)))))))))))
          (.splitMask 17 6
            (.splitMask 5 1
              (.witness (mkRat 1 18) (mkRat 20 357) 2)
              (.splitMask 10 5
                (.splitMask 12 6
                  (.witness (mkRat 32 105) (mkRat 109 357) 2)
                  (.splitMask 10 4
                    (.witness (mkRat 43 119) (mkRat 38 105) 1)
                    (.splitMask 9 6
                      (.witness (mkRat 17 56) (mkRat 83 273) 2)
                      (.splitMask 3 5
                        (.splitMask 7 3
                          (.witness (mkRat 61 378) (mkRat 17 105) 1)
                          (.splitMask 3 4
                            (.witness (mkRat 187 378) (mkRat 52 105) 1)
                            (.splitMask 16 6
                              (.witness (mkRat 26 63) (mkRat 55 133) 2)
                              (.splitMask 13 6
                                (.witness (mkRat 85 399) (mkRat 3 14) 1)
                                (.splitMask 18 6
                                  (.witness (mkRat 10 63) (mkRat 67 420) 1)
                                  (.splitMask 14 3
                                    (.witness (mkRat 58 119) (mkRat 41 84) 1)
                                    (.witness (mkRat 58 119) (mkRat 41 84) 2)))))))
                        (.splitMask 7 6
                          (.witness (mkRat 187 378) (mkRat 52 105) 1)
                          (.splitMask 16 6
                            (.witness (mkRat 26 63) (mkRat 55 133) 2)
                            (.splitMask 8 3
                              (.witness (mkRat 43 168) (mkRat 10 39) 1)
                              (.witness (mkRat 43 168) (mkRat 10 39) 2))))))))
                (.splitMask 12 5
                  (.witness (mkRat 43 119) (mkRat 38 105) 1)
                  (.splitMask 9 5
                    (.witness (mkRat 33 91) (mkRat 61 168) 1)
                    (.splitMask 3 5
                      (.splitMask 7 3
                        (.witness (mkRat 61 378) (mkRat 17 105) 1)
                        (.splitMask 3 4
                          (.witness (mkRat 187 378) (mkRat 52 105) 1)
                          (.splitMask 16 3
                            (.witness (mkRat 5 63) (mkRat 32 399) 1)
                            (.splitMask 8 3
                              (.witness (mkRat 1 13) (mkRat 13 168) 2)
                              (.witness (mkRat 16 39) (mkRat 23 56) 1)))))
                      (.splitMask 7 6
                        (.witness (mkRat 187 378) (mkRat 52 105) 1)
                        (.splitMask 16 3
                          (.witness (mkRat 5 63) (mkRat 32 399) 1)
                          (.splitMask 13 6
                            (.witness (mkRat 85 399) (mkRat 3 14) 1)
                            (.witness (mkRat 19 42) (mkRat 181 399) 1)))))))))
            (.splitMask 10 5
              (.splitMask 12 6
                (.witness (mkRat 32 105) (mkRat 109 357) 2)
                (.splitMask 10 4
                  (.witness (mkRat 43 119) (mkRat 38 105) 1)
                  (.splitMask 9 6
                    (.witness (mkRat 17 56) (mkRat 83 273) 2)
                    (.splitMask 13 6
                      (.splitMask 14 3
                        (.witness (mkRat 5 14) (mkRat 143 399) 1)
                        (.splitMask 16 5
                          (.witness (mkRat 58 119) (mkRat 41 84) 2)
                          (.splitMask 6 6
                            (.witness (mkRat 3 7) (mkRat 181 420) 1)
                            (.splitMask 13 2
                              (.witness (mkRat 33 140) (mkRat 5 21) 1)
                              (.witness (mkRat 33 140) (mkRat 5 21) 2)))))
                      (.splitMask 6 3
                        (.splitMask 19 6
                          (.witness (mkRat 1 21) (mkRat 1 20) 1)
                          (.splitMask 16 6
                            (.witness (mkRat 33 140) (mkRat 5 21) 2)
                            (.splitMask 3 6
                              (.witness (mkRat 5 21) (mkRat 101 420) 2)
                              (.splitMask 18 6
                                (.witness (mkRat 19 60) (mkRat 20 63) 2)
                                (.splitMask 4 6
                                  (.witness (mkRat 4 21) (mkRat 27 140) 1)
                                  (.splitMask 14 6
                                    (.witness (mkRat 2 15) (mkRat 15 112) 2)
                                    (.witness (mkRat 58 119) (mkRat 41 84) 1)))))))
                        (.splitMask 16 6
                          (.witness (mkRat 33 140) (mkRat 5 21) 1)
                          (.splitMask 3 6
                            (.witness (mkRat 5 21) (mkRat 101 420) 1)
                            (.splitMask 14 3
                              (.witness (mkRat 58 119) (mkRat 41 84) 1)
                              (.witness (mkRat 58 119) (mkRat 41 84) 2)))))))))
              (.splitMask 12 5
                (.witness (mkRat 43 119) (mkRat 38 105) 1)
                (.splitMask 9 5
                  (.witness (mkRat 33 91) (mkRat 61 168) 1)
                  (.splitMask 13 5
                    (.splitMask 14 3
                      (.witness (mkRat 41 133) (mkRat 13 42) 2)
                      (.splitMask 16 6
                        (.witness (mkRat 5 28) (mkRat 64 357) 1)
                        (.splitMask 6 3
                          (.witness (mkRat 2 21) (mkRat 41 420) 2)
                          (.splitMask 13 1
                            (.witness (mkRat 2 21) (mkRat 41 420) 1)
                            (.witness (mkRat 3 7) (mkRat 181 420) 1)))))
                    (.splitMask 3 3
                      (.splitMask 6 5
                        (.witness (mkRat 13 140) (mkRat 2 21) 1)
                        (.witness (mkRat 179 420) (mkRat 3 7) 2))
                      (.splitMask 7 3
                        (.splitMask 5 2
                          (.witness (mkRat 61 378) (mkRat 17 105) 1)
                          (.splitMask 16 5
                            (.witness (mkRat 5 63) (mkRat 32 399) 2)
                            (.witness (mkRat 26 63) (mkRat 55 133) 1)))
                        (.splitMask 5 2
                          (.witness (mkRat 187 378) (mkRat 52 105) 1)
                          (.splitMask 16 5
                            (.witness (mkRat 85 399) (mkRat 3 14) 1)
                            (.witness (mkRat 101 399) (mkRat 16 63) 1)))))))))))
        (.splitMask 11 3
          (.splitMask 17 6
            (.witness (mkRat 1 18) (mkRat 20 357) 2)
            (.splitMask 10 5
              (.splitMask 12 6
                (.witness (mkRat 32 105) (mkRat 109 357) 2)
                (.splitMask 10 4
                  (.witness (mkRat 43 119) (mkRat 38 105) 1)
                  (.splitMask 9 6
                    (.witness (mkRat 17 56) (mkRat 83 273) 2)
                    (.splitMask 3 5
                      (.splitMask 7 3
                        (.witness (mkRat 61 378) (mkRat 17 105) 1)
                        (.splitMask 3 4
                          (.witness (mkRat 187 378) (mkRat 52 105) 1)
                          (.splitMask 8 5
                            (.splitMask 16 6
                              (.witness (mkRat 16 39) (mkRat 23 56) 1)
                              (.witness (mkRat 13 35) (mkRat 125 336) 2))
                            (.splitMask 16 6
                              (.witness (mkRat 16 39) (mkRat 23 56) 2)
                              (.witness (mkRat 13 35) (mkRat 125 336) 1)))))
                      (.splitMask 7 6
                        (.witness (mkRat 187 378) (mkRat 52 105) 1)
                        (.splitMask 8 3
                          (.splitMask 16 3
                            (.witness (mkRat 43 168) (mkRat 10 39) 1)
                            (.witness (mkRat 16 39) (mkRat 23 56) 2))
                          (.splitMask 16 5
                            (.witness (mkRat 43 168) (mkRat 10 39) 2)
                            (.witness (mkRat 33 112) (mkRat 31 105) 1))))))))
              (.splitMask 12 5
                (.witness (mkRat 43 119) (mkRat 38 105) 1)
                (.splitMask 11 1
                  (.witness (mkRat 32 105) (mkRat 109 357) 1)
                  (.splitMask 9 5
                    (.witness (mkRat 33 91) (mkRat 61 168) 1)
                    (.splitMask 3 5
                      (.splitMask 7 3
                        (.witness (mkRat 61 378) (mkRat 17 105) 1)
                        (.splitMask 3 4
                          (.witness (mkRat 187 378) (mkRat 52 105) 1)
                          (.splitMask 16 3
                            (.witness (mkRat 5 63) (mkRat 32 399) 1)
                            (.splitMask 8 3
                              (.witness (mkRat 1 13) (mkRat 13 168) 2)
                              (.witness (mkRat 16 39) (mkRat 23 56) 1)))))
                      (.splitMask 7 6
                        (.witness (mkRat 187 378) (mkRat 52 105) 1)
                        (.splitMask 16 3
                          (.witness (mkRat 5 63) (mkRat 32 399) 1)
                          (.splitMask 13 6
                            (.witness (mkRat 85 399) (mkRat 3 14) 1)
                            (.witness (mkRat 19 42) (mkRat 181 399) 1))))))))))
          (.splitMask 10 3
            (.splitMask 12 6
              (.witness (mkRat 32 105) (mkRat 109 357) 1)
              (.splitMask 10 2
                (.witness (mkRat 43 119) (mkRat 38 105) 2)
                (.splitMask 9 6
                  (.witness (mkRat 17 56) (mkRat 83 273) 1)
                  (.splitMask 3 5
                    (.splitMask 7 3
                      (.witness (mkRat 61 378) (mkRat 17 105) 1)
                      (.splitMask 3 4
                        (.witness (mkRat 187 378) (mkRat 52 105) 1)
                        (.splitMask 16 6
                          (.witness (mkRat 26 63) (mkRat 55 133) 2)
                          (.splitMask 13 6
                            (.witness (mkRat 85 399) (mkRat 3 14) 1)
                            (.splitMask 18 6
                              (.witness (mkRat 10 63) (mkRat 67 420) 1)
                              (.splitMask 14 3
                                (.witness (mkRat 58 119) (mkRat 41 84) 1)
                                (.witness (mkRat 58 119) (mkRat 41 84) 2)))))))
                    (.splitMask 7 6
                      (.witness (mkRat 187 378) (mkRat 52 105) 1)
                      (.splitMask 16 6
                        (.witness (mkRat 26 63) (mkRat 55 133) 2)
                        (.splitMask 8 3
                          (.witness (mkRat 43 168) (mkRat 10 39) 1)
                          (.witness (mkRat 43 168) (mkRat 10 39) 2))))))))
            (.splitMask 12 3
              (.witness (mkRat 43 119) (mkRat 38 105) 2)
              (.splitMask 9 3
                (.witness (mkRat 33 91) (mkRat 61 168) 2)
                (.splitMask 3 5
                  (.splitMask 7 3
                    (.witness (mkRat 61 378) (mkRat 17 105) 1)
                    (.splitMask 3 4
                      (.witness (mkRat 187 378) (mkRat 52 105) 1)
                      (.splitMask 16 3
                        (.witness (mkRat 5 63) (mkRat 32 399) 1)
                        (.witness (mkRat 26 63) (mkRat 55 133) 2))))
                  (.splitMask 7 6
                    (.witness (mkRat 187 378) (mkRat 52 105) 1)
                    (.splitMask 16 3
                      (.witness (mkRat 5 63) (mkRat 32 399) 1)
                      (.witness (mkRat 26 63) (mkRat 55 133) 2)))))))))
  | ⟨1, _⟩ =>
    .witness (mkRat 128 399) (mkRat 9 28) 1
  | ⟨2, _⟩ =>
    .splitMask 5 6
      (.splitMask 7 5
        (.witness (mkRat 61 378) (mkRat 17 105) 2)
        (.splitMask 16 3
          (.splitMask 18 6
            (.witness (mkRat 10 63) (mkRat 67 420) 2)
            (.splitMask 16 2
              (.witness (mkRat 73 420) (mkRat 11 63) 2)
              (.splitMask 8 5
                (.splitMask 12 6
                  (.witness (mkRat 1 13) (mkRat 13 168) 1)
                  (.witness (mkRat 43 168) (mkRat 10 39) 2))
                (.splitMask 12 3
                  (.witness (mkRat 43 168) (mkRat 10 39) 1)
                  (.splitMask 11 6
                    (.witness (mkRat 101 399) (mkRat 16 63) 2)
                    (.splitMask 10 3
                      (.witness (mkRat 32 105) (mkRat 109 357) 1)
                      (.witness (mkRat 32 105) (mkRat 109 357) 2)))))))
          (.splitMask 18 5
            (.witness (mkRat 73 420) (mkRat 11 63) 2)
            (.splitMask 8 5
              (.splitMask 12 5
                (.witness (mkRat 43 168) (mkRat 10 39) 2)
                (.splitMask 17 3
                  (.witness (mkRat 33 112) (mkRat 31 105) 1)
                  (.splitMask 19 3
                    (.witness (mkRat 19 60) (mkRat 20 63) 1)
                    (.witness (mkRat 22 63) (mkRat 7 20) 2))))
              (.splitMask 12 5
                (.witness (mkRat 16 39) (mkRat 23 56) 2)
                (.splitMask 10 3
                  (.splitMask 11 5
                    (.witness (mkRat 32 105) (mkRat 109 357) 1)
                    (.splitMask 10 1
                      (.witness (mkRat 32 105) (mkRat 109 357) 2)
                      (.splitMask 9 5
                        (.witness (mkRat 33 91) (mkRat 61 168) 1)
                        (.splitMask 13 5
                          (.witness (mkRat 5 42) (mkRat 16 133) 1)
                          (.splitMask 6 5
                            (.witness (mkRat 2 21) (mkRat 41 420) 1)
                            (.splitMask 4 3
                              (.witness (mkRat 59 420) (mkRat 1 7) 2)
                              (.witness (mkRat 23 57) (mkRat 17 42) 2)))))))
                  (.splitMask 11 3
                    (.witness (mkRat 32 105) (mkRat 109 357) 2)
                    (.witness (mkRat 43 119) (mkRat 38 105) 2))))))))
      (.splitMask 11 5
        (.splitMask 17 6
          (.witness (mkRat 1 18) (mkRat 20 357) 1)
          (.splitMask 10 3
            (.splitMask 12 6
              (.witness (mkRat 32 105) (mkRat 109 357) 1)
              (.splitMask 10 2
                (.witness (mkRat 43 119) (mkRat 38 105) 2)
                (.splitMask 9 6
                  (.witness (mkRat 17 56) (mkRat 83 273) 1)
                  (.splitMask 8 3
                    (.splitMask 16 3
                      (.witness (mkRat 43 168) (mkRat 10 39) 1)
                      (.witness (mkRat 16 39) (mkRat 23 56) 2))
                    (.splitMask 16 5
                      (.witness (mkRat 43 168) (mkRat 10 39) 2)
                      (.splitMask 4 3
                        (.witness (mkRat 1 17) (mkRat 5 84) 1)
                        (.splitMask 15 6
                          (.witness (mkRat 25 399) (mkRat 4 63) 2)
                          (.witness (mkRat 11 28) (mkRat 157 399) 2))))))))
            (.splitMask 12 3
              (.witness (mkRat 43 119) (mkRat 38 105) 2)
              (.splitMask 11 1
                (.witness (mkRat 32 105) (mkRat 109 357) 2)
                (.splitMask 9 3
                  (.witness (mkRat 33 91) (mkRat 61 168) 2)
                  (.splitMask 8 5
                    (.splitMask 16 3
                      (.witness (mkRat 1 13) (mkRat 13 168) 1)
                      (.witness (mkRat 43 168) (mkRat 10 39) 2))
                    (.splitMask 16 6
                      (.witness (mkRat 16 39) (mkRat 23 56) 2)
                      (.splitMask 7 5
                        (.witness (mkRat 5 63) (mkRat 32 399) 1)
                        (.witness (mkRat 101 399) (mkRat 16 63) 2)))))))))
        (.splitMask 17 6
          (.witness (mkRat 1 18) (mkRat 20 357) 2)
          (.splitMask 10 5
            (.splitMask 12 6
              (.witness (mkRat 32 105) (mkRat 109 357) 2)
              (.splitMask 10 4
                (.witness (mkRat 43 119) (mkRat 38 105) 1)
                (.splitMask 9 6
                  (.witness (mkRat 17 56) (mkRat 83 273) 2)
                  (.splitMask 8 3
                    (.splitMask 16 3
                      (.witness (mkRat 43 168) (mkRat 10 39) 1)
                      (.witness (mkRat 16 39) (mkRat 23 56) 2))
                    (.splitMask 16 5
                      (.witness (mkRat 43 168) (mkRat 10 39) 2)
                      (.splitMask 7 6
                        (.witness (mkRat 101 399) (mkRat 16 63) 1)
                        (.witness (mkRat 26 63) (mkRat 55 133) 2)))))))
            (.splitMask 12 5
              (.witness (mkRat 43 119) (mkRat 38 105) 1)
              (.splitMask 9 5
                (.witness (mkRat 33 91) (mkRat 61 168) 1)
                (.splitMask 8 5
                  (.splitMask 16 3
                    (.witness (mkRat 1 13) (mkRat 13 168) 1)
                    (.splitMask 19 6
                      (.witness (mkRat 40 133) (mkRat 19 63) 1)
                      (.witness (mkRat 23 63) (mkRat 146 399) 2)))
                  (.splitMask 16 3
                    (.witness (mkRat 43 168) (mkRat 10 39) 1)
                    (.splitMask 4 5
                      (.witness (mkRat 1 17) (mkRat 5 84) 2)
                      (.witness (mkRat 23 84) (mkRat 14 51) 1)))))))))
  | ⟨3, _⟩ =>
    .splitMask 5 6
      (.splitMask 7 3
        (.witness (mkRat 61 378) (mkRat 17 105) 1)
        (.witness (mkRat 61 378) (mkRat 17 105) 2))
      (.splitMask 11 5
        (.splitMask 17 6
          (.witness (mkRat 1 18) (mkRat 20 357) 1)
          (.splitMask 10 3
            (.splitMask 12 6
              (.witness (mkRat 32 105) (mkRat 109 357) 1)
              (.splitMask 10 2
                (.witness (mkRat 43 119) (mkRat 38 105) 2)
                (.splitMask 9 6
                  (.witness (mkRat 17 56) (mkRat 83 273) 1)
                  (.splitMask 15 6
                    (.witness (mkRat 25 399) (mkRat 4 63) 1)
                    (.splitMask 7 5
                      (.witness (mkRat 82 399) (mkRat 13 63) 1)
                      (.witness (mkRat 82 399) (mkRat 13 63) 2))))))
            (.splitMask 12 3
              (.witness (mkRat 43 119) (mkRat 38 105) 2)
              (.splitMask 11 1
                (.witness (mkRat 32 105) (mkRat 109 357) 2)
                (.splitMask 9 3
                  (.witness (mkRat 33 91) (mkRat 61 168) 2)
                  (.splitMask 15 6
                    (.witness (mkRat 25 399) (mkRat 4 63) 1)
                    (.witness (mkRat 17 63) (mkRat 36 133) 1)))))))
        (.splitMask 17 6
          (.witness (mkRat 1 18) (mkRat 20 357) 2)
          (.splitMask 10 5
            (.splitMask 12 6
              (.witness (mkRat 32 105) (mkRat 109 357) 2)
              (.splitMask 10 4
                (.witness (mkRat 43 119) (mkRat 38 105) 1)
                (.splitMask 9 6
                  (.witness (mkRat 17 56) (mkRat 83 273) 2)
                  (.splitMask 15 6
                    (.witness (mkRat 25 399) (mkRat 4 63) 1)
                    (.splitMask 7 5
                      (.witness (mkRat 82 399) (mkRat 13 63) 1)
                      (.witness (mkRat 82 399) (mkRat 13 63) 2))))))
            (.splitMask 12 5
              (.witness (mkRat 43 119) (mkRat 38 105) 1)
              (.splitMask 9 5
                (.witness (mkRat 33 91) (mkRat 61 168) 1)
                (.splitMask 15 3
                  (.witness (mkRat 158 399) (mkRat 25 63) 1)
                  (.splitMask 7 6
                    (.witness (mkRat 8 63) (mkRat 17 133) 2)
                    (.witness (mkRat 82 399) (mkRat 13 63) 2))))))))
  | ⟨4, _⟩ =>
    .splitMask 7 3
      (.witness (mkRat 61 378) (mkRat 17 105) 1)
      (.witness (mkRat 61 378) (mkRat 17 105) 2)
  | ⟨5, _⟩ =>
    .splitMask 11 5
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 1)
        (.splitMask 10 3
          (.splitMask 12 6
            (.witness (mkRat 32 105) (mkRat 109 357) 1)
            (.splitMask 10 2
              (.witness (mkRat 43 119) (mkRat 38 105) 2)
              (.splitMask 9 6
                (.witness (mkRat 17 56) (mkRat 83 273) 1)
                (.splitMask 13 6
                  (.witness (mkRat 179 420) (mkRat 3 7) 1)
                  (.splitMask 19 6
                    (.witness (mkRat 1 21) (mkRat 1 20) 1)
                    (.splitMask 14 6
                      (.witness (mkRat 2 15) (mkRat 15 112) 2)
                      (.witness (mkRat 89 210) (mkRat 14 33) 1)))))))
          (.splitMask 12 3
            (.witness (mkRat 43 119) (mkRat 38 105) 2)
            (.splitMask 11 1
              (.witness (mkRat 32 105) (mkRat 109 357) 2)
              (.splitMask 9 3
                (.witness (mkRat 33 91) (mkRat 61 168) 2)
                (.splitMask 13 5
                  (.witness (mkRat 13 140) (mkRat 2 21) 2)
                  (.witness (mkRat 179 420) (mkRat 3 7) 1)))))))
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 2)
        (.splitMask 10 5
          (.splitMask 12 6
            (.witness (mkRat 32 105) (mkRat 109 357) 2)
            (.splitMask 10 4
              (.witness (mkRat 43 119) (mkRat 38 105) 1)
              (.splitMask 9 6
                (.witness (mkRat 17 56) (mkRat 83 273) 2)
                (.splitMask 13 6
                  (.witness (mkRat 179 420) (mkRat 3 7) 1)
                  (.splitMask 19 6
                    (.witness (mkRat 1 21) (mkRat 1 20) 1)
                    (.splitMask 14 6
                      (.witness (mkRat 2 15) (mkRat 15 112) 2)
                      (.witness (mkRat 89 210) (mkRat 14 33) 1)))))))
          (.splitMask 12 5
            (.witness (mkRat 43 119) (mkRat 38 105) 1)
            (.splitMask 9 5
              (.witness (mkRat 33 91) (mkRat 61 168) 1)
              (.splitMask 13 5
                (.witness (mkRat 13 140) (mkRat 2 21) 2)
                (.witness (mkRat 179 420) (mkRat 3 7) 2))))))
  | ⟨6, _⟩ =>
    .splitMask 11 5
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 1)
        (.splitMask 10 3
          (.splitMask 12 6
            (.witness (mkRat 32 105) (mkRat 109 357) 1)
            (.splitMask 10 2
              (.witness (mkRat 43 119) (mkRat 38 105) 2)
              (.splitMask 9 6
                (.witness (mkRat 17 56) (mkRat 83 273) 1)
                (.splitMask 15 6
                  (.witness (mkRat 25 399) (mkRat 4 63) 1)
                  (.splitMask 16 6
                    (.witness (mkRat 1 17) (mkRat 5 84) 1)
                    (.splitMask 13 6
                      (.witness (mkRat 85 399) (mkRat 3 14) 2)
                      (.splitMask 19 6
                        (.witness (mkRat 1 21) (mkRat 1 20) 1)
                        (.splitMask 14 6
                          (.witness (mkRat 2 15) (mkRat 15 112) 2)
                          (.witness (mkRat 53 140) (mkRat 8 21) 1)))))))))
          (.splitMask 12 3
            (.witness (mkRat 43 119) (mkRat 38 105) 2)
            (.splitMask 11 1
              (.witness (mkRat 32 105) (mkRat 109 357) 2)
              (.splitMask 9 3
                (.witness (mkRat 33 91) (mkRat 61 168) 2)
                (.splitMask 13 3
                  (.witness (mkRat 13 140) (mkRat 2 21) 1)
                  (.witness (mkRat 13 140) (mkRat 2 21) 2)))))))
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 2)
        (.splitMask 10 5
          (.splitMask 12 6
            (.witness (mkRat 32 105) (mkRat 109 357) 2)
            (.splitMask 10 4
              (.witness (mkRat 43 119) (mkRat 38 105) 1)
              (.splitMask 9 6
                (.witness (mkRat 17 56) (mkRat 83 273) 2)
                (.splitMask 15 6
                  (.witness (mkRat 25 399) (mkRat 4 63) 1)
                  (.splitMask 16 6
                    (.witness (mkRat 26 63) (mkRat 55 133) 1)
                    (.splitMask 13 6
                      (.witness (mkRat 85 399) (mkRat 3 14) 2)
                      (.splitMask 19 6
                        (.witness (mkRat 1 21) (mkRat 1 20) 1)
                        (.witness (mkRat 1 12) (mkRat 10 119) 2))))))))
          (.splitMask 12 5
            (.witness (mkRat 43 119) (mkRat 38 105) 1)
            (.splitMask 9 5
              (.witness (mkRat 33 91) (mkRat 61 168) 1)
              (.splitMask 13 3
                (.witness (mkRat 13 140) (mkRat 2 21) 1)
                (.witness (mkRat 13 140) (mkRat 2 21) 2))))))
  | ⟨7, _⟩ =>
    .splitMask 11 5
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 1)
        (.splitMask 18 6
          (.witness (mkRat 3 28) (mkRat 43 399) 2)
          (.witness (mkRat 30 133) (mkRat 19 84) 1)))
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 2)
        (.splitMask 18 6
          (.witness (mkRat 3 28) (mkRat 43 399) 1)
          (.witness (mkRat 30 133) (mkRat 19 84) 2)))
  | ⟨8, _⟩ =>
    .splitMask 11 5
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 1)
        (.splitMask 10 3
          (.witness (mkRat 17 56) (mkRat 83 273) 1)
          (.witness (mkRat 33 91) (mkRat 61 168) 2)))
      (.splitMask 17 6
        (.witness (mkRat 1 18) (mkRat 20 357) 2)
        (.splitMask 10 5
          (.witness (mkRat 17 56) (mkRat 83 273) 2)
          (.splitMask 12 5
            (.witness (mkRat 43 119) (mkRat 38 105) 1)
            (.splitMask 16 3
              (.witness (mkRat 1 13) (mkRat 13 168) 1)
              (.witness (mkRat 1 13) (mkRat 13 168) 2)))))
  | ⟨9, _⟩ =>
    .splitMask 11 3
      (.witness (mkRat 33 91) (mkRat 61 168) 1)
      (.witness (mkRat 33 91) (mkRat 61 168) 2)
  | ⟨10, _⟩ =>
    .splitMask 17 6
      (.witness (mkRat 1 18) (mkRat 20 357) 2)
      (.splitMask 12 6
        (.witness (mkRat 32 105) (mkRat 109 357) 2)
        (.splitMask 16 6
          (.witness (mkRat 16 39) (mkRat 23 56) 1)
          (.splitMask 13 6
            (.witness (mkRat 85 399) (mkRat 3 14) 1)
            (.splitMask 19 6
              (.witness (mkRat 1 21) (mkRat 1 20) 1)
              (.splitMask 14 6
                (.witness (mkRat 2 15) (mkRat 15 112) 2)
                (.splitMask 15 6
                  (.witness (mkRat 79 420) (mkRat 4 21) 1)
                  (.witness (mkRat 1 12) (mkRat 10 119) 1)))))))
  | ⟨11, _⟩ =>
    .witness (mkRat 32 105) (mkRat 109 357) 1
  | ⟨12, _⟩ =>
    .splitMask 17 6
      (.witness (mkRat 1 18) (mkRat 20 357) 1)
      (.splitMask 16 6
        (.witness (mkRat 16 39) (mkRat 23 56) 1)
        (.witness (mkRat 85 399) (mkRat 3 14) 1))
  | ⟨13, _⟩ =>
    .splitMask 17 6
      (.witness (mkRat 1 18) (mkRat 20 357) 1)
      (.splitMask 19 3
        (.witness (mkRat 2 15) (mkRat 15 112) 2)
        (.witness (mkRat 2 15) (mkRat 15 112) 1))
  | ⟨14, _⟩ =>
    .witness (mkRat 79 420) (mkRat 4 21) 1
  | ⟨15, _⟩ =>
    .witness (mkRat 16 39) (mkRat 23 56) 1
  | ⟨16, _⟩ =>
    .witness (mkRat 1 18) (mkRat 20 357) 1
  | ⟨17, _⟩ =>
    .witness (mkRat 199 420) (mkRat 10 21) 1
  | ⟨18, _⟩ =>
    .witness (mkRat 1 21) (mkRat 1 20) 1
  | ⟨_ + 19, h⟩ => absurd h (by omega)

/-- Pure-kernel exact-minimal `d = 3` diagonal-lift theorem for `k = 21` (`K = 20, Q₀ = 2311`,
lowering `diagLift_20_3_ge4000` from `4000` to `2311`). -/
theorem diagLift_20_3_ge2311 {Q : ℕ} (hQ : 2311 ≤ Q) {m : Fin 20 → ℤ}
    (hm : WitnessFreeLift 20 Q 3 m) : DiagLift 20 3 m :=
  diagLift_of_checkNormMaskTrees (by decide) (by decide : Nat.Prime 3)
    (by decide : 3 ∣ 21) (by decide)
    (by decide +kernel : checkNormMaskTrees 20 3 2311 normMaskTrees_20_3_2311 = true)
    hQ hm

/-- Parametric `k = 21` (`K = 20, N = 21 = 3 · 7`) tight-orbit closure at exact minimal
`Q₀ = 2311` (`3.09×` reduction from `7141`): combines `diagLift_20_3_ge2311` with any
`d = 7` diagonal-lift closure at `Q₀ = 2311`. -/
theorem hypTightH_20_of_d7_ge2311
    (hd7 : ∀ Q ≥ 2311, ∀ m : Fin 20 → ℤ, WitnessFreeLift 20 Q 7 m → DiagLift 20 7 m) :
    ∀ Q ≥ 2311, HypTightH 20 Q := by
  intro Q hQ p hp hp21 m hm
  rcases factor_21_q0 hp hp21 with ⟨rfl, h3⟩ | ⟨rfl, h7⟩
  · rw [h3] at hm ⊢
    exact diagLift_20_3_ge2311 hQ hm
  · rw [h7] at hm ⊢
    exact hd7 Q hQ m hm

/-- Every primitive tight lift of `k = 21` (`K = 20, N = 21`) modulo any `Q ≥ 2311`
satisfies `LonelyRunner.HasLR v`, given `d = 7` closure at `Q₀ = 2311`. -/
theorem hasLR_tightLift20_of_d7_ge2311
    (hd7 : ∀ Q ≥ 2311, ∀ m : Fin 20 → ℤ, WitnessFreeLift 20 Q 7 m → DiagLift 20 7 m)
    {Q : ℕ} (hQ : 2311 ≤ Q) {v : Fin 20 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 20 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_20_of_d7_ge2311 hd7 Q hQ) hgcd hlift

end LonelyRunner.CompositeTightQ0
