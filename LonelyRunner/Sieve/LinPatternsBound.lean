module

public import LonelyRunner.Sieve.LinPatterns
public import Mathlib.Data.Nat.Order.Lemmas

@[expose] public section

/-!
# Lemma 4.3: `linPatterns` for `p > (K-1) K`

Constructive representative `r = ⌈a p / K⌉`. Gap width `≥ 1/((K-1)K) > 1/p`
keeps `{j r / p}` in the same `K`-arc as `{j a / K}`.
-/

namespace LonelyRunner

/-- `x ≤ d * ⌈x / d⌉`. -/
theorem le_mul_ceilDiv (x d : ℕ) (hd : 0 < d) :
    x ≤ d * ((x + d - 1) / d) := by
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd
  generalize hs : x + d - 1 = s
  generalize hq : s / d = q
  generalize hrm : s % d = r
  have hdecomp : s = d * q + r := by
    rw [← hq, ← hrm]
    exact (Nat.div_add_mod s d).symm
  have hmod : r ≤ d - 1 := by
    rw [← hrm]
    exact Nat.le_pred_of_lt (Nat.mod_lt s hd)
  have hx : x + (d - 1) = s := by
    rw [← hs]
    exact (Nat.add_sub_assoc hd1 x).symm
  have hsum : x + (d - 1) ≤ d * q + (d - 1) := by
    rw [hx, hdecomp]
    exact Nat.add_le_add_left hmod _
  exact Nat.le_of_add_le_add_right hsum

/-- `⌈a p / K⌉ < p` when `a < K` and `p > (K-1) K`. -/
theorem ceilDiv_lt {a p K : ℕ} (hK : 2 ≤ K) (hp : (K - 1) * K < p) (ha : a < K) :
    (a * p + K - 1) / K < p := by
  have hKpos : 0 < K := Nat.lt_of_lt_of_le (by omega : 0 < 2) hK
  have hK1 : 1 ≤ K := Nat.le_trans (by omega : 1 ≤ 2) hK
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
  have hKp : K - 1 < p := by
    have : K - 1 ≤ (K - 1) * K := Nat.le_mul_of_pos_right (K - 1) hKpos
    exact Nat.lt_of_le_of_lt this hp
  have hbound : (K - 1) * p + (K - 1) < p * K := by
    rw [Nat.mul_comm p K, ← hmul]
    exact Nat.add_lt_add_left hKp _
  exact Nat.lt_of_le_of_lt hap hbound

theorem mul_comm_assoc_pq (K p q : ℕ) : K * q * p = K * (p * q) := by
  rw [Nat.mul_assoc K q p, Nat.mul_comm q p, ← Nat.mul_assoc]

/-- Discrete slope of the ceil representative equals the linear pattern. -/
theorem linPattern_ceil {p K a j : ℕ} (hK : 2 ≤ K) (hp : (K - 1) * K < p)
    (_ha : a < K) (_hj0 : 0 < j) (hj : j ≤ K - 1) :
    K * ((((a * p + K - 1) / K) * j) % p) / p = a * j % K := by
  have hKpos : 0 < K := Nat.lt_of_lt_of_le (by omega : 0 < 2) hK
  have hK1le : 1 ≤ K := Nat.le_trans (by omega : 1 ≤ 2) hK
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
    have hcancel : K * (p * q) + K * w = K * (p * q) + (u * p + δ * j) := by
      rw [← hL, hR]
    exact Nat.add_left_cancel hcancel
  have hsq : (K - 1) * (K - 1) < p := by
    have hsplit : (K - 1) * K = (K - 1) * (K - 1) + (K - 1) := by
      calc (K - 1) * K
          = (K - 1) * (K - 1 + 1) := by rw [hK1]
        _ = (K - 1) * (K - 1) + (K - 1) * 1 := Nat.mul_add _ _ _
        _ = (K - 1) * (K - 1) + (K - 1) := by rw [Nat.mul_one]
    have : (K - 1) * (K - 1) ≤ (K - 1) * K := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_le_of_lt this hp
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
          < (K - 1) * p + p := Nat.add_lt_add_left hsq _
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
    have : p * q + r * j % p = p * q + w := by
      rw [← hdecomp, hrjw]
    exact Nat.add_left_cancel this
  have hδj : δ * j < p := Nat.lt_of_le_of_lt (Nat.mul_le_mul hδle hj) hsq
  have : K * (r * j % p) / p = u := by
    rw [hmod, hKw, Nat.mul_comm u p, Nat.mul_add_div hppos, Nat.div_eq_of_lt hδj,
      Nat.add_zero]
  simpa [r, u] using this

/-- **Lemma 4.3 (constructive):** every linear pattern appears as a discrete
slope once `p > (K-1) K`. -/
theorem linPatterns_of_mul_lt {p K : ℕ} (hK : 2 ≤ K) (hp : (K - 1) * K < p) :
    linPatterns p K = true := by
  unfold linPatterns
  refine List.all_eq_true.mpr fun a ha => ?_
  have haK : a < K := List.mem_range.mp ha
  refine List.any_eq_true.mpr ?_
  let r := (a * p + K - 1) / K
  have hrlt : r < p := ceilDiv_lt hK hp haK
  refine ⟨r, List.mem_range.mpr hrlt, ?_⟩
  refine List.all_eq_true.mpr fun i hi => ?_
  have hiK : i < K - 1 := List.mem_range.mp hi
  have heq : K * ((r * (i + 1)) % p) / p = a * (i + 1) % K :=
    linPattern_ceil hK hp haK (Nat.succ_pos i) (Nat.succ_le_of_lt hiK)
  simpa [r, decide_eq_true_eq] using heq

/-- Inclusion range for idea B at `k = 19` (`K = 19`, `n K = 342`). -/
theorem linPatterns_nineteen_of_gt {p : ℕ} (hp : 18 * 19 < p) :
    linPatterns p 19 = true :=
  linPatterns_of_mul_lt (by omega) (by omega)

end LonelyRunner
