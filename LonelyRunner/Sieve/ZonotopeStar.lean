module

public import LonelyRunner.Sieve.ZonotopeFlag
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Star-flag Gram–Schmidt of the spike lattice

Slow vectors `g_j` (`1 ≤ j < n`) are supported on coordinates `≥ j`:
peak `(m-1)/m` at `j`, tails `-1/m` afterwards, `m = n-j`. Combined with
`spikePiE0` this is the LLL flag of `π(ℤⁿ)` on `v = (1,t,…,t)`.

This file proves the geometric half of `ρ ≤ 3/4`: any Babai combination
has spike `D`-norm `≤ (α + t)/2`. Paired with `rhoTriangleOk_k13_to_17`
that is `≤ (3/4)·(1/2)√(t₀ + Σ t_j)` for Lean `k = 13..17`.
-/

namespace LonelyRunner

open Finset

theorem spikeStarVec_eq {n j : ℕ} {i : Fin n} (hj : 0 < j) (hjn : j < n) :
    spikeStarVec (n := n) j i =
      if i.val = j then ((n - j : ℕ) : ℝ)⁻¹ * (((n - j : ℕ) : ℝ) - 1)
      else if j < i.val then -((n - j : ℕ) : ℝ)⁻¹
      else 0 := by
  have hm : ((n - j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hjn)
  by_cases hz : i.val = 0 ∨ i.val < j
  · have hne : i.val ≠ j := by omega
    have hng : ¬ j < i.val := by omega
    simp [spikeStarVec, hz, hne, hng]
  · by_cases heq : i.val = j
    · simp [heq]
      simp only [spikeStarVec]
      rw [ite_eq_right (c := i.val = 0 ∨ i.val < j) hz, ite_eq_left heq]
      field_simp [hm]
    · have hgt : j < i.val := by omega
      simp [heq, hgt]
      simp only [spikeStarVec]
      rw [ite_eq_right (c := i.val = 0 ∨ i.val < j) hz, ite_eq_right heq]

theorem spikeStarVec_abs {n j : ℕ} {i : Fin n} (hj : 0 < j) (hjn : j < n) :
    |spikeStarVec (n := n) j i| =
      if i.val = j then ((n - j : ℕ) : ℝ)⁻¹ * (((n - j : ℕ) : ℝ) - 1)
      else if j < i.val then ((n - j : ℕ) : ℝ)⁻¹
      else 0 := by
  have hmpos : 0 < ((n - j : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjn)
  have h1 : 1 ≤ n - j := by omega
  have hpeak_nn :
      0 ≤ ((n - j : ℕ) : ℝ)⁻¹ * (((n - j : ℕ) : ℝ) - 1) := by
    have : 0 ≤ ((n - j : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n - j : ℕ) := by exact_mod_cast h1
      linarith
    positivity
  rw [spikeStarVec_eq hj hjn]
  split_ifs
  · exact abs_of_nonneg hpeak_nn
  · rw [abs_neg]
    exact abs_of_nonneg (le_of_lt (inv_pos.mpr hmpos))
  · simp

theorem spikeStarVec_fast {n j : ℕ} (i : Fin n) (hi : i.val = 0) :
    spikeStarVec (n := n) j i = 0 := by
  simp [spikeStarVec, hi]

/-- `H_n = ∑_{k=1}^n 1/k`. -/
theorem harmQ_eq_sum : ∀ n : ℕ,
    (harmQ n : ℝ) = ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹
  | 0 => by
    simp [harmQ, Icc_eq_empty_of_lt]
  | n + 1 => by
    rw [harmQ_succ]
    push_cast
    have hmem : n + 1 ∉ Icc 1 n := by
      simp [mem_Icc]
    have hunion : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hunion, sum_insert hmem, harmQ_eq_sum n, add_comm]
    simp [Nat.cast_succ]

theorem harmQ_sub_eq_sum {a b : ℕ} (h : b ≤ a) :
    (harmQ a : ℝ) - (harmQ b : ℝ) = ∑ k ∈ Icc (b + 1) a, (k : ℝ)⁻¹ := by
  rw [harmQ_eq_sum, harmQ_eq_sum]
  by_cases hb : b = 0
  · subst hb
    simp
  · have hunion : Icc 1 a = Icc 1 b ∪ Icc (b + 1) a := by
      ext k
      simp only [mem_Icc, mem_union]
      omega
    have hdisj : Disjoint (Icc (1 : ℕ) b) (Icc (b + 1) a) := by
      refine disjoint_left.mpr ?_
      intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2
      omega
    rw [hunion, sum_union hdisj]
    ring

/-- Tails `∑_{j=1}^{k-1} 1/(n-j) = H_{n-1} - H_{n-k}`. -/
theorem star_tail_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ Icc 1 (k - 1), ((n - j : ℕ) : ℝ)⁻¹ =
      (harmQ (n - 1) : ℝ) - (harmQ (n - k) : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp
  · have hk2 : 2 ≤ k := by omega
    have hsum :
        ∑ j ∈ Icc 1 (k - 1), ((n - j : ℕ) : ℝ)⁻¹ =
          ∑ u ∈ Icc (n - k + 1) (n - 1), (u : ℝ)⁻¹ := by
      refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_Icc] at hj ⊢
        omega
      · intro j1 hj1 j2 hj2 heq
        simp only [mem_Icc] at hj1 hj2
        omega
      · intro u hu
        simp only [mem_Icc] at hu
        refine ⟨n - u, ?_, ?_⟩
        · simp only [mem_Icc]
          omega
        · omega
      · intro j hj
        rfl
    have hle : n - k ≤ n - 1 := by omega
    rw [hsum, ← harmQ_sub_eq_sum hle]

theorem starAlpha_nonneg {n r : ℕ} (hr : 0 < r) (hrn : r + 1 < n) :
    0 ≤ starAlpha n r := by
  have hR : 0 ≤ (starAlpha n r : ℝ) := by
    dsimp [starAlpha]
    push_cast
    have hH : (harmQ (n - r) : ℝ) ≤ harmQ (n - 1) := by
      rw [harmQ_eq_sum, harmQ_eq_sum]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        omega
      · intro k _ _
        positivity
    have hm : (2 : ℝ) ≤ (n - r : ℕ) := by exact_mod_cast (show 2 ≤ n - r by omega)
    have hpos : 0 < ((n - r : ℕ) : ℝ) := by linarith
    have hinv : ((n - r : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hpos (by positivity)]
      simpa using hm
    linarith
  exact_mod_cast hR

theorem spikeStarPeak_eq {n j : ℕ} (hjn : j < n) :
    ((n - j : ℕ) : ℝ)⁻¹ * (((n - j : ℕ) : ℝ) - 1) =
      1 - ((n - j : ℕ) : ℝ)⁻¹ := by
  have hm : ((n - j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hjn)
  field_simp [hm]

theorem starAlpha_coe (n r : ℕ) :
    (starAlpha n r : ℝ) =
      (1 : ℝ) - ((n - r : ℕ) : ℝ)⁻¹ + (harmQ (n - 1) : ℝ) - (harmQ (n - r) : ℝ) := by
  simp [starAlpha]

theorem harmQ_add_one (k : ℕ) :
    (harmQ (k + 1) : ℝ) = (harmQ k : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmQ_succ]

theorem two_inv_sub_nonneg {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ -((m - 1 : ℕ) : ℝ)⁻¹ + 2 * (m : ℝ)⁻¹ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  rw [hcast]
  have heq : -((m : ℝ) - 1)⁻¹ + 2 * (m : ℝ)⁻¹ =
      ((m : ℝ) - 2) / (((m : ℝ) - 1) * m) := by
    field_simp [ne_of_gt hmpos, ne_of_gt (sub_pos.mpr h1)]
    ring
  rw [heq]
  refine div_nonneg ?_ (mul_nonneg (le_of_lt (sub_pos.mpr h1)) (le_of_lt hmpos))
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem starAlpha_le_succ {n s : ℕ} (hsn : s + 2 ≤ n) :
    starAlpha n s ≤ starAlpha n (s + 1) := by
  have hR : (starAlpha n s : ℝ) ≤ starAlpha n (s + 1) := by
    have hH : (harmQ (n - s) : ℝ) =
        (harmQ (n - (s + 1)) : ℝ) + ((n - s : ℕ) : ℝ)⁻¹ := by
      have h : n - s = n - (s + 1) + 1 := by omega
      rw [h, harmQ_add_one]
    have hdiff :
        (starAlpha n (s + 1) : ℝ) - starAlpha n s =
          -((n - (s + 1) : ℕ) : ℝ)⁻¹ + 2 * ((n - s : ℕ) : ℝ)⁻¹ := by
      rw [starAlpha_coe, starAlpha_coe, hH]
      ring
    have hnn : 0 ≤ -((n - (s + 1) : ℕ) : ℝ)⁻¹ + 2 * ((n - s : ℕ) : ℝ)⁻¹ := by
      have hm : 2 ≤ n - s := by omega
      have hnat : n - (s + 1) = n - s - 1 := by omega
      simpa [hnat] using two_inv_sub_nonneg hm
    linarith
  exact_mod_cast hR

theorem starAlpha_mono {n r s : ℕ} (hs : s ≤ r) (hrn : r + 1 < n) :
    starAlpha n s ≤ starAlpha n r := by
  have hk : ∀ t, t ≤ r - s → starAlpha n s ≤ starAlpha n (s + t) := by
    intro t
    induction t with
    | zero => intro; simp
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (starAlpha_le_succ (by omega))
  simpa [Nat.add_sub_of_le hs] using hk (r - s) le_rfl

/-- Coordinate-wise triangle weight of a rank-`r` star combination is `≤ α`. -/
theorem starAbsSum_le_starAlpha {n r : ℕ} {i : Fin n}
    (hr : 0 < r) (hrn : r + 1 < n) :
    ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i| ≤ (starAlpha n r : ℝ) := by
  have hαnn : 0 ≤ (starAlpha n r : ℝ) := by
    exact_mod_cast starAlpha_nonneg hr hrn
  by_cases hi0 : i.val = 0
  · have hz : ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i| = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [spikeStarVec_fast i hi0]
    rw [hz]
    exact hαnn
  · by_cases hile : i.val ≤ r
    · have hi1 : 1 ≤ i.val := by omega
      have hiv : i.val < n := i.isLt
      have hunion : Icc (1 : ℕ) r = Icc 1 i.val ∪ Icc (i.val + 1) r := by
        ext k
        simp only [mem_Icc, mem_union]
        omega
      have hdisj : Disjoint (Icc (1 : ℕ) i.val) (Icc (i.val + 1) r) := by
        refine disjoint_left.mpr ?_
        intro k hk1 hk2
        simp only [mem_Icc] at hk1 hk2
        omega
      have hinsert : Icc (1 : ℕ) i.val = insert i.val (Icc 1 (i.val - 1)) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      have hmem : i.val ∉ Icc 1 (i.val - 1) := by
        simp only [mem_Icc]
        omega
      have hzero : ∑ j ∈ Icc (i.val + 1) r, |spikeStarVec (n := n) j i| = 0 := by
        refine sum_eq_zero fun j hj => ?_
        simp only [mem_Icc] at hj
        have hj0 : 0 < j := by omega
        have hjn : j < n := by omega
        rw [spikeStarVec_abs hj0 hjn]
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      have hpeak :
          |spikeStarVec (n := n) i.val i| =
            ((n - i.val : ℕ) : ℝ)⁻¹ * (((n - i.val : ℕ) : ℝ) - 1) := by
        have hj0 : 0 < i.val := by omega
        rw [spikeStarVec_abs hj0 hiv]
        simp
      have htail :
          ∑ j ∈ Icc 1 (i.val - 1), |spikeStarVec (n := n) j i| =
            ∑ j ∈ Icc 1 (i.val - 1), ((n - j : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_Icc] at hj
        have hj0 : 0 < j := by omega
        have hjn : j < n := by omega
        rw [spikeStarVec_abs hj0 hjn]
        split_ifs with h1 h2
        · omega
        · rfl
        · omega
      have heq :
          |spikeStarVec (n := n) i.val i| +
              ∑ j ∈ Icc 1 (i.val - 1), |spikeStarVec (n := n) j i| =
            (starAlpha n i.val : ℝ) := by
        rw [hpeak, htail, spikeStarPeak_eq hiv,
          star_tail_sum (n := n) (k := i.val) hi1 (le_of_lt hiv), starAlpha_coe]
        ring
      have hmono : (starAlpha n i.val : ℝ) ≤ starAlpha n r :=
        mod_cast starAlpha_mono hile hrn
      calc
        ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i|
            = ∑ j ∈ Icc 1 i.val, |spikeStarVec (n := n) j i| +
                ∑ j ∈ Icc (i.val + 1) r, |spikeStarVec (n := n) j i| := by
              rw [hunion, sum_union hdisj]
          _ = |spikeStarVec (n := n) i.val i| +
                ∑ j ∈ Icc 1 (i.val - 1), |spikeStarVec (n := n) j i| + 0 := by
              rw [hinsert, sum_insert hmem, hzero]
          _ = (starAlpha n i.val : ℝ) := by
              rw [add_zero, heq]
          _ ≤ (starAlpha n r : ℝ) := hmono
    · have hgt : r < i.val := by omega
      have hwt :
          ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i| =
            ∑ j ∈ Icc 1 r, ((n - j : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_Icc] at hj
        have hj0 : 0 < j := by omega
        have hjn : j < n := by omega
        rw [spikeStarVec_abs hj0 hjn]
        split_ifs with h1 h2
        · omega
        · rfl
        · omega
      have hsum := star_tail_sum (n := n) (k := r + 1) (by omega) (by omega)
      have hnat : n - (r + 1) = n - r - 1 := by omega
      have hH : (harmQ (n - r) : ℝ) =
          (harmQ (n - r - 1) : ℝ) + ((n - r : ℕ) : ℝ)⁻¹ := by
        have h : n - r = n - r - 1 + 1 := by omega
        rw [h, harmQ_add_one]
        simp [show n - r - 1 + 1 = n - r by omega]
      have hsum' :
          ∑ j ∈ Icc 1 r, ((n - j : ℕ) : ℝ)⁻¹ =
            (harmQ (n - 1) : ℝ) - harmQ (n - (r + 1)) := by
        simpa [Nat.add_one_sub_one] using hsum
      have hdiff :
          (starAlpha n r : ℝ) - ∑ j ∈ Icc 1 r, ((n - j : ℕ) : ℝ)⁻¹ =
            1 - 2 * ((n - r : ℕ) : ℝ)⁻¹ := by
        rw [starAlpha_coe, hsum', hnat, hH]
        ring
      have hm : (2 : ℝ) ≤ (n - r : ℕ) := by
        exact_mod_cast (show 2 ≤ n - r by omega)
      have hpos : 0 < ((n - r : ℕ) : ℝ) := by linarith
      have hinv : ((n - r : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hpos (by positivity)]
        simpa using hm
      rw [hwt]
      linarith [hdiff, hinv]

/-- Slow residual of a rank-`r` star Babai combination (coefficients on `g_1..g_r`). -/
noncomputable def starResidual {n : ℕ} (r : ℕ) (θ : ℕ → ℝ) : Fin n → ℝ :=
  fun i => ∑ j ∈ Icc 1 r, θ j * spikeStarVec (n := n) j i

theorem starResidual_fast {n r : ℕ} (θ : ℕ → ℝ) {i : Fin n} (hi : i.val = 0) :
    starResidual (n := n) r θ i = 0 := by
  simp [starResidual, spikeStarVec_fast i hi]

/-- On the star flag, every Babai corner has slow `ℓ_∞` at most `α/2`. -/
theorem starResidual_abs_le {n r : ℕ} {θ : ℕ → ℝ} {i : Fin n}
    (hr : 0 < r) (hrn : r + 1 < n)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2) :
    |starResidual (n := n) r θ i| ≤ (starAlpha n r : ℝ) / 2 := by
  have hsum : |starResidual (n := n) r θ i| ≤
      ∑ j ∈ Icc 1 r, |θ j| * |spikeStarVec (n := n) j i| := by
    simp only [starResidual]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
  have hhalf :
      ∑ j ∈ Icc 1 r, |θ j| * |spikeStarVec (n := n) j i| ≤
        (1 / 2 : ℝ) * ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i| := by
    have h :
        ∑ j ∈ Icc 1 r, |θ j| * |spikeStarVec (n := n) j i| ≤
          ∑ j ∈ Icc 1 r, (1 / 2 : ℝ) * |spikeStarVec (n := n) j i| :=
      sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hθ j hj) (abs_nonneg _)
    exact h.trans (le_of_eq (mul_sum (Icc 1 r)
      (fun j => |spikeStarVec (n := n) j i|) (1 / 2 : ℝ)).symm)
  have hw := starAbsSum_le_starAlpha (n := n) (r := r) (i := i) hr hrn
  have : (1 / 2 : ℝ) * ∑ j ∈ Icc 1 r, |spikeStarVec (n := n) j i| ≤
      (starAlpha n r : ℝ) / 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) := by positivity
    nlinarith
  linarith

/-- Spike `D`-norm of a star Babai combination is `≤ (α + t)/2`. -/
theorem star_babai_d_le {n r : ℕ} {t a : ℝ} {θ : ℕ → ℝ} {v : Fin n → ℝ}
    (h0 : 0 < n) (hr : 0 < r) (hrn : r + 1 < n)
    (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = t)
    (ht : 0 ≤ t) (ha : |a| ≤ (1 : ℝ) / 2)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ i : Fin n,
      |(a • spikePiE0 t) i + starResidual (n := n) r θ i + c * v i| ≤
        ((starAlpha n r : ℝ) + t) / 2 := by
  let e : Fin n → ℝ := a • spikePiE0 t + starResidual (n := n) r θ
  let e' : Fin n → ℝ := starResidual (n := n) r θ
  have he0 : e' ⟨0, h0⟩ = 0 := starResidual_fast (n := n) (r := r) θ rfl
  have he : e = a • spikePiE0 t + e' := rfl
  have hshift :=
    spike_shift_of_H0 (t := t) (a := a) (e := e) (e' := e') (v := v)
      h0 hv0 hvt he0 he
  refine ⟨-e ⟨0, h0⟩, fun i => ?_⟩
  have hei : e i = (a • spikePiE0 t) i + starResidual (n := n) r θ i := by
    simp [e, Pi.add_apply]
  rw [← hei]
  have hα : 0 ≤ (starAlpha n r : ℝ) := by exact_mod_cast starAlpha_nonneg hr hrn
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    rw [hi', hshift.1]
    linarith
  · rw [hshift.2 i hi]
    have habs := starResidual_abs_le (n := n) (r := r) (θ := θ) (i := i) hr hrn hθ
    have htri : |e' i - a * t| ≤ |e' i| + |a| * t := by
      calc |e' i - a * t|
          ≤ |e' i| + |a * t| := abs_sub _ _
        _ = |e' i| + |a| * |t| := by rw [abs_mul]
        _ = |e' i| + |a| * t := by rw [abs_of_nonneg ht]
    have : |e' i| + |a| * t ≤ (starAlpha n r : ℝ) / 2 + (1 / 2 : ℝ) * t := by
      nlinarith
    have : (starAlpha n r : ℝ) / 2 + (1 / 2 : ℝ) * t =
        ((starAlpha n r : ℝ) + t) / 2 := by ring
    linarith

theorem rhoTriangleSqLe_coe {n r : ℕ} {t : ℚ} (h : rhoTriangleSqLe n r t) :
    ((starAlpha n r : ℝ) + (t : ℝ)) ^ 2 ≤
      (9 / 16 : ℝ) * ((spikeT0Q n t : ℝ) + (starTsum n r : ℝ)) := by
  simpa using (mod_cast h : ((starAlpha n r + t : ℚ) : ℝ) ^ 2 ≤
    ((9 / 16 : ℚ) * (spikeT0Q n t + starTsum n r) : ℝ))

/-- Certified `D² ≤ (9/64)(t₀ + Σ t_j)`, i.e. `ρ ≤ 3/4` against the star energy. -/
theorem star_babai_d_sq_le {n r : ℕ} {t : ℚ} {a : ℝ} {θ : ℕ → ℝ} {v : Fin n → ℝ}
    (h0 : 0 < n) (hr : 0 < r) (hrn : r + 1 < n)
    (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = (t : ℝ))
    (ht : 0 ≤ t) (ha : |a| ≤ (1 : ℝ) / 2)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2)
    (hρ : rhoTriangleSqLe n r t) :
    ∃ c : ℝ, ∀ i : Fin n,
      |(a • spikePiE0 (t : ℝ)) i + starResidual (n := n) r θ i + c * v i| ^ 2 ≤
        (9 / 64 : ℝ) * ((spikeT0Q n t : ℝ) + (starTsum n r : ℝ)) := by
  let e : Fin n → ℝ := a • spikePiE0 (t : ℝ) + starResidual (n := n) r θ
  have htR : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  obtain ⟨c, hc⟩ :=
    star_babai_d_le (n := n) (r := r) (t := (t : ℝ)) (a := a) (θ := θ) (v := v)
      h0 hr hrn hv0 hvt htR ha hθ
  refine ⟨c, fun i => ?_⟩
  have hei : e i = (a • spikePiE0 (t : ℝ)) i + starResidual (n := n) r θ i := by
    simp [e, Pi.add_apply]
  rw [← hei]
  have hD := hc i
  have hαt : 0 ≤ (starAlpha n r : ℝ) + (t : ℝ) := by
    have hα : 0 ≤ (starAlpha n r : ℝ) := by exact_mod_cast starAlpha_nonneg hr hrn
    linarith
  have hnn : 0 ≤ ((starAlpha n r : ℝ) + (t : ℝ)) / 2 := by linarith
  have hsq : |e i + c * v i| ^ 2 ≤ (((starAlpha n r : ℝ) + (t : ℝ)) / 2) ^ 2 := by
    rw [sq_le_sq, abs_abs, abs_of_nonneg hnn]
    exact hD
  have htri := rhoTriangleSqLe_coe hρ
  have hdiv : (((starAlpha n r : ℝ) + (t : ℝ)) / 2) ^ 2 =
      ((starAlpha n r : ℝ) + (t : ℝ)) ^ 2 / 4 := by ring
  have hnum : 0 ≤ (4 : ℝ) := by positivity
  have : ((starAlpha n r : ℝ) + (t : ℝ)) ^ 2 / 4 ≤
      ((9 / 16 : ℝ) * ((spikeT0Q n t : ℝ) + (starTsum n r : ℝ))) / 4 := by
    exact div_le_div_of_nonneg_right htri hnum
  have h64 : ((9 / 16 : ℝ) * ((spikeT0Q n t : ℝ) + (starTsum n r : ℝ))) / 4 =
      (9 / 64 : ℝ) * ((spikeT0Q n t : ℝ) + (starTsum n r : ℝ)) := by ring
  nlinarith

theorem mem_rhoTrianglePairs {n r : ℕ}
    (hn1 : 12 ≤ n) (hn2 : n ≤ 16) (hr1 : 3 ≤ r) (hr2 : r ≤ n - 2) :
    (n, r) ∈ rhoTrianglePairs := by
  unfold rhoTrianglePairs
  rw [List.mem_flatMap]
  refine ⟨n, ?_, ?_⟩
  · rw [List.mem_range'_1]
    omega
  · rw [List.mem_map]
    refine ⟨r, ?_, rfl⟩
    rw [List.mem_range'_1]
    omega

theorem rhoTriangleSqLe_k13_to_17 {n r : ℕ}
    (hn1 : 12 ≤ n) (hn2 : n ≤ 16) (hr1 : 3 ≤ r) (hr2 : r ≤ n - 2) :
    rhoTriangleSqLe n r (spikeTRatio n) := by
  have hmem := mem_rhoTrianglePairs hn1 hn2 hr1 hr2
  have hok : rhoTriangleOk n r = true := by
    have hall := List.all_eq_true.mp rhoTriangleOk_k13_to_17
    exact hall (n, r) hmem
  exact rhoTriangleSqLe_of_ok hok

theorem spikeTRatio_nonneg (n : ℕ) : 0 ≤ spikeTRatio n := by
  simp [spikeTRatio]
  positivity

/-- On the Allikvere spike `t = 11/(10n)`, every star-flag Babai combination of
prefix length `r ≥ 3` at Lean `k = 13..17` has `D² ≤ (9/64)(t₀ + Σ t_j)`. -/
theorem star_babai_rho_sq_le_k13_to_17 {n r : ℕ} {a : ℝ} {θ : ℕ → ℝ} {v : Fin n → ℝ}
    (h0 : 0 < n) (hn1 : 12 ≤ n) (hn2 : n ≤ 16) (hr1 : 3 ≤ r) (hr2 : r ≤ n - 2)
    (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = (spikeTRatio n : ℝ))
    (ha : |a| ≤ (1 : ℝ) / 2)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ i : Fin n,
      |(a • spikePiE0 (spikeTRatio n : ℝ)) i +
          starResidual (n := n) r θ i + c * v i| ^ 2 ≤
        (9 / 64 : ℝ) * ((spikeT0Q n (spikeTRatio n) : ℝ) + (starTsum n r : ℝ)) := by
  have hr : 0 < r := by omega
  have hrn : r + 1 < n := by omega
  exact star_babai_d_sq_le (n := n) (r := r) (t := spikeTRatio n) (a := a)
    (θ := θ) (v := v) h0 hr hrn hv0 hvt (spikeTRatio_nonneg n) ha hθ
    (rhoTriangleSqLe_k13_to_17 hn1 hn2 hr1 hr2)

end LonelyRunner
