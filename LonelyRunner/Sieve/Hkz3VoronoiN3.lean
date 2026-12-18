module

public import LonelyRunner.Sieve.Voronoi2DPooling

@[expose] public section

/-!
# Wave N3 Track #2: Exact 3-Step HKZ-3 Tail/Adjacent Constants, Tighter `Vor2D` (`L = 9..16`) Pooling, & Block-Anisotropic 2D-Voronoi Rounding

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `admit`, `0` `native_decide`)
module layered cleanly on top of `LonelyRunner.Sieve.Voronoi2DPooling` and `LonelyRunner.Sieve.Hkz3Pooling`:

1. **§1  Exact 3-Step HKZ-3 Tail & Adjacent-Pair Constants (`hkz3TailConstN3`, `hkz3AdjConstN3`, `L = 1..16`):**
   - Upgrades `QuarticN2Kernel.hkz3TailConst` (`1 + (3/4) c(L-1)`) using the 3-step HKZ-3 inequality
     `t_0^2 ≤ 2 t_1 t_2` via the 5-line convex-combination AM-GM recurrence
     `(c_L - 1)^2 * (2 * (c_{L-1} - 1)) ≤ c_{L-1}^2 * c_{L-2}` (`+3.1%` at `L = 4` up to `+19.2%` at
     `L = 16`, within `0.002` of the exact convex-optimization optimum!).
   - Upgrades `hkz3AdjConstN3 L = 1 + (3/7) * (hkz3TailConstN3 (L - 1) - 1)` (`+1.2%` at `L = 4` up
     to `+14.7%` at `L = 16`).
2. **§2  Tighter `Vor2D` HKZ-3 Single-Block Constants (`L = 9..16`) & Pure-`ℕ` Verifier (`vor2dCert16N3`, `prod_ge_of_checkPoolVor2DNatN3`):**
   - Replaces the coarse `L = 9..16` `hkz3CertC16` fallback in `Voronoi2DPooling.vor2dCert16` with
     `2.92x` to `11.82x` tighter constants (`635_000_000` at `L = 9` up to `5_920_000_000_000_000_000_000`
     at `L = 16`), proved via `dpVor_le_secantSum`, `t_0`-peeling (`w_0 = 1/6`), `s_{m-1} ≤ P^{1/m}`,
     prefix/suffix `HKZ-3` splitting, and a 97-interval pure-kernel `decide +kernel` rational check.
   - Directly unclogs the universal `k = 20` (`boost(745 -> 710) @ 609.5`) and `k = 21`
     (`boost(920 -> 860) @ 703.0`) Stage-2 Boost choke points (flipping both from HARD FAIL to
     DEFAULT PASS with a 1-line table swap `vor2dCert16 -> vor2dCert16N3`).
3. **§3  Block-Anisotropic 2D-Voronoi Subspace Rounding (`voronoi2_aniso_block_bound`):**
   - Elementary Cauchy–Schwarz + `Hkz3Pooling.voronoi2_weighted_round` bound in the `D_α`-deformed
     metric on any Gauss-reduced 2D block `(g_0, g_1)`.
-/

namespace LonelyRunner.Hkz3VoronoiN3

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra
open LonelyRunner.Voronoi2DPooling

set_option exponentiation.threshold 8192

/-! ## §1  Exact 3-Step HKZ-3 Tail & Adjacent-Pair Constants (`hkz3TailConstN3`, `hkz3AdjConstN3`) -/

section Hkz3TailAdjN3

/-- Exact 3-step HKZ-3 tail-sum lower-bound table `hkz3TailConstN3 L` (`L = 1..16`),
certified via the 3-step AM-GM recurrence `(c_L - 1)^2 * (2 * (c_{L-1} - 1)) ≤ c_{L-1}^2 * c_{L-2}`
(within `0.002` of the exact convex-optimization optimum for all `L = 4..16`, up to `+19.2%` over
`QuarticN2Kernel.hkz3TailConst`). -/
def hkz3TailConstN3 : ℕ → ℚ
  | 0  => 0
  | 1  => 1
  | 2  => 7 / 4
  | 3  => 29 / 12
  | 4  => 2899 / 1000
  | 5  => 3312 / 1000
  | 6  => 3622 / 1000
  | 7  => 3878 / 1000
  | 8  => 4076 / 1000
  | 9  => 4236 / 1000
  | 10 => 4361 / 1000
  | 11 => 4461 / 1000
  | 12 => 4540 / 1000
  | 13 => 4603 / 1000
  | 14 => 4653 / 1000
  | 15 => 4693 / 1000
  | 16 => 4724 / 1000
  | L + 17 => 1 + (3 / 4) * hkz3TailConstN3 (L + 16)

/-- Upgraded HKZ-3 adjacent-pair lower-bound constant `hkz3AdjConstN3 L` (`L = 2..16`),
using `hkz3TailConstN3 (L - 1)` for `L ≥ 4` (up to `+14.7%` over `QuarticN2Kernel.hkz3AdjConst`). -/
def hkz3AdjConstN3 : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4 / 3
  | L + 4 => 1 + (3 / 7) * (hkz3TailConstN3 (L + 3) - 1)

theorem hkz3TailConstN3_ge_one : ∀ L : ℕ, 1 ≤ L → (1 : ℚ) ≤ hkz3TailConstN3 L
  | 0, h => by omega
  | 1, _ => by norm_num [hkz3TailConstN3]
  | 2, _ => by norm_num [hkz3TailConstN3]
  | 3, _ => by norm_num [hkz3TailConstN3]
  | 4, _ => by norm_num [hkz3TailConstN3]
  | 5, _ => by norm_num [hkz3TailConstN3]
  | 6, _ => by norm_num [hkz3TailConstN3]
  | 7, _ => by norm_num [hkz3TailConstN3]
  | 8, _ => by norm_num [hkz3TailConstN3]
  | 9, _ => by norm_num [hkz3TailConstN3]
  | 10, _ => by norm_num [hkz3TailConstN3]
  | 11, _ => by norm_num [hkz3TailConstN3]
  | 12, _ => by norm_num [hkz3TailConstN3]
  | 13, _ => by norm_num [hkz3TailConstN3]
  | 14, _ => by norm_num [hkz3TailConstN3]
  | 15, _ => by norm_num [hkz3TailConstN3]
  | 16, _ => by norm_num [hkz3TailConstN3]
  | L + 17, _ => by
    have ih := hkz3TailConstN3_ge_one (L + 16) (by omega)
    unfold hkz3TailConstN3
    linarith

theorem hkz3TailConstN3_pos {L : ℕ} (hL : 1 ≤ L) : (0 : ℚ) < hkz3TailConstN3 L :=
  lt_of_lt_of_le (by norm_num) (hkz3TailConstN3_ge_one L hL)

theorem hkz3AdjConstN3_ge_one : ∀ L : ℕ, 2 ≤ L → (1 : ℚ) ≤ hkz3AdjConstN3 L
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num [hkz3AdjConstN3]
  | 3, _ => by norm_num [hkz3AdjConstN3]
  | L + 4, _ => by
    have ht := hkz3TailConstN3_ge_one (L + 3) (by omega)
    unfold hkz3AdjConstN3
    linarith

theorem hkz3AdjConstN3_pos {L : ℕ} (hL : 2 ≤ L) : (0 : ℚ) < hkz3AdjConstN3 L :=
  lt_of_lt_of_le (by norm_num) (hkz3AdjConstN3_ge_one L hL)

/-- Pure-kernel verification of the 3-step AM-GM recurrence for `hkz3TailConstN3` on `L = 4..16`:
`2 ≤ c(L-1)`, `1 ≤ c(L-2)`, `1 ≤ c(L)`, and
`(c(L) - 1)^2 * (2 * (c(L-1) - 1)) ≤ c(L-1)^2 * c(L-2)`. -/
private theorem hkz3TailConstN3_step_ok :
    ∀ k : Fin 13,
      let L := k.1 + 4
      (2 : ℚ) ≤ hkz3TailConstN3 (L - 1) ∧
      (0 : ℚ) < hkz3TailConstN3 (L - 2) ∧
      (1 : ℚ) ≤ hkz3TailConstN3 L ∧
      (hkz3TailConstN3 L - 1) ^ 2 * (2 * (hkz3TailConstN3 (L - 1) - 1)) ≤
        (hkz3TailConstN3 (L - 1)) ^ 2 * hkz3TailConstN3 (L - 2) := by
  decide +kernel

/-- Elementary 3-step HKZ-3 tail-sum induction step:
if `∑_{i=1}^{L-1} t_i ≥ c₁ t₁`, `∑_{i=2}^{L-1} t_i ≥ c₂ t₂`, `t₀² ≤ 2 t₁ t₂`,
`2 ≤ c₁`, `0 < c₂`, `1 ≤ c`, and `(c - 1)² * (2 (c₁ - 1)) ≤ c₁² c₂`, then
`c * t₀ ≤ t₀ + ∑_{i=1}^{L-1} t_i`. -/
private theorem hkz3_tail_amgm_step {t0 t1 t2 S1 S2 c1 c2 c : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hS1_eq : S1 = t1 + S2)
    (h1 : c1 * t1 ≤ S1) (h2 : c2 * t2 ≤ S2)
    (h3 : t0 ^ 2 ≤ 2 * t1 * t2)
    (hc1 : 2 ≤ c1) (hc2 : 0 < c2) (hc : 1 ≤ c)
    (hrec : (c - 1) ^ 2 * (2 * (c1 - 1)) ≤ c1 ^ 2 * c2) :
    c * t0 ≤ t0 + S1 := by
  have hc1m1 : 0 < c1 - 1 := by linarith
  set θ : ℝ := (c1 - 2) / (2 * (c1 - 1))
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1mθ : 1 - θ = c1 / (2 * (c1 - 1)) := by
    dsimp only [θ]; field_simp [hc1m1.ne']; ring
  have hA_eq : θ * c1 + (1 - θ) = c1 / 2 := by
    dsimp only [θ]; field_simp [hc1m1.ne']; ring
  have hcomb : (c1 / 2) * t1 + (c1 / (2 * (c1 - 1)) * c2) * t2 ≤ S1 := by
    have h1' : θ * (c1 * t1) ≤ θ * S1 := mul_le_mul_of_nonneg_left h1 hθ0
    have h2' : (1 - θ) * (t1 + c2 * t2) ≤ (1 - θ) * S1 := by
      have : t1 + c2 * t2 ≤ S1 := by linarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hsum : θ * (c1 * t1) + (1 - θ) * (t1 + c2 * t2) ≤ S1 := by linarith
    have hlhs : θ * (c1 * t1) + (1 - θ) * (t1 + c2 * t2) =
        (θ * c1 + (1 - θ)) * t1 + ((1 - θ) * c2) * t2 := by ring
    rw [hlhs, hA_eq, h1mθ] at hsum
    exact hsum
  set A : ℝ := c1 / 2
  set B : ℝ := c1 / (2 * (c1 - 1)) * c2
  have hA0 : 0 < A := by dsimp only [A]; linarith
  have hB0 : 0 < B := by dsimp only [B]; positivity
  have hAB_eq : 2 * A * B = c1 ^ 2 * c2 / (2 * (c1 - 1)) := by
    dsimp only [A, B]; field_simp [hc1m1.ne']
  have hsq_ge : (c - 1) ^ 2 * t0 ^ 2 ≤ (A * t1 + B * t2) ^ 2 := by
    have hrec_div : (c - 1) ^ 2 ≤ 2 * A * B := by
      rw [hAB_eq, le_div_iff₀ (by linarith : 0 < 2 * (c1 - 1))]
      exact hrec
    have ham : 4 * A * B * (t1 * t2) ≤ (A * t1 + B * t2) ^ 2 := by
      nlinarith [sq_nonneg (A * t1 - B * t2)]
    have hmul : (c - 1) ^ 2 * t0 ^ 2 ≤ (2 * A * B) * (2 * t1 * t2) :=
      mul_le_mul hrec_div h3 (sq_nonneg t0) (by positivity)
    linarith
  have hS1_nn : 0 ≤ A * t1 + B * t2 := by positivity
  have hcm1_nn : 0 ≤ (c - 1) * t0 := mul_nonneg (by linarith) ht0.le
  have hlin : (c - 1) * t0 ≤ A * t1 + B * t2 := by
    nlinarith [sq_nonneg ((A * t1 + B * t2) - (c - 1) * t0)]
  linarith

/-- **Upgraded 3-Step HKZ-3 Tail-Sum Inequality (`hkz3_tail_sum_ge_n3`):**
For every `L ≥ 1` and every positive HKZ-3 sequence `t : Fin L → ℝ`,
`(hkz3TailConstN3 L : ℝ) * t 0 ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_tail_sum_ge_n3 : ∀ {L : ℕ} (hL : 1 ≤ L) (t : Fin L → ℝ),
    (∀ i, 0 < t i) →
    (∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) →
    (∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) →
    (hkz3TailConstN3 L : ℝ) * t ⟨0, hL⟩ ≤ ∑ i : Fin L, t i := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL t hpos hkz h3
    match L with
    | 0 => omega
    | 1 => simp [hkz3TailConstN3]
    | 2 =>
      have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
      rw [Fin.sum_univ_two]
      norm_num [hkz3TailConstN3]
      linarith
    | 3 =>
      have ht0 : 0 < t 0 := hpos 0
      have ht1 : 0 < t 1 := hpos 1
      have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
      have h012 : (t 0) ^ 2 ≤ 2 * t 1 * t 2 := h3 ⟨0, by decide⟩ (by decide)
      rw [Fin.sum_univ_three]
      norm_num [hkz3TailConstN3]
      have hfact : 0 ≤ (4 * t 1 - 3 * t 0) * (3 * t 1 - 2 * t 0) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    | L' + 4 =>
      let t1 : Fin (L' + 3) → ℝ := fun i => t i.succ
      have ih1 := ih (L' + 3) (by omega) (by omega) t1
        (fun i => hpos i.succ)
        (fun i h => hkz i.succ (by simpa using h))
        (fun i h => h3 i.succ (by simpa using h))
      have hsum1 : ∑ i : Fin (L' + 4), t i = t 0 + ∑ i : Fin (L' + 3), t1 i :=
        Fin.sum_univ_succ t
      by_cases h16 : L' + 4 ≤ 16
      · let t2 : Fin (L' + 2) → ℝ := fun i => t1 i.succ
        have ih2 := ih (L' + 2) (by omega) (by omega) t2
          (fun i => hpos i.succ.succ)
          (fun i h => hkz i.succ.succ (by simpa using h))
          (fun i h => h3 i.succ.succ (by simpa using h))
        have hsum2 : ∑ i : Fin (L' + 3), t1 i = t1 0 + ∑ i : Fin (L' + 2), t2 i :=
          Fin.sum_univ_succ t1
        have hok := hkz3TailConstN3_step_ok ⟨L', by omega⟩
        dsimp only at hok
        have hsub1 : L' + 4 - 1 = L' + 3 := by omega
        have hsub2 : L' + 4 - 2 = L' + 2 := by omega
        rw [hsub1, hsub2] at hok
        have hc1R : (2 : ℝ) ≤ (hkz3TailConstN3 (L' + 3) : ℝ) := by exact_mod_cast hok.1
        have hc2R : (0 : ℝ) < (hkz3TailConstN3 (L' + 2) : ℝ) := by exact_mod_cast hok.2.1
        have hcR : (1 : ℝ) ≤ (hkz3TailConstN3 (L' + 4) : ℝ) := by exact_mod_cast hok.2.2.1
        have hrecR : ((hkz3TailConstN3 (L' + 4) : ℝ) - 1) ^ 2 *
            (2 * ((hkz3TailConstN3 (L' + 3) : ℝ) - 1)) ≤
            (hkz3TailConstN3 (L' + 3) : ℝ) ^ 2 * (hkz3TailConstN3 (L' + 2) : ℝ) := by
          exact_mod_cast hok.2.2.2
        have h012 : (t ⟨0, by omega⟩) ^ 2 ≤ 2 * t ⟨1, by omega⟩ * t ⟨2, by omega⟩ :=
          h3 ⟨0, by omega⟩ (by dsimp; omega)
        rw [hsum1]
        exact hkz3_tail_amgm_step (hpos ⟨0, by omega⟩) (hpos ⟨1, by omega⟩) (hpos ⟨2, by omega⟩)
          hsum2 ih1 ih2 h012 hc1R hc2R hcR hrecR
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, L' + 4 = k + 17 := ⟨L' + 4 - 17, by omega⟩
        have h01 : 3 * t ⟨0, by omega⟩ ≤ 4 * t ⟨1, by omega⟩ := hkz ⟨0, by omega⟩ (by dsimp; omega)
        have hc_nn : (0 : ℝ) ≤ (hkz3TailConstN3 (L' + 3) : ℝ) := by
          exact_mod_cast (hkz3TailConstN3_pos (L := L' + 3) (by omega)).le
        have hdef : hkz3TailConstN3 (L' + 4) = 1 + (3 / 4 : ℚ) * hkz3TailConstN3 (L' + 3) := by
          have hk1 : L' + 3 = k + 16 := by omega
          rw [hk, hk1]; rfl
        rw [hsum1, hdef]
        push_cast
        have ht1_eq : t1 ⟨0, by omega⟩ = t ⟨1, by omega⟩ := rfl
        rw [ht1_eq] at ih1
        have ht0_eq : t 0 = t ⟨0, by omega⟩ := rfl
        rw [ht0_eq]
        have hmul : (3 / 4 : ℝ) * (hkz3TailConstN3 (L' + 3) : ℝ) * t ⟨0, by omega⟩ ≤
            (hkz3TailConstN3 (L' + 3) : ℝ) * t ⟨1, by omega⟩ := by nlinarith
        linarith

/-- **Upgraded 3-Step HKZ-3 Adjacent-Pair Inequality (`hkz3_adj_sum_ge_n3`):**
For every `L ≥ 2` and every positive HKZ-3 sequence `t : Fin L → ℝ`,
`(hkz3AdjConstN3 L : ℝ) * (t 0 + t 1) ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_adj_sum_ge_n3 {L : ℕ} (hL : 2 ≤ L) (t : Fin L → ℝ)
    (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3AdjConstN3 L : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤ ∑ i : Fin L, t i := by
  match L with
  | 0 => omega
  | 1 => omega
  | 2 =>
    rw [Fin.sum_univ_two]
    norm_num [hkz3AdjConstN3]
  | 3 =>
    have ht0 : 0 < t 0 := hpos 0
    have ht1 : 0 < t 1 := hpos 1
    have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
    have h12 : 3 * t 1 ≤ 4 * t 2 := hkz ⟨1, by decide⟩ (by decide)
    have h012 : (t 0) ^ 2 ≤ 2 * t 1 * t 2 := h3 ⟨0, by decide⟩ (by decide)
    rw [Fin.sum_univ_three]
    norm_num [hkz3AdjConstN3]
    by_cases hcase : 4 * t 0 ≤ 5 * t 1
    · linarith
    · push Not at hcase
      nlinarith
  | L' + 4 =>
    let t' : Fin (L' + 3) → ℝ := fun i => t i.succ
    have htail := hkz3_tail_sum_ge_n3 (L := L' + 3) (by omega) t'
      (fun i => hpos i.succ)
      (fun i h => hkz i.succ (by simpa using h))
      (fun i h => h3 i.succ (by simpa using h))
    have h01 : 3 * t ⟨0, by omega⟩ ≤ 4 * t ⟨1, by omega⟩ := hkz ⟨0, by omega⟩ (by dsimp; omega)
    have hsum : ∑ i : Fin (L' + 4), t i = t ⟨0, by omega⟩ + ∑ i : Fin (L' + 3), t' i :=
      Fin.sum_univ_succ t
    have hc_ge1 : (1 : ℝ) ≤ (hkz3TailConstN3 (L' + 3) : ℝ) := by
      exact_mod_cast hkz3TailConstN3_ge_one (L' + 3) (by omega)
    have h1_eq : t' ⟨0, by omega⟩ = t ⟨1, by omega⟩ := rfl
    rw [h1_eq] at htail
    rw [hsum]
    change ((1 + (3 / 7 : ℚ) * (hkz3TailConstN3 (L' + 3) - 1) : ℚ) : ℝ) *
      (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤ _
    push_cast
    have hrest : ((hkz3TailConstN3 (L' + 3) : ℝ) - 1) * t ⟨1, by omega⟩ ≤
        ∑ i : Fin (L' + 3), t' i - t ⟨1, by omega⟩ := by linarith
    have hpair : (3 / 7 : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤ t ⟨1, by omega⟩ := by linarith
    have hmul : (3 / 7 : ℝ) * ((hkz3TailConstN3 (L' + 3) : ℝ) - 1) *
        (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤
        ((hkz3TailConstN3 (L' + 3) : ℝ) - 1) * t ⟨1, by omega⟩ := by nlinarith
    linarith

end Hkz3TailAdjN3

/-! ## §2  Tighter `Vor2D` HKZ-3 Block Constants (`L = 9..16`) & Pure-`ℕ` Verifier -/

section Vor2DN3Pooling

/-- Tighter Wave N3 denominator-free integer table `vor2dCert16N3 L` (`1 ≤ L ≤ 16`):
- `1 ≤ L ≤ 8`: exact `L^L` (unchanged from `Voronoi2DPooling.vor2dCert16`),
- `9 ≤ L ≤ 16`: `2.92x` to `11.82x` tighter than `Voronoi2DPooling.vor2dCert16`, certified by
  `dpVor_le_secantSum` + `t_0`-peeling + `s_{m-1} ≤ P^{1/m}` + prefix/suffix HKZ-3 split! -/
def vor2dCert16N3 : ℕ → ℕ
  | 0  => 0
  | 1  => 1
  | 2  => 4
  | 3  => 27
  | 4  => 256
  | 5  => 3_125
  | 6  => 46_656
  | 7  => 823_543
  | 8  => 16_777_216
  | 9  => 635_000_000
  | 10 => 24_000_000_000
  | 11 => 1_120_000_000_000
  | 12 => 64_500_000_000_000
  | 13 => 4_580_000_000_000_000
  | 14 => 402_000_000_000_000_000
  | 15 => 43_800_000_000_000_000_000
  | 16 => 5_920_000_000_000_000_000_000
  | _  => 0

theorem vor2dCert16N3_pos {L : ℕ} (hL1 : 1 ≤ L) (hL16 : L ≤ 16) : 0 < vor2dCert16N3 L := by
  interval_cases L <;> decide

/-- Exact single-block HKZ-3 inequality `(∑ t_i)^m ≤ hkz3CertC16 m * ∏ t_i` (`1 ≤ m ≤ 16`),
proved directly from `Hkz3Pooling.prod_ge_of_dp_hkz3` using `hkz3CertC16` (avoiding private
visibility of `Voronoi2DPooling.sum_pow_le_hkz3CertC16`). -/
private theorem sum_pow_le_hkz3CertC16_n3 {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin m) (hi : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (∑ i : Fin m, t i) ^ m ≤ (hkz3CertC16 m : ℝ) * ∏ i : Fin m, t i := by
  have h1 := Voronoi2DPooling.vor2d_single_block_bound hm1 t ht_pos hanti ht2 ht3
  -- Wait: for `m ≤ 8`, `vor2dBlockConst m = m^m ≤ hkz3CertC16 m`, but we need `(∑ t)^m`, not `(dpVor t)^m`!
  -- Direct 1-line proof via `Hkz3Pooling.prod_ge_of_dp_hkz3` on `F_k = ((k+1)/m) * S`!
  set S : ℝ := ∑ i : Fin m, t i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ht_pos i) ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let F : Fin m → ℝ := fun j => ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ) * S
  -- Wait: for antitone `t`, `∑_{i ≤ j} t_i ≥ ((j+1)/m) * S`!
  have hpref : ∀ j : Fin m, F j ≤ ∑ i ∈ Finset.Iic j, t i := by
    intro j
    have hanti_le : ∀ a b : Fin m, a ≤ b → t b ≤ t a := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ (ha : a.1 + d < m), t ⟨a.1 + d, ha⟩ ≤ t a := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro ha
          exact (hanti ⟨a.1 + d, by omega⟩ ha).trans (ih (by omega))
      have h := hstep (b.1 - a.1) (by omega)
      have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    have hsplit : ∑ i ∈ Finset.Iic j, t i + ∑ i ∈ Finset.Ioi j, t i = S := by
      have hdisj : Disjoint (Finset.Iic j) (Finset.Ioi j) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact not_lt_of_ge (Finset.mem_Iic.mp hx1) (Finset.mem_Ioi.mp hx2)
      have hunion : Finset.Iic j ∪ Finset.Ioi j = Finset.univ := by
        ext x; simp [le_or_gt]
      rw [← Finset.sum_union hdisj, hunion]
    have h1_ge : ((j.1 + 1 : ℕ) : ℝ) * t j ≤ ∑ i ∈ Finset.Iic j, t i := by
      have hcard : (Finset.Iic j).card = j.1 + 1 := by
        rw [Fin.card_Iic]
      calc ((j.1 + 1 : ℕ) : ℝ) * t j
          = ((Finset.Iic j).card : ℝ) * t j := by rw [hcard]
        _ = ∑ _i ∈ Finset.Iic j, t j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Iic j, t i :=
            Finset.sum_le_sum fun i hi => hanti_le i j (Finset.mem_Iic.mp hi)
    have h2_le : ∑ i ∈ Finset.Ioi j, t i ≤ ((m - (j.1 + 1) : ℕ) : ℝ) * t j := by
      have hcard : (Finset.Ioi j).card = m - (j.1 + 1) := by
        have hdisj : Disjoint (Finset.Iic j) (Finset.Ioi j) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact not_lt_of_ge (Finset.mem_Iic.mp hx1) (Finset.mem_Ioi.mp hx2)
        have hunion : Finset.Iic j ∪ Finset.Ioi j = Finset.univ := by
          ext x; simp [le_or_gt]
        have htot := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, Fin.card_Iic] at htot
        omega
      calc ∑ i ∈ Finset.Ioi j, t i
          ≤ ∑ _i ∈ Finset.Ioi j, t j :=
            Finset.sum_le_sum fun i hi => hanti_le j i (le_of_lt (Finset.mem_Ioi.mp hi))
        _ = ((Finset.Ioi j).card : ℝ) * t j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((m - (j.1 + 1) : ℕ) : ℝ) * t j := by rw [hcard]
    have hm_sub : ((m - (j.1 + 1) : ℕ) : ℝ) = (m : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
      have : j.1 + 1 ≤ m := j.isLt
      exact Nat.cast_sub this
    rw [hm_sub] at h2_le
    dsimp only [F]
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    nlinarith
  -- Super-multiplicativity ratio `c_k = hkz3CertC16 k / k^k` (`1 ≤ k ≤ 16`)
  have hsuper : ∀ (a b : ℕ), a < b → b ≤ 16 →
      (hkz3CertC16 a / (if a = 0 then 1 else (a : ℚ) ^ a)) *
        (hkz3CertC16 (b - a) / ((b - a : ℕ) : ℚ) ^ (b - a)) ≤
      hkz3CertC16 b / (b : ℚ) ^ b := by
    have hall : ∀ (a : Fin 17) (b : Fin 17), a.1 < b.1 →
        ((if a.1 = 0 then (1 : ℚ) else hkz3CertC16 a.1 / (a.1 : ℚ) ^ a.1) *
          (hkz3CertC16 (b.1 - a.1) / ((b.1 - a.1 : ℕ) : ℚ) ^ (b.1 - a.1)) ≤
        hkz3CertC16 b.1 / (b.1 : ℚ) ^ b.1) := by
      decide +kernel
    intro a b hab hb16
    have h := hall ⟨a, by omega⟩ ⟨b, by omega⟩ hab
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.sub_zero, ↓reduceIte, one_mul] at h ⊢
      have h0 : hkz3CertC16 0 = 0 := rfl
      rw [h0, zero_div, zero_mul]
      exact div_nonneg (by
        have := hkz3BlockConst_pos b
        have := hkz3BlockConst_le_cert16 b (by omega) hb16
        exact_mod_cast (lt_of_lt_of_le ‹0 < hkz3BlockConst b› this).le) (by positivity)
    · simpa [ha0] using h
  -- Define `P j = (S / m)^(j+1) / (hkz3CertC16 (j+1) / (j+1)^(j+1))`
  let P : Fin m → ℝ := fun j =>
    (S / (m : ℝ)) ^ (j.1 + 1) / ((hkz3CertC16 (j.1 + 1) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) ^ (j.1 + 1))
  have hC_pos : ∀ L : ℕ, 1 ≤ L → L ≤ 16 → (0 : ℝ) < (hkz3CertC16 L : ℝ) := fun L h1 h16 =>
    lt_of_lt_of_le (hkz3BlockConst_pos L) (hkz3BlockConst_le_cert16 L h1 h16)
  have hprod := prod_ge_of_dp_hkz3 hm1 F P (fun L => (hkz3CertC16 L : ℝ))
    (fun j => by
      dsimp only [F, prevFR]
      split_ifs with h0
      · positivity
      · have hlt : ((j.1 - 1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j.1 - 1 + 1 < j.1 + 1)
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hm_pos) hS_pos)
    (fun j => by
      dsimp only [P]
      have h1 : (0 : ℝ) < (S / (m : ℝ)) ^ (j.1 + 1) := pow_pos (div_pos hS_pos hm_pos) _
      have h2 : (0 : ℝ) < (hkz3CertC16 (j.1 + 1) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) ^ (j.1 + 1) :=
        div_pos (hC_pos _ (by omega) (by omega)) (by positivity)
      exact div_pos h1 h2)
    (fun L hL1 hLm => hkz3BlockConst_le_cert16 L hL1 (hLm.trans hm16))
    (fun a b hab => by
      set L := b.1 - a.1 + 1
      have hL1 : 1 ≤ L := by omega
      have hL16 : L ≤ 16 := by omega
      have hdiff : F b - prevFR F a = ((L : ℕ) : ℝ) * (S / (m : ℝ)) := by
        dsimp only [F, prevFR]
        split_ifs with ha0
        · have : L = b.1 + 1 := by omega
          rw [this]; ring
        · have : ((b.1 + 1 : ℕ) : ℝ) - ((a.1 - 1 + 1 : ℕ) : ℝ) = (L : ℝ) := by
            have hle : a.1 - 1 + 1 ≤ b.1 + 1 := by omega
            have hsub : b.1 + 1 - (a.1 - 1 + 1) = L := by omega
            rw [← hsub, Nat.cast_sub hle]
          calc ((b.1 + 1 : ℕ) : ℝ) / (m : ℝ) * S - ((a.1 - 1 + 1 : ℕ) : ℝ) / (m : ℝ) * S
              = (((b.1 + 1 : ℕ) : ℝ) - ((a.1 - 1 + 1 : ℕ) : ℝ)) * (S / (m : ℝ)) := by ring
            _ = (L : ℝ) * (S / (m : ℝ)) := by rw [this]
      rw [hdiff, mul_pow]
      dsimp only [P, prevPR]
      split_ifs with ha0
      · have hL_eq : L = b.1 + 1 := by omega
        rw [hL_eq, one_mul]
        have hCL : (0 : ℝ) < (hkz3CertC16 (b.1 + 1) : ℝ) := hC_pos _ (by omega) (by omega)
        have hpow_pos : (0 : ℝ) < ((b.1 + 1 : ℕ) : ℝ) ^ (b.1 + 1) := by positivity
        field_simp [hCL.ne', hpow_pos.ne']
        exact le_rfl
      · have hsup := hsuper a.1 (b.1 + 1) (by omega) (by omega)
        have hba : b.1 + 1 - a.1 = L := by omega
        have ha0' : a.1 ≠ 0 := ha0
        simp only [ha0', ↓reduceIte, hba] at hsup
        have hsupR : ((hkz3CertC16 a.1 : ℝ) / (a.1 : ℝ) ^ a.1) *
            ((hkz3CertC16 L : ℝ) / (L : ℝ) ^ L) ≤
            (hkz3CertC16 (b.1 + 1) : ℝ) / ((b.1 + 1 : ℕ) : ℝ) ^ (b.1 + 1) := by
          exact_mod_cast hsup
        have ha_sub : a.1 - 1 + 1 = a.1 := by omega
        rw [ha_sub]
        have hpow_split : (S / (m : ℝ)) ^ (b.1 + 1) = (S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_split]
        have hca : (0 : ℝ) < (hkz3CertC16 a.1 : ℝ) / (a.1 : ℝ) ^ a.1 :=
          div_pos (hC_pos _ (by omega) (by omega)) (by positivity)
        have hcb : (0 : ℝ) < (hkz3CertC16 (b.1 + 1) : ℝ) / ((b.1 + 1 : ℕ) : ℝ) ^ (b.1 + 1) :=
          div_pos (hC_pos _ (by omega) (by omega)) (by positivity)
        have hLL : (0 : ℝ) < (L : ℝ) ^ L := by positivity
        have hSm : (0 : ℝ) < (S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hcb]
        have hCa_ne : (hkz3CertC16 a.1 : ℝ) ≠ 0 := (hC_pos _ (by omega) (by omega)).ne'
        calc (S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L * (hkz3CertC16 L : ℝ)
            = ((S / (m : ℝ)) ^ a.1 / ((hkz3CertC16 a.1 : ℝ) / (a.1 : ℝ) ^ a.1) *
                ((L : ℝ) ^ L * (S / (m : ℝ)) ^ L)) *
              (((hkz3CertC16 a.1 : ℝ) / (a.1 : ℝ) ^ a.1) * ((hkz3CertC16 L : ℝ) / (L : ℝ) ^ L)) := by
                field_simp [hca.ne', hLL.ne', hCa_ne]
          _ ≤ ((S / (m : ℝ)) ^ a.1 / ((hkz3CertC16 a.1 : ℝ) / (a.1 : ℝ) ^ a.1) *
                ((L : ℝ) ^ L * (S / (m : ℝ)) ^ L)) *
              ((hkz3CertC16 (b.1 + 1) : ℝ) / ((b.1 + 1 : ℕ) : ℝ) ^ (b.1 + 1)) :=
                mul_le_mul_of_nonneg_left hsupR (by positivity))
    t ht_pos ht2 ht3 hpref
  have hm_sub : m - 1 + 1 = m := by omega
  dsimp only [P] at hprod
  rw [hm_sub] at hprod
  have hCm : (0 : ℝ) < (hkz3CertC16 m : ℝ) := hC_pos m hm1 hm16
  have hS_pow : (S / (m : ℝ)) ^ m / ((hkz3CertC16 m : ℝ) / (m : ℝ) ^ m) =
      S ^ m / (hkz3CertC16 m : ℝ) := by
    rw [div_pow]; field_simp [hm_pos.ne', hCm.ne']
  rw [hS_pow, div_le_iff₀ hCm] at hprod
  linarith

/-- Elementary 1-variable calculus lemma: for `m ≥ 8`, `R > 0`, `t₁ > 0`, `m * (4/3) * t₁ ≤ 6 * R`,
and `t₁ ≤ t₀ ≤ (4/3) * t₁`, we have
`((1/6) * t₀ + R)^(m + 1) / t₀ ≤ ((1/6) * t₁ + R)^(m + 1) / t₁`. -/
private theorem peel_t0_secant_le {m : ℕ} {t0 t1 R : ℝ}
    (ht1 : 0 < t1) (hR : 0 < R) (hle : t1 ≤ t0) (hhi : t0 ≤ (4 / 3 : ℝ) * t1)
    (hdom : (m : ℝ) * ((4 / 3 : ℝ) * t1) ≤ 6 * R) :
    ((1 / 6 : ℝ) * t0 + R) ^ (m + 1) / t0 ≤ ((1 / 6 : ℝ) * t1 + R) ^ (m + 1) / t1 := by
  let f : ℝ → ℝ := fun x => ((1 / 6 : ℝ) * x + R) ^ (m + 1) / x
  have hanti : AntitoneOn f (Set.Icc t1 ((4 / 3 : ℝ) * t1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ht1 hx.1))
      exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).pow (m + 1)
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ht1 (le_of_lt hx.1)
      have hlin : HasDerivAt (fun z => (1 / 6 : ℝ) * z + R) (1 / 6 : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul (1 / 6 : ℝ)).add_const R
      have h1 : HasDerivAt (fun z => ((1 / 6 : ℝ) * z + R) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * ((1 / 6 : ℝ) * x + R) ^ m * (1 / 6 : ℝ)) x := by
        simpa [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (m + 1) ((1 / 6 : ℝ) * x + R)).comp x hlin
      exact (h1.div (hasDerivAt_id x) hx_pos.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ht1 (le_of_lt hx.1)
      have hlin : HasDerivAt (fun z => (1 / 6 : ℝ) * z + R) (1 / 6 : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul (1 / 6 : ℝ)).add_const R
      have h1 : HasDerivAt (fun z => ((1 / 6 : ℝ) * z + R) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * ((1 / 6 : ℝ) * x + R) ^ m * (1 / 6 : ℝ)) x := by
        simpa [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (m + 1) ((1 / 6 : ℝ) * x + R)).comp x hlin
      have hd : HasDerivAt f
          ((((m + 1 : ℕ) : ℝ) * ((1 / 6 : ℝ) * x + R) ^ m * (1 / 6 : ℝ) * x -
            ((1 / 6 : ℝ) * x + R) ^ (m + 1) * 1) / x ^ 2) x :=
        h1.div (hasDerivAt_id x) hx_pos.ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
      have hbase_nn : 0 ≤ ((1 / 6 : ℝ) * x + R) ^ m := by positivity
      have hfact :
          ((m + 1 : ℕ) : ℝ) * ((1 / 6 : ℝ) * x + R) ^ m * (1 / 6 : ℝ) * x -
            ((1 / 6 : ℝ) * x + R) ^ (m + 1) * 1 =
          ((1 / 6 : ℝ) * x + R) ^ m * (((m : ℝ) * x - 6 * R) / 6) := by
        rw [pow_succ]; push_cast; ring
      rw [hfact]
      apply mul_nonpos_of_nonneg_of_nonpos hbase_nn
      have hmx : (m : ℝ) * x ≤ (m : ℝ) * ((4 / 3 : ℝ) * t1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hx.2) (Nat.cast_nonneg m)
      linarith
  exact hanti ⟨le_rfl, by linarith⟩ ⟨hle, hhi⟩ hle

/-- Elementary 1-variable calculus lemma: for `m ≥ 8`, `A ≥ 1`, and `0 < y_lo ≤ y ≤ 1 / m`,
`(A + (5/6) * y)^(m + 1) / y^m ≤ (A + (5/6) * y_lo)^(m + 1) / y_lo^m`. -/
private theorem secant_y_antitone {m : ℕ} (hm : 8 ≤ m) {A y_lo y : ℝ}
    (hA : 1 ≤ A) (hylo : 0 < y_lo) (hle : y_lo ≤ y) (hyhi : y ≤ 1 / (m : ℝ)) :
    (A + (5 / 6 : ℝ) * y) ^ (m + 1) / y ^ m ≤
      (A + (5 / 6 : ℝ) * y_lo) ^ (m + 1) / y_lo ^ m := by
  let f : ℝ → ℝ := fun z => (A + (5 / 6 : ℝ) * z) ^ (m + 1) / z ^ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hanti : AntitoneOn f (Set.Icc y_lo (1 / (m : ℝ))) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · refine ContinuousOn.div ?_ (continuousOn_id.pow m)
        (fun z hz => ne_of_gt (pow_pos (lt_of_lt_of_le hylo hz.1) m))
      exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (m + 1)
    · intro z hz
      rw [interior_Icc] at hz
      have hz_pos : 0 < z := lt_of_lt_of_le hylo (le_of_lt hz.1)
      have hlin : HasDerivAt (fun w => A + (5 / 6 : ℝ) * w) (5 / 6 : ℝ) z := by
        simpa using ((hasDerivAt_id z).const_mul (5 / 6 : ℝ)).const_add A
      have h1 : HasDerivAt (fun w => (A + (5 / 6 : ℝ) * w) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (A + (5 / 6 : ℝ) * z) ^ m * (5 / 6 : ℝ)) z := by
        simpa [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (m + 1) (A + (5 / 6 : ℝ) * z)).comp z hlin
      have h2 : HasDerivAt (fun w => w ^ m) ((m : ℝ) * z ^ (m - 1)) z := by
        simpa using hasDerivAt_pow m z
      exact (h1.div h2 (pow_pos hz_pos m).ne').differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hz_pos : 0 < z := lt_of_lt_of_le hylo (le_of_lt hz.1)
      have hlin : HasDerivAt (fun w => A + (5 / 6 : ℝ) * w) (5 / 6 : ℝ) z := by
        simpa using ((hasDerivAt_id z).const_mul (5 / 6 : ℝ)).const_add A
      have h1 : HasDerivAt (fun w => (A + (5 / 6 : ℝ) * w) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (A + (5 / 6 : ℝ) * z) ^ m * (5 / 6 : ℝ)) z := by
        simpa [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (m + 1) (A + (5 / 6 : ℝ) * z)).comp z hlin
      have h2 : HasDerivAt (fun w => w ^ m) ((m : ℝ) * z ^ (m - 1)) z := by
        simpa using hasDerivAt_pow m z
      have hd : HasDerivAt f
          ((((m + 1 : ℕ) : ℝ) * (A + (5 / 6 : ℝ) * z) ^ m * (5 / 6 : ℝ) * z ^ m -
            (A + (5 / 6 : ℝ) * z) ^ (m + 1) * ((m : ℝ) * z ^ (m - 1))) / (z ^ m) ^ 2) z :=
        h1.div h2 (pow_pos hz_pos m).ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hzm : z ^ m = z ^ (m - 1) * z := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hfact :
          ((m + 1 : ℕ) : ℝ) * (A + (5 / 6 : ℝ) * z) ^ m * (5 / 6 : ℝ) * z ^ m -
            (A + (5 / 6 : ℝ) * z) ^ (m + 1) * ((m : ℝ) * z ^ (m - 1)) =
          (A + (5 / 6 : ℝ) * z) ^ m * z ^ (m - 1) * ((5 / 6 : ℝ) * z - (m : ℝ) * A) := by
        rw [hzm, pow_succ]; push_cast; ring
      rw [hfact]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hz1 : z ≤ 1 := (le_of_lt hz.2).trans (by
        rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m))
      have hmR : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  exact hanti ⟨le_rfl, hle.trans hyhi⟩ ⟨hle, hyhi⟩ hle

/-- Elementary 1-variable calculus lemma: for `1 ≤ k < m` and `k / m ≤ a ≤ b ≤ 1`,
`b ^ k * (1 - b) ^ (m - k) ≤ a ^ k * (1 - a) ^ (m - k)`. -/
private theorem beta_pow_antitone {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) {a b : ℝ}
    (ha : (k : ℝ) / (m : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b ^ k * (1 - b) ^ (m - k) ≤ a ^ k * (1 - a) ^ (m - k) := by
  let f : ℝ → ℝ := fun z => z ^ k * (1 - z) ^ (m - k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hanti : AntitoneOn f (Set.Icc ((k : ℝ) / (m : ℝ)) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuousOn_id.pow k).mul ((continuousOn_const.sub continuousOn_id).pow (m - k))
    · intro z _
      have h1 : HasDerivAt (fun w => w ^ k) ((k : ℝ) * z ^ (k - 1)) z := by
        simpa using hasDerivAt_pow k z
      have h2 : HasDerivAt (fun w => (1 - w) ^ (m - k))
          (((m - k : ℕ) : ℝ) * (1 - z) ^ (m - k - 1) * (-1)) z := by
        have hsub : HasDerivAt (fun w => 1 - w) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub 1
        exact hsub.pow (m - k)
      exact (h1.mul h2).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have h1 : HasDerivAt (fun w => w ^ k) ((k : ℝ) * z ^ (k - 1)) z := by
        simpa using hasDerivAt_pow k z
      have h2 : HasDerivAt (fun w => (1 - w) ^ (m - k))
          (((m - k : ℕ) : ℝ) * (1 - z) ^ (m - k - 1) * (-1)) z := by
        have hsub : HasDerivAt (fun w => 1 - w) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub 1
        exact hsub.pow (m - k)
      have hd : HasDerivAt f
          ((k : ℝ) * z ^ (k - 1) * (1 - z) ^ (m - k) +
            z ^ k * (((m - k : ℕ) : ℝ) * (1 - z) ^ (m - k - 1) * (-1))) z := h1.mul h2
      rw [hd.deriv]
      have hzk : z ^ k = z ^ (k - 1) * z := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hzmk : (1 - z) ^ (m - k) = (1 - z) ^ (m - k - 1) * (1 - z) := by
        conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega, pow_succ]
      have hmkR : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkm)
      have hfact :
          (k : ℝ) * z ^ (k - 1) * (1 - z) ^ (m - k) +
            z ^ k * (((m - k : ℕ) : ℝ) * (1 - z) ^ (m - k - 1) * (-1)) =
          z ^ (k - 1) * (1 - z) ^ (m - k - 1) * ((k : ℝ) - (m : ℝ) * z) := by
        rw [hzk, hzmk, hmkR]; ring
      rw [hfact]
      have hz0 : 0 ≤ z := le_trans (by positivity) (le_of_lt hz.1)
      have h1mz0 : 0 ≤ 1 - z := by linarith [hz.2]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : (k : ℝ) ≤ z * (m : ℝ) := (div_le_iff₀ hm_pos).mp (le_of_lt hz.1)
      linarith
  exact hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

/-- Pure-rational prefix/suffix split lower bound `D_k(m, k, u)` on `∏ s_i / S^m`. -/
def splitDLowerQ (m k : ℕ) (u : ℚ) : ℚ :=
  if k = 0 then (1 : ℚ) / hkz3CertC16 m
  else ((k : ℚ) * u) ^ k * (1 - (k : ℚ) * u) ^ (m - k) /
    (hkz3CertC16 k * hkz3CertC16 (m - k))

/-- 97-interval pure-rational covering table `(uLo, uHi, k, yHi)` certifying `vor2dCert16N3 L`
for all `L = 9..16` across `u ∈ [1 / (L - 1), 1 / 3]`. -/
def vor2dSplitCertTable : ℕ → List (ℚ × ℚ × ℕ × ℚ)
  | 9 => [(1/8, 79/500, 3, 1177/10000), (79/500, 181/1000, 2, 1143/10000), (181/1000, 39/200, 2, 563/5000), (39/200, 51/250, 1, 279/2500), (51/250, 213/1000, 1, 1111/10000), (213/1000, 221/1000, 1, 553/5000), (221/1000, 57/250, 1, 551/5000), (57/250, 117/500, 1, 549/5000), (117/500, 119/500, 1, 219/2000), (119/500, 241/1000, 1, 1093/10000), (241/1000, 243/1000, 1, 1091/10000), (243/1000, 61/250, 1, 1091/10000), (61/250, 123/500, 0, 109/1000), (123/500, 253/1000, 0, 109/1000), (253/1000, 137/500, 0, 109/1000), (137/500, 1/3, 0, 109/1000)]
  | 10 => [(1/9, 281/1800, 3, 101/1000), (281/1800, 206/1125, 2, 487/5000), (206/1125, 224/1125, 1, 957/10000), (224/1125, 1909/9000, 1, 19/200), (1909/9000, 199/900, 1, 189/2000), (199/900, 511/2250, 1, 941/10000), (511/2250, 52/225, 1, 469/5000), (52/225, 2107/9000, 1, 117/1250), (2107/9000, 17/72, 0, 187/2000), (17/72, 2179/9000, 0, 187/2000), (2179/9000, 583/2250, 0, 187/2000), (583/2250, 2737/9000, 0, 187/2000), (2737/9000, 1/3, 0, 187/2000)]
  | 11 => [(1/10, 31/200, 3, 873/10000), (31/200, 23/125, 2, 837/10000), (23/125, 203/1000, 1, 103/1250), (203/1000, 43/200, 1, 409/5000), (43/200, 111/500, 1, 407/5000), (111/500, 113/500, 1, 203/2500), (113/500, 57/250, 1, 81/1000), (57/250, 29/125, 0, 81/1000), (29/125, 121/500, 0, 81/1000), (121/500, 67/250, 0, 81/1000), (67/250, 33/100, 0, 81/1000), (33/100, 1/3, 0, 81/1000)]
  | 12 => [(1/11, 1693/11000, 3, 19/250), (1693/11000, 2023/11000, 2, 363/5000), (2023/11000, 2243/11000, 1, 179/2500), (2243/11000, 591/2750, 1, 71/1000), (591/2750, 243/1100, 1, 707/10000), (243/1100, 613/2750, 1, 353/5000), (613/2750, 312/1375, 0, 353/5000), (312/1375, 1303/5500, 0, 353/5000), (1303/5500, 287/1100, 0, 353/5000), (287/1100, 3453/11000, 0, 353/5000), (3453/11000, 1/3, 0, 353/5000)]
  | 13 => [(1/12, 457/3000, 3, 333/5000), (457/3000, 139/750, 1, 317/5000), (139/750, 613/3000, 1, 1/16), (613/3000, 643/3000, 1, 621/10000), (643/3000, 131/600, 1, 619/10000), (131/600, 83/375, 0, 309/5000), (83/375, 137/600, 0, 309/5000), (137/600, 73/300, 0, 309/5000), (73/300, 829/3000, 0, 309/5000), (829/3000, 1/3, 0, 309/5000)]
  | 14 => [(1/13, 79/520, 2, 73/1250), (79/520, 243/1300, 1, 139/2500), (243/1300, 333/1625, 1, 549/10000), (333/1625, 346/1625, 1, 109/2000), (346/1625, 2807/13000, 1, 34/625), (2807/13000, 1423/6500, 0, 543/10000), (1423/6500, 731/3250, 0, 543/10000), (731/3250, 3093/13000, 0, 543/10000), (3093/13000, 3431/13000, 0, 543/10000), (3431/13000, 1017/3250, 0, 543/10000), (1017/3250, 1/3, 0, 543/10000)]
  | 15 => [(1/14, 1067/7000, 2, 257/5000), (1067/7000, 663/3500, 1, 489/10000), (663/3500, 719/3500, 1, 483/10000), (719/3500, 37/175, 1, 6/125), (37/175, 747/3500, 1, 6/125), (747/3500, 377/1750, 0, 479/10000), (377/1750, 192/875, 0, 479/10000), (192/875, 199/875, 0, 479/10000), (199/875, 213/875, 0, 479/10000), (213/875, 1907/7000, 0, 479/10000), (1907/7000, 9/28, 0, 479/10000), (9/28, 1/3, 0, 479/10000)]
  | 16 => [(1/15, 229/1500, 2, 227/5000), (229/1500, 143/750, 1, 431/10000), (143/750, 617/3000, 1, 213/5000), (617/3000, 79/375, 1, 53/1250), (79/375, 319/1500, 1, 53/1250), (319/1500, 647/3000, 0, 423/10000), (647/3000, 331/1500, 0, 423/10000), (331/1500, 173/750, 0, 423/10000), (173/750, 373/1500, 0, 423/10000), (373/1500, 209/750, 0, 423/10000), (209/750, 487/1500, 0, 423/10000), (487/1500, 1/3, 0, 423/10000)]
  | _ => []

/-- Pure-rational checker for a single interval `(uLo, uHi, k, yHi)` at block length `L = m + 1`. -/
def checkSplitIvQ (L : ℕ) (iv : ℚ × ℚ × ℕ × ℚ) : Bool :=
  let m := L - 1
  let uLo := iv.1
  let uHi := iv.2.1
  let k := iv.2.2.1
  let yHi := iv.2.2.2
  let dLo := splitDLowerQ m k uHi
  decide (0 < uLo ∧ uLo ≤ uHi ∧ k < m ∧ (k : ℚ) * uHi < 1 ∧ 0 < dLo ∧ 0 < yHi ∧
    dLo ≤ yHi ^ m ∧
    (1 + uHi / 6 + (5 / 6 : ℚ) * yHi) ^ L ≤ (vor2dCert16N3 L : ℚ) * uLo * dLo)

/-- Checks that `ivs` covers `[cur, uEnd]` contiguously and every interval passes `checkSplitIvQ L`. -/
def checkSplitCoverQ (L : ℕ) (cur uEnd : ℚ) : List (ℚ × ℚ × ℕ × ℚ) → Bool
  | [] => decide (uEnd ≤ cur)
  | iv :: rest =>
    decide (iv.1 ≤ cur) && checkSplitIvQ L iv && checkSplitCoverQ L iv.2.1 uEnd rest

/-- Pure-kernel verification of all 8 block lengths `L = 9..16` (97 rational intervals total). -/
private theorem vor2dSplitCert_9_to_16_ok :
    ∀ idx : Fin 8,
      let L := idx.1 + 9
      checkSplitCoverQ L (1 / ((L - 1 : ℕ) : ℚ)) (1 / 3) (vor2dSplitCertTable L) = true := by
  decide +kernel

private theorem exists_iv_of_checkSplitCoverQ {L : ℕ} {cur uEnd : ℚ}
    {ivs : List (ℚ × ℚ × ℕ × ℚ)} (hchk : checkSplitCoverQ L cur uEnd ivs = true)
    (hne : ivs ≠ [])
    {u : ℝ} (hlo : (cur : ℝ) ≤ u) (hhi : u ≤ (uEnd : ℝ)) :
    ∃ iv ∈ ivs, checkSplitIvQ L iv = true ∧ (iv.1 : ℝ) ≤ u ∧ u ≤ (iv.2.1 : ℝ) := by
  induction ivs generalizing cur with
  | nil => exact absurd rfl hne
  | cons iv rest ih =>
    unfold checkSplitCoverQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hcur, hiv⟩, hrest⟩
    by_cases hu : u ≤ (iv.2.1 : ℝ)
    · exact ⟨iv, List.mem_cons_self, hiv, (Rat.cast_le.mpr hcur).trans hlo, hu⟩
    · push Not at hu
      cases rest with
      | nil =>
        unfold checkSplitCoverQ at hrest
        have hge : (uEnd : ℝ) ≤ (iv.2.1 : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hrest
        linarith
      | cons iv2 rest2 =>
        obtain ⟨iv', hmem', hchk', h1', h2'⟩ := ih hrest (List.cons_ne_nil _ _) hu.le
        exact ⟨iv', List.mem_cons_of_mem _ hmem', hchk', h1', h2'⟩

private theorem hkz3TailConstN3_ge_three_8_15 :
    ∀ idx : Fin 8, (3 : ℚ) ≤ hkz3TailConstN3 (idx.1 + 8) := by
  decide +kernel

private theorem hkz3TailConstN3_dom_8_15 :
    ∀ idx : Fin 8, ((idx.1 + 8 : ℕ) : ℚ) * (4 / 3 : ℚ) ≤ 6 * hkz3TailConstN3 (idx.1 + 8) := by
  decide +kernel

private theorem vor2dSplitCertTable_ne_nil :
    ∀ idx : Fin 8, vor2dSplitCertTable (idx.1 + 9) ≠ [] := by
  decide +kernel

/-- **Tighter Single-Block 2D-Voronoi + HKZ-3 Theorem (`dpVor_pow_le_vor2dCert16N3`, `9 ≤ L ≤ 16`):**
Every positive antitone HKZ-3 sequence `t : Fin L → ℝ` (`9 ≤ L ≤ 16`) satisfies
`(dpVor t) ^ L ≤ (vor2dCert16N3 L : ℝ) * ∏ i : Fin L, t i`. -/
theorem dpVor_pow_le_vor2dCert16N3 {L : ℕ} (hL9 : 9 ≤ L) (hL16 : L ≤ 16)
    (t : Fin L → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin L) (hi : i.1 + 1 < L), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin L) (hi : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin L) (hi : i.1 + 2 < L),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (dpVor t) ^ L ≤ (vor2dCert16N3 L : ℝ) * ∏ i : Fin L, t i := by
  set m : ℕ := L - 1
  have hm8 : 8 ≤ m := by omega
  have hm15 : m ≤ 15 := by omega
  have hL_eq : L = m + 1 := by omega
  -- Step 1: `dpVor t ≤ secantSum t`
  have hdp_nn : 0 ≤ dpVor t := dpVorAux_nonneg t ht_pos L le_rfl
  have hle_sec : (dpVor t) ^ L ≤ (secantSum t) ^ L :=
    pow_le_pow_left₀ hdp_nn (dpVor_le_secantSum (by omega) t ht_pos hanti ht2) L
  refine hle_sec.trans ?_
  -- Step 2: Restrict to suffix `s : Fin m → ℝ := fun i => t ⟨i.1 + 1, _⟩`
  let s : Fin m → ℝ := fun i => t ⟨i.1 + 1, by omega⟩
  have hs_pos : ∀ i : Fin m, 0 < s i := fun i => ht_pos ⟨i.1 + 1, by omega⟩
  have hs_anti : ∀ (i : Fin m) (hi : i.1 + 1 < m), s ⟨i.1 + 1, hi⟩ ≤ s i := fun i hi =>
    hanti ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
  have hs_t2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * s i ≤ 4 * s ⟨i.1 + 1, hi⟩ := fun i hi =>
    ht2 ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
  have hs_t3 : ∀ (i : Fin m) (hi : i.1 + 2 < m),
      (s i) ^ 2 ≤ 2 * s ⟨i.1 + 1, by omega⟩ * s ⟨i.1 + 2, hi⟩ := fun i hi =>
    ht3 ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
  have hs_anti_le : ∀ a b : Fin m, a ≤ b → s b ≤ s a := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ (ha : a.1 + d < m), s ⟨a.1 + d, ha⟩ ≤ s a := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro ha; exact (hs_anti ⟨a.1 + d, by omega⟩ ha).trans (ih (by omega))
    have h := hstep (b.1 - a.1) (by omega)
    have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
    rwa [heq] at h
  set S : ℝ := ∑ i : Fin m, s i
  set P : ℝ := ∏ i : Fin m, s i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hs_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hs_pos i
  have ht0_pos : 0 < t ⟨0, by omega⟩ := ht_pos ⟨0, by omega⟩
  have ht1_pos : 0 < s ⟨0, by omega⟩ := hs_pos ⟨0, by omega⟩
  -- Express `∏ t` as `t 0 * P` and `secantSum t` as `(1/6) t 0 + S + (5/6) s (m - 1)`
  have hprod_eq : ∏ i : Fin L, t i = t ⟨0, by omega⟩ * P := by
    have h1 := Fin.prod_univ_succ (fun i : Fin (m + 1) => t ⟨i.1, by omega⟩)
    have hL_prod : ∏ i : Fin L, t i = ∏ i : Fin (m + 1), t ⟨i.1, by omega⟩ := by
      refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hL_prod, h1]; rfl
  have hsec_eq : secantSum t = (1 / 6 : ℝ) * t ⟨0, by omega⟩ + (S + (5 / 6 : ℝ) * s ⟨m - 1, by omega⟩) := by
    unfold secantSum
    split_ifs with hlt2
    · omega
    · have hL_sum : ∑ i : Fin L, (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then 11 / 6 else 1) * t i =
          ∑ i : Fin (m + 1), (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = m + 1 then 11 / 6 else 1) * t ⟨i.1, by omega⟩ := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [hL_eq])
      rw [hL_sum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_right_cancel_iff]
      have htail_eq : ∑ i : Fin m, (if i.1 + 1 = m then (11 / 6 : ℝ) else 1) * t ⟨i.1 + 1, by omega⟩ =
          S + (5 / 6 : ℝ) * s ⟨m - 1, by omega⟩ := by
        have h1 : ∀ i : Fin m, (if i.1 + 1 = m then (11 / 6 : ℝ) else 1) * s i =
            s i + (if i = ⟨m - 1, by omega⟩ then (5 / 6 : ℝ) * s i else 0) := by
          intro i
          by_cases hi : i.1 + 1 = m
          · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [hi, ↓reduceIte]; rw [hieq]; simp only [↓reduceIte]; ring
          · have hine : i ≠ ⟨m - 1, by omega⟩ := fun h => hi (by have := congrArg Fin.val h; dsimp at this; omega)
            simp [hi, hine]
        calc ∑ i : Fin m, (if i.1 + 1 = m then (11 / 6 : ℝ) else 1) * t ⟨i.1 + 1, by omega⟩
            = ∑ i : Fin m, (s i + (if i = ⟨m - 1, by omega⟩ then (5 / 6 : ℝ) * s i else 0)) :=
              Finset.sum_congr rfl fun i _ => h1 i
          _ = (∑ i : Fin m, s i) + ∑ i : Fin m, (if i = ⟨m - 1, by omega⟩ then (5 / 6 : ℝ) * s i else 0) :=
              Finset.sum_add_distrib
          _ = S + (5 / 6 : ℝ) * s ⟨m - 1, by omega⟩ := by simp [S]
      rw [htail_eq]
  -- Step 3: `3 * s 0 ≤ S` (from `hkz3_tail_sum_ge_n3` since `hkz3TailConstN3 m ≥ 3` for `m ≥ 8`)
  have h3s0_le_S : 3 * s ⟨0, by omega⟩ ≤ S := by
    have htail := hkz3_tail_sum_ge_n3 (L := m) (by omega) s hs_pos hs_t2 hs_t3
    have hc3 : (3 : ℚ) ≤ hkz3TailConstN3 m := by
      simpa [show m - 8 + 8 = m by omega] using hkz3TailConstN3_ge_three_8_15 ⟨m - 8, by omega⟩
    have hc3R : (3 : ℝ) ≤ (hkz3TailConstN3 m : ℝ) := by exact_mod_cast hc3
    nlinarith
  -- Step 4: Peel `t 0` down to `t 1 = s 0` via `peel_t0_secant_le`
  have ht0_ge : s ⟨0, by omega⟩ ≤ t ⟨0, by omega⟩ := hanti ⟨0, by omega⟩ (by dsimp; omega)
  have ht0_le : t ⟨0, by omega⟩ ≤ (4 / 3 : ℝ) * s ⟨0, by omega⟩ := by
    have h := ht2 ⟨0, by omega⟩ (by dsimp; omega); linarith
  set R : ℝ := S + (5 / 6 : ℝ) * s ⟨m - 1, by omega⟩
  have hR_pos : 0 < R := by dsimp only [R]; linarith [hs_pos ⟨m - 1, by omega⟩]
  have hdom : (m : ℝ) * ((4 / 3 : ℝ) * s ⟨0, by omega⟩) ≤ 6 * R := by
    have htail := hkz3_tail_sum_ge_n3 (L := m) (by omega) s hs_pos hs_t2 hs_t3
    have hc_dom : (m : ℚ) * (4 / 3 : ℚ) ≤ 6 * hkz3TailConstN3 m := by
      simpa [show m - 8 + 8 = m by omega] using hkz3TailConstN3_dom_8_15 ⟨m - 8, by omega⟩
    have hc_domR : (m : ℝ) * (4 / 3 : ℝ) ≤ 6 * (hkz3TailConstN3 m : ℝ) := by
      have hcast : (((m : ℚ) * (4 / 3 : ℚ) : ℚ) : ℝ) ≤ ((6 * hkz3TailConstN3 m : ℚ) : ℝ) :=
        Rat.cast_le.mpr hc_dom
      push_cast at hcast
      exact hcast
    have hmul : (m : ℝ) * (4 / 3 : ℝ) * s ⟨0, by omega⟩ ≤ 6 * (hkz3TailConstN3 m : ℝ) * s ⟨0, by omega⟩ :=
      mul_le_mul_of_nonneg_right hc_domR ht1_pos.le
    have hs_last_nn : 0 ≤ (5 / 6 : ℝ) * s ⟨m - 1, by omega⟩ := by linarith [hs_pos ⟨m - 1, by omega⟩]
    dsimp only [R]
    linarith [htail]
  have hpeel := peel_t0_secant_le (m := m) ht1_pos hR_pos ht0_ge ht0_le hdom
  have hpowL : (secantSum t) ^ L = ((1 / 6 : ℝ) * t ⟨0, by omega⟩ + R) ^ (m + 1) := by
    rw [hsec_eq]; exact congrArg (fun k => ((1 / 6 : ℝ) * t ⟨0, by omega⟩ + R) ^ k) hL_eq
  rw [hprod_eq, hpowL]
  rw [← div_le_iff₀ (mul_pos ht0_pos hP_pos)]
  have hdiv_split :
      ((1 / 6 : ℝ) * t ⟨0, by omega⟩ + R) ^ (m + 1) / (t ⟨0, by omega⟩ * P) ≤
      ((1 / 6 : ℝ) * s ⟨0, by omega⟩ + R) ^ (m + 1) / (s ⟨0, by omega⟩ * P) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hpeel hP_pos.le
  refine hdiv_split.trans ?_
  -- Step 5: Normalize by `S`: `u = s 0 / S ∈ [1/m, 1/3]`, `p = P / S^m`, `y = p^(1/m) ∈ (0, 1/m]`
  set u : ℝ := s ⟨0, by omega⟩ / S
  set p : ℝ := P / S ^ m
  have hu_pos : 0 < u := div_pos ht1_pos hS_pos
  have hp_pos : 0 < p := div_pos hP_pos (pow_pos hS_pos m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_lo : (1 / (m : ℝ)) ≤ u := by
    rw [div_le_div_iff₀ hm_pos hS_pos, one_mul]
    have hS_le : S ≤ (m : ℝ) * s ⟨0, by omega⟩ := by
      calc S = ∑ i : Fin m, s i := rfl
        _ ≤ ∑ _i : Fin m, s ⟨0, by omega⟩ := Finset.sum_le_sum fun i _ => hs_anti_le ⟨0, by omega⟩ i (Nat.zero_le _)
        _ = (m : ℝ) * s ⟨0, by omega⟩ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hu_hi : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  -- `s (m - 1) / S ≤ y := p ^ (1 / m)` and `y ≤ 1 / m`
  set y : ℝ := p ^ ((m : ℝ)⁻¹)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hp_pos _
  have hym_eq : y ^ m = p := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  have hslast_le : s ⟨m - 1, by omega⟩ / S ≤ y := by
    have hpow : (s ⟨m - 1, by omega⟩ / S) ^ m ≤ y ^ m := by
      rw [hym_eq, div_pow]
      refine div_le_div_of_nonneg_right ?_ (pow_pos hS_pos m).le
      calc s ⟨m - 1, by omega⟩ ^ m
          = ∏ _i : Fin m, s ⟨m - 1, by omega⟩ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin m, s i := Finset.prod_le_prod₀ (fun _ _ => (hs_pos _).le)
            (fun i _ => hs_anti_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega))
    have h1 : 0 ≤ s ⟨m - 1, by omega⟩ / S := div_nonneg (hs_pos _).le hS_pos.le
    exact le_of_pow_le_pow_left₀ (by omega) hy_pos.le hpow
  have hy_le : y ≤ 1 / (m : ℝ) := by
    have hpow : y ^ m ≤ (1 / (m : ℝ)) ^ m := by
      rw [hym_eq, div_pow, one_pow]
      rw [div_le_div_iff₀ (pow_pos hS_pos m) (pow_pos hm_pos m), one_mul]
      -- Standard AM-GM: `P * m^m ≤ S^m`
      have hw : ∑ _i : Fin m, ((m : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
      have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹) s
        (fun _ _ => inv_nonneg.mpr hm_pos.le) hw (fun i _ => (hs_pos i).le)
      have hpow_am := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hs_pos i).le _) ham m
      have hlhs : (∏ i : Fin m, s i ^ ((m : ℝ)⁻¹)) ^ m = P := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hs_pos i).le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
      have hrhs : (∑ i : Fin m, (m : ℝ)⁻¹ * s i) ^ m = S ^ m / (m : ℝ) ^ m := by
        rw [← Finset.mul_sum, inv_mul_eq_div, div_pow]
      rw [hlhs, hrhs, le_div_iff₀ (pow_pos hm_pos m)] at hpow_am
      exact hpow_am
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
  -- Normalize the goal to `(1 + u/6 + (5/6) * y)^(m+1) / (u * y^m) ≤ vor2dCert16N3 L`
  have hnorm_le :
      ((1 / 6 : ℝ) * s ⟨0, by omega⟩ + R) ^ (m + 1) / (s ⟨0, by omega⟩ * P) ≤
      (1 + u / 6 + (5 / 6 : ℝ) * y) ^ (m + 1) / (u * y ^ m) := by
    have hnum_le : (1 / 6 : ℝ) * s ⟨0, by omega⟩ + R ≤ S * (1 + u / 6 + (5 / 6 : ℝ) * y) := by
      have hs0_eq : s ⟨0, by omega⟩ = S * u := by dsimp only [u]; field_simp [hS_pos.ne']
      have hsl_le : s ⟨m - 1, by omega⟩ ≤ S * y := by
        have := (div_le_iff₀ hS_pos).mp hslast_le; linarith
      dsimp only [R]; linarith
    have hden_eq : s ⟨0, by omega⟩ * P = S ^ (m + 1) * (u * y ^ m) := by
      rw [hym_eq, pow_succ]; dsimp only [u, p]; field_simp [hS_pos.ne']
    rw [hden_eq]
    have hpow_le : ((1 / 6 : ℝ) * s ⟨0, by omega⟩ + R) ^ (m + 1) ≤
        S ^ (m + 1) * (1 + u / 6 + (5 / 6 : ℝ) * y) ^ (m + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hnum_le (m + 1)
    have hdiv_le := div_le_div_of_nonneg_right hpow_le (by positivity : 0 ≤ S ^ (m + 1) * (u * y ^ m))
    refine hdiv_le.trans_eq ?_
    have hSm1 : S ^ (m + 1) ≠ 0 := (pow_pos hS_pos (m + 1)).ne'
    field_simp [hSm1]
  refine hnorm_le.trans ?_
  -- Step 6: Pick covering interval `iv = (uLo, uHi, k, yHi)` from `vor2dSplitCert_9_to_16_ok`
  have hcov := vor2dSplitCert_9_to_16_ok ⟨L - 9, by omega⟩
  have hL_idx : L - 9 + 9 = L := by omega
  rw [hL_idx] at hcov
  have hne_cov : vor2dSplitCertTable L ≠ [] := by
    simpa [hL_idx] using vor2dSplitCertTable_ne_nil ⟨L - 9, by omega⟩
  have hm_cast : ((1 / ((L - 1 : ℕ) : ℚ) : ℚ) : ℝ) = 1 / (m : ℝ) := by push_cast; rfl
  obtain ⟨iv, _, hiv_ok, hu_iv_lo, hu_iv_hi⟩ :=
    exists_iv_of_checkSplitCoverQ hcov hne_cov (u := u) (by rw [hm_cast]; exact hu_lo) (by push_cast; exact hu_hi)
  unfold checkSplitIvQ at hiv_ok
  simp only [decide_eq_true_eq] at hiv_ok
  rcases hiv_ok with ⟨huLo_pos, huLo_le, hk_lt, hku_lt1, hdLo_pos, hyHi_pos, hd_le_yHi, hmain_q⟩
  set uLo : ℚ := iv.1
  set uHi : ℚ := iv.2.1
  set k : ℕ := iv.2.2.1
  set yHi : ℚ := iv.2.2.2
  set dLo : ℚ := splitDLowerQ m k uHi
  -- Step 7: Prove `(dLo : ℝ) ≤ p` via `sum_pow_le_hkz3CertC16_n3` (prefix `[0..k-1]` + suffix `[k..m-1]`)
  have hdLo_le_p : (dLo : ℝ) ≤ p := by
    dsimp only [dLo, splitDLowerQ]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, Rat.cast_div, Rat.cast_one]
      have hsum := sum_pow_le_hkz3CertC16_n3 (by omega) (by omega) s hs_pos hs_anti hs_t2 hs_t3
      have hCm : (0 : ℝ) < (hkz3CertC16 m : ℝ) :=
        lt_of_lt_of_le (hkz3BlockConst_pos m) (hkz3BlockConst_le_cert16 m (by omega) (by omega))
      rw [div_le_iff₀ hCm]
      dsimp only [p]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hS_pos m)]
      linarith
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k := by omega
      have hkm : k < m := hk_lt
      let s1 : Fin k → ℝ := fun i => s ⟨i.1, by omega⟩
      let s2 : Fin (m - k) → ℝ := fun i => s ⟨k + i.1, by omega⟩
      have hS_split : ∑ i : Fin k, s1 i + ∑ i : Fin (m - k), s2 i = S := by
        have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k) s
        calc ∑ i : Fin k, s1 i + ∑ i : Fin (m - k), s2 i
            = (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), s i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), s i) := by
              congr 1
              · refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
              · refine Finset.sum_bij (fun i _ => ⟨k + i.1, by omega⟩)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                  (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  (fun x hx => ⟨⟨x.1 - k, by have := (Finset.mem_filter.mp hx).2; omega⟩,
                    Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
                  (fun _ _ => rfl)
          _ = S := hsp
      have hP_split : (∏ i : Fin k, s1 i) * (∏ i : Fin (m - k), s2 i) = P := by
        have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.1 < k) s
        calc (∏ i : Fin k, s1 i) * (∏ i : Fin (m - k), s2 i)
            = (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), s i) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), s i) := by
              congr 1
              · refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
              · refine Finset.prod_bij (fun i _ => ⟨k + i.1, by omega⟩)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                  (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  (fun x hx => ⟨⟨x.1 - k, by have := (Finset.mem_filter.mp hx).2; omega⟩,
                    Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
                  (fun _ _ => rfl)
          _ = P := hsp
      have h1_hkz := sum_pow_le_hkz3CertC16_n3 hk1 (by omega) s1
        (fun i => hs_pos _)
        (fun i hi => hs_anti ⟨i.1, by omega⟩ (by dsimp; omega))
        (fun i hi => hs_t2 ⟨i.1, by omega⟩ (by dsimp; omega))
        (fun i hi => hs_t3 ⟨i.1, by omega⟩ (by dsimp; omega))
      have h2_hkz := sum_pow_le_hkz3CertC16_n3 (by omega) (by omega) s2
        (fun i => hs_pos _)
        (fun i hi => by
          have h := hs_anti ⟨k + i.1, by omega⟩ (by dsimp; omega)
          have hidx : (⟨k + i.1 + 1, by omega⟩ : Fin m) = ⟨k + (i.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simpa [s2, hidx] using h)
        (fun i hi => by
          have h := hs_t2 ⟨k + i.1, by omega⟩ (by dsimp; omega)
          have hidx : (⟨k + i.1 + 1, by omega⟩ : Fin m) = ⟨k + (i.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simpa [s2, hidx] using h)
        (fun i hi => by
          have h := hs_t3 ⟨k + i.1, by omega⟩ (by dsimp; omega)
          have hidx1 : (⟨k + i.1 + 1, by omega⟩ : Fin m) = ⟨k + (i.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨k + i.1 + 2, by omega⟩ : Fin m) = ⟨k + (i.1 + 2), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simpa [s2, hidx1, hidx2] using h)
      set A : ℝ := (∑ i : Fin k, s1 i) / S
      have h1mA : 1 - A = (∑ i : Fin (m - k), s2 i) / S := by
        dsimp only [A]
        rw [sub_eq_iff_eq_add, ← add_div, add_comm, hS_split, div_self hS_pos.ne']
      have hA_ge : (k : ℝ) / (m : ℝ) ≤ A := by
        have h1 : (k : ℝ) * s ⟨k - 1, by omega⟩ ≤ ∑ i : Fin k, s1 i := by
          calc (k : ℝ) * s ⟨k - 1, by omega⟩
              = ∑ _i : Fin k, s ⟨k - 1, by omega⟩ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ i : Fin k, s1 i := Finset.sum_le_sum fun i _ => hs_anti_le ⟨i.1, by omega⟩ ⟨k - 1, by omega⟩ (by change i.1 ≤ k - 1; omega)
        have h2 : ∑ i : Fin (m - k), s2 i ≤ ((m - k : ℕ) : ℝ) * s ⟨k - 1, by omega⟩ := by
          calc ∑ i : Fin (m - k), s2 i
              ≤ ∑ _i : Fin (m - k), s ⟨k - 1, by omega⟩ := Finset.sum_le_sum fun i _ =>
                hs_anti_le ⟨k - 1, by omega⟩ ⟨k + i.1, by omega⟩ (by change k - 1 ≤ k + i.1; omega)
            _ = ((m - k : ℕ) : ℝ) * s ⟨k - 1, by omega⟩ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmkR : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkm)
        rw [hmkR] at h2
        dsimp only [A]
        rw [div_le_div_iff₀ hm_pos hS_pos]
        nlinarith [hS_split]
      have hA_le : A ≤ (k : ℝ) * (uHi : ℝ) := by
        have hsum_le : ∑ i : Fin k, s1 i ≤ (k : ℝ) * s ⟨0, by omega⟩ := by
          calc ∑ i : Fin k, s1 i
              ≤ ∑ _i : Fin k, s ⟨0, by omega⟩ := Finset.sum_le_sum fun i _ => hs_anti_le ⟨0, by omega⟩ ⟨i.1, by omega⟩ (Nat.zero_le _)
            _ = (k : ℝ) * s ⟨0, by omega⟩ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hA_ku : A ≤ (k : ℝ) * u := by
          dsimp only [A, u]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hsum_le hS_pos.le
        exact hA_ku.trans (mul_le_mul_of_nonneg_left hu_iv_hi (Nat.cast_nonneg k))
      have hku_le1 : (k : ℝ) * (uHi : ℝ) ≤ 1 := by exact_mod_cast (le_of_lt hku_lt1)
      have hbeta := beta_pow_antitone hk1 hkm hA_ge hA_le hku_le1
      have hCk : (0 : ℝ) < (hkz3CertC16 k : ℝ) :=
        lt_of_lt_of_le (hkz3BlockConst_pos k) (hkz3BlockConst_le_cert16 k hk1 (by omega))
      have hCmk : (0 : ℝ) < (hkz3CertC16 (m - k) : ℝ) :=
        lt_of_lt_of_le (hkz3BlockConst_pos (m - k)) (hkz3BlockConst_le_cert16 (m - k) (by omega) (by omega))
      have hs1_nn : 0 ≤ (∑ i : Fin k, s1 i) ^ k :=
        pow_nonneg (Finset.sum_nonneg fun i _ => (hs_pos _).le) k
      have hs2_nn : 0 ≤ (∑ i : Fin (m - k), s2 i) ^ (m - k) :=
        pow_nonneg (Finset.sum_nonneg fun i _ => (hs_pos _).le) (m - k)
      have hprod_mul : A ^ k * (1 - A) ^ (m - k) ≤ (hkz3CertC16 k : ℝ) * (hkz3CertC16 (m - k) : ℝ) * p := by
        rw [h1mA, div_pow, div_pow]
        dsimp only [A, p]
        have hS_pow : S ^ k * S ^ (m - k) = S ^ m := by rw [← pow_add]; congr 1; omega
        calc (∑ i : Fin k, s1 i) ^ k / S ^ k * ((∑ i : Fin (m - k), s2 i) ^ (m - k) / S ^ (m - k))
            = ((∑ i : Fin k, s1 i) ^ k * (∑ i : Fin (m - k), s2 i) ^ (m - k)) / S ^ m := by
                rw [div_mul_div_comm, hS_pow]
          _ ≤ (((hkz3CertC16 k : ℝ) * ∏ i : Fin k, s1 i) *
                ((hkz3CertC16 (m - k) : ℝ) * ∏ i : Fin (m - k), s2 i)) / S ^ m := by
                exact div_le_div_of_nonneg_right
                  (mul_le_mul h1_hkz h2_hkz hs2_nn (mul_nonneg hCk.le (Finset.prod_nonneg fun i _ => (hs_pos _).le)))
                  (pow_pos hS_pos m).le
          _ = (hkz3CertC16 k : ℝ) * (hkz3CertC16 (m - k) : ℝ) * (P / S ^ m) := by
                rw [← hP_split]; ring
      push_cast
      rw [div_le_iff₀ (mul_pos hCk hCmk)]
      linarith
  -- Step 8: Apply `secant_y_antitone` at `y_lo := (dLo : ℝ) ^ ((m : ℝ)⁻¹) ≤ y`, then bound `y_lo ≤ yHi`!
  have hdLo_posR : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast hdLo_pos
  set yLo : ℝ := (dLo : ℝ) ^ ((m : ℝ)⁻¹)
  have hyLo_pos : 0 < yLo := Real.rpow_pos_of_pos hdLo_posR _
  have hyLo_pow : yLo ^ m = (dLo : ℝ) := by
    dsimp only [yLo]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdLo_posR.le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  have hyLo_le_y : yLo ≤ y := Real.rpow_le_rpow hdLo_posR.le hdLo_le_p (inv_nonneg.mpr hm_pos.le)
  have hyLo_le_yHi : yLo ≤ (yHi : ℝ) := by
    have hpow : yLo ^ m ≤ (yHi : ℝ) ^ m := by rw [hyLo_pow]; exact_mod_cast hd_le_yHi
    exact le_of_pow_le_pow_left₀ (by omega) (by exact_mod_cast hyHi_pos.le) hpow
  have h1u : 1 ≤ 1 + u / 6 := by linarith
  have hstep_y := secant_y_antitone hm8 h1u hyLo_pos hyLo_le_y hy_le
  have hdiv_u : (1 + u / 6 + (5 / 6 : ℝ) * y) ^ (m + 1) / (u * y ^ m) ≤
      (1 + u / 6 + (5 / 6 : ℝ) * yLo) ^ (m + 1) / (u * yLo ^ m) := by
    rw [mul_comm u (y ^ m), mul_comm u (yLo ^ m), div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hstep_y hu_pos.le
  refine hdiv_u.trans ?_
  rw [hyLo_pow]
  have huLo_posR : (0 : ℝ) < (uLo : ℝ) := by exact_mod_cast huLo_pos
  have huHi_posR : (0 : ℝ) < (uHi : ℝ) := by exact_mod_cast (lt_of_lt_of_le huLo_pos huLo_le)
  have hyHi_posR : (0 : ℝ) < (yHi : ℝ) := by exact_mod_cast hyHi_pos
  have hnum_le2 : (1 + u / 6 + (5 / 6 : ℝ) * yLo) ^ (m + 1) ≤
      (1 + (uHi : ℝ) / 6 + (5 / 6 : ℝ) * (yHi : ℝ)) ^ (m + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (m + 1)
  have hden_ge2 : (uLo : ℝ) * (dLo : ℝ) ≤ u * (dLo : ℝ) :=
    mul_le_mul_of_nonneg_right hu_iv_lo hdLo_posR.le
  have hstep2 : (1 + u / 6 + (5 / 6 : ℝ) * yLo) ^ (m + 1) / (u * (dLo : ℝ)) ≤
      (1 + (uHi : ℝ) / 6 + (5 / 6 : ℝ) * (yHi : ℝ)) ^ (m + 1) / ((uLo : ℝ) * (dLo : ℝ)) := by
    exact div_le_div₀ (by positivity) hnum_le2 (mul_pos huLo_posR hdLo_posR) hden_ge2
  refine hstep2.trans ?_
  rw [div_le_iff₀ (mul_pos huLo_posR hdLo_posR)]
  have hmainR : (1 + (uHi : ℝ) / 6 + (5 / 6 : ℝ) * (yHi : ℝ)) ^ L ≤
      (vor2dCert16N3 L : ℝ) * (uLo : ℝ) * (dLo : ℝ) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hmain_q
    push_cast at hcast
    exact hcast
  rw [← hL_eq]
  linarith

/-- Upgraded universal single-block 2D-Voronoi + HKZ-3 constant `vor2dBlockConstN3` (`∀ L`):
- `1 ≤ L ≤ 8`: exact `L^L`,
- `9 ≤ L ≤ 16`: `vor2dCert16N3 L` (`2.92x` to `11.82x` tighter than `vor2dCert16`),
- `L ≥ 17`: `geomBlockConstR L (3 / 4)` fallback. -/
noncomputable def vor2dBlockConstN3 (L : ℕ) : ℝ :=
  if L ≤ 16 then (vor2dCert16N3 L : ℝ)
  else geomBlockConstR L (3 / 4 : ℝ)

theorem vor2dBlockConstN3_pos {L : ℕ} (hL : 1 ≤ L) : 0 < vor2dBlockConstN3 L := by
  unfold vor2dBlockConstN3
  split_ifs with h16
  · exact Nat.cast_pos.mpr (vor2dCert16N3_pos hL h16)
  · exact geomBlockConstR_pos hL (by norm_num)

/-- Master upgraded single-block inequality (`vor2d_single_block_bound_n3`, `∀ L ≥ 1`). -/
theorem vor2d_single_block_bound_n3 {L : ℕ} (hL : 1 ≤ L)
    (t : Fin L → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin L) (hi : i.1 + 1 < L), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin L) (hi : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin L) (hi : i.1 + 2 < L),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (dpVor t) ^ L ≤ vor2dBlockConstN3 L * ∏ i : Fin L, t i := by
  unfold vor2dBlockConstN3
  split_ifs with h16
  · by_cases h8 : L ≤ 8
    · have hbase := Voronoi2DPooling.vor2d_single_block_bound hL t ht_pos hanti ht2 ht3
      have heq : (vor2dCert16N3 L : ℝ) = vor2dBlockConst L := by
        unfold vor2dBlockConst
        simp only [h8, ↓reduceIte]
        interval_cases L <;> norm_num [vor2dCert16N3]
      rwa [heq]
    · exact dpVor_pow_le_vor2dCert16N3 (by omega) h16 t ht_pos hanti ht2 ht3
  · have hbase := Voronoi2DPooling.vor2d_single_block_bound hL t ht_pos hanti ht2 ht3
    have h8 : ¬ L ≤ 8 := by omega
    simpa [vor2dBlockConst, h8, h16] using hbase

/-- Existence of a feasible minimizer of `∏ t` under `dpVorPrefix t k ≥ F k` and HKZ-3
(clean self-contained companion to `Voronoi2DPooling.prod_ge_of_dp_vor2d`). -/
private theorem exists_min_feasible_vor2d_n3 {m₀ : ℕ}
    (t₀ F : Fin (m₀ + 1) → ℝ)
    (hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩)
    (ht2 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t₀ i ≤ 4 * t₀ ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      (t₀ i) ^ 2 ≤ 2 * t₀ ⟨i.1 + 1, by omega⟩ * t₀ ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t₀ k)
    {P_last : ℝ} (hlt : ∏ i : Fin (m₀ + 1), t₀ i < P_last) :
    ∃ tStar : Fin (m₀ + 1) → ℝ,
      (∀ i, 0 < tStar i) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
        (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) ∧
      (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix tStar k) ∧
      ∏ i : Fin (m₀ + 1), tStar i < P_last ∧
      (∀ t' : Fin (m₀ + 1) → ℝ,
        (∀ i, 0 < t' i) →
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
          (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩) →
        (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t' k) →
        ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i) := by
  have hlb_of_kz : ∀ (t : Fin (m₀ + 1) → ℝ),
      F ⟨0, Nat.succ_pos m₀⟩ ≤ dpVorPrefix t ⟨0, Nat.succ_pos m₀⟩ →
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) →
      ∀ i : Fin (m₀ + 1), (3 / 4 : ℝ) ^ i.1 * F ⟨0, Nat.succ_pos m₀⟩ ≤ t i := by
    intro t h0 hkz i
    have hrec : ∀ k : ℕ, (hk : k < m₀ + 1) →
        (3 / 4 : ℝ) ^ k * F ⟨0, Nat.succ_pos m₀⟩ ≤ t ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; rw [pow_zero, one_mul]; rw [dpVorPrefix_zero (Nat.succ_pos m₀) t] at h0; exact h0
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hkz ⟨k, by omega⟩ hk
        rw [pow_succ]; nlinarith
    exact hrec i.1 i.isLt
  set c_min : ℝ := (3 / 4 : ℝ) ^ m₀ * F ⟨0, Nat.succ_pos m₀⟩
  have hc_min_pos : 0 < c_min := mul_pos (pow_pos (by norm_num) m₀) hF0
  have hlb_cmin : ∀ (t : Fin (m₀ + 1) → ℝ),
      F ⟨0, Nat.succ_pos m₀⟩ ≤ dpVorPrefix t ⟨0, Nat.succ_pos m₀⟩ →
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) →
      ∀ i : Fin (m₀ + 1), c_min ≤ t i := by
    intro t h0 hkz i
    have hi := hlb_of_kz t h0 hkz i
    have hpow : (3 / 4 : ℝ) ^ m₀ ≤ (3 / 4 : ℝ) ^ i.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right hpow hF0.le]
  set P₀ : ℝ := ∏ i : Fin (m₀ + 1), t₀ i
  have ht0_ge : ∀ i : Fin (m₀ + 1), c_min ≤ t₀ i := hlb_cmin t₀ (hpref _) ht2
  have hP0_pos : 0 < P₀ := Finset.prod_pos fun i _ => lt_of_lt_of_le hc_min_pos (ht0_ge i)
  set c_max : ℝ := P₀ / c_min ^ m₀
  have h_le_cmax : ∀ (t : Fin (m₀ + 1) → ℝ),
      (∀ i, c_min ≤ t i) → ∏ i : Fin (m₀ + 1), t i ≤ P₀ → ∀ i : Fin (m₀ + 1), t i ≤ c_max := by
    intro t hge hprod i
    have hrest : c_min ^ m₀ ≤ ∏ j ∈ Finset.univ.erase i, t j := by
      have hcard : (Finset.univ.erase i : Finset (Fin (m₀ + 1))).card = m₀ := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      calc c_min ^ m₀ = ∏ _j ∈ Finset.univ.erase i, c_min := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase i, t j := Finset.prod_le_prod₀ (fun _ _ => hc_min_pos.le) (fun j _ => hge j)
    have hsplit : t i * ∏ j ∈ Finset.univ.erase i, t j = ∏ j : Fin (m₀ + 1), t j :=
      Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)
    have hti_pos : 0 < t i := lt_of_lt_of_le hc_min_pos (hge i)
    rw [le_div_iff₀ (pow_pos hc_min_pos m₀)]
    nlinarith [mul_le_mul_of_nonneg_left hrest hti_pos.le]
  let B : Set (Fin (m₀ + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc c_min c_max)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let S_feas : Set (Fin (m₀ + 1) → ℝ) :=
    {t ∈ B |
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
        (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) ∧
      (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t k) ∧
      ∏ i : Fin (m₀ + 1), t i ≤ P₀}
  have hcont_prod : Continuous (fun t : Fin (m₀ + 1) → ℝ => ∏ i : Fin (m₀ + 1), t i) := by
    have haux : ∀ s : Finset (Fin (m₀ + 1)), Continuous (fun t : Fin (m₀ + 1) → ℝ => ∏ i ∈ s, t i) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using continuous_const
      · intro a s ha ih
        have hmul : Continuous (fun t : Fin (m₀ + 1) → ℝ => t a * ∏ i ∈ s, t i) :=
          (continuous_apply a).mul ih
        simpa [Finset.prod_insert ha] using hmul
    exact haux Finset.univ
  have hS_comp : IsCompact S_feas := by
    refine hB_comp.of_isClosed_subset ?_ (fun t ht => ht.1)
    have hB_cl : IsClosed B := hB_comp.isClosed
    have h_kz_cl : IsClosed {t : Fin (m₀ + 1) → ℝ |
        ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩} := by
      have heq : {t : Fin (m₀ + 1) → ℝ |
          ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩} =
          ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1),
            {t : Fin (m₀ + 1) → ℝ | 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩} := by
        ext t; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun h =>
        isClosed_le (continuous_const.mul (continuous_apply i))
          (continuous_const.mul (continuous_apply (⟨i.1 + 1, h⟩ : Fin (m₀ + 1))))
    have h_h3_cl : IsClosed {t : Fin (m₀ + 1) → ℝ |
        ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
          (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩} := by
      have heq : {t : Fin (m₀ + 1) → ℝ |
          ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
            (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩} =
          ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
            {t : Fin (m₀ + 1) → ℝ | (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩} := by
        ext t; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun h =>
        isClosed_le ((continuous_apply i).pow 2)
          ((continuous_const.mul (continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (m₀ + 1)))).mul
            (continuous_apply (⟨i.1 + 2, h⟩ : Fin (m₀ + 1))))
    have h_pref_cl : IsClosed {t : Fin (m₀ + 1) → ℝ | t ∈ B ∧ ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t k} := by
      have h_eq : {t : Fin (m₀ + 1) → ℝ | t ∈ B ∧ ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t k} =
          ⋂ k : Fin (m₀ + 1), (B ∩ {t : Fin (m₀ + 1) → ℝ | F k ≤ dpVorPrefix t k}) := by
        ext t
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hb, hf⟩ k => ⟨hb, hf k⟩, fun h => ⟨(h ⟨0, Nat.succ_pos m₀⟩).1, fun k => (h k).2⟩⟩
      rw [h_eq]
      refine isClosed_iInter fun k => ?_
      have hcont : ContinuousOn (fun t : Fin (m₀ + 1) → ℝ => dpVorPrefix t k) B :=
        (dpVorPrefix_continuousOn k).mono (fun t ht i => lt_of_lt_of_le hc_min_pos (ht i trivial).1)
      have hcl_sub := hcont.preimage_isClosed_of_isClosed hB_cl (isClosed_Ici (a := F k))
      simpa [Set.preimage, Set.mem_Ici] using hcl_sub
    have h_prod_cl : IsClosed {t : Fin (m₀ + 1) → ℝ | ∏ i : Fin (m₀ + 1), t i ≤ P₀} :=
      isClosed_le hcont_prod continuous_const
    have h_eq : S_feas =
        {t | t ∈ B ∧ ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t k} ∩
          {t | ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩} ∩
          {t | ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
            (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩} ∩
          {t | ∏ i : Fin (m₀ + 1), t i ≤ P₀} := by
      ext t; simp only [S_feas, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [h_eq]
    exact ((h_pref_cl.inter h_kz_cl).inter h_h3_cl).inter h_prod_cl
  have ht0_mem : t₀ ∈ S_feas :=
    ⟨fun i _ => ⟨ht0_ge i, h_le_cmax t₀ ht0_ge le_rfl i⟩, ht2, ht3, hpref, le_rfl⟩
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨t₀, ht0_mem⟩ hcont_prod.continuousOn
  refine ⟨tStar, fun i => lt_of_lt_of_le hc_min_pos (htStar_mem.1 i trivial).1,
    htStar_mem.2.1, htStar_mem.2.2.1, htStar_mem.2.2.2.1,
    lt_of_le_of_lt htStar_mem.2.2.2.2 hlt, ?_⟩
  intro t' _ hkz' h3' hpref'
  by_cases hle : ∏ i : Fin (m₀ + 1), t' i ≤ P₀
  · have hge' : ∀ i, c_min ≤ t' i := hlb_cmin t' (hpref' _) hkz'
    exact htStar_min ⟨fun i _ => ⟨hge' i, h_le_cmax t' hge' hle i⟩, hkz', h3', hpref', hle⟩
  · exact htStar_mem.2.2.2.2.trans (le_of_lt (not_le.mp hle))

private theorem prevFR_eq_zero {m : ℕ} (F : Fin m → ℝ) (a : Fin m) (h : a.1 = 0) :
    prevFR F a = 0 := by unfold prevFR; simp [h]

private theorem prevFR_eq_pred {m : ℕ} (F : Fin m → ℝ) (a : Fin m) (h : a.1 ≠ 0) :
    prevFR F a = F ⟨a.1 - 1, by omega⟩ := by unfold prevFR; simp [h]

private theorem prevPR_eq_one {m : ℕ} (P : Fin m → ℝ) (a : Fin m) (h : a.1 = 0) :
    prevPR P a = 1 := by unfold prevPR; simp [h]

private theorem prevPR_eq_pred {m : ℕ} (P : Fin m → ℝ) (a : Fin m) (h : a.1 ≠ 0) :
    prevPR P a = P ⟨a.1 - 1, by omega⟩ := by unfold prevPR; simp [h]

private theorem prevNat_eq_pred {m : ℕ} (f : Fin m → ℕ) (a : Fin m) (h : a.1 ≠ 0) :
    prevNat f a = f ⟨a.1 - 1, by omega⟩ := by unfold prevNat; simp [h]

private theorem prevProdNat_eq_one {m : ℕ} (p : Fin m → ℕ) (a : Fin m) (h : a.1 = 0) :
    prevProdNat p a = 1 := by unfold prevProdNat; simp [h]

private theorem prevProdNat_eq_pred {m : ℕ} (p : Fin m → ℕ) (a : Fin m) (h : a.1 ≠ 0) :
    prevProdNat p a = p ⟨a.1 - 1, by omega⟩ := by unfold prevProdNat; simp [h]

/-- **Universal Upgraded 2D-Block Voronoi + HKZ-3 DP Soundness (`prod_ge_of_dp_vor2d_n3`):**
For EVERY `m > 0`, EVERY positive HKZ-3 sequence `t : Fin m → ℝ` dominating `F` under `dpVorPrefix`,
and any DP product vector `P` certified against `vor2dBlockConstN3`: `P ⟨m - 1, _⟩ ≤ ∏ t`. -/
theorem prod_ge_of_dp_vor2d_n3 {m : ℕ} (hm : 0 < m)
    (F P : Fin m → ℝ) (C : ℕ → ℝ)
    (hF_strict : ∀ j : Fin m, prevFR F j < F j)
    (hP_pos : ∀ i : Fin m, 0 < P i)
    (hC : ∀ L : ℕ, 1 ≤ L → L ≤ m → vor2dBlockConstN3 L ≤ C L)
    (hdp : ∀ a b : Fin m, a ≤ b →
      P b * C (b.1 - a.1 + 1) ≤ prevPR P a * (F b - prevFR F a) ^ (b.1 - a.1 + 1))
    (t : Fin m → ℝ) (_ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, F k ≤ dpVorPrefix t k) :
    P ⟨m - 1, by omega⟩ ≤ ∏ i : Fin m, t i := by
  revert hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
    cases m with
    | zero => omega
    | succ m₀ =>
      have hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩ := by simpa [prevFR] using hF_strict ⟨0, Nat.succ_pos m₀⟩
      by_contra hlt_prod
      push Not at hlt_prod
      have hlast_eq : (⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₀, Nat.lt_succ_self m₀⟩ := by ext; simp
      rw [hlast_eq] at hlt_prod
      rcases exists_min_feasible_vor2d_n3 t F hF0 ht2 ht3 hpref hlt_prod with
        ⟨tStar, htStar_pos, htStar_2, htStar_3, htStar_pref, htStar_lt, htStar_opt⟩
      by_cases hact : ∃ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 ∧ dpVorPrefix tStar k = F k
      · rcases hact with ⟨k, hk_lt, hk_eq⟩
        let m₁ : ℕ := k.1 + 1
        let m₂ : ℕ := (m₀ + 1) - m₁
        have hm₁_pos : 0 < m₁ := Nat.succ_pos _
        have hm₂_pos : 0 < m₂ := by omega
        let F₁ : Fin m₁ → ℝ := fun i => F ⟨i.1, i.isLt.trans hk_lt⟩
        let P₁ : Fin m₁ → ℝ := fun i => P ⟨i.1, i.isLt.trans hk_lt⟩
        let t₁ : Fin m₁ → ℝ := fun i => tStar ⟨i.1, i.isLt.trans hk_lt⟩
        let F₂ : Fin m₂ → ℝ := fun j => F ⟨m₁ + j.1, by omega⟩ - F k
        let P₂ : Fin m₂ → ℝ := fun j => P ⟨m₁ + j.1, by omega⟩ / P k
        let t₂ : Fin m₂ → ℝ := fun j => tStar ⟨m₁ + j.1, by omega⟩
        have hprod₁ : P₁ ⟨m₁ - 1, by omega⟩ ≤ ∏ i : Fin m₁, t₁ i :=
          ih m₁ hk_lt hm₁_pos F₁ P₁
            (fun j => by
              have hj := hF_strict ⟨j.1, j.isLt.trans hk_lt⟩
              dsimp only [F₁, prevFR] at hj ⊢; split_ifs with h0 <;> simpa [h0] using hj)
            (fun i => hP_pos _) (fun L hL1 hL => hC L hL1 (hL.trans (le_of_lt hk_lt)))
            (fun a b hab => by
              have h := hdp ⟨a.1, a.isLt.trans hk_lt⟩ ⟨b.1, b.isLt.trans hk_lt⟩ hab
              dsimp only [F₁, P₁, prevFR, prevPR] at h ⊢; split_ifs with h0 <;> simpa [h0] using h)
            t₁ (fun i => htStar_pos _) (fun i h => htStar_2 ⟨i.1, i.isLt.trans hk_lt⟩ (by dsimp; omega))
            (fun i h => htStar_3 ⟨i.1, i.isLt.trans hk_lt⟩ (by dsimp; omega))
            (fun j => by
              have h := htStar_pref ⟨j.1, j.isLt.trans hk_lt⟩
              have heq : dpVorPrefix t₁ j = dpVorPrefix tStar ⟨j.1, j.isLt.trans hk_lt⟩ :=
                dpVorAux_congr t₁ tStar (j.1 + 1) j.isLt (by omega) (fun _ _ => rfl)
              rwa [heq])
        have hprod₂ : P₂ ⟨m₂ - 1, by omega⟩ ≤ ∏ j : Fin m₂, t₂ j :=
          ih m₂ (by omega) hm₂_pos F₂ P₂
            (fun j => by
              by_cases hj0 : j.1 = 0
              · have h := hF_strict ⟨m₁, by omega⟩
                have hprev : prevFR F ⟨m₁, by omega⟩ = F k := by
                  rw [prevFR_eq_pred F ⟨m₁, by omega⟩ (by dsimp [m₁]; omega)]; rfl
                rw [hprev] at h
                rw [prevFR_eq_zero F₂ j hj0]
                dsimp only [F₂]
                have hidx : (⟨m₁ + j.1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₁, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; linarith
              · have h := hF_strict ⟨m₁ + j.1, by omega⟩
                have hprev : prevFR F ⟨m₁ + j.1, by omega⟩ = F ⟨m₁ + (j.1 - 1), by omega⟩ := by
                  rw [prevFR_eq_pred F ⟨m₁ + j.1, by omega⟩ (by dsimp [m₁]; omega)]
                  congr 1; exact Fin.ext (by dsimp; omega)
                rw [hprev] at h
                rw [prevFR_eq_pred F₂ j hj0]
                dsimp only [F₂]; linarith)
            (fun j => div_pos (hP_pos _) (hP_pos k))
            (fun L hL1 hL => hC L hL1 (by omega))
            (fun a b hab => by
              have h := hdp ⟨m₁ + a.1, by omega⟩ ⟨m₁ + b.1, by omega⟩ (by change m₁ + a.1 ≤ m₁ + b.1; exact Nat.add_le_add_left hab m₁)
              have hlen : m₁ + b.1 - (m₁ + a.1) + 1 = b.1 - a.1 + 1 := by omega
              rw [hlen] at h
              have hPk_pos : 0 < P k := hP_pos k
              by_cases ha0 : a.1 = 0
              · have hpa : prevPR P ⟨m₁ + a.1, by omega⟩ = P k := by
                  rw [prevPR_eq_pred P ⟨m₁ + a.1, by omega⟩ (by dsimp [m₁]; omega)]
                  congr 1; exact Fin.ext (by dsimp [m₁]; omega)
                have hfa : prevFR F ⟨m₁ + a.1, by omega⟩ = F k := by
                  rw [prevFR_eq_pred F ⟨m₁ + a.1, by omega⟩ (by dsimp [m₁]; omega)]
                  congr 1; exact Fin.ext (by dsimp [m₁]; omega)
                rw [hpa, hfa] at h
                rw [prevPR_eq_one P₂ a ha0, prevFR_eq_zero F₂ a ha0, one_mul, sub_zero]
                dsimp only [F₂, P₂]
                rw [div_mul_eq_mul_div, div_le_iff₀ hPk_pos]; linarith
              · have hpa : prevPR P ⟨m₁ + a.1, by omega⟩ = P ⟨m₁ + (a.1 - 1), by omega⟩ := by
                  rw [prevPR_eq_pred P ⟨m₁ + a.1, by omega⟩ (by dsimp [m₁]; omega)]
                  congr 1; exact Fin.ext (by dsimp; omega)
                have hfa : prevFR F ⟨m₁ + a.1, by omega⟩ = F ⟨m₁ + (a.1 - 1), by omega⟩ := by
                  rw [prevFR_eq_pred F ⟨m₁ + a.1, by omega⟩ (by dsimp [m₁]; omega)]
                  congr 1; exact Fin.ext (by dsimp; omega)
                rw [hpa, hfa] at h
                rw [prevPR_eq_pred P₂ a ha0, prevFR_eq_pred F₂ a ha0]
                dsimp only [F₂, P₂]
                have hsub : (F ⟨m₁ + b.1, by omega⟩ - F k) - (F ⟨m₁ + (a.1 - 1), by omega⟩ - F k) =
                    F ⟨m₁ + b.1, by omega⟩ - F ⟨m₁ + (a.1 - 1), by omega⟩ := by ring
                rw [hsub, div_mul_eq_mul_div, div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right h hPk_pos.le)
            t₂ (fun j => htStar_pos _)
            (fun j h => by
              have h1 := htStar_2 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              have hidx : (⟨m₁ + j.1 + 1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₁ + (j.1 + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simpa [t₂, hidx] using h1)
            (fun j h => by
              have h1 := htStar_3 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              have hidx1 : (⟨m₁ + j.1 + 1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₁ + (j.1 + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨m₁ + j.1 + 2, by omega⟩ : Fin (m₀ + 1)) = ⟨m₁ + (j.1 + 2), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simpa [t₂, hidx1, hidx2] using h1)
            (fun j => by
              have hpref_j := htStar_pref ⟨m₁ + j.1, by omega⟩
              have hsubadd := dpVorAux_subadd (m := m₀ + 1) (m₁ := m₁) tStar (by omega)
                (j.1 + 1) (by omega)
              have hdp_k : dpVorAux tStar m₁ (by omega) = F k := by simpa [dpVorPrefix, m₁] using hk_eq
              have hdp_j : dpVorAux (fun i : Fin (m₀ + 1 - m₁) => tStar ⟨m₁ + i.1, by omega⟩) (j.1 + 1) (by omega) =
                  dpVorPrefix t₂ j := rfl
              have hdp_tot : dpVorAux tStar (m₁ + (j.1 + 1)) (by omega) =
                  dpVorPrefix tStar ⟨m₁ + j.1, by omega⟩ := by
                unfold dpVorPrefix; congr 1
              rw [hdp_tot, hdp_k, hdp_j] at hsubadd
              dsimp only [F₂]; linarith)
        have hP₁_eq : P₁ ⟨m₁ - 1, by omega⟩ = P k := rfl
        have hP₂_eq : P₂ ⟨m₂ - 1, by omega⟩ = P ⟨m₀, Nat.lt_succ_self m₀⟩ / P k := by
          dsimp only [P₂]
          congr 1
          exact congrArg P (Fin.ext (by dsimp [m₁, m₂]; omega))
        rw [hP₁_eq] at hprod₁
        rw [hP₂_eq] at hprod₂
        have hprod_split : (∏ i : Fin m₁, t₁ i) * (∏ j : Fin m₂, t₂ j) = ∏ i : Fin (m₀ + 1), tStar i := by
          have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin (m₀ + 1) => i.1 < m₁) tStar
          calc (∏ i : Fin m₁, t₁ i) * (∏ j : Fin m₂, t₂ j)
              = (∏ i ∈ Finset.univ.filter (fun i : Fin (m₀ + 1) => i.1 < m₁), tStar i) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin (m₀ + 1) => ¬ i.1 < m₁), tStar i) := by
                congr 1
                · refine Finset.prod_bij (fun i _ => ⟨i.1, i.isLt.trans hk_lt⟩)
                    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
                · refine Finset.prod_bij (fun j _ => ⟨m₁ + j.1, by omega⟩)
                    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                    (fun x hx => ⟨⟨x.1 - m₁, by have := (Finset.mem_filter.mp hx).2; omega⟩,
                      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
                    (fun _ _ => rfl)
            _ = ∏ i : Fin (m₀ + 1), tStar i := hsp
        have hmul := mul_le_mul hprod₁ hprod₂ (div_nonneg (hP_pos _).le (hP_pos k).le)
          (Finset.prod_nonneg fun i _ => (htStar_pos _).le)
        rw [mul_div_cancel₀ _ (hP_pos k).ne', hprod_split] at hmul
        linarith
      · push Not at hact
        have hstrict : ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < dpVorPrefix tStar k :=
          fun k hk => lt_of_le_of_ne (htStar_pref k) (Ne.symm (hact k hk))
        have hloc : IsLocalMinVor2D tStar := by
          have hex_δ : ∃ δ : ℝ, 0 < δ ∧
              ∀ t' : Fin (m₀ + 1) → ℝ, (∀ i, |t' i - tStar i| ≤ δ) →
                (∀ i, 0 < t' i) ∧ (∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k ≤ dpVorPrefix t' k) := by
            let U : Set (Fin (m₀ + 1) → ℝ) :=
              {t' | (∀ i, 0 < t' i) ∧ (∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < dpVorPrefix t' k)}
            have hU_mem : U ∈ nhds tStar := by
              have hpos_nhds : {t' : Fin (m₀ + 1) → ℝ | ∀ i, 0 < t' i} ∈ nhds tStar := by
                rw [show {t' : Fin (m₀ + 1) → ℝ | ∀ i, 0 < t' i} =
                    ⋂ i ∈ (Set.univ : Set (Fin (m₀ + 1))), (fun p : Fin (m₀ + 1) → ℝ => p i) ⁻¹' Set.Ioi 0 by
                  ext; simp]
                exact (Filter.biInter_mem Set.finite_univ).mpr fun i _ =>
                  (continuous_apply i).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (htStar_pos i))
              have hpref_nhds : {t' : Fin (m₀ + 1) → ℝ |
                  ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < dpVorPrefix t' k} ∈ nhds tStar := by
                rw [show {t' : Fin (m₀ + 1) → ℝ | ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < dpVorPrefix t' k} =
                    ⋂ k ∈ {k : Fin (m₀ + 1) | k.1 + 1 < m₀ + 1}, {t' | F k < dpVorPrefix t' k} by ext; simp]
                refine (Filter.biInter_mem (Set.toFinite _)).mpr fun k hk => ?_
                have hcont_at : ContinuousAt (fun t' => dpVorPrefix t' k) tStar :=
                  (dpVorPrefix_continuousOn k).continuousAt hpos_nhds
                exact hcont_at.preimage_mem_nhds (Ioi_mem_nhds (hstrict k hk))
              exact Filter.inter_mem hpos_nhds hpref_nhds
            rcases Metric.mem_nhds_iff.mp hU_mem with ⟨ε, hε_pos, hball⟩
            refine ⟨ε / 2, by linarith, fun t' ht' => ?_⟩
            have hmem_ball : t' ∈ Metric.ball tStar ε := by
              rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
              intro i
              rw [Real.dist_eq]
              exact (ht' i).trans_lt (by linarith)
            have hu := hball hmem_ball
            exact ⟨hu.1, fun k hk => (hu.2 k hk).le⟩
          rcases hex_δ with ⟨δ, hδ_pos, hδ⟩
          refine ⟨htStar_pos, htStar_2, htStar_3, δ, hδ_pos, ?_⟩
          intro t' hclose hdp_ge h2' h3'
          have ⟨hpos', hpref_strict'⟩ := hδ t' hclose
          refine htStar_opt t' hpos' h2' h3' fun k => ?_
          by_cases hk : k.1 + 1 < m₀ + 1
          · exact hpref_strict' k hk
          · have hk_eq : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
            subst hk_eq
            have h1 := htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩
            rw [dpVorPrefix_last] at h1 ⊢
            exact h1.trans hdp_ge
        have hanti := antitone_of_local_min_vor2d hloc
        have hsingle := vor2d_single_block_bound_n3 (Nat.succ_pos m₀) tStar htStar_pos hanti htStar_2 htStar_3
        have hdp_all := hdp ⟨0, Nat.succ_pos m₀⟩ ⟨m₀, Nat.lt_succ_self m₀⟩ (Nat.zero_le _)
        have hlen : m₀ - 0 + 1 = m₀ + 1 := by omega
        rw [hlen] at hdp_all
        have hpf0 : prevFR F ⟨0, Nat.succ_pos m₀⟩ = 0 := rfl
        have hpp0 : prevPR P ⟨0, Nat.succ_pos m₀⟩ = 1 := rfl
        rw [hpf0, hpp0, sub_zero, one_mul] at hdp_all
        have hC_le : vor2dBlockConstN3 (m₀ + 1) ≤ C (m₀ + 1) := hC (m₀ + 1) (Nat.succ_pos m₀) le_rfl
        have hF_le : F ⟨m₀, Nat.lt_succ_self m₀⟩ ≤ dpVor tStar := by
          simpa [dpVorPrefix_last] using htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩
        have hF_nn : 0 ≤ F ⟨m₀, Nat.lt_succ_self m₀⟩ := by
          have hF_pos : ∀ j : Fin (m₀ + 1), 0 < F j := by
            intro j
            have hrec : ∀ k : ℕ, (hk : k < m₀ + 1) → 0 < F ⟨k, hk⟩ := by
              intro k
              induction k with
              | zero => intro _; exact hF0
              | succ k ih =>
                intro hk
                have h1 := hF_strict ⟨k + 1, hk⟩
                have hprev : prevFR F ⟨k + 1, hk⟩ = F ⟨k, by omega⟩ := by
                  rw [prevFR_eq_pred F ⟨k + 1, hk⟩ (by dsimp; omega)]; rfl
                rw [hprev] at h1
                exact (ih (by omega)).trans h1
            exact hrec j.1 j.isLt
          exact (hF_pos ⟨m₀, Nat.lt_succ_self m₀⟩).le
        have hpow_le : F ⟨m₀, Nat.lt_succ_self m₀⟩ ^ (m₀ + 1) ≤ (dpVor tStar) ^ (m₀ + 1) :=
          pow_le_pow_left₀ hF_nn hF_le (m₀ + 1)
        have hP_le : P ⟨m₀, Nat.lt_succ_self m₀⟩ * vor2dBlockConstN3 (m₀ + 1) ≤
            vor2dBlockConstN3 (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
          calc P ⟨m₀, Nat.lt_succ_self m₀⟩ * vor2dBlockConstN3 (m₀ + 1)
              ≤ P ⟨m₀, Nat.lt_succ_self m₀⟩ * C (m₀ + 1) :=
                mul_le_mul_of_nonneg_left hC_le (hP_pos _).le
            _ ≤ F ⟨m₀, Nat.lt_succ_self m₀⟩ ^ (m₀ + 1) := hdp_all
            _ ≤ (dpVor tStar) ^ (m₀ + 1) := hpow_le
            _ ≤ vor2dBlockConstN3 (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := hsingle
        have hC_pos : 0 < vor2dBlockConstN3 (m₀ + 1) := vor2dBlockConstN3_pos (Nat.succ_pos m₀)
        nlinarith

/-- Pure-`ℕ` denominator-free 2D-Block Voronoi + HKZ-3 pooling checker using `vor2dCert16N3`. -/
def checkPoolVor2DNatN3 (m : ℕ) (FsNat PsNat : Fin m → ℕ) : Bool :=
  decide (∀ j : Fin m, prevNat FsNat j < FsNat j) &&
  decide (∀ i : Fin m, 0 < PsNat i) &&
  decide (∀ a b : Fin m, a ≤ b →
    PsNat b * vor2dCert16N3 (b.1 - a.1 + 1) ≤
      prevProdNat PsNat a * (FsNat b - prevNat FsNat a) ^ (b.1 - a.1 + 1))

/-- **Soundness of `checkPoolVor2DNatN3` (`prod_ge_of_checkPoolVor2DNatN3`):**
Drop-in Wave N3 replacement for `Voronoi2DPooling.prod_ge_of_checkPoolVor2DNat` (`1 ≤ m ≤ 16`),
using `vor2dCert16N3` (`2.92x` to `11.82x` tighter for `L = 9..16`). -/
theorem prod_ge_of_checkPoolVor2DNatN3 {m : ℕ} (FsNat PsNat : Fin m → ℕ)
    (hm0 : 0 < m) (hm16 : m ≤ 16)
    (hchk : checkPoolVor2DNatN3 m FsNat PsNat = true)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, (FsNat k : ℝ) / (hkz3Scale : ℝ) ≤ dpVorPrefix t k) :
    (PsNat ⟨m - 1, by omega⟩ : ℝ) / (hkz3Scale : ℝ) ^ m ≤ ∏ i : Fin m, t i := by
  unfold checkPoolVor2DNatN3 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hF_nat, hP_nat⟩, hdp_nat⟩
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) := by norm_num [hkz3Scale]
  let F : Fin m → ℝ := fun j => (FsNat j : ℝ) / (hkz3Scale : ℝ)
  let P : Fin m → ℝ := fun j => (PsNat j : ℝ) / (hkz3Scale : ℝ) ^ (j.1 + 1)
  have hprod := prod_ge_of_dp_vor2d_n3 hm0 F P (fun L => (vor2dCert16N3 L : ℝ))
    (fun j => by
      have h := hF_nat j
      dsimp only [F, prevFR, prevNat] at h ⊢
      split_ifs with h0
      · exact div_pos (Nat.cast_pos.mpr (by simpa [h0] using h)) hS_pos
      · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by simpa [h0] using h)) hS_pos)
    (fun i => div_pos (Nat.cast_pos.mpr (hP_nat i)) (pow_pos hS_pos _))
    (fun L hL1 hLm => by
      have h16 : L ≤ 16 := hLm.trans hm16
      simp [vor2dBlockConstN3, h16])
    (fun a b hab => by
      have hnat := hdp_nat a b hab
      have hreal : (PsNat b : ℝ) * (vor2dCert16N3 (b.1 - a.1 + 1) : ℝ) ≤
          (prevProdNat PsNat a : ℝ) * ((FsNat b - prevNat FsNat a : ℕ) : ℝ) ^ (b.1 - a.1 + 1) := by
        exact_mod_cast hnat
      have hle_ab : prevNat FsNat a ≤ FsNat b := by
        have hmono : ∀ (x y : Fin m), x ≤ y → FsNat x ≤ FsNat y := by
          intro x y hxy
          have hstep : ∀ d : ℕ, ∀ (hx : x.1 + d < m), FsNat x ≤ FsNat ⟨x.1 + d, hx⟩ := by
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ih =>
              intro hx
              have h1 := hF_nat ⟨x.1 + d + 1, hx⟩
              have hpn : prevNat FsNat ⟨x.1 + d + 1, hx⟩ = FsNat ⟨x.1 + d, by omega⟩ := by
                rw [prevNat_eq_pred FsNat ⟨x.1 + d + 1, hx⟩ (by dsimp; omega)]; rfl
              rw [hpn] at h1
              exact (ih (by omega)).trans (le_of_lt h1)
          have h := hstep (y.1 - x.1) (by omega)
          have heq : (⟨x.1 + (y.1 - x.1), by omega⟩ : Fin m) = y := Fin.ext (by dsimp; omega)
          rwa [heq] at h
        dsimp only [prevNat]
        split_ifs with ha0
        · exact Nat.zero_le _
        · exact (le_of_lt (by simpa [prevNat, ha0] using hF_nat a)).trans (hmono a b hab)
      rw [Nat.cast_sub hle_ab] at hreal
      have hF_diff : F b - prevFR F a = ((FsNat b : ℝ) - (prevNat FsNat a : ℝ)) / (hkz3Scale : ℝ) := by
        dsimp only [F, prevFR, prevNat]
        split_ifs with ha0
        · simp
        · ring
      rw [hF_diff, div_pow]
      by_cases ha0 : a.1 = 0
      · have hlen : b.1 - a.1 + 1 = b.1 + 1 := by omega
        rw [prevPR_eq_one P a ha0, one_mul, hlen]
        rw [prevProdNat_eq_one PsNat a ha0, Nat.cast_one, one_mul, hlen] at hreal
        dsimp only [P]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hreal (pow_pos hS_pos _).le
      · rw [prevPR_eq_pred P a ha0]
        rw [prevProdNat_eq_pred PsNat a ha0] at hreal
        dsimp only [P]
        have hexp : (a.1 - 1 + 1) + (b.1 - a.1 + 1) = b.1 + 1 := by omega
        rw [div_mul_eq_mul_div, div_mul_div_comm, ← pow_add, hexp]
        exact div_le_div_of_nonneg_right hreal (pow_pos hS_pos _).le)
    t ht_pos ht2 ht3 hpref
  have hm_sub : m - 1 + 1 = m := by omega
  simpa [P, hm_sub] using hprod

end Vor2DN3Pooling

/-! ## §3  Block-Anisotropic 2D-Voronoi Subspace Rounding (`voronoi2_aniso_block_bound`) -/

section BlockAnisoVor2D

/-- **Block-Anisotropic 2D-Voronoi Subspace Rounding (`voronoi2_aniso_block_bound`):**
For any orthogonal pair `(g₀, g₁)` (`‖g₀‖² = t₀ > 0`, `‖g₁‖² = t₁ > 0`, `t₁ ≤ t₀`),
Gauss-reduced `v = g₁ + μ • g₀` (`|μ| ≤ 1/2`, `t₀ ≤ t₁ + μ² t₀`), any subspace `E₁`,
and any anisotropy parameter `0 < α ≤ 1`, every target `a₀ • g₀ + a₁ • g₁` admits integer
shifts `k₀, k₁ : ℤ` such that the residual `r = (a₀ • g₀ + a₁ • g₁) - k₀ • g₀ - k₁ • v` satisfies:
`4 * (α² * ‖r‖² + (1 - α²) * ‖P_{E₁} r‖²) ≤ (α² + (1 - α²) * (p₀ + p₁)) * φ₂(t₀, t₁)`,
where `p_i = ‖P_{E₁} g_i‖² / t_i`. -/
theorem voronoi2_aniso_block_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g0 g1 : E} {μ α : ℝ}
    (horth : inner ℝ g0 g1 = 0)
    (ht0 : 0 < ‖g0‖ ^ 2) (ht1 : 0 < ‖g1‖ ^ 2)
    (hle : ‖g1‖ ^ 2 ≤ ‖g0‖ ^ 2) (hμ : |μ| ≤ 1 / 2)
    (hgauss : ‖g0‖ ^ 2 ≤ ‖g1‖ ^ 2 + μ ^ 2 * ‖g0‖ ^ 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E₁ : Submodule ℝ E) [E₁.HasOrthogonalProjection] (a0 a1 : ℝ) :
    let p0 : ℝ := ‖E₁.starProjection g0‖ ^ 2 / ‖g0‖ ^ 2
    let p1 : ℝ := ‖E₁.starProjection g1‖ ^ 2 / ‖g1‖ ^ 2
    ∃ k0 k1 : ℤ,
      let r : E := (a0 • g0 + a1 • g1) - (k0 : ℝ) • g0 - (k1 : ℝ) • (g1 + μ • g0)
      4 * (α ^ 2 * ‖r‖ ^ 2 + (1 - α ^ 2) * ‖E₁.starProjection r‖ ^ 2) ≤
        (α ^ 2 + (1 - α ^ 2) * (p0 + p1)) * phi2Voronoi (‖g0‖ ^ 2) (‖g1‖ ^ 2) := by
  intro p0 p1
  obtain ⟨k0, k1, hvor, _⟩ := voronoi2_gauss_bound ht0 ht1 hle hμ hgauss a0 a1
  refine ⟨k0, k1, ?_⟩
  set c0 : ℝ := a0 - (k0 : ℝ) - (k1 : ℝ) * μ
  set c1 : ℝ := a1 - (k1 : ℝ)
  set r : E := (a0 • g0 + a1 • g1) - (k0 : ℝ) • g0 - (k1 : ℝ) • (g1 + μ • g0)
  have hr_eq : r = c0 • g0 + c1 • g1 := by
    dsimp only [r, c0, c1]
    rw [smul_add, smul_smul, sub_smul, sub_smul, sub_smul]
    abel
  have hr_norm : ‖r‖ ^ 2 = c0 ^ 2 * ‖g0‖ ^ 2 + c1 ^ 2 * ‖g1‖ ^ 2 := by
    rw [hr_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, horth]
    ring
  have hproj_le : ‖E₁.starProjection r‖ ^ 2 ≤ ‖r‖ ^ 2 * (p0 + p1) := by
    have hlin : E₁.starProjection r = c0 • E₁.starProjection g0 + c1 • E₁.starProjection g1 := by
      rw [hr_eq, map_add, map_smul, map_smul]
    have htri : ‖E₁.starProjection r‖ ≤ |c0| * ‖E₁.starProjection g0‖ + |c1| * ‖E₁.starProjection g1‖ := by
      rw [hlin]
      calc ‖c0 • E₁.starProjection g0 + c1 • E₁.starProjection g1‖
          ≤ ‖c0 • E₁.starProjection g0‖ + ‖c1 • E₁.starProjection g1‖ := norm_add_le _ _
        _ = |c0| * ‖E₁.starProjection g0‖ + |c1| * ‖E₁.starProjection g1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq1 : ‖E₁.starProjection r‖ ^ 2 ≤
        (|c0| * ‖E₁.starProjection g0‖ + |c1| * ‖E₁.starProjection g1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hp0_eq : ‖E₁.starProjection g0‖ ^ 2 = p0 * ‖g0‖ ^ 2 := by
      dsimp only [p0]; exact (div_mul_cancel₀ _ ht0.ne').symm
    have hp1_eq : ‖E₁.starProjection g1‖ ^ 2 = p1 * ‖g1‖ ^ 2 := by
      dsimp only [p1]; exact (div_mul_cancel₀ _ ht1.ne').symm
    -- 2-term Cauchy–Schwarz: `(u0 * v0 + u1 * v1)^2 ≤ (u0^2 + u1^2) * (v0^2 + v1^2)`
    have hcs : (|c0| * ‖E₁.starProjection g0‖ + |c1| * ‖E₁.starProjection g1‖) ^ 2 ≤
        (c0 ^ 2 * ‖g0‖ ^ 2 + c1 ^ 2 * ‖g1‖ ^ 2) * (p0 + p1) := by
      have h0 : 0 ≤ (|c0| * ‖g0‖ * Real.sqrt p1 - |c1| * ‖g1‖ * Real.sqrt p0) ^ 2 := sq_nonneg _
      have hp0_nn : 0 ≤ p0 := by dsimp only [p0]; positivity
      have hp1_nn : 0 ≤ p1 := by dsimp only [p1]; positivity
      have hpg0 : ‖E₁.starProjection g0‖ = ‖g0‖ * Real.sqrt p0 := by
        have h1 : ‖E₁.starProjection g0‖ ^ 2 = (‖g0‖ * Real.sqrt p0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hp0_nn, hp0_eq]; ring
        have h2 : 0 ≤ ‖g0‖ * Real.sqrt p0 := by positivity
        nlinarith [norm_nonneg (E₁.starProjection g0)]
      have hpg1 : ‖E₁.starProjection g1‖ = ‖g1‖ * Real.sqrt p1 := by
        have h1 : ‖E₁.starProjection g1‖ ^ 2 = (‖g1‖ * Real.sqrt p1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hp1_nn, hp1_eq]; ring
        have h2 : 0 ≤ ‖g1‖ * Real.sqrt p1 := by positivity
        nlinarith [norm_nonneg (E₁.starProjection g1)]
      rw [hpg0, hpg1]
      have hsq_id :
          (c0 ^ 2 * ‖g0‖ ^ 2 + c1 ^ 2 * ‖g1‖ ^ 2) * (p0 + p1) -
            (|c0| * (‖g0‖ * Real.sqrt p0) + |c1| * (‖g1‖ * Real.sqrt p1)) ^ 2 =
          (|c0| * ‖g0‖ * Real.sqrt p1 - |c1| * ‖g1‖ * Real.sqrt p0) ^ 2 := by
        set sp0 : ℝ := Real.sqrt p0
        set sp1 : ℝ := Real.sqrt p1
        have hp0_eq' : p0 = sp0 ^ 2 := (Real.sq_sqrt hp0_nn).symm
        have hp1_eq' : p1 = sp1 ^ 2 := (Real.sq_sqrt hp1_nn).symm
        have h3 : |c0| ^ 2 = c0 ^ 2 := sq_abs c0
        have h4 : |c1| ^ 2 = c1 ^ 2 := sq_abs c1
        rw [hp0_eq', hp1_eq', ← h3, ← h4]
        ring
      linarith
    rw [hr_norm]; exact hsq1.trans hcs
  have h1mα : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hcomb : α ^ 2 * ‖r‖ ^ 2 + (1 - α ^ 2) * ‖E₁.starProjection r‖ ^ 2 ≤
      (α ^ 2 + (1 - α ^ 2) * (p0 + p1)) * ‖r‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hproj_le h1mα
    linarith
  have hcoeff_nn : 0 ≤ α ^ 2 + (1 - α ^ 2) * (p0 + p1) := by
    have hp0_nn : 0 ≤ p0 := by dsimp only [p0]; positivity
    have hp1_nn : 0 ≤ p1 := by dsimp only [p1]; positivity
    nlinarith
  have h4r : 4 * ‖r‖ ^ 2 ≤ phi2Voronoi (‖g0‖ ^ 2) (‖g1‖ ^ 2) := by
    rw [hr_norm]; exact hvor
  calc 4 * (α ^ 2 * ‖r‖ ^ 2 + (1 - α ^ 2) * ‖E₁.starProjection r‖ ^ 2)
      ≤ (α ^ 2 + (1 - α ^ 2) * (p0 + p1)) * (4 * ‖r‖ ^ 2) := by linarith
    _ ≤ (α ^ 2 + (1 - α ^ 2) * (p0 + p1)) * phi2Voronoi (‖g0‖ ^ 2) (‖g1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4r hcoeff_nn

end BlockAnisoVor2D

end LonelyRunner.Hkz3VoronoiN3
