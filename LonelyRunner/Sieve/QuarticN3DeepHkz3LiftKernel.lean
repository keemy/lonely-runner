module

public import LonelyRunner.Sieve.QuarticN3DeepKernel

@[expose] public section

/-! # Wave N3-W4 Pure-Kernel 3-Step HKZ-3 Lift & Pure-Isotropic `Vor2D` Kernel (`QuarticN3DeepHkz3LiftKernel`)

100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`,
zero `native_decide`, zero `unsafe`, zero `partial`) strictly additive Wave N3-W4 kernel layered
on top of `QuarticN3DeepKernel` and `Hkz3VoronoiN3`:

1. **§1  3-Step HKZ-3 Tail, Exact Adjacent-Pair, & Adjacent-Triple Constants:**
   - Reuses `Hkz3VoronoiN3.hkz3TailConstN3` (`+3.1%..+19.2%` over `QuarticN2Kernel.hkz3TailConst`
     on `L = 4..16`, `c(13): 3.911 -> 4.603`), proving `hkz3TailConst_le_hkz3TailConstN3` (zero
     regression ∀ `L`).
   - Proves `hkz3AdjConstN3Exact` (`L = 4..16` via the exact 3-step HKZ-3 inequality
     `2 (c - 1)^2 (c_1 - 1) ≤ c_2 (c_1 - c)^2`, beating BOTH `hkz3AdjConst` AND `hkz3AdjConstN3`,
     up to `+14.9%` at `L = 13`: `2.2348 -> 2.5660`).
   - Proves `hkz3Adj3ConstN3` (`1 + (1 / 4) * (hkz3TailConstN3 (L - 2) - 1)`, up to `+9.1%` at
     `L = 13`: `1.7104 -> 1.8653`).
2. **§2  Upgraded 3-Step HKZ-3 Anisotropic Lifts:**
   - `liftAniso1Hkz3N3Q` + `lift_aniso1_hkz3_n3_sound`,
   - `liftAniso2Hkz3N3ExactQ` + `lift_aniso2_hkz3_n3_exact_sound`,
   - `liftAniso3Hkz3N3ExactQ` + `lift_aniso3_hkz3_n3_exact_sound`,
   - `checkLiftCoupledD1Hkz3N3Q` + `lift_coupled_d1_hkz3_n3_sound`.
3. **§3  Upgraded Anisotropic Cell Closure Lemmas (3-Step HKZ-3 Lifts):**
   - Full upgraded soundness across `s = j - 1`, `s = j - 2`, `s = j - 3`, heavy rank-2 flats
     (`.base` & `.sharp`), and heavy rank-3 flats (`.base` & `.sharp`).
4. **§4  Purely-Isotropic `Vor2D` (`vor2dCert16N3`) & `QuarticRppN3DeepHkz3Entry`:**
   - `isPureIsoAnisoN3Deep`: detects `.anisoN3Deep` / `.anisoN3DeepHkz3` entries whose active
     branches never invoke anisotropic Babai or flat covers, unlocking **zero-loss** `vor2dCert16N3`
     pooling (`mode == .vor2D`) via `rpp_anisoN3Deep_pureIso_closure_qC`!
   - `QuarticRppN3DeepHkz3Entry`: `.deep e` (tags `0..3`, 100% verbatim `QCert3Deep`) and
     `.anisoN3DeepHkz3` (tag `4`, identical payload to tag `3`, upgraded 3-step HKZ-3 lifts!).
5. **§5  Sharded Descending-`B` Ladder, PDD Monotonicity Transfer, & Top-Level Endpoints:**
   - `WIntervalChainN3DeepHkz3`, `WTailLayerN3DeepHkz3`, `WRegionN3DeepHkz3`, `N3DeepHkz3Shard`,
     `N3DeepHkz3ShardedRound`, `N3DeepHkz3ShardedRoundValid`, `N3DeepHkz3ShardedLadderValid`,
   - `n3DeepHkz3Shard_check_mono_pdd`, `n3DeepHkz3ShardedLadderValid_mono_pdd`,
   - `log_speedProd_lt_of_n3DeepHkz3_sharded_round`, `log_speedProd_lt_of_n3DeepHkz3_sharded_ladder`,
   - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_log_lb`,
     `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert`,
     `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper`.
-/

namespace LonelyRunner.QuarticN3DeepHkz3LiftKernel

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost LonelyRunner.Hkz3VoronoiN3
open LonelyRunner.Rank3FlatShiftN3 LonelyRunner.QuarticBoostN2Fusion
open LonelyRunner.QuarticN3Kernel LonelyRunner.Rank3DeepShiftN3
open LonelyRunner.QuarticN3DeepKernel

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  3-Step HKZ-3 Tail, Exact Adjacent-Pair, & Adjacent-Triple Constants -/

section Hkz3LiftConstsN3

/-- Exact 3-step HKZ-3 adjacent-pair lower-bound table `hkz3AdjConstN3Exact L` (`L = 2..16`),
certified via the sharp 3-step HKZ-3 inequality `2 (c - 1)² (c₁ - 1) ≤ c₂ (c₁ - c)²`
where `c₁ = hkz3TailConstN3 (L - 1)` and `c₂ = hkz3TailConstN3 (L - 2)`.
Strictly improves both `QuarticN2Kernel.hkz3AdjConst` and `Hkz3VoronoiN3.hkz3AdjConstN3` on
`L = 4..16` (up to `+14.9%` at `L = 13`: `2.2348 -> 2.5660`). -/
def hkz3AdjConstN3Exact : ℕ → ℚ
  | 0  => 0
  | 1  => 0
  | 2  => 1
  | 3  => 4 / 3
  | 4  => 1623 / 1000
  | 5  => 1842 / 1000
  | 6  => 2021 / 1000
  | 7  => 2161 / 1000
  | 8  => 2273 / 1000
  | 9  => 2361 / 1000
  | 10 => 2431 / 1000
  | 11 => 2487 / 1000
  | 12 => 2531 / 1000
  | 13 => 2566 / 1000
  | 14 => 2594 / 1000
  | 15 => 2616 / 1000
  | 16 => 2634 / 1000
  | L + 17 => 1 + (3 / 7) * (hkz3TailConstN3 (L + 16) - 1)

/-- Upgraded 3-step HKZ-3 adjacent-triple lower-bound constant `hkz3Adj3ConstN3 L`,
using `Hkz3VoronoiN3.hkz3TailConstN3 (L - 2)` for `L ≥ 4` (up to `+9.1%` over
`Rank3FlatShiftN3.hkz3Adj3Const` at `L = 13`: `1.7104 -> 1.8653`). -/
def hkz3Adj3ConstN3 : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | L + 4 => 1 + (1 / 4) * (hkz3TailConstN3 (L + 2) - 1)

private theorem hkz3TailConst_le_hkz3TailConstN3_le16 :
    ∀ k : Fin 17, hkz3TailConst k.1 ≤ hkz3TailConstN3 k.1 := by
  decide +kernel

/-- Zero-regression monotonicity: `hkz3TailConst L ≤ hkz3TailConstN3 L` for ALL `L : ℕ`. -/
theorem hkz3TailConst_le_hkz3TailConstN3 : ∀ L : ℕ, hkz3TailConst L ≤ hkz3TailConstN3 L := by
  intro L
  induction L with
  | zero => exact hkz3TailConst_le_hkz3TailConstN3_le16 ⟨0, by decide⟩
  | succ L' ih =>
    by_cases h16 : L' + 1 ≤ 16
    · exact hkz3TailConst_le_hkz3TailConstN3_le16 ⟨L' + 1, by omega⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, L' + 1 = k + 17 := ⟨L' + 1 - 17, by omega⟩
      have hL' : L' = k + 16 := by omega
      have h1 : hkz3TailConst (L' + 1) = 1 + (3 / 4 : ℚ) * hkz3TailConst L' := by
        have hk4 : L' + 1 = (k + 13) + 4 := by omega
        have hL4 : L' = (k + 13) + 3 := by omega
        rw [hk4, hL4]; rfl
      have h2 : hkz3TailConstN3 (L' + 1) = 1 + (3 / 4 : ℚ) * hkz3TailConstN3 L' := by
        rw [hk, hL']; rfl
      rw [h1, h2]
      linarith

private theorem hkz3AdjConstN3Exact_step_ok :
    ∀ k : Fin 13,
      let L := k.1 + 4
      let c := hkz3AdjConstN3Exact L
      let c1 := hkz3TailConstN3 (L - 1)
      let c2 := hkz3TailConstN3 (L - 2)
      (1 : ℚ) < c ∧ c < c1 ∧ (0 : ℚ) < c2 ∧
      2 * (c - 1) ^ 2 * (c1 - 1) ≤ c2 * (c1 - c) ^ 2 := by
  decide +kernel

private theorem hkz3AdjConstN3Exact_mono_le16 :
    ∀ k : Fin 17,
      hkz3AdjConst k.1 ≤ hkz3AdjConstN3Exact k.1 ∧
      hkz3AdjConstN3 k.1 ≤ hkz3AdjConstN3Exact k.1 := by
  decide +kernel

theorem hkz3AdjConstN3Exact_ge_one : ∀ L : ℕ, 2 ≤ L → (1 : ℚ) ≤ hkz3AdjConstN3Exact L := by
  intro L hL
  by_cases h16 : L ≤ 16
  · have hm := (hkz3AdjConstN3Exact_mono_le16 ⟨L, by omega⟩).1
    exact (hkz3AdjConst_ge_one L hL).trans hm
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, L = k + 17 := ⟨L - 17, by omega⟩
    have ht := hkz3TailConstN3_ge_one (k + 16) (by omega)
    rw [hk]; unfold hkz3AdjConstN3Exact; linarith

theorem hkz3AdjConstN3Exact_pos {L : ℕ} (hL : 2 ≤ L) : (0 : ℚ) < hkz3AdjConstN3Exact L :=
  lt_of_lt_of_le (by norm_num) (hkz3AdjConstN3Exact_ge_one L hL)

/-- Zero-regression monotonicity: `hkz3AdjConst L ≤ hkz3AdjConstN3Exact L` for ALL `L : ℕ`. -/
theorem hkz3AdjConst_le_hkz3AdjConstN3Exact (L : ℕ) :
    hkz3AdjConst L ≤ hkz3AdjConstN3Exact L := by
  by_cases h16 : L ≤ 16
  · exact (hkz3AdjConstN3Exact_mono_le16 ⟨L, by omega⟩).1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, L = k + 17 := ⟨L - 17, by omega⟩
    have hm := hkz3TailConst_le_hkz3TailConstN3 (k + 16)
    have h1 : hkz3AdjConst L = 1 + (3 / 7 : ℚ) * (hkz3TailConst (k + 16) - 1) := by
      have hk4 : L = (k + 13) + 4 := by omega
      have h16' : k + 16 = (k + 13) + 3 := by omega
      rw [hk4, h16']; rfl
    have h2 : hkz3AdjConstN3Exact L = 1 + (3 / 7 : ℚ) * (hkz3TailConstN3 (k + 16) - 1) := by
      rw [hk]; rfl
    rw [h1, h2]; linarith

/-- Zero-regression monotonicity: `hkz3AdjConstN3 L ≤ hkz3AdjConstN3Exact L` for ALL `L : ℕ`. -/
theorem hkz3AdjConstN3_le_hkz3AdjConstN3Exact (L : ℕ) :
    hkz3AdjConstN3 L ≤ hkz3AdjConstN3Exact L := by
  by_cases h16 : L ≤ 16
  · exact (hkz3AdjConstN3Exact_mono_le16 ⟨L, by omega⟩).2
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, L = k + 17 := ⟨L - 17, by omega⟩
    have h1 : hkz3AdjConstN3 L = 1 + (3 / 7 : ℚ) * (hkz3TailConstN3 (k + 16) - 1) := by
      have hk4 : L = (k + 13) + 4 := by omega
      have h16' : k + 16 = (k + 13) + 3 := by omega
      rw [hk4, h16']; rfl
    have h2 : hkz3AdjConstN3Exact L = 1 + (3 / 7 : ℚ) * (hkz3TailConstN3 (k + 16) - 1) := by
      rw [hk]; rfl
    rw [h1, h2]

theorem hkz3Adj3ConstN3_ge_one : ∀ L : ℕ, 3 ≤ L → (1 : ℚ) ≤ hkz3Adj3ConstN3 L
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num [hkz3Adj3ConstN3]
  | L + 4, _ => by
    have ht := hkz3TailConstN3_ge_one (L + 2) (by omega)
    unfold hkz3Adj3ConstN3; linarith

theorem hkz3Adj3ConstN3_pos {L : ℕ} (hL : 3 ≤ L) : (0 : ℚ) < hkz3Adj3ConstN3 L :=
  lt_of_lt_of_le (by norm_num) (hkz3Adj3ConstN3_ge_one L hL)

/-- Zero-regression monotonicity: `hkz3Adj3Const L ≤ hkz3Adj3ConstN3 L` for ALL `L : ℕ`. -/
theorem hkz3Adj3Const_le_hkz3Adj3ConstN3 : ∀ L : ℕ, hkz3Adj3Const L ≤ hkz3Adj3ConstN3 L
  | 0 => le_rfl
  | 1 => le_rfl
  | 2 => le_rfl
  | 3 => le_rfl
  | L + 4 => by
    unfold hkz3Adj3Const hkz3Adj3ConstN3
    have hm := hkz3TailConst_le_hkz3TailConstN3 (L + 2)
    linarith

/-- Sub-block slice corollary of `Hkz3VoronoiN3.hkz3_tail_sum_ge_n3`:
for any `a < b ≤ j`, `(hkz3TailConstN3 (b - a) : ℝ) * t a ≤ ∑ i : Fin (b - a), t (a + i)`. -/
theorem hkz3_subblock_tail_sum_ge_n3 {j a b : ℕ} (hab : a < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3TailConstN3 (b - a) : ℝ) * t ⟨a, by omega⟩ ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_tail_sum_ge_n3 (L := b - a) (by omega) t'
    (fun i => hpos ⟨a + i.1, by omega⟩)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := hkz ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx] using h1)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := h3 ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + i.1 + 2, by omega⟩ : Fin j) = ⟨a + (i.1 + 2), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx1, hidx2] using h1)
  simpa [t'] using h

/-- Elementary 3-step HKZ-3 adjacent-pair step lemma:
if `S₁ = t₁ + S₂`, `c₁ * t₁ ≤ S₁`, `c₂ * t₂ ≤ S₂`, `t₀² ≤ 2 t₁ t₂`,
`1 < c < c₁`, `0 < c₂`, and `2 (c - 1)² (c₁ - 1) ≤ c₂ (c₁ - c)²`, then
`c * (t₀ + t₁) ≤ t₀ + S₁`. -/
private theorem hkz3_adj_3step_of_rec {t0 t1 t2 S1 S2 c1 c2 c : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hS1_eq : S1 = t1 + S2)
    (h1 : c1 * t1 ≤ S1) (h2 : c2 * t2 ≤ S2)
    (h3 : t0 ^ 2 ≤ 2 * t1 * t2)
    (hc_gt1 : 1 < c) (hc_lt : c < c1) (hc2_pos : 0 < c2)
    (hrec : 2 * (c - 1) ^ 2 * (c1 - 1) ≤ c2 * (c1 - c) ^ 2) :
    c * (t0 + t1) ≤ t0 + S1 := by
  by_cases hcase : (c - 1) * (t0 + t1) ≤ (c1 - 1) * t1
  · linarith
  · push Not at hcase
    have hcm1 : 0 < c - 1 := by linarith
    have hc1mc : 0 < c1 - c := by linarith
    have hc1m1 : 0 < c1 - 1 := by linarith
    have hA : (c1 - c) * t1 < (c - 1) * t0 := by linarith
    have hB : (c1 - c) * (t0 + t1) < (c1 - 1) * t0 := by linarith
    have hprod1 : (c1 - c) ^ 2 * (t1 * (t0 + t1)) < (c - 1) * (c1 - 1) * t0 ^ 2 := by
      have h1pos : 0 < (c1 - c) * t1 := mul_pos hc1mc ht1
      have h2pos : 0 < (c - 1) * t0 := mul_pos hcm1 ht0
      have h3pos : 0 < (c1 - c) * (t0 + t1) := mul_pos hc1mc (by linarith)
      have hm := mul_lt_mul'' hA hB h1pos.le h3pos.le
      nlinarith
    have hprod2 : 2 * (c - 1) * (c1 - c) ^ 2 * (t1 * (t0 + t1)) <
        (2 * (c - 1) ^ 2 * (c1 - 1)) * t0 ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hprod1 (by linarith : 0 < 2 * (c - 1))
      linarith
    have hle1 : (2 * (c - 1) ^ 2 * (c1 - 1)) * t0 ^ 2 ≤ (c2 * (c1 - c) ^ 2) * t0 ^ 2 :=
      mul_le_mul_of_nonneg_right hrec (sq_nonneg t0)
    have hle2 : (c2 * (c1 - c) ^ 2) * t0 ^ 2 ≤ (c2 * (c1 - c) ^ 2) * (2 * t1 * t2) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hc2_pos.le (sq_nonneg _))
    have hle3 : (c2 * (c1 - c) ^ 2) * (2 * t1 * t2) ≤ (c1 - c) ^ 2 * (2 * t1) * S2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (c1 - c)) (by linarith : 0 ≤ 2 * t1))
      linarith
    have hlt_S2 : (2 * t1 * (c1 - c) ^ 2) * ((c - 1) * (t0 + t1)) <
        (2 * t1 * (c1 - c) ^ 2) * S2 := by linarith
    have hpos_fac : 0 < 2 * t1 * (c1 - c) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hc1mc)
    have hle_S2 : (c - 1) * (t0 + t1) ≤ S2 := le_of_lt (lt_of_mul_lt_mul_left hlt_S2 hpos_fac.le)
    linarith

/-- **Sharp 3-Step HKZ-3 Adjacent-Pair Inequality (`hkz3_adj_sum_ge_n3Exact`):**
For every `L ≥ 2` and positive HKZ-3 sequence `t : Fin L → ℝ`,
`(hkz3AdjConstN3Exact L : ℝ) * (t 0 + t 1) ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_adj_sum_ge_n3Exact {L : ℕ} (hL : 2 ≤ L) (t : Fin L → ℝ)
    (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3AdjConstN3Exact L : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤ ∑ i : Fin L, t i := by
  by_cases hlt4 : L < 4
  · have heq : hkz3AdjConstN3Exact L = hkz3AdjConstN3 L := by
      interval_cases L <;> rfl
    rw [heq]
    exact hkz3_adj_sum_ge_n3 hL t hpos hkz h3
  · by_cases h16 : L ≤ 16
    · obtain ⟨L', hL'⟩ : ∃ L' : ℕ, L = L' + 4 := ⟨L - 4, by omega⟩
      subst hL'
      let t1 : Fin (L' + 3) → ℝ := fun i => t i.succ
      let t2 : Fin (L' + 2) → ℝ := fun i => t1 i.succ
      have htail1 := hkz3_tail_sum_ge_n3 (L := L' + 3) (by omega) t1
        (fun i => hpos i.succ)
        (fun i h => hkz i.succ (by simpa using h))
        (fun i h => h3 i.succ (by simpa using h))
      have htail2 := hkz3_tail_sum_ge_n3 (L := L' + 2) (by omega) t2
        (fun i => hpos i.succ.succ)
        (fun i h => hkz i.succ.succ (by simpa using h))
        (fun i h => h3 i.succ.succ (by simpa using h))
      have hsum1 : ∑ i : Fin (L' + 4), t i = t ⟨0, by omega⟩ + ∑ i : Fin (L' + 3), t1 i :=
        Fin.sum_univ_succ t
      have hsum2 : ∑ i : Fin (L' + 3), t1 i = t ⟨1, by omega⟩ + ∑ i : Fin (L' + 2), t2 i :=
        Fin.sum_univ_succ t1
      have hok := hkz3AdjConstN3Exact_step_ok ⟨L', by omega⟩
      dsimp only at hok
      have hsub1 : L' + 4 - 1 = L' + 3 := by omega
      have hsub2 : L' + 4 - 2 = L' + 2 := by omega
      rw [hsub1, hsub2] at hok
      have hc_gt1 : (1 : ℝ) < (hkz3AdjConstN3Exact (L' + 4) : ℝ) := by exact_mod_cast hok.1
      have hc_lt : (hkz3AdjConstN3Exact (L' + 4) : ℝ) < (hkz3TailConstN3 (L' + 3) : ℝ) := by
        exact_mod_cast hok.2.1
      have hc2_pos : (0 : ℝ) < (hkz3TailConstN3 (L' + 2) : ℝ) := by exact_mod_cast hok.2.2.1
      have hrecR : 2 * ((hkz3AdjConstN3Exact (L' + 4) : ℝ) - 1) ^ 2 *
          ((hkz3TailConstN3 (L' + 3) : ℝ) - 1) ≤
          (hkz3TailConstN3 (L' + 2) : ℝ) *
            ((hkz3TailConstN3 (L' + 3) : ℝ) - (hkz3AdjConstN3Exact (L' + 4) : ℝ)) ^ 2 := by
        exact_mod_cast hok.2.2.2
      have h012 : (t ⟨0, by omega⟩) ^ 2 ≤ 2 * t ⟨1, by omega⟩ * t ⟨2, by omega⟩ :=
        h3 ⟨0, by omega⟩ (by dsimp; omega)
      rw [hsum1]
      exact hkz3_adj_3step_of_rec (hpos ⟨0, by omega⟩) (hpos ⟨1, by omega⟩) hsum2
        htail1 htail2 h012 hc_gt1 hc_lt hc2_pos hrecR
    · have heq : hkz3AdjConstN3Exact L = hkz3AdjConstN3 L := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, L = k + 17 := ⟨L - 17, by omega⟩
        have hk4 : L = (k + 13) + 4 := by omega
        have h16' : k + 16 = (k + 13) + 3 := by omega
        rw [hk]; unfold hkz3AdjConstN3Exact
        have : hkz3AdjConstN3 (k + 17) = 1 + (3 / 7 : ℚ) * (hkz3TailConstN3 (k + 16) - 1) := by
          rw [← hk, hk4, h16']; rfl
        rw [this]
      rw [heq]
      exact hkz3_adj_sum_ge_n3 hL t hpos hkz h3

/-- Sub-block slice corollary of `hkz3_adj_sum_ge_n3Exact`. -/
theorem hkz3_subblock_adj_sum_ge_n3Exact {j a b : ℕ} (hab : a + 1 < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3AdjConstN3Exact (b - a) : ℝ) * (t ⟨a, by omega⟩ + t ⟨a + 1, by omega⟩) ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_adj_sum_ge_n3Exact (L := b - a) (by omega) t'
    (fun i => hpos ⟨a + i.1, by omega⟩)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := hkz ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx] using h1)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := h3 ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + i.1 + 2, by omega⟩ : Fin j) = ⟨a + (i.1 + 2), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx1, hidx2] using h1)
  simpa [t'] using h

/-- **Upgraded 3-Step HKZ-3 Adjacent-Triple Sum Inequality (`hkz3_adj3_sum_ge_n3`):**
For every `L ≥ 3` and positive HKZ-3 sequence `t : Fin L → ℝ`,
`(hkz3Adj3ConstN3 L : ℝ) * (t 0 + t 1 + t 2) ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_adj3_sum_ge_n3 {L : ℕ} (hL : 3 ≤ L) (t : Fin L → ℝ)
    (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3Adj3ConstN3 L : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩) ≤
      ∑ i : Fin L, t i := by
  match L with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 =>
    rw [Fin.sum_univ_three]
    norm_num [hkz3Adj3ConstN3]
  | L' + 4 =>
    let t' : Fin (L' + 2) → ℝ := fun i => t ⟨i.1 + 2, by omega⟩
    have htail := hkz3_tail_sum_ge_n3 (L := L' + 2) (by omega) t'
      (fun i => hpos ⟨i.1 + 2, by omega⟩)
      (fun i hi => by
        have h1 := hkz ⟨i.1 + 2, by omega⟩ (by dsimp; omega)
        have hidx : (⟨i.1 + 2 + 1, by omega⟩ : Fin (L' + 4)) = ⟨(i.1 + 1) + 2, by omega⟩ :=
          Fin.ext (show i.1 + 2 + 1 = (i.1 + 1) + 2 by omega)
        simpa [t', hidx] using h1)
      (fun i hi => by
        have h1 := h3 ⟨i.1 + 2, by omega⟩ (by dsimp; omega)
        have hidx1 : (⟨i.1 + 2 + 1, by omega⟩ : Fin (L' + 4)) = ⟨(i.1 + 1) + 2, by omega⟩ :=
          Fin.ext (show i.1 + 2 + 1 = (i.1 + 1) + 2 by omega)
        have hidx2 : (⟨i.1 + 2 + 2, by omega⟩ : Fin (L' + 4)) = ⟨(i.1 + 2) + 2, by omega⟩ :=
          Fin.ext (show i.1 + 2 + 2 = (i.1 + 2) + 2 by omega)
        simpa [t', hidx1, hidx2] using h1)
    have h12 : 3 * t ⟨1, by omega⟩ ≤ 4 * t ⟨2, by omega⟩ :=
      hkz ⟨1, by omega⟩ (show 1 + 1 < L' + 4 by omega)
    have h012 : (t ⟨0, by omega⟩) ^ 2 ≤ 2 * t ⟨1, by omega⟩ * t ⟨2, by omega⟩ :=
      h3 ⟨0, by omega⟩ (show 0 + 2 < L' + 4 by omega)
    have ht0 : 0 < t ⟨0, by omega⟩ := hpos ⟨0, by omega⟩
    have ht2 : 0 < t ⟨2, by omega⟩ := hpos ⟨2, by omega⟩
    have ht0_le : 3 * t ⟨0, by omega⟩ ≤ 5 * t ⟨2, by omega⟩ := by
      have hsq : (3 * t ⟨0, by omega⟩) ^ 2 ≤ (5 * t ⟨2, by omega⟩) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (3 * t ⟨0, by omega⟩ - 5 * t ⟨2, by omega⟩)]
    have htriple : t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩ ≤ 4 * t ⟨2, by omega⟩ := by
      linarith
    have hsum : ∑ i : Fin (L' + 4), t i =
        t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + ∑ i : Fin (L' + 2), t' i := by
      rw [Fin.sum_univ_succ t, Fin.sum_univ_succ (fun i : Fin (L' + 3) => t i.succ)]
      have htail_eq : ∑ i : Fin (L' + 2), t i.succ.succ = ∑ i : Fin (L' + 2), t' i :=
        Finset.sum_congr rfl fun i _ => congrArg t (Fin.ext (by simp [Fin.succ]))
      have h0 : t (0 : Fin (L' + 4)) = t ⟨0, by omega⟩ := rfl
      have h1 : t (Fin.succ (0 : Fin (L' + 3))) = t ⟨1, by omega⟩ := rfl
      rw [h0, h1, htail_eq]; ring
    have hc_ge1 : (1 : ℝ) ≤ (hkz3TailConstN3 (L' + 2) : ℝ) := by
      exact_mod_cast hkz3TailConstN3_ge_one (L' + 2) (by omega)
    have h2_eq : t' ⟨0, by omega⟩ = t ⟨2, by omega⟩ := rfl
    rw [h2_eq] at htail
    rw [hsum]
    change ((1 + (1 / 4 : ℚ) * (hkz3TailConstN3 (L' + 2) - 1) : ℚ) : ℝ) *
      (t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩) ≤ _
    push_cast
    have hrest : ((hkz3TailConstN3 (L' + 2) : ℝ) - 1) * t ⟨2, by omega⟩ ≤
        ∑ i : Fin (L' + 2), t' i - t ⟨2, by omega⟩ := by linarith
    have hmul : (1 / 4 : ℝ) * ((hkz3TailConstN3 (L' + 2) : ℝ) - 1) *
        (t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩) ≤
        ((hkz3TailConstN3 (L' + 2) : ℝ) - 1) * t ⟨2, by omega⟩ := by nlinarith
    linarith

/-- Sub-block slice corollary of `hkz3_adj3_sum_ge_n3`. -/
theorem hkz3_subblock_adj3_sum_ge_n3 {j a b : ℕ} (hab : a + 2 < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3Adj3ConstN3 (b - a) : ℝ) * (t ⟨a, by omega⟩ + t ⟨a + 1, by omega⟩ + t ⟨a + 2, by omega⟩) ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_adj3_sum_ge_n3 (L := b - a) (by omega) t'
    (fun i => hpos ⟨a + i.1, by omega⟩)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := hkz ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx] using h1)
    (fun i hi => by
      have hi' := i.isLt
      have h1 := h3 ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + i.1 + 2, by omega⟩ : Fin j) = ⟨a + (i.1 + 2), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx1, hidx2] using h1)
  simpa [t'] using h

end Hkz3LiftConstsN3

/-! ## §2  Upgraded 3-Step HKZ-3 Anisotropic Lifts (`liftAniso{1,2,3}Hkz3N3*`) -/

section UpgradedHkz3LiftsN3

private theorem foldl_min_le_init_w4 {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem_w4 {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) {x : β} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (foldl_min_le_init_w4 f ys (min init (f x))).trans (min_le_right _ _)
    · exact ih (min init (f y)) hmem

private theorem fin_sum_split_w4 {j m : ℕ} (hm : m ≤ j) (t : Fin j → ℝ) :
    ∑ i : Fin j, t i =
      (∑ i : Fin m, t ⟨i.1, by omega⟩) + ∑ i : Fin (j - m), t ⟨m + i.1, by omega⟩ := by
  have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j => i.1 < m) t
  rw [← hsp]; congr 1
  · symm; refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  · symm; refine Finset.sum_bij (fun i _ => ⟨m + i.1, by omega⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
      (fun _ _ => rfl)

private theorem fin_prefix_split_w4 {j a b : ℕ} (hab : a ≤ b) (hbj : b ≤ j) (t : Fin j → ℝ) :
    ∑ i : Fin b, t ⟨i.1, by omega⟩ =
      (∑ i : Fin a, t ⟨i.1, by omega⟩) + ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  simpa using fin_sum_split_w4 (j := b) (m := a) hab (fun i => t ⟨i.1, by omega⟩)

private theorem prefix_floor_le_w4 {j m : ℕ} (hm : m < j) {t : Fin j → ℝ}
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩) :
    ((if m = 0 then (0 : ℚ) else prevFs.getD (m - 1) 0) : ℝ) ≤
      ∑ i : Fin m, t ⟨i.1, by omega⟩ := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    have h1 := hprev (m - 1) (by omega)
    have hsum_eq : ∑ i : Fin (m - 1 + 1), t ⟨i.1, by omega⟩ =
        ∑ i : Fin m, t ⟨i.1, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    exact h1.trans_eq hsum_eq

/-- Upgraded 3-step `d₁ = 1` anisotropic lift branch using `Hkz3VoronoiN3.hkz3TailConstN3`. -/
def liftAniso1BranchN3Q (j a : ℕ) (c1 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  let ct := hkz3TailConstN3 (j - a)
  (c1 + ((1 - alphaSq) / ct) * Fa) / (alphaSq + (1 - alphaSq) / ct)

/-- Upgraded 3-step `d₁ = 1` HKZ-3 anisotropic lift (`liftAniso1Hkz3N3Q`). -/
def liftAniso1Hkz3N3Q (j : ℕ) (c1 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  match j with
  | 0 => 0
  | j' + 1 =>
    (List.range j').foldl
      (fun acc k => min acc (liftAniso1BranchN3Q (j' + 1) (k + 1) c1 alphaSq prevFs))
      (liftAniso1BranchN3Q (j' + 1) 0 c1 alphaSq prevFs)

private theorem liftAniso1Hkz3N3Q_le_branch {j a : ℕ} (ha : a < j)
    (c1 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso1Hkz3N3Q j c1 alphaSq prevFs ≤ liftAniso1BranchN3Q j a c1 alphaSq prevFs := by
  cases j with
  | zero => omega
  | succ j' =>
    unfold liftAniso1Hkz3N3Q
    by_cases ha0 : a = 0
    · rw [ha0]; exact foldl_min_le_init_w4 _ _ _
    · have hmem : a - 1 ∈ List.range j' := List.mem_range.mpr (by omega)
      have h := foldl_min_le_mem_w4 (fun k => liftAniso1BranchN3Q (j' + 1) (k + 1) c1 alphaSq prevFs)
        (List.range j') (liftAniso1BranchN3Q (j' + 1) 0 c1 alphaSq prevFs) hmem
      have ha_eq : a - 1 + 1 = a := by omega
      rwa [ha_eq] at h

/-- **Soundness of `liftAniso1Hkz3N3Q` (`lift_aniso1_hkz3_n3_sound`):** -/
theorem lift_aniso1_hkz3_n3_sound {j : ℕ} (_hj : 1 ≤ j)
    {t : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    {c1 alphaSq : ℚ} (hα0 : (0 : ℚ) < alphaSq) (hα1 : alphaSq ≤ 1)
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    {a : Fin j}
    (hbind : (c1 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (alphaSq : ℝ)) * t a) :
    (liftAniso1Hkz3N3Q j c1 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_branch := liftAniso1Hkz3N3Q_le_branch a.isLt c1 alphaSq prevFs
  refine (Rat.cast_le.mpr hle_branch).trans ?_
  have hsplit := fin_sum_split_w4 (m := a.1) a.isLt.le t
  have htail := hkz3_subblock_tail_sum_ge_n3 (a := a.1) (b := j) a.isLt le_rfl t hpos hkz h3
  set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
  have hFa_le : (FaQ : ℝ) ≤ ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
    simpa [FaQ, apply_ite] using prefix_floor_le_w4 (t := t) a.isLt hprev
  set ct : ℝ := (hkz3TailConstN3 (j - a.1) : ℝ)
  have hct_pos : 0 < ct := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := j - a.1) (by omega))
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ct := by
    have : 0 ≤ (1 - (alphaSq : ℝ)) / ct := div_nonneg (by linarith) hct_pos.le
    linarith
  have hta_le : t a ≤ ((∑ i : Fin j, t i) - (FaQ : ℝ)) / ct := by
    rw [le_div_iff₀ hct_pos]
    have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
    rw [hta_eq] at htail
    linarith
  have hineq : (c1 : ℝ) + ((1 - (alphaSq : ℝ)) / ct) * (FaQ : ℝ) ≤
      (∑ i : Fin j, t i) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ct) := by
    have hmul : (1 - (alphaSq : ℝ)) * t a ≤
        ((1 - (alphaSq : ℝ)) / ct) * ((∑ i : Fin j, t i) - (FaQ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hta_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      linarith [show (1 - (alphaSq : ℝ)) * (((∑ i : Fin j, t i) - (FaQ : ℝ)) / ct) =
        ((1 - (alphaSq : ℝ)) / ct) * ((∑ i : Fin j, t i) - (FaQ : ℝ)) by ring]
    linarith
  unfold liftAniso1BranchN3Q
  change (((c1 + ((1 - alphaSq) / hkz3TailConstN3 (j - a.1)) * FaQ) /
      (alphaSq + (1 - alphaSq) / hkz3TailConstN3 (j - a.1)) : ℚ) : ℝ) ≤ _
  push_cast
  exact (div_le_iff₀ hden_pos).mpr hineq

/-- Upgraded 3-step `d₁ = 2` pair lift using `hkz3AdjConstN3Exact` and `hkz3TailConstN3`. -/
def liftAniso2PairN3Q (j a b : ℕ) (c2 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  if b = a + 1 then
    let ca := hkz3AdjConstN3Exact (j - a)
    (c2 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)
  else
    let Fb := prevFs.getD (b - 1) 0
    let ca := hkz3TailConstN3 (b - a)
    let cb := hkz3TailConstN3 (j - b)
    if cb ≤ ca then
      (c2 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cb - 1 / ca))) / (alphaSq + (1 - alphaSq) / cb)
    else
      (c2 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)

/-- Upgraded 3-step `d₁ = 2` HKZ-3 anisotropic lift (`liftAniso2Hkz3N3ExactQ`). -/
def liftAniso2Hkz3N3ExactQ (j : ℕ) (c2 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  if j < 2 then 0
  else
    let pairs := (List.range j).flatMap fun a =>
      (List.range (j - (a + 1))).map fun off => (a, a + 1 + off)
    match pairs with
    | [] => 0
    | p0 :: rest =>
      rest.foldl (fun acc pr => min acc (liftAniso2PairN3Q j pr.1 pr.2 c2 alphaSq prevFs))
        (liftAniso2PairN3Q j p0.1 p0.2 c2 alphaSq prevFs)

private theorem liftAniso2Hkz3N3ExactQ_le_pair {j a b : ℕ} (hj : 2 ≤ j)
    (hab : a < b) (hbj : b < j) (c2 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso2Hkz3N3ExactQ j c2 alphaSq prevFs ≤ liftAniso2PairN3Q j a b c2 alphaSq prevFs := by
  have hlist_le : ∀ (f : ℕ × ℕ → ℚ) (l : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ l →
      (match l with | [] => 0 | p0 :: rest => rest.foldl (fun acc q => min acc (f q)) (f p0)) ≤ f p := by
    intro f l p hp
    cases l with
    | nil => cases hp
    | cons p0 rest =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact foldl_min_le_init_w4 f rest (f p)
      · exact foldl_min_le_mem_w4 f rest (f p0) hrest
  unfold liftAniso2Hkz3N3ExactQ
  have hnotlt : ¬ j < 2 := by omega
  simp only [hnotlt, ↓reduceIte]
  refine hlist_le (fun pr => liftAniso2PairN3Q j pr.1 pr.2 c2 alphaSq prevFs) _ (a, b) ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨b - (a + 1), List.mem_range.mpr (by omega), ?_⟩
  exact Prod.ext rfl (by dsimp; omega)

/-- **Soundness of `liftAniso2Hkz3N3ExactQ` (`lift_aniso2_hkz3_n3_exact_sound`):** -/
theorem lift_aniso2_hkz3_n3_exact_sound {j : ℕ} (hj : 2 ≤ j)
    {t : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    {c2 alphaSq : ℚ} (hα0 : (0 : ℚ) < alphaSq) (hα1 : alphaSq ≤ 1)
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    {a b : Fin j} (hab : a < b)
    (hbind : (c2 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (alphaSq : ℝ)) * (t a + t b)) :
    (liftAniso2Hkz3N3ExactQ j c2 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_pair := liftAniso2Hkz3N3ExactQ_le_pair hj hab b.isLt c2 alphaSq prevFs
  refine (Rat.cast_le.mpr hle_pair).trans ?_
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set Sj : ℝ := ∑ i : Fin j, t i
  set Sa : ℝ := ∑ i : Fin a.1, t ⟨i.1, by omega⟩
  set Sb : ℝ := ∑ i : Fin b.1, t ⟨i.1, by omega⟩
  set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
  have hFa : (FaQ : ℝ) ≤ Sa := by simpa [FaQ, apply_ite] using prefix_floor_le_w4 (t := t) a.isLt hprev
  have hSb_le_Sj : Sb ≤ Sj := by
    have hsp := fin_sum_split_w4 b.isLt.le t
    have hnn : 0 ≤ ∑ i : Fin (j - b.1), t ⟨b.1 + i.1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ => (hpos _).le
    linarith
  unfold liftAniso2PairN3Q
  dsimp only
  by_cases hba : b.1 = a.1 + 1
  · simp only [hba, ↓reduceIte]
    have hsp := fin_sum_split_w4 a.isLt.le t
    have hadj := hkz3_subblock_adj_sum_ge_n3Exact (a := a.1) (b := j) (by omega) le_rfl t hpos hkz h3
    have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
    have htb_eq : t ⟨a.1 + 1, by omega⟩ = t b := congrArg t (Fin.ext hba.symm)
    rw [hta_eq, htb_eq] at hadj
    set ca : ℝ := (hkz3AdjConstN3Exact (j - a.1) : ℝ)
    have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3AdjConstN3Exact_pos (L := j - a.1) (by omega))
    have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
      have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le
      linarith
    have hsum_ab : t a + t b ≤ (Sj - (FaQ : ℝ)) / ca := by
      rw [le_div_iff₀ hca_pos]; linarith
    have hineq : (c2 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
        Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
      have hmul : (1 - (alphaSq : ℝ)) * (t a + t b) ≤
          ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_ab (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
          ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
      linarith
    change (((c2 + ((1 - alphaSq) / hkz3AdjConstN3Exact (j - a.1)) * FaQ) /
        (alphaSq + (1 - alphaSq) / hkz3AdjConstN3Exact (j - a.1)) : ℚ) : ℝ) ≤ Sj
    push_cast
    exact (div_le_iff₀ hden_pos).mpr hineq
  · simp only [hba, ↓reduceIte]
    have hsp_ab := fin_prefix_split_w4 (a := a.1) (b := b.1) (le_of_lt hab) b.isLt.le t
    have hsp_bj := fin_sum_split_w4 b.isLt.le t
    have htail_a := hkz3_subblock_tail_sum_ge_n3 (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
    have htail_b := hkz3_subblock_tail_sum_ge_n3 (a := b.1) (b := j) b.isLt le_rfl t hpos hkz h3
    have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
    have htb_eq : t ⟨b.1, by omega⟩ = t b := rfl
    rw [hta_eq] at htail_a; rw [htb_eq] at htail_b
    set FbQ : ℚ := prevFs.getD (b.1 - 1) 0
    have hFb : (FbQ : ℝ) ≤ Sb := by
      have h := prefix_floor_le_w4 (t := t) b.isLt hprev
      have hb0 : b.1 ≠ 0 := by omega
      simpa [FbQ, hb0] using h
    set caQ : ℚ := hkz3TailConstN3 (b.1 - a.1)
    set cbQ : ℚ := hkz3TailConstN3 (j - b.1)
    set ca : ℝ := (caQ : ℝ)
    set cb : ℝ := (cbQ : ℝ)
    have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := b.1 - a.1) (by omega))
    have hcb_pos : 0 < cb := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := j - b.1) (by omega))
    have hta_le : t a ≤ (Sb - (FaQ : ℝ)) / ca := by rw [le_div_iff₀ hca_pos]; linarith
    have htb_le : t b ≤ (Sj - Sb) / cb := by rw [le_div_iff₀ hcb_pos]; linarith
    by_cases hcb_le : cbQ ≤ caQ
    · simp only [hcb_le, ↓reduceIte]
      have hcb_leR : cb ≤ ca := Rat.cast_le.mpr hcb_le
      have hinv_nn : 0 ≤ 1 / cb - 1 / ca := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hcb_pos hcb_leR
      have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb := by
        have : 0 ≤ (1 - (alphaSq : ℝ)) / cb := div_nonneg (by linarith) hcb_pos.le
        linarith
      have hsum_ab : t a + t b ≤ Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) := by
        have h1 : (FbQ : ℝ) * (1 / cb - 1 / ca) ≤ Sb * (1 / cb - 1 / ca) :=
          mul_le_mul_of_nonneg_right hFb hinv_nn
        have h2 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cb =
            Sj / cb - (FaQ : ℝ) / ca - Sb * (1 / cb - 1 / ca) := by
          field_simp [hca_pos.ne', hcb_pos.ne']; ring
        linarith
      have hineq : (c2 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) ≤
          Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_ab (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        have hring : (alphaSq : ℝ) * Sj +
            (1 - (alphaSq : ℝ)) * (Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca)) +
            (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) =
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by ring
        linarith
      change (((c2 + (1 - alphaSq) * (FaQ / caQ + FbQ * (1 / cbQ - 1 / caQ))) /
          (alphaSq + (1 - alphaSq) / cbQ) : ℚ) : ℝ) ≤ Sj
      push_cast
      exact (div_le_iff₀ hden_pos).mpr hineq
    · simp only [hcb_le, ↓reduceIte]
      have hca_ltR : ca < cb := Rat.cast_lt.mpr (lt_of_not_ge hcb_le)
      have hinv_nn : 0 ≤ 1 / ca - 1 / cb := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hca_pos hca_ltR.le
      have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
        have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le
        linarith
      have hsum_ab : t a + t b ≤ (Sj - (FaQ : ℝ)) / ca := by
        have h1 : (Sj - Sb) / cb ≤ (Sj - Sb) / ca :=
          div_le_div_of_nonneg_left (by linarith) hca_pos hca_ltR.le
        have h2 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / ca = (Sj - (FaQ : ℝ)) / ca := by ring
        linarith
      have hineq : (c2 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
          Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
        have hmul : (1 - (alphaSq : ℝ)) * (t a + t b) ≤
            ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_ab (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
          linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
            ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
        linarith
      change (((c2 + ((1 - alphaSq) / caQ) * FaQ) /
          (alphaSq + (1 - alphaSq) / caQ) : ℚ) : ℝ) ≤ Sj
      push_cast
      exact (div_le_iff₀ hden_pos).mpr hineq

/-- Upgraded 3-step `d₁ = 3` triple lift using `hkz3Adj3ConstN3`, `hkz3AdjConstN3Exact`, and `hkz3TailConstN3`. -/
def liftAniso3TripleN3Q (j a b c : ℕ) (c3 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  let Fb := if b = 0 then 0 else prevFs.getD (b - 1) 0
  let Fc := if c = 0 then 0 else prevFs.getD (c - 1) 0
  if b = a + 1 ∧ c = b + 1 then
    let c3k := hkz3Adj3ConstN3 (j - a)
    (c3 + ((1 - alphaSq) / c3k) * Fa) / (alphaSq + (1 - alphaSq) / c3k)
  else if b = a + 1 then
    let cab := hkz3AdjConstN3Exact (c - a)
    let cc := hkz3TailConstN3 (j - c)
    if cc ≤ cab then
      (c3 + (1 - alphaSq) * (Fa / cab + Fc * (1 / cc - 1 / cab))) / (alphaSq + (1 - alphaSq) / cc)
    else
      (c3 + ((1 - alphaSq) / cab) * Fa) / (alphaSq + (1 - alphaSq) / cab)
  else if c = b + 1 then
    let ca := hkz3TailConstN3 (b - a)
    let cbc := hkz3AdjConstN3Exact (j - b)
    if cbc ≤ ca then
      (c3 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cbc - 1 / ca))) / (alphaSq + (1 - alphaSq) / cbc)
    else
      (c3 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)
  else
    let ca := hkz3TailConstN3 (b - a)
    let cb := hkz3TailConstN3 (c - b)
    let cc := hkz3TailConstN3 (j - c)
    if cb ≤ ca then
      if cc ≤ cb then
        (c3 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cb - 1 / ca) + Fc * (1 / cc - 1 / cb))) /
          (alphaSq + (1 - alphaSq) / cc)
      else
        (c3 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cb - 1 / ca))) / (alphaSq + (1 - alphaSq) / cb)
    else
      if cc ≤ ca then
        (c3 + (1 - alphaSq) * (Fa / ca + Fc * (1 / cc - 1 / ca))) / (alphaSq + (1 - alphaSq) / cc)
      else
        (c3 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)

/-- Upgraded 3-step `d₁ = 3` HKZ-3 anisotropic lift (`liftAniso3Hkz3N3ExactQ`). -/
def liftAniso3Hkz3N3ExactQ (j : ℕ) (c3 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  if j < 3 then 0
  else
    let triples := (List.range j).flatMap fun a =>
      (List.range (j - (a + 1))).flatMap fun off1 =>
        let b := a + 1 + off1
        (List.range (j - (b + 1))).map fun off2 => (a, b, b + 1 + off2)
    match triples with
    | [] => 0
    | t0 :: rest =>
      rest.foldl (fun acc tr => min acc (liftAniso3TripleN3Q j tr.1 tr.2.1 tr.2.2 c3 alphaSq prevFs))
        (liftAniso3TripleN3Q j t0.1 t0.2.1 t0.2.2 c3 alphaSq prevFs)

private theorem liftAniso3Hkz3N3ExactQ_le_triple {j a b c : ℕ} (hj : 3 ≤ j)
    (hab : a < b) (hbc : b < c) (hcj : c < j)
    (c3 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso3Hkz3N3ExactQ j c3 alphaSq prevFs ≤ liftAniso3TripleN3Q j a b c c3 alphaSq prevFs := by
  have hlist_le : ∀ (f : ℕ × ℕ × ℕ → ℚ) (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ), p ∈ l →
      (match l with | [] => 0 | p0 :: rest => rest.foldl (fun acc q => min acc (f q)) (f p0)) ≤ f p := by
    intro f l p hp
    cases l with
    | nil => cases hp
    | cons p0 rest =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact foldl_min_le_init_w4 f rest (f p)
      · exact foldl_min_le_mem_w4 f rest (f p0) hrest
  unfold liftAniso3Hkz3N3ExactQ
  have hnotlt : ¬ j < 3 := by omega
  simp only [hnotlt, ↓reduceIte]
  refine hlist_le (fun tr => liftAniso3TripleN3Q j tr.1 tr.2.1 tr.2.2 c3 alphaSq prevFs) _ (a, b, c) ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b - (a + 1), List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨c - (b + 1), List.mem_range.mpr (by omega), ?_⟩
  refine Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))

/-- **Soundness of `liftAniso3Hkz3N3ExactQ` (`lift_aniso3_hkz3_n3_exact_sound`):** -/
theorem lift_aniso3_hkz3_n3_exact_sound {j : ℕ} (hj : 3 ≤ j)
    {t : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    {c3 alphaSq : ℚ} (hα0 : (0 : ℚ) < alphaSq) (hα1 : alphaSq ≤ 1)
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    {a b c : Fin j} (hab : a < b) (hbc : b < c)
    (hbind : (c3 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) +
      (1 - (alphaSq : ℝ)) * (t a + t b + t c)) :
    (liftAniso3Hkz3N3ExactQ j c3 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_tr := liftAniso3Hkz3N3ExactQ_le_triple hj hab hbc c.isLt c3 alphaSq prevFs
  refine (Rat.cast_le.mpr hle_tr).trans ?_
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set Sj : ℝ := ∑ i : Fin j, t i
  set Sa : ℝ := ∑ i : Fin a.1, t ⟨i.1, by omega⟩
  set Sb : ℝ := ∑ i : Fin b.1, t ⟨i.1, by omega⟩
  set Sc : ℝ := ∑ i : Fin c.1, t ⟨i.1, by omega⟩
  set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
  set FbQ : ℚ := if b.1 = 0 then 0 else prevFs.getD (b.1 - 1) 0
  set FcQ : ℚ := if c.1 = 0 then 0 else prevFs.getD (c.1 - 1) 0
  have hFa : (FaQ : ℝ) ≤ Sa := by simpa [FaQ, apply_ite] using prefix_floor_le_w4 (t := t) a.isLt hprev
  have hFb : (FbQ : ℝ) ≤ Sb := by simpa [FbQ, apply_ite] using prefix_floor_le_w4 (t := t) b.isLt hprev
  have hFc : (FcQ : ℝ) ≤ Sc := by simpa [FcQ, apply_ite] using prefix_floor_le_w4 (t := t) c.isLt hprev
  have hSb_le_Sc : Sb ≤ Sc := by
    have hsp := fin_prefix_split_w4 (le_of_lt hbc) c.isLt.le t
    have hnn : 0 ≤ ∑ i : Fin (c.1 - b.1), t ⟨b.1 + i.1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ => (hpos _).le
    linarith
  have hSc_le_Sj : Sc ≤ Sj := by
    have hsp := fin_sum_split_w4 c.isLt.le t
    have hnn : 0 ≤ ∑ i : Fin (j - c.1), t ⟨c.1 + i.1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ => (hpos _).le
    linarith
  have hSb_le_Sj : Sb ≤ Sj := hSb_le_Sc.trans hSc_le_Sj
  unfold liftAniso3TripleN3Q
  dsimp only
  by_cases h123 : b.1 = a.1 + 1 ∧ c.1 = b.1 + 1
  · simp only [h123, ↓reduceIte]
    rcases h123 with ⟨hba, hcb⟩
    have hsp := fin_sum_split_w4 a.isLt.le t
    have hadj3 := hkz3_subblock_adj3_sum_ge_n3 (a := a.1) (b := j) (by omega) le_rfl t hpos hkz h3
    have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
    have htb_eq : t ⟨a.1 + 1, by omega⟩ = t b := congrArg t (Fin.ext hba.symm)
    have htc_eq : t ⟨a.1 + 2, by omega⟩ = t c := congrArg t (Fin.ext (by dsimp; omega))
    rw [hta_eq, htb_eq, htc_eq] at hadj3
    set c3k : ℝ := (hkz3Adj3ConstN3 (j - a.1) : ℝ)
    have hc3k_pos : 0 < c3k := Rat.cast_pos.mpr (hkz3Adj3ConstN3_pos (L := j - a.1) (by omega))
    have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / c3k := by
      have : 0 ≤ (1 - (alphaSq : ℝ)) / c3k := div_nonneg (by linarith) hc3k_pos.le
      linarith
    have hsum_abc : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / c3k := by
      rw [le_div_iff₀ hc3k_pos]; linarith
    have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / c3k) * (FaQ : ℝ) ≤
        Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / c3k) := by
      have hmul : (1 - (alphaSq : ℝ)) * (t a + t b + t c) ≤
          ((1 - (alphaSq : ℝ)) / c3k) * (Sj - (FaQ : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / c3k) =
          ((1 - (alphaSq : ℝ)) / c3k) * (Sj - (FaQ : ℝ)) by ring]
      linarith
    change (((c3 + ((1 - alphaSq) / hkz3Adj3ConstN3 (j - a.1)) * FaQ) /
        (alphaSq + (1 - alphaSq) / hkz3Adj3ConstN3 (j - a.1)) : ℚ) : ℝ) ≤ Sj
    push_cast
    exact (div_le_iff₀ hden_pos).mpr hineq
  · simp only [h123, ↓reduceIte]
    by_cases hba : b.1 = a.1 + 1
    · simp only [hba, ↓reduceIte]
      have hsp_ac := fin_prefix_split_w4 (a := a.1) (b := c.1) (le_of_lt (lt_trans hab hbc)) c.isLt.le t
      have hsp_cj := fin_sum_split_w4 c.isLt.le t
      have hadj_ab := hkz3_subblock_adj_sum_ge_n3Exact (a := a.1) (b := c.1) (by omega) c.isLt.le t hpos hkz h3
      have htail_c := hkz3_subblock_tail_sum_ge_n3 (a := c.1) (b := j) c.isLt le_rfl t hpos hkz h3
      have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
      have htb_eq : t ⟨a.1 + 1, by omega⟩ = t b := congrArg t (Fin.ext hba.symm)
      have htc_eq : t ⟨c.1, by omega⟩ = t c := rfl
      rw [hta_eq, htb_eq] at hadj_ab; rw [htc_eq] at htail_c
      set cabQ : ℚ := hkz3AdjConstN3Exact (c.1 - a.1)
      set ccQ : ℚ := hkz3TailConstN3 (j - c.1)
      set cab : ℝ := (cabQ : ℝ)
      set cc : ℝ := (ccQ : ℝ)
      have hcab_pos : 0 < cab := Rat.cast_pos.mpr (hkz3AdjConstN3Exact_pos (L := c.1 - a.1) (by omega))
      have hcc_pos : 0 < cc := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := j - c.1) (by omega))
      have hab_le : t a + t b ≤ (Sc - (FaQ : ℝ)) / cab := by rw [le_div_iff₀ hcab_pos]; linarith
      have hc_le : t c ≤ (Sj - Sc) / cc := by rw [le_div_iff₀ hcc_pos]; linarith
      by_cases hcc_le : ccQ ≤ cabQ
      · simp only [hcc_le, ↓reduceIte]
        have hcc_leR : cc ≤ cab := Rat.cast_le.mpr hcc_le
        have hinv_nn : 0 ≤ 1 / cc - 1 / cab := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le hcc_pos hcc_leR
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
          have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le
          linarith
        have hsum_abc : t a + t b + t c ≤ Sj / cc - (FaQ : ℝ) / cab - (FcQ : ℝ) * (1 / cc - 1 / cab) := by
          have h1 := mul_le_mul_of_nonneg_right hFc hinv_nn
          have h2 : (Sc - (FaQ : ℝ)) / cab + (Sj - Sc) / cc =
              Sj / cc - (FaQ : ℝ) / cab - Sc * (1 / cc - 1 / cab) := by
            field_simp [hcab_pos.ne', hcc_pos.ne']; ring
          linarith
        have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / cab + (FcQ : ℝ) * (1 / cc - 1 / cab)) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
          have hring : (alphaSq : ℝ) * Sj +
              (1 - (alphaSq : ℝ)) * (Sj / cc - (FaQ : ℝ) / cab - (FcQ : ℝ) * (1 / cc - 1 / cab)) +
              (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / cab + (FcQ : ℝ) * (1 / cc - 1 / cab)) =
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
          linarith
        change (((c3 + (1 - alphaSq) * (FaQ / cabQ + FcQ * (1 / ccQ - 1 / cabQ))) /
            (alphaSq + (1 - alphaSq) / ccQ) : ℚ) : ℝ) ≤ Sj
        push_cast
        exact (div_le_iff₀ hden_pos).mpr hineq
      · simp only [hcc_le, ↓reduceIte]
        have hcab_ltR : cab < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le)
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cab := by
          have : 0 ≤ (1 - (alphaSq : ℝ)) / cab := div_nonneg (by linarith) hcab_pos.le
          linarith
        have hsum_abc : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / cab := by
          have h1 : (Sj - Sc) / cc ≤ (Sj - Sc) / cab :=
            div_le_div_of_nonneg_left (by linarith) hcab_pos hcab_ltR.le
          have h2 : (Sc - (FaQ : ℝ)) / cab + (Sj - Sc) / cab = (Sj - (FaQ : ℝ)) / cab := by ring
          linarith
        have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / cab) * (FaQ : ℝ) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cab) := by
          have hmul : (1 - (alphaSq : ℝ)) * (t a + t b + t c) ≤
              ((1 - (alphaSq : ℝ)) / cab) * (Sj - (FaQ : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
            linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / cab) =
              ((1 - (alphaSq : ℝ)) / cab) * (Sj - (FaQ : ℝ)) by ring]
          linarith
        change (((c3 + ((1 - alphaSq) / cabQ) * FaQ) /
            (alphaSq + (1 - alphaSq) / cabQ) : ℚ) : ℝ) ≤ Sj
        push_cast
        exact (div_le_iff₀ hden_pos).mpr hineq
    · simp only [hba, ↓reduceIte]
      by_cases hcb : c.1 = b.1 + 1
      · simp only [hcb, ↓reduceIte]
        have hsp_ab := fin_prefix_split_w4 (a := a.1) (b := b.1) (le_of_lt hab) b.isLt.le t
        have hsp_bj := fin_sum_split_w4 b.isLt.le t
        have htail_a := hkz3_subblock_tail_sum_ge_n3 (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
        have hadj_bc := hkz3_subblock_adj_sum_ge_n3Exact (a := b.1) (b := j) (by omega) le_rfl t hpos hkz h3
        have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
        have htb_eq : t ⟨b.1, by omega⟩ = t b := rfl
        have htc_eq : t ⟨b.1 + 1, by omega⟩ = t c := congrArg t (Fin.ext hcb.symm)
        rw [hta_eq] at htail_a; rw [htb_eq, htc_eq] at hadj_bc
        set caQ : ℚ := hkz3TailConstN3 (b.1 - a.1)
        set cbcQ : ℚ := hkz3AdjConstN3Exact (j - b.1)
        set ca : ℝ := (caQ : ℝ)
        set cbc : ℝ := (cbcQ : ℝ)
        have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := b.1 - a.1) (by omega))
        have hcbc_pos : 0 < cbc := Rat.cast_pos.mpr (hkz3AdjConstN3Exact_pos (L := j - b.1) (by omega))
        have ha_le : t a ≤ (Sb - (FaQ : ℝ)) / ca := by rw [le_div_iff₀ hca_pos]; linarith
        have hbc_le : t b + t c ≤ (Sj - Sb) / cbc := by rw [le_div_iff₀ hcbc_pos]; linarith
        by_cases hcbc_le : cbcQ ≤ caQ
        · simp only [hcbc_le, ↓reduceIte]
          have hcbc_leR : cbc ≤ ca := Rat.cast_le.mpr hcbc_le
          have hinv_nn : 0 ≤ 1 / cbc - 1 / ca := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le hcbc_pos hcbc_leR
          have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc := by
            have : 0 ≤ (1 - (alphaSq : ℝ)) / cbc := div_nonneg (by linarith) hcbc_pos.le
            linarith
          have hsum_abc : t a + t b + t c ≤ Sj / cbc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cbc - 1 / ca) := by
            have h1 := mul_le_mul_of_nonneg_right hFb hinv_nn
            have h2 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cbc =
                Sj / cbc - (FaQ : ℝ) / ca - Sb * (1 / cbc - 1 / ca) := by
              field_simp [hca_pos.ne', hcbc_pos.ne']; ring
            linarith
          have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cbc - 1 / ca)) ≤
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc) := by
            have hmul := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
            have hring : (alphaSq : ℝ) * Sj +
                (1 - (alphaSq : ℝ)) * (Sj / cbc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cbc - 1 / ca)) +
                (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cbc - 1 / ca)) =
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc) := by ring
            linarith
          change (((c3 + (1 - alphaSq) * (FaQ / caQ + FbQ * (1 / cbcQ - 1 / caQ))) /
              (alphaSq + (1 - alphaSq) / cbcQ) : ℚ) : ℝ) ≤ Sj
          push_cast
          exact (div_le_iff₀ hden_pos).mpr hineq
        · simp only [hcbc_le, ↓reduceIte]
          have hca_ltR : ca < cbc := Rat.cast_lt.mpr (lt_of_not_ge hcbc_le)
          have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
            have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le
            linarith
          have hsum_abc : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / ca := by
            have h1 : (Sj - Sb) / cbc ≤ (Sj - Sb) / ca :=
              div_le_div_of_nonneg_left (by linarith) hca_pos hca_ltR.le
            have h2 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / ca = (Sj - (FaQ : ℝ)) / ca := by ring
            linarith
          have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
            have hmul : (1 - (alphaSq : ℝ)) * (t a + t b + t c) ≤
                ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
                ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
            linarith
          change (((c3 + ((1 - alphaSq) / caQ) * FaQ) /
              (alphaSq + (1 - alphaSq) / caQ) : ℚ) : ℝ) ≤ Sj
          push_cast
          exact (div_le_iff₀ hden_pos).mpr hineq
      · simp only [hcb, ↓reduceIte]
        have hsp_ab := fin_prefix_split_w4 (a := a.1) (b := b.1) (le_of_lt hab) b.isLt.le t
        have hsp_bc := fin_prefix_split_w4 (a := b.1) (b := c.1) (le_of_lt hbc) c.isLt.le t
        have hsp_cj := fin_sum_split_w4 c.isLt.le t
        have htail_a := hkz3_subblock_tail_sum_ge_n3 (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
        have htail_b := hkz3_subblock_tail_sum_ge_n3 (a := b.1) (b := c.1) hbc c.isLt.le t hpos hkz h3
        have htail_c := hkz3_subblock_tail_sum_ge_n3 (a := c.1) (b := j) c.isLt le_rfl t hpos hkz h3
        have hta_eq : t ⟨a.1, by omega⟩ = t a := rfl
        have htb_eq : t ⟨b.1, by omega⟩ = t b := rfl
        have htc_eq : t ⟨c.1, by omega⟩ = t c := rfl
        rw [hta_eq] at htail_a; rw [htb_eq] at htail_b; rw [htc_eq] at htail_c
        set caQ : ℚ := hkz3TailConstN3 (b.1 - a.1)
        set cbQ : ℚ := hkz3TailConstN3 (c.1 - b.1)
        set ccQ : ℚ := hkz3TailConstN3 (j - c.1)
        set ca : ℝ := (caQ : ℝ)
        set cb : ℝ := (cbQ : ℝ)
        set cc : ℝ := (ccQ : ℝ)
        have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := b.1 - a.1) (by omega))
        have hcb_pos : 0 < cb := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := c.1 - b.1) (by omega))
        have hcc_pos : 0 < cc := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := j - c.1) (by omega))
        have ha_le : t a ≤ (Sb - (FaQ : ℝ)) / ca := by rw [le_div_iff₀ hca_pos]; linarith
        have hb_le : t b ≤ (Sc - Sb) / cb := by rw [le_div_iff₀ hcb_pos]; linarith
        have hc_le : t c ≤ (Sj - Sc) / cc := by rw [le_div_iff₀ hcc_pos]; linarith
        by_cases hcb_le : cbQ ≤ caQ
        · simp only [hcb_le, ↓reduceIte]
          have hcb_leR : cb ≤ ca := Rat.cast_le.mpr hcb_le
          have hinv_ba : 0 ≤ 1 / cb - 1 / ca := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le hcb_pos hcb_leR
          by_cases hcc_le : ccQ ≤ cbQ
          · simp only [hcc_le, ↓reduceIte]
            have hcc_leR : cc ≤ cb := Rat.cast_le.mpr hcc_le
            have hinv_cb : 0 ≤ 1 / cc - 1 / cb := by
              rw [sub_nonneg]; exact one_div_le_one_div_of_le hcc_pos hcc_leR
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le
              linarith
            have hsum_abc : t a + t b + t c ≤
                Sj / cc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) - (FcQ : ℝ) * (1 / cc - 1 / cb) := by
              have h1 := mul_le_mul_of_nonneg_right hFb hinv_ba
              have h2 := mul_le_mul_of_nonneg_right hFc hinv_cb
              have h3' : (Sb - (FaQ : ℝ)) / ca + (Sc - Sb) / cb + (Sj - Sc) / cc =
                  Sj / cc - (FaQ : ℝ) / ca - Sb * (1 / cb - 1 / ca) - Sc * (1 / cc - 1 / cb) := by
                field_simp [hca_pos.ne', hcb_pos.ne', hcc_pos.ne']; ring
              linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) *
                ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca) + (FcQ : ℝ) * (1 / cc - 1 / cb)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hring : (alphaSq : ℝ) * Sj +
                  (1 - (alphaSq : ℝ)) * (Sj / cc - (FaQ : ℝ) / ca -
                    (FbQ : ℝ) * (1 / cb - 1 / ca) - (FcQ : ℝ) * (1 / cc - 1 / cb)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca +
                    (FbQ : ℝ) * (1 / cb - 1 / ca) + (FcQ : ℝ) * (1 / cc - 1 / cb)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / caQ + FbQ * (1 / cbQ - 1 / caQ) +
                FcQ * (1 / ccQ - 1 / cbQ))) / (alphaSq + (1 - alphaSq) / ccQ) : ℚ) : ℝ) ≤ Sj
            push_cast
            exact (div_le_iff₀ hden_pos).mpr hineq
          · simp only [hcc_le, ↓reduceIte]
            have hcb_ltR : cb < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le)
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cb := div_nonneg (by linarith) hcb_pos.le
              linarith
            have hsum_abc : t a + t b + t c ≤
                Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) := by
              have h1 : (Sj - Sc) / cc ≤ (Sj - Sc) / cb :=
                div_le_div_of_nonneg_left (by linarith) hcb_pos hcb_ltR.le
              have h2 := mul_le_mul_of_nonneg_right hFb hinv_ba
              have h3' : (Sb - (FaQ : ℝ)) / ca + (Sc - Sb) / cb + (Sj - Sc) / cb =
                  Sj / cb - (FaQ : ℝ) / ca - Sb * (1 / cb - 1 / ca) := by
                field_simp [hca_pos.ne', hcb_pos.ne']; ring
              linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) *
                ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hring : (alphaSq : ℝ) * Sj +
                  (1 - (alphaSq : ℝ)) * (Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / caQ + FbQ * (1 / cbQ - 1 / caQ))) /
                (alphaSq + (1 - alphaSq) / cbQ) : ℚ) : ℝ) ≤ Sj
            push_cast
            exact (div_le_iff₀ hden_pos).mpr hineq
        · simp only [hcb_le, ↓reduceIte]
          have hca_ltR : ca < cb := Rat.cast_lt.mpr (lt_of_not_ge hcb_le)
          have hb_le' : t b ≤ (Sc - Sb) / ca :=
            hb_le.trans (div_le_div_of_nonneg_left (by linarith) hca_pos hca_ltR.le)
          by_cases hcc_le : ccQ ≤ caQ
          · simp only [hcc_le, ↓reduceIte]
            have hcc_leR : cc ≤ ca := Rat.cast_le.mpr hcc_le
            have hinv_ca : 0 ≤ 1 / cc - 1 / ca := by
              rw [sub_nonneg]; exact one_div_le_one_div_of_le hcc_pos hcc_leR
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le
              linarith
            have hsum_abc : t a + t b + t c ≤
                Sj / cc - (FaQ : ℝ) / ca - (FcQ : ℝ) * (1 / cc - 1 / ca) := by
              have h1 := mul_le_mul_of_nonneg_right hFc hinv_ca
              have h2 : (Sb - (FaQ : ℝ)) / ca + (Sc - Sb) / ca + (Sj - Sc) / cc =
                  Sj / cc - (FaQ : ℝ) / ca - Sc * (1 / cc - 1 / ca) := by
                field_simp [hca_pos.ne', hcc_pos.ne']; ring
              linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) *
                ((FaQ : ℝ) / ca + (FcQ : ℝ) * (1 / cc - 1 / ca)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hring : (alphaSq : ℝ) * Sj +
                  (1 - (alphaSq : ℝ)) * (Sj / cc - (FaQ : ℝ) / ca - (FcQ : ℝ) * (1 / cc - 1 / ca)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FcQ : ℝ) * (1 / cc - 1 / ca)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / caQ + FcQ * (1 / ccQ - 1 / caQ))) /
                (alphaSq + (1 - alphaSq) / ccQ) : ℚ) : ℝ) ≤ Sj
            push_cast
            exact (div_le_iff₀ hden_pos).mpr hineq
          · simp only [hcc_le, ↓reduceIte]
            have hca_lt_c : ca < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le)
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le
              linarith
            have hsum_abc : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / ca := by
              have h1 : (Sj - Sc) / cc ≤ (Sj - Sc) / ca :=
                div_le_div_of_nonneg_left (by linarith) hca_pos hca_lt_c.le
              have h2 : (Sb - (FaQ : ℝ)) / ca + (Sc - Sb) / ca + (Sj - Sc) / ca =
                  (Sj - (FaQ : ℝ)) / ca := by ring
              linarith
            have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
              have hmul : (1 - (alphaSq : ℝ)) * (t a + t b + t c) ≤
                  ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left hsum_abc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
                linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
                  ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
              linarith
            change (((c3 + ((1 - alphaSq) / caQ) * FaQ) /
                (alphaSq + (1 - alphaSq) / caQ) : ℚ) : ℝ) ≤ Sj
            push_cast
            exact (div_le_iff₀ hden_pos).mpr hineq

/-- Upgraded 3-step `checkCoupledD1CellN3Q` using `hkz3TailConstN3`. -/
def checkCoupledD1CellN3Q (j : ℕ) (c1 alphaSq Sj_lb : ℚ) (prevFs : List ℚ)
    (c : CoupledD1CellQ) : Bool :=
  let Fjm1 := if j < 2 then 0 else prevFs.getD (j - 2) 0
  let Fjm2 := if j < 3 then 0 else prevFs.getD (j - 3) 0
  decide (2 ≤ j ∧ 0 ≤ c.qLo ∧ c.qLo ≤ c.qHi ∧ c.qHi ≤ 1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1 ∧
    0 ≤ c.sPrevLb) &&
  if c.qHi ≤ 1 / 2 then
    let smLb := max Fjm1 c.sPrevLb
    decide (Sj_lb * (alphaSq + (1 - alphaSq) * (1 - c.qLo)) ≤
      c1 + (1 - alphaSq) * (1 - 2 * c.qHi) * smLb)
  else
    decide (1 / 2 ≤ c.qLo ∧
      Sj_lb * (alphaSq + (1 - alphaSq) * (3 + c.qHi) / 7) ≤
        c1 + (1 - alphaSq) * ((3 + c.qHi) / 7) * Fjm2) &&
    (List.range (j - 2)).all fun a =>
      let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
      let ca := hkz3TailConstN3 (j - 1 - a)
      let okLow := decide (Sj_lb * (alphaSq + (1 - alphaSq) * (1 - c.qLo)) ≤
        c1 + (1 - alphaSq) * ((c.qHi / ca) * Fa + ((1 - c.qLo) - c.qHi / ca) * Fjm1))
      let okHigh := decide (Sj_lb * (alphaSq + (1 - alphaSq) * (c.qHi / ca)) ≤
        c1 + (1 - alphaSq) * ((c.qHi / ca) * Fa))
      if c.qHi / ca ≤ 1 - c.qHi then okLow
      else if 1 - c.qLo ≤ c.qHi / ca then okHigh
      else okLow && okHigh

/-- Upgraded 3-step `checkLiftCoupledD1Hkz3N3Q` using `hkz3TailConstN3`. -/
def checkLiftCoupledD1Hkz3N3Q (j : ℕ) (c1 alphaSq Sj_lb : ℚ) (prevFs : List ℚ)
    (cells : List CoupledD1CellQ) : Bool :=
  decide (2 ≤ j ∧ 0 < alphaSq ∧ alphaSq ≤ 1 ∧ 0 ≤ Sj_lb) &&
  checkCoupledD1CoverAux 0 cells &&
  cells.all (checkCoupledD1CellN3Q j c1 alphaSq Sj_lb prevFs)

private theorem exists_coupledD1Cell_of_cover_w4 :
    ∀ {cells : List CoupledD1CellQ} {cur : ℚ},
      checkCoupledD1CoverAux cur cells = true →
      ∀ {q : ℝ}, (cur : ℝ) ≤ q → q ≤ 1 →
        q ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.qLo : ℝ) ≤ q ∧ q ≤ (c.qHi : ℝ)
  | [], cur, hchk, q, _, hq1 => by
    unfold checkCoupledD1CoverAux at hchk
    have hle : (1 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hchk
    exact Or.inl (hq1.trans hle)
  | c :: rest, cur, hchk, q, hcur, hq1 => by
    unfold checkCoupledD1CoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hqc : q ≤ (c.qHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hcur, hqc⟩
    · push Not at hqc
      have hmax : ((max cur c.qHi : ℚ) : ℝ) ≤ q := by rw [Rat.cast_max]; exact max_le hcur hqc.le
      rcases exists_coupledD1Cell_of_cover_w4 hrest hmax hq1 with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.qHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- **Soundness of `checkLiftCoupledD1Hkz3N3Q` (`lift_coupled_d1_hkz3_n3_sound`):** -/
theorem lift_coupled_d1_hkz3_n3_sound {j : ℕ} {c1 alphaSq Sj_lb : ℚ}
    {prevFs : List ℚ} {cells : List CoupledD1CellQ}
    (hchk : checkLiftCoupledD1Hkz3N3Q j c1 alphaSq Sj_lb prevFs cells = true)
    {t p : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : Fin j, p i ≤ 1)
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    (hcouple : ∀ c ∈ cells, c.qHi ≤ 1 / 2 →
      (∑ i : Fin (j - 1), p ⟨i.1, by omega⟩) ≤ (c.qHi : ℝ) →
      (c.sPrevLb : ℝ) ≤ ∑ i : Fin (j - 1), t ⟨i.1, by omega⟩)
    (hbind : (c1 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) +
      (1 - (alphaSq : ℝ)) * (∑ i : Fin j, p i * t i)) :
    (Sj_lb : ℝ) ≤ ∑ i : Fin j, t i := by
  unfold checkLiftCoupledD1Hkz3N3Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hj2, hα0, hα1, _⟩, hcov⟩, hall⟩
  set Sj : ℝ := ∑ i : Fin j, t i
  set Sjm1 : ℝ := ∑ i : Fin (j - 1), t ⟨i.1, by omega⟩
  set tLast : ℝ := t ⟨j - 1, by omega⟩
  set q : ℝ := ∑ i : Fin (j - 1), p ⟨i.1, by omega⟩
  set pLast : ℝ := p ⟨j - 1, by omega⟩
  have hS_split : Sj = Sjm1 + tLast := by
    have h := fin_sum_split_w4 (j := j) (m := j - 1) (by omega) t
    have h1 : ∑ i : Fin (j - (j - 1)), t ⟨j - 1 + i.1, by omega⟩ = tLast := by
      have hcard : (Finset.univ : Finset (Fin (j - (j - 1)))) = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hcard, Finset.sum_singleton]; rfl
    linarith
  have hp_split : ∑ i : Fin j, p i = q + pLast := by
    have h := fin_sum_split_w4 (j := j) (m := j - 1) (by omega) p
    have h1 : ∑ i : Fin (j - (j - 1)), p ⟨j - 1 + i.1, by omega⟩ = pLast := by
      have hcard : (Finset.univ : Finset (Fin (j - (j - 1)))) = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hcard, Finset.sum_singleton]; rfl
    linarith
  have hpt_split : ∑ i : Fin j, p i * t i =
      (∑ i : Fin (j - 1), p ⟨i.1, by omega⟩ * t ⟨i.1, by omega⟩) + pLast * tLast := by
    have h := fin_sum_split_w4 (j := j) (m := j - 1) (by omega) (fun i => p i * t i)
    have h1 : ∑ i : Fin (j - (j - 1)), p ⟨j - 1 + i.1, by omega⟩ * t ⟨j - 1 + i.1, by omega⟩ =
        pLast * tLast := by
      have hcard : (Finset.univ : Finset (Fin (j - (j - 1)))) = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hcard, Finset.sum_singleton]; rfl
    linarith
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => hp0 _
  have hpLast0 : 0 ≤ pLast := hp0 _
  have hq1 : q ≤ 1 := by linarith
  have hpLast_le : pLast ≤ 1 - q := by linarith
  have hSjm1_pos : 0 < Sjm1 :=
    Finset.sum_pos (fun i _ => hpos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSj_pos : 0 < Sj := by linarith [hpos ⟨j - 1, by omega⟩]
  have hcell : ∃ c ∈ cells, (c.qLo : ℝ) ≤ q ∧ q ≤ (c.qHi : ℝ) := by
    rcases exists_coupledD1Cell_of_cover_w4 hcov (by exact_mod_cast hq0) hq1 with hle | hex
    · cases cells with
      | nil => unfold checkCoupledD1CoverAux at hcov; norm_num at hcov
      | cons c0 rest =>
        unfold checkCoupledD1CoverAux at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        have hc0_lo : (c0.qLo : ℝ) ≤ 0 := by exact_mod_cast hcov.1.1
        have hc0_hi : (0 : ℝ) ≤ (c0.qHi : ℝ) := by
          have := hall c0 List.mem_cons_self
          unfold checkCoupledD1CellN3Q at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact_mod_cast this.1.2.1.trans this.1.2.2.1
        have hq_eq : q = 0 := le_antisymm (by simpa using hle) hq0
        exact ⟨c0, List.mem_cons_self, by linarith, by linarith⟩
    · exact hex
  rcases hcell with ⟨c, hc_mem, hc_lo, hc_hi⟩
  have hc_ok := hall c hc_mem
  unfold checkCoupledD1CellN3Q at hc_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
  rcases hc_ok with ⟨⟨_, hqLo0, hqLoHi, hqHi1, _, _, _⟩, hbranch⟩
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set Fjm1Q : ℚ := if j < 2 then 0 else prevFs.getD (j - 2) 0
  set Fjm2Q : ℚ := if j < 3 then 0 else prevFs.getD (j - 3) 0
  have hFjm1_le : (Fjm1Q : ℝ) ≤ Sjm1 := by
    have hnot : ¬ j < 2 := by omega
    simp only [Fjm1Q, hnot, ↓reduceIte]
    have h1 := hprev (j - 2) (by omega)
    have heq : ∑ i : Fin (j - 2 + 1), t ⟨i.1, by omega⟩ = Sjm1 := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    exact h1.trans_eq heq
  by_cases hhalf : c.qHi ≤ 1 / 2
  · simp only [hhalf, ↓reduceIte, decide_eq_true_eq] at hbranch
    have hqHi_half : (c.qHi : ℝ) ≤ 1 / 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hhalf; push_cast at h; exact h
    set smLbQ : ℚ := max Fjm1Q c.sPrevLb
    have hsm_lb : (smLbQ : ℝ) ≤ Sjm1 := by
      dsimp only [smLbQ]; rw [Rat.cast_max]; exact max_le hFjm1_le (hcouple c hc_mem hhalf hc_hi)
    have hpref_pt : ∑ i : Fin (j - 1), p ⟨i.1, by omega⟩ * t ⟨i.1, by omega⟩ ≤ q * Sjm1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp0 _)
      exact Finset.single_le_sum (f := fun k : Fin (j - 1) => t ⟨k.1, by omega⟩)
        (fun k _ => (hpos _).le) (Finset.mem_univ i)
    have hpt_le : ∑ i : Fin j, p i * t i ≤ (1 - q) * Sj - (1 - 2 * q) * Sjm1 := by
      have h1 : pLast * tLast ≤ (1 - q) * tLast := mul_le_mul_of_nonneg_right hpLast_le (hpos _).le
      have ht_eq : (1 - q) * tLast = (1 - q) * (Sj - Sjm1) := by rw [show tLast = Sj - Sjm1 by linarith]
      have h2 : q * Sjm1 + (1 - q) * (Sj - Sjm1) = (1 - q) * Sj - (1 - 2 * q) * Sjm1 := by ring
      linarith
    have hqLo_le1 : (c.qLo : ℝ) ≤ 1 := by exact_mod_cast hqLoHi.trans hqHi1
    have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ)) := by nlinarith
    have hbrR : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) ≤
        (c1 : ℝ) + (1 - (alphaSq : ℝ)) * (1 - 2 * (c.qHi : ℝ)) * (smLbQ : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hbranch
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h'
    have hstep1 : ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - q)) * Sj ≤
        ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) * Sj :=
      mul_le_mul_of_nonneg_right (by nlinarith) hSj_pos.le
    have hstep2 : (1 - (alphaSq : ℝ)) * (1 - 2 * (c.qHi : ℝ)) * (smLbQ : ℝ) ≤
        (1 - (alphaSq : ℝ)) * (1 - 2 * q) * Sjm1 := by
      have h1 := mul_le_mul_of_nonneg_left hsm_lb (by nlinarith : 0 ≤ (1 - (alphaSq : ℝ)) * (1 - 2 * (c.qHi : ℝ)))
      have h2 := mul_le_mul_of_nonneg_right (by nlinarith : (1 - (alphaSq : ℝ)) * (1 - 2 * (c.qHi : ℝ)) ≤
        (1 - (alphaSq : ℝ)) * (1 - 2 * q)) hSjm1_pos.le
      linarith
    have hcomb : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) ≤
        Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hpt_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      linarith
    exact le_of_mul_le_mul_right hcomb hden_pos
  · simp only [hhalf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hbranch
    rcases hbranch with ⟨⟨hqLo_half, h_adj⟩, h_rest⟩
    obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (j - 1)))
      (fun i => t ⟨i.1, by omega⟩) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hpref_pt : ∑ i : Fin (j - 1), p ⟨i.1, by omega⟩ * t ⟨i.1, by omega⟩ ≤
        q * t ⟨a.1, by omega⟩ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha_max i (Finset.mem_univ i)) (hp0 _)
    have hpt_le : ∑ i : Fin j, p i * t i ≤ q * t ⟨a.1, by omega⟩ + (1 - q) * tLast := by
      have h1 : pLast * tLast ≤ (1 - q) * tLast := mul_le_mul_of_nonneg_right hpLast_le (hpos _).le
      linarith
    have hqLo_halfR : (1 / 2 : ℝ) ≤ (c.qLo : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hqLo_half; push_cast at h; exact h
    have hq_half : 1 / 2 ≤ q := hqLo_halfR.trans hc_lo
    by_cases ha_last : a.1 = j - 2
    · have hkz_last : 3 * t ⟨j - 2, by omega⟩ ≤ 4 * tLast := by
        have h1 := hkz ⟨j - 2, by omega⟩ (show j - 2 + 1 < j by omega)
        have hidx : (⟨j - 2 + 1, by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ :=
          Fin.ext (show j - 2 + 1 = j - 1 by omega)
        simpa [tLast, hidx] using h1
      have hsp2 : Sj = (∑ i : Fin (j - 2), t ⟨i.1, by omega⟩) + (t ⟨j - 2, by omega⟩ + tLast) := by
        have h1 := fin_prefix_split_w4 (j := j) (a := j - 2) (b := j - 1) (by omega) (by omega) t
        have h2 : ∑ i : Fin (j - 1 - (j - 2)), t ⟨j - 2 + i.1, by omega⟩ = t ⟨j - 2, by omega⟩ := by
          have hcard : (Finset.univ : Finset (Fin (j - 1 - (j - 2)))) = {⟨0, by omega⟩} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
          rw [hcard, Finset.sum_singleton]; rfl
        linarith
      have hFjm2_le : (Fjm2Q : ℝ) ≤ ∑ i : Fin (j - 2), t ⟨i.1, by omega⟩ := by
        by_cases hj3 : j < 3
        · have hj_eq : j = 2 := by omega
          subst hj_eq; simp [Fjm2Q]
        · simp only [Fjm2Q, hj3, ↓reduceIte]
          have h1 := hprev (j - 3) (by omega)
          have heq : ∑ i : Fin (j - 3 + 1), t ⟨i.1, by omega⟩ = ∑ i : Fin (j - 2), t ⟨i.1, by omega⟩ := by
            refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
          exact h1.trans_eq heq
      have hpair_pos : 0 ≤ t ⟨j - 2, by omega⟩ + tLast := by linarith [hpos ⟨j - 2, by omega⟩, hpos ⟨j - 1, by omega⟩]
      have hta_eq : t ⟨a.1, by omega⟩ = t ⟨j - 2, by omega⟩ := congrArg t (Fin.ext ha_last)
      rw [hta_eq] at hpt_le
      have hcomb_pair : q * t ⟨j - 2, by omega⟩ + (1 - q) * tLast ≤
          ((3 + (c.qHi : ℝ)) / 7) * (Sj - (Fjm2Q : ℝ)) := by
        have h1 : q * t ⟨j - 2, by omega⟩ + (1 - q) * tLast ≤ ((3 + q) / 7) * (t ⟨j - 2, by omega⟩ + tLast) := by
          have h2q : 0 ≤ 2 * q - 1 := by linarith
          have h47 : 7 * t ⟨j - 2, by omega⟩ ≤ 4 * (t ⟨j - 2, by omega⟩ + tLast) := by linarith
          have hmul := mul_le_mul_of_nonneg_left h47 h2q
          linarith
        have h2 : ((3 + q) / 7) * (t ⟨j - 2, by omega⟩ + tLast) ≤
            ((3 + (c.qHi : ℝ)) / 7) * (t ⟨j - 2, by omega⟩ + tLast) :=
          mul_le_mul_of_nonneg_right (by linarith) hpair_pos
        have h3' : t ⟨j - 2, by omega⟩ + tLast ≤ Sj - (Fjm2Q : ℝ) := by linarith
        have h4 : 0 ≤ (3 + (c.qHi : ℝ)) / 7 := by
          have : (0 : ℝ) ≤ (c.qHi : ℝ) := by exact_mod_cast hqLo0.trans hqLoHi
          linarith
        have h5 := mul_le_mul_of_nonneg_left h3' h4
        linarith
      have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7 := by
        have : (0 : ℝ) ≤ (c.qHi : ℝ) := by exact_mod_cast hqLo0.trans hqLoHi
        have : 0 ≤ (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7 := by nlinarith
        linarith
      have hadjR : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7) ≤
          (c1 : ℝ) + (1 - (alphaSq : ℝ)) * ((3 + (c.qHi : ℝ)) / 7) * (Fjm2Q : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr h_adj
        simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
      have hmul := mul_le_mul_of_nonneg_left (hpt_le.trans hcomb_pair) (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      have hcomb : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7) ≤
          Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7) := by
        have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * (((3 + (c.qHi : ℝ)) / 7) * (Sj - (Fjm2Q : ℝ))) +
            (1 - (alphaSq : ℝ)) * ((3 + (c.qHi : ℝ)) / 7) * (Fjm2Q : ℝ) =
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.qHi : ℝ)) / 7) := by ring
        linarith
      exact le_of_mul_le_mul_right hcomb hden_pos
    · have ha_lt : a.1 < j - 2 := by omega
      have hbr_a := h_rest a.1 ha_lt
      have hsp_a := fin_prefix_split_w4 (j := j) (a := a.1) (b := j - 1) (by omega) (by omega) t
      have htail_a := hkz3_subblock_tail_sum_ge_n3 (a := a.1) (b := j - 1) (by omega) (by omega) t hpos hkz h3
      set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
      have hFa : (FaQ : ℝ) ≤ ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
        simpa [FaQ, apply_ite] using prefix_floor_le_w4 (t := t) (show a.1 < j by omega) hprev
      set caQ : ℚ := hkz3TailConstN3 (j - 1 - a.1)
      set ca : ℝ := (caQ : ℝ)
      have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConstN3_pos (L := j - 1 - a.1) (by omega))
      have hta_le : t ⟨a.1, by omega⟩ ≤ (Sjm1 - (FaQ : ℝ)) / ca := by
        rw [le_div_iff₀ hca_pos]; linarith
      have hdiff_nn : 0 ≤ (Sjm1 - (FaQ : ℝ)) / ca := (hpos ⟨a.1, by omega⟩).le.trans hta_le
      have hqta_le : q * t ⟨a.1, by omega⟩ ≤ (c.qHi : ℝ) * ((Sjm1 - (FaQ : ℝ)) / ca) :=
        (mul_le_mul_of_nonneg_left hta_le hq0).trans (mul_le_mul_of_nonneg_right hc_hi hdiff_nn)
      have hqLo0R : (0 : ℝ) ≤ (c.qLo : ℝ) := by exact_mod_cast hqLo0
      have hqHi1R : (c.qHi : ℝ) ≤ 1 := by exact_mod_cast hqHi1
      have hqLo_le1 : (c.qLo : ℝ) ≤ 1 := by exact_mod_cast hqLoHi.trans hqHi1
      have hpt_a : ∑ i : Fin j, p i * t i ≤
          (1 - q) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) + ((c.qHi : ℝ) / ca - (1 - q)) * Sjm1 := by
        have ht_eq : (1 - q) * tLast = (1 - q) * (Sj - Sjm1) := by rw [show tLast = Sj - Sjm1 by linarith]
        have h1 : (c.qHi : ℝ) * ((Sjm1 - (FaQ : ℝ)) / ca) + (1 - q) * (Sj - Sjm1) =
            (1 - q) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) + ((c.qHi : ℝ) / ca - (1 - q)) * Sjm1 := by ring
        linarith
      have hSjm1_le_Sj : Sjm1 ≤ Sj := by linarith [hpos ⟨j - 1, by omega⟩]
      have hclose_high : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca)) ≤
          (c1 : ℝ) + (1 - (alphaSq : ℝ)) * (((c.qHi : ℝ) / ca) * (FaQ : ℝ)) →
          0 ≤ (c.qHi : ℝ) / ca - (1 - q) → (Sj_lb : ℝ) ≤ Sj := by
        intro hbrR hpos_c
        have h1 : ((c.qHi : ℝ) / ca - (1 - q)) * Sjm1 ≤ ((c.qHi : ℝ) / ca - (1 - q)) * Sj :=
          mul_le_mul_of_nonneg_left hSjm1_le_Sj hpos_c
        have hr : (1 - q) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) + ((c.qHi : ℝ) / ca - (1 - q)) * Sj =
            ((c.qHi : ℝ) / ca) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) := by ring
        have hpt2 : ∑ i : Fin j, p i * t i ≤ ((c.qHi : ℝ) / ca) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) := by
          linarith
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca) := by
          have h1' : 0 ≤ (c.qHi : ℝ) / ca := div_nonneg (by linarith) hca_pos.le
          have h2' : 0 ≤ (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca) := mul_nonneg (by linarith) h1'
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpt2 (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        have hcomb : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca)) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca)) := by
          have hr2 : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * (((c.qHi : ℝ) / ca) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ)) +
              (1 - (alphaSq : ℝ)) * (((c.qHi : ℝ) / ca) * (FaQ : ℝ)) =
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * ((c.qHi : ℝ) / ca)) := by ring
          linarith
        exact le_of_mul_le_mul_right hcomb hden_pos
      have hclose_low : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) ≤
          (c1 : ℝ) + (1 - (alphaSq : ℝ)) * (((c.qHi : ℝ) / ca) * (FaQ : ℝ) +
            ((1 - (c.qLo : ℝ)) - (c.qHi : ℝ) / ca) * (Fjm1Q : ℝ)) →
          (c.qHi : ℝ) / ca - (1 - q) ≤ 0 → (Sj_lb : ℝ) ≤ Sj := by
        intro hbrR hnp_c
        have h1 : ((c.qHi : ℝ) / ca - (1 - q)) * Sjm1 ≤ ((c.qHi : ℝ) / ca - (1 - q)) * (Fjm1Q : ℝ) :=
          mul_le_mul_of_nonpos_left hFjm1_le hnp_c
        have hSj_sub_F : 0 ≤ Sj - (Fjm1Q : ℝ) := by linarith
        have h2 : (1 - q) * (Sj - (Fjm1Q : ℝ)) ≤ (1 - (c.qLo : ℝ)) * (Sj - (Fjm1Q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hSj_sub_F
        have hpt2 : ∑ i : Fin j, p i * t i ≤
            (1 - (c.qLo : ℝ)) * Sj - ((c.qHi : ℝ) / ca) * (FaQ : ℝ) -
              ((1 - (c.qLo : ℝ)) - (c.qHi : ℝ) / ca) * (Fjm1Q : ℝ) := by
          have hr1 : (1 - q) * Sj + ((c.qHi : ℝ) / ca - (1 - q)) * (Fjm1Q : ℝ) =
              (1 - q) * (Sj - (Fjm1Q : ℝ)) + ((c.qHi : ℝ) / ca) * (Fjm1Q : ℝ) := by ring
          have hr2 : (1 - (c.qLo : ℝ)) * (Sj - (Fjm1Q : ℝ)) + ((c.qHi : ℝ) / ca) * (Fjm1Q : ℝ) =
              (1 - (c.qLo : ℝ)) * Sj - ((1 - (c.qLo : ℝ)) - (c.qHi : ℝ) / ca) * (Fjm1Q : ℝ) := by ring
          linarith
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ)) := by
          have h2' : 0 ≤ (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ)) := mul_nonneg (by linarith) (by linarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpt2 (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        have hcomb : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) := by
          have hr3 : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * ((1 - (c.qLo : ℝ)) * Sj -
              ((c.qHi : ℝ) / ca) * (FaQ : ℝ) - ((1 - (c.qLo : ℝ)) - (c.qHi : ℝ) / ca) * (Fjm1Q : ℝ)) +
              (1 - (alphaSq : ℝ)) * (((c.qHi : ℝ) / ca) * (FaQ : ℝ) +
                ((1 - (c.qLo : ℝ)) - (c.qHi : ℝ) / ca) * (Fjm1Q : ℝ)) =
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) := by ring
          linarith
        exact le_of_mul_le_mul_right hcomb hden_pos
      split_ifs at hbr_a with hcond1 hcond2
      · simp only [decide_eq_true_eq] at hbr_a
        have hcondR : (c.qHi : ℝ) / ca ≤ 1 - (c.qHi : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr hcond1
          simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using h
        exact hclose_low (by
          have h := Rat.cast_le (K := ℝ).mpr hbr_a
          simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h) (by linarith)
      · simp only [decide_eq_true_eq] at hbr_a
        have hcondR : 1 - (c.qLo : ℝ) ≤ (c.qHi : ℝ) / ca := by
          have h := Rat.cast_le (K := ℝ).mpr hcond2
          simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using h
        exact hclose_high (by
          have h := Rat.cast_le (K := ℝ).mpr hbr_a
          simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h) (by linarith)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr_a
        by_cases hsign : (c.qHi : ℝ) / ca - (1 - q) ≤ 0
        · exact hclose_low (by
            have h := Rat.cast_le (K := ℝ).mpr hbr_a.1
            simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h) hsign
        · exact hclose_high (by
            have h := Rat.cast_le (K := ℝ).mpr hbr_a.2
            simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h) (by linarith)

end UpgradedHkz3LiftsN3


/-! ## §3  Upgraded Anisotropic Cell Closure Lemmas (3-Step HKZ-3 Lifts) -/

section UpgradedAnisoCellsN3

set_option maxHeartbeats 1600000

variable {n : ℕ}

set_option maxHeartbeats 600000 in
/-- Generic `s = j - 1, d₁ = 1` closure given ANY proof that `α² S_j + (1 - α²) ∑ p_i t_i ≤ 4 r₁²`. -/
private theorem rpp_sjm1_aniso1_of_bound_w4 {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi : ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true)
    (hbound_p : ∀ p : Fin j → ℝ, (∀ i, 0 ≤ p i) → (∑ i : Fin j, p i ≤ 1) →
      (c.alphaSq : ℝ) * (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
        (1 - (c.alphaSq : ℝ)) *
          (∑ i : Fin j, p i * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ≤
        4 * (c.r1 : ℝ) ^ 2) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm1Aniso1Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, _, hwLo_pos, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud, h2gF⟩, hchkF⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 1 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 1 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 1 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 2 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - (j - 1) := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 1 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 1).2 hF_ne rfl
    rw [hrk_F] at h; omega
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    let p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
    have hp_sum1 : ∑ i : Fin j, p i ≤ 1 := by rw [hp_sum]; exact_mod_cast hE₁_dim
    have hcomb := hbound_p p (fun i => (hp_b i).1) hp_sum1
    have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · rw [hα_sq] at hnorm1
      have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
          (c.r1 : ℝ) ^ 2 := by linarith
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · rw [hα_sq] at hnorm2
      have hle_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
          (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) :=
        hnorm2.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      have hdiv_le : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hy_sq : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by linarith
      rw [← Real.sqrt_sq hr2_nnR]; exact Real.sqrt_le_sqrt hy_sq
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
  have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_nnR hr2_nnR
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ↓reduceIte]
      have hlev1 : shiftedLeverage q hq V vR F 1 k ≤ 1 := by
        rw [hlev_scale]
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hkF'
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      exact mul_le_of_le_one_right hr1_nnR ((Real.sqrt_le_sqrt hlev1).trans_eq Real.sqrt_one))
    hround
    (fun i hi => by
      rw [hlev_scale]
      have hiF : i ∉ F := Finset.notMem_compl.mpr hi
      have hlev_le : shiftedLeverage q hq V u F 1 i ≤ 1 + (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        have h1 := shiftedLeverage_le_off_subset hq V (fun s => (hu s).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
        have hwi : coordWeight q u i ≤ 1 / 2 := by
          simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
        have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
          rw [hWF_eq]
          exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
            (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
        have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
            coordWeight q u i / subsetWeight q u F := by ring
        linarith
      have hq2 : q i ≤ 2 := speedWeightQuartic_le_qMax (hu i).2
      have hqh : q i * shiftedLeverage q hq V u F 1 i ≤ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul hq2 hlev_le (shiftedLeverage_nonneg q hq V u F 1 i) (by norm_num)
      have hbudR : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u F 1 i))]
        nlinarith [sq_nonneg (c.r2 : ℝ)]
      have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) :=
        mul_nonneg hr2_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => by
      rw [hlev_scale]
      have hlev1 : shiftedLeverage q hq V u F 1 k ≤ 1 := by
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hk
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      have hq2 : q k ≤ 2 := speedWeightQuartic_le_qMax (hu k).2
      have hqh : q k * shiftedLeverage q hq V u F 1 k ≤ 2 :=
        (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans (by linarith)
      have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V u F 1 k))]
        nlinarith [sq_nonneg (c.r1 : ℝ)]
      have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) :=
        mul_nonneg hr1_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    (by
      intro H hHF hH_rk2
      have hH_rk_eq : matroidRank V H = 2 := le_antisymm (hrk_F ▸ matroidRank_mono V hHF) hH_rk2
      rw [hH_rk_eq]
      have hmono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
        have hcongr : ∀ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
            2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
            (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := fun k hk => by
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hHF hk)), hlev_scale k]; push_cast; rfl
        rw [Finset.sum_congr rfl hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
      rw [hrk_F] at hsum_lev
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((1 : ℚ) : ℝ) := by push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ ?_
        · have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
            calc ∑ i ∈ F, rppWQuartic (u i)
                ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          push_cast; exact h1
        · cases hcA : caseA with
          | true =>
            simp only [↓reduceIte, Rat.cast_min]
            exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
            refine le_min hWF_hi ?_
            have hk0_notF : k₀ ∉ F := hcaseB hcA
            have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
            rw [hk₀, rppWQuartic_one] at h1
            have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
              Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
            unfold totalWQuartic at hW_hi; push_cast; linarith
      have hchkF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          1 ((2 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hchkF
      have h2gF' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by simpa [hF_card] using h2gF
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn (by norm_num) h2gF' hwHi_F
        (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_F hchkF')

/-- Soundness of `.aniso1Coupled` (`checkLiftCoupledD1Hkz3N3Q` for `j = 2, 3, 4, ...`). -/
theorem rpp_sjm1_aniso1_coupled_closure_n3_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi Fj : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ} {cells : List CoupledD1CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true)
    (hsPrev : ∀ cl ∈ cells, cl.sPrevLb ≤ prevFs.getD (j - 2) 0)
    (hlift : checkLiftCoupledD1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq Fj prevFs cells = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  refine rpp_sjm1_aniso1_of_bound_w4 hj2 hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs hS_eq hcaseA hcaseB hW_hi hWF_lo hWF_hi hchk ?_
  intro p hp0 hpsum
  by_contra hgt; push Not at hgt
  have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) *
      (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
      (1 - (c.alphaSq : ℝ)) *
        (∑ i : Fin j, p i * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) := by
    push_cast; exact hgt.le
  have hcouple : ∀ cl ∈ cells, cl.qHi ≤ 1 / 2 →
      (∑ i : Fin (j - 1), p ⟨i.1, by omega⟩) ≤ (cl.qHi : ℝ) →
      (cl.sPrevLb : ℝ) ≤ ∑ i : Fin (j - 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
    intro cl hcl _ _
    have h1 : (cl.sPrevLb : ℝ) ≤ (prevFs.getD (j - 2) 0 : ℝ) := Rat.cast_le.mpr (hsPrev cl hcl)
    have h2 := hprevF (j - 2) (by omega)
    have hsum_eq : ∑ i : Fin (j - 2 + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) =
        ∑ i : Fin (j - 1),
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    exact h1.trans (h2.trans_eq hsum_eq)
  have hlb := lift_coupled_d1_hkz3_n3_sound hlift hb_pos ht_kz ht_hkz3 hp0 hpsum hprevF hcouple hbind
  linarith



/-- Upgraded 3-step HKZ-3 soundness of `checkRppN2Sjm1Aniso1Q` (`s = j - 1, λ = 1, d₁ = 1`). -/
theorem rpp_sjm1_aniso1_closure_n3_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      (liftAniso1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  have hα : (0 : ℚ) < c.alphaSq ∧ c.alphaSq ≤ 1 := by
    unfold checkRppN2Sjm1Aniso1Q at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.2.2.2.2.2.2.2.1, hchk.1.2.2.2.2.2.2.2.2.1⟩
  refine rpp_sjm1_aniso1_of_bound_w4 hj2 hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs hS_eq hcaseA hcaseB hW_hi hWF_lo hWF_hi hchk ?_
  intro p hp0 hpsum
  obtain ⟨a, htop1⟩ := sum_mul_le_exists_max_dim1 (by omega : 1 ≤ j) hp0 hpsum (fun i => (hb_pos i).le)
  have hsingle : (c.alphaSq : ℝ) * (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
      (1 - (c.alphaSq : ℝ)) * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar a) ≤
      4 * (c.r1 : ℝ) ^ 2 := by
    by_contra hgt; push Not at hgt
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤
        (c.alphaSq : ℝ) * (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
        (1 - (c.alphaSq : ℝ)) * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar a) := by
      push_cast; exact hgt.le
    have hlb := lift_aniso1_hkz3_n3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα.1 hα.2 hprevF (a := a) hbind
    linarith
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα.2
  have hmul := mul_le_mul_of_nonneg_left htop1 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
  linarith

/-- Soundness of `checkRppN2Sjm1Aniso2Q` (`s = j - 1`, `lam = 0`, `dim E₁ ≤ 2`, `liftAniso2Hkz3N3ExactQ`). -/
theorem rpp_sjm1_aniso2_closure_n3_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      (liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm1Aniso2Q n j W_hi caseA c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm1Aniso2Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, _, hwLo_nn, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud, hhF_nn, h2gF⟩, hchkF⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 0 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 0 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 0 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 2 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - (j - 1) := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 0
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 0
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 :=
    hrk_F ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 0).1
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
      rw [hp_sum]; exact_mod_cast hE₁_dim
    obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 hj2
      (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
    have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
        push_cast; exact hgt.le
      have hlb := lift_aniso2_hkz3_n3_exact_sound hj2 hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
      linarith
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hlev_le1 : ∀ k, shiftedLeverage q hq V vR F 0 k ≤ 1 := fun k => by
    rw [shiftedLeverage_zero]; exact leverageScore_le_one q hq _ k
  have h1m2g_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_F : ∀ k ∈ F, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k _ => by
    have hqh : q k * shiftedLeverage q hq V vR F 0 k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_le1 k) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR F 0 k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_S : ∀ i ∈ S, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i _ => by
    have hqh : q i * shiftedLeverage q hq V vR F 0 i ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_le1 i) (hq i).le).trans (by linarith [speedWeightQuartic_le_qMax (hu i).2])
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR F 0 i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 0) le_rfl le_rfl zero_le_one (Or.inl rfl)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ))
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ite_true]
      exact mul_le_of_le_one_right (by exact_mod_cast hr1_nn)
        ((Real.sqrt_le_sqrt (hlev_le1 k)).trans_eq Real.sqrt_one))
    hround hbud_S hbud_F
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    ?_
  intro H hHF hH_rk2
  have hH_rk_eq : matroidRank V H = 2 := by have := hrk_F ▸ matroidRank_mono V hHF; omega
  rw [hH_rk_eq]
  have hsum_mono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) ≤
      ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 0 k)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => ?_).trans_eq
      (Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true, hlev_scale k]; push_cast; rfl)
    have : (0 : ℝ) ≤ if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ) := by
      split_ifs <;> exact_mod_cast (by assumption)
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) this) (Real.sqrt_nonneg _))
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hsum_lev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 0 k ≤ ((2 - c.wLo / W_hi : ℚ) : ℝ) := by
    have h := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 0
    rw [hrk_F, hWF_eq, hW_tot] at h
    have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ F, rppWQuartic (u i)) / totalWQuartic u :=
      (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
        (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
    push_cast at h ⊢; linarith
  have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
      ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · calc ∑ i ∈ F, rppWQuartic (u i)
          ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ = ((F.card : ℚ) / 2 : ℚ) := by push_cast; rfl
    · cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_min]
        exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
        refine le_min hWF_hi ?_
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => (hcaseB hca) (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
  have h2g' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by rw [hF_card]; exact h2gF
  have hchkF' : checkTangEdgeQ caseA F.card c.r1
      (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
      (2 - c.wLo / W_hi) ((2 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hF_card]; exact hchkF
  have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhF_nn h2g' hWF_le_cell
    (fun i _ => shiftedLeverage_nonneg q hq V u F 0 i) hsum_lev_F hchkF'
  exact hsum_mono.trans (by simpa using hres)

/-- Soundness of `checkRppN2Sjm2Aniso2SkipQ` (`s = j - 2`, `lam = 1`, `dim E₁ ≤ 2`, skipping rank-2 flats `≥ s2Skip`). -/
theorem rpp_sjm2_skip_closure_n3_qC {j s2Skip : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = j - 2)
    (hno_big : ¬ ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      (liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm2Aniso2SkipQ n j s2Skip W_hi caseA c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm2Aniso2SkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨_, _, hwLo_pos, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud,
    h2g2, h2g3⟩, hchkF⟩, hall_k2⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 1 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 1 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 1 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 3 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - (j - 2) := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 1).2 hF_ne rfl
    rw [hrk_F] at h; omega
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
      rw [hp_sum]; exact_mod_cast hE₁_dim
    obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
      (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
    have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
        push_cast; exact hgt.le
      have hlb := lift_aniso2_hkz3_n3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
      linarith
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hlev_F_le1 : ∀ k ∈ F, shiftedLeverage q hq V vR F 1 k ≤ 1 := fun k hkF => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hkF
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hlev_S_le : ∀ i ∈ S, shiftedLeverage q hq V vR F 1 i ≤ 1 + (1 / 2) / (c.wLo : ℝ) := fun i hiS => by
    rw [hlev_scale]
    have hiF : i ∉ F := by simp [F, hiS]
    have h1 := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
    have hwi : coordWeight q u i ≤ 1 / 2 := by
      simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
    have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
    have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
      rw [hWF_eq]
      exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
        (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
    have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
        coordWeight q u i / subsetWeight q u F := by ring
    linarith
  have h1m2g_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_F : ∀ k ∈ F, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkF => by
    have hqh : q k * shiftedLeverage q hq V vR F 1 k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_F_le1 k hkF) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR F 1 k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_S : ∀ i ∈ S, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 1 i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiS => by
    have hqh : q i * shiftedLeverage q hq V vR F 1 i ≤ 2 * (1 + (1 / 2) / (c.wLo : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (hlev_S_le i hiS) (hq i).le
      have h2 := speedWeightQuartic_le_qMax (hu i).2
      have h3 : (0 : ℝ) ≤ 1 + (1 / 2) / (c.wLo : ℝ) := by
        have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 1 i)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR F 1 i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2) / (c.wLo : ℝ)) ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 1 i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 1 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ))
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ite_true]
      exact mul_le_of_le_one_right (by exact_mod_cast hr1_nn)
        ((Real.sqrt_le_sqrt (hlev_F_le1 k hkF')).trans_eq Real.sqrt_one))
    hround hbud_S hbud_F
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    ?_
  intro H hHF hH_rk2
  have hH_rk_le : matroidRank V H ≤ 3 := hrk_F ▸ matroidRank_mono V hHF
  have hH_card_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
  have hsum_lev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by
    have h := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
    rw [hrk_F] at h; norm_num at h ⊢; exact h
  have hsum_lev_H : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => shiftedLeverage_nonneg q hq V u F 1 k).trans hsum_lev_F
  have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
      ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) :=
    Finset.sum_congr rfl fun k hk => by rw [ite_eq_left_of_eq_true _ _ (eq_true (hHF hk)), hlev_scale k]; push_cast; rfl
  by_cases hrk2 : matroidRank V H = 2
  · rw [hsum_eq, hrk2]
    have hH_card_lt : H.card < s2Skip := by
      by_contra hge; exact hno_big ⟨H, hHF, hrk2, by omega⟩
    have hH_card_le1 : H.card ≤ n - j := by
      have h := card_le_of_subset_core_rank_lt V hV_dim hHF (by omega : matroidRank V H < matroidRank V F)
      omega
    have hH_card_le : H.card ≤ min (s2Skip - 1) (n - j) := by omega
    have hpair := hall_k2 (H.card - 2) (by omega)
    have hadd2 : H.card - 2 + 2 = H.card := by omega
    rw [hadd2] at hpair
    have h2g_le : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
      have hk_le : (H.card : ℚ) ≤ ((min (s2Skip - 1) (n - j) : ℕ) : ℚ) := by exact_mod_cast hH_card_le
      have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
      nlinarith
    have hWH_le_cell : ∑ i ∈ H, rppWQuartic (u i) ≤
        ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      rw [Rat.cast_min]; refine le_min ?_ ?_
      · calc ∑ i ∈ H, rppWQuartic (u i)
            ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = ((H.card : ℚ) / 2 : ℚ) := by push_cast; rfl
      · have hWH_le_WF : ∑ i ∈ H, rppWQuartic (u i) ≤ ∑ i ∈ F, rppWQuartic (u i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)
        cases hca : caseA with
        | true =>
          simp only [ite_true, Rat.cast_min]
          exact le_min (hWH_le_WF.trans hWF_hi)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        | false =>
          simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
          refine le_min (hWH_le_WF.trans hWF_hi) ?_
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => (hcaseB hca) (hHF (h ▸ hi)), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
    change _ ≤ ((2 : ℚ) : ℝ)
    by_cases hk0H : k₀ ∈ H
    · have hca_true : caseA = true := by
        cases hca : caseA with
        | true => rfl
        | false => exact False.elim ((hcaseB hca) (hHF hk0H))
      subst hca_true
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_nn (by norm_num) h2g_le hWH_le_cell
        (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hsum_lev_H hpair.1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr1_nn (by norm_num) h2g_le hWH_le_cell
        (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hsum_lev_H hpair.2
  · have hrk3 : matroidRank V H = 3 := by omega
    rw [hrk3]
    have hsum_mono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) ≤
        ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => ?_).trans_eq
        (Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true, hlev_scale k]; push_cast; rfl)
      have : (0 : ℝ) ≤ if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ) := by
        split_ifs <;> exact_mod_cast (by assumption)
      exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) this) (Real.sqrt_nonneg _))
    have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
        ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      rw [Rat.cast_min]; refine le_min ?_ ?_
      · calc ∑ i ∈ F, rppWQuartic (u i)
            ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = ((F.card : ℚ) / 2 : ℚ) := by push_cast; rfl
      · cases hca : caseA with
        | true =>
          simp only [ite_true, Rat.cast_min]
          exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        | false =>
          simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
          refine le_min hWF_hi ?_
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => (hcaseB hca) (h ▸ hi), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
    have h2g' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by rw [hF_card]; exact h2g3
    have hchkF' : checkTangEdgeQ caseA F.card c.r1
        (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
        2 ((3 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hF_card]; exact hchkF
    have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn (by norm_num) h2g' hWF_le_cell
      (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hsum_lev_F hchkF'
    exact hsum_mono.trans (by simpa using hres)

/-- Flat closure of `H ⊆ F` inside `F` with respect to `matroidRank V`. -/
noncomputable def flatClosureIn (V : Submodule ℝ (Fin n → ℝ)) (F H : Finset (Fin n)) : Finset (Fin n) :=
  F.filter fun x => matroidRank V (insert x H) = matroidRank V H

theorem subset_flatClosureIn (V : Submodule ℝ (Fin n → ℝ)) {F H : Finset (Fin n)} (hHF : H ⊆ F) :
    H ⊆ flatClosureIn V F H := fun x hx =>
  Finset.mem_filter.mpr ⟨hHF hx, by rw [Finset.insert_eq_of_mem hx]⟩

theorem matroidRank_flatClosureIn (V : Submodule ℝ (Fin n → ℝ)) {F H : Finset (Fin n)} (hHF : H ⊆ F) :
    matroidRank V (flatClosureIn V F H) = matroidRank V H := by
  let Hcl := flatClosureIn V F H
  have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hHF
  have hind : ∀ T : Finset (Fin n), T ⊆ Hcl → matroidRank V (H ∪ T) = matroidRank V H := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hsub
      have ha_rk : matroidRank V (insert a H) = matroidRank V H :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).2
      have hs_rk : matroidRank V (H ∪ s) = matroidRank V H :=
        ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have hsm := submodular_subspace_rank V (insert a H) (H ∪ s)
      have hunion : insert a H ∪ (H ∪ s) = H ∪ insert a s := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter : H ⊆ insert a H ∩ (H ∪ s) :=
        Finset.subset_inter (Finset.subset_insert a H) Finset.subset_union_left
      have hge1 := matroidRank_mono V hinter
      have hge2 := matroidRank_mono V (Finset.subset_union_left (s₁ := H) (s₂ := insert a s))
      rw [hunion, ha_rk, hs_rk] at hsm; omega
  have h1 : matroidRank V Hcl ≤ matroidRank V (H ∪ Hcl) := matroidRank_mono V Finset.subset_union_right
  have h2 := hind Hcl le_rfl
  have h3 : matroidRank V H ≤ matroidRank V Hcl := matroidRank_mono V hH_sub_cl
  change matroidRank V Hcl = matroidRank V H
  omega


theorem rpp_sjm2_aniso3_skip_n3_sound {j s2Skip : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    {M_v : ℝ} (hMv_pos : 0 < M_v)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hu_def : ∀ i, u i = (v i : ℝ) / M_v)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hs_eq : (coloopSet V).card = j - 2)
    (hno_big2 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 2 → H.card < s2Skip)
    (z : Fin j → Fin n → ℤ)
    (hzV : ∀ i, (fun s => (z i s : ℝ)) ∈ V)
    (hV_span : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i, 0 < wNormSq (fun k => speedWeightQuartic (u k)) (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic (u s)) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic (u s)) (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff (fun s => speedWeightQuartic (u s))
          (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, h⟩))
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic (u s)) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 2, h⟩))
    {prevFs : List ℚ}
    (hprevFs : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤
        ∑ i : Fin (k + 1), wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩))
    {W_hi : ℚ} (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    {caseA : Bool} (hcaseA : caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ)
    {c : RppN2CellQ}
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (c.wHi : ℝ))
    (hchk : checkRppN3Sjm2Aniso3SkipQ n j s2Skip W_hi caseA c = true) :
    (liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ) ≤
      ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ∨
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) := by
  unfold checkRppN3Sjm2Aniso3SkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hj3, hjn, hwLo0, hwLoHi, hW_hi_pos, hr1_0, hr2_0, hα0, hα1, hlam0,
    hr12_α, hbud2, hbud1, hhF0, hkLim2_g, hkF_g⟩, hEdgeF⟩, hEdge2⟩
  set q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hv_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  set S := coloopSet V
  set F := Sᶜ
  set t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hF_rk : matroidRank V F = 3 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hF_card : F.card = n - (j - 2) := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  set E₁ := flatShiftActiveSubspace q hq V vR F 0
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR F 0
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 3 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hv_pos hvV F 0).1
    exact h.trans hF_rk.le
  set p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
  by_cases hbig : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤
      (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (∑ i : Fin j, p i * t i)
  · left
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := Rat.cast_pos.mpr hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hab := anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
      hgs E₁ hE₁_le (Real.sqrt_pos.mpr hα0R) (by rw [Real.sqrt_le_one]; exact hα1R) hvV
    have hp0 : ∀ i, 0 ≤ p i := fun i => (hab.1 i).1
    have hp1 : ∀ i, p i ≤ 1 := fun i => (hab.1 i).2
    have hpsum : ∑ i : Fin j, p i ≤ 3 := by
      have hsum_eq : ∑ i : Fin j, p i = (Module.finrank ℝ E₁ : ℝ) := hab.2.1
      rw [hsum_eq]; exact_mod_cast hE₁_dim
    obtain ⟨a, b, c_idx, hab_lt, hbc_lt, htop3⟩ :=
      sum_mul_le_exists_top3_dim3 hj3 hp0 hp1 hpsum (fun i => (hb_pos i).le)
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) +
        (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) := by
      have hmul := mul_le_mul_of_nonneg_left htop3 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith
    exact lift_aniso3_hkz3_n3_exact_sound hj3 hb_pos hkz h3 hα0 hα1 hprevFs hab_lt hbc_lt hbind
  · right
    push Not at hbig
    set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
    have hα_le1 : α ≤ 1 := by rw [Real.sqrt_le_one]; exact hα1R
    have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
    have hr1_0R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_0
    have hr2_0R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_0
    have hr12_R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_α; push_cast at h; exact h
    have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
        (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
        let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
        ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
        Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
      intro θ hθ
      obtain ⟨_, _, z_sum, hzV', h1, h2⟩ :=
        anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
          hgs E₁ hE₁_le hα_pos hα_le1 hθ
      refine ⟨z_sum, hzV', ?_, ?_⟩
      · rw [hα_sq] at h1
        have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
            (c.r1 : ℝ) ^ 2 := by
          have : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          linarith
        nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
          norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
      · rw [hα_sq] at h2
        have hbound_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
            (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hbig.le (by positivity : (0 : ℝ) ≤ 1 / (c.alphaSq : ℝ))
          have hr1_eq : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          rw [hr1_eq] at hmul
          exact h2.trans hmul
        have hwy_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
          have hdiv : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
          linarith
        rw [← Real.sqrt_sq hr2_0R]; exact Real.sqrt_le_sqrt hwy_le
    have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hrad_bud : ∀ {r : ℚ}, 0 ≤ r → 8 * r ^ 2 ≤ (1 - 2 * (1 / ((n : ℚ) + 1))) ^ 2 →
        ∀ k : Fin n, (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) ≤
          1 / 2 - 1 / ((n : ℝ) + 1) := by
      intro r hr0 hr8 k
      rw [shiftedLeverage_zero]
      have hlev1 : leverageScore q hq (V ⊓ wOrthogonal q vR) k ≤ 1 := leverageScore_le_one q hq _ k
      have hq2 : q k ≤ 2 := speedWeightQuartic_le_qMax (hu k).2
      have hqh : q k * leverageScore q hq (V ⊓ wOrthogonal q vR) k ≤ 2 :=
        (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans (by linarith)
      have hsq : ((r : ℝ) * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q vR) k)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (leverageScore_nonneg q hq _ k))]
        have h8R : 8 * (r : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hr8; push_cast at h; exact h
        have h1 : (r : ℝ) ^ 2 * (q k * leverageScore q hq (V ⊓ wOrthogonal q vR) k) ≤ (r : ℝ) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hqh (sq_nonneg _)
        linarith
      have hnn : 0 ≤ (r : ℝ) * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q vR) k) :=
        mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((r : ℝ) * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q vR) k) -
        (1 / 2 - 1 / ((n : ℝ) + 1)))]
    refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
      (Gstar := F) (lam := 0) le_rfl le_rfl zero_le_one (Or.inl rfl)
      (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ))
      hr1_0R hr2_0R
      (fun k hkF => by
        have hkF' : k ∈ F := hkF
        simp only [hkF', ↓reduceIte, shiftedLeverage_zero]
        have h1 : Real.sqrt (leverageScore q hq (V ⊓ wOrthogonal q vR) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (leverageScore_le_one q hq _ k)
        exact mul_le_of_le_one_right hr1_0R h1)
      hround
      (fun i _ => hrad_bud hr2_0 hbud2 i)
      (fun k _ => hrad_bud hr1_0 hbud1 k)
      (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
      ?_
    -- Verify `hRpp_ge2` for any `H ⊆ F` with `2 ≤ matroidRank V H` (`rk(H) ∈ {2, 3}`!)
    intro H hHF hH_rk2
    have hH_rk_le : matroidRank V H ≤ 3 := hF_rk ▸ matroidRank_mono V hHF
    have hscale : ∀ k, shiftedLeverage q hq V vR F 0 k = shiftedLeverage q hq V u H 0 k := by
      intro k
      have hv_eq : vR = M_v • u := by ext i; simp [vR, hu_def i, mul_div_cancel₀ _ hMv_pos.ne']
      rw [shiftedLeverage_zero, shiftedLeverage_zero]
      have horth_eq : wOrthogonal q vR = wOrthogonal q u := by
        rw [hv_eq]; ext x; change wInner q (M_v • u) x = 0 ↔ wInner q u x = 0
        rw [wInner_smul_left, mul_eq_zero]; exact ⟨fun h => h.resolve_left hMv_pos.ne', Or.inr⟩
      rw [horth_eq]
    have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) *
          Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) =
        ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u H 0 k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkF' : k ∈ F := hHF hk
      simp only [hkF', ite_true, hscale k]; push_cast; rfl
    rw [hsum_eq]
    have huV : u ∈ V := by
      have h : u = M_v⁻¹ • vR := by ext k; simp [hu_def k, vR, div_eq_inv_mul]
      rw [h]; exact V.smul_mem _ hvV
    have hH_card_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
    have hWH_le_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
      calc ∑ i ∈ H, rppWQuartic (u i)
          ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hWH_le_F : ∑ i ∈ H, rppWQuartic (u i) ≤ ∑ i ∈ F, rppWQuartic (u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)
    have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2) : ℚ) : ℝ) := by
      cases hcA : caseA with
      | true =>
        simp only [↓reduceIte, Rat.cast_min]
        refine le_min hWF_hi ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
        refine le_min hWF_hi ?_
        have hk0_notF : k₀ ∉ F := by intro h; exact Bool.false_ne_true (hcA ▸ hcaseA.mpr h)
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi
        push_cast; linarith
    by_cases hH_rk3 : matroidRank V H = 3
    · -- Rank-3 subset `H ⊆ F`: bound via `F` (since `H ⊆ F`, `∑_H ≤ ∑_F`!)
      rw [hH_rk3]
      have hmono : ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u H 0 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 0 k)) := by
        have hcongr : ∀ k ∈ H, shiftedLeverage q hq V u H 0 k = shiftedLeverage q hq V u F 0 k := fun k _ => by
          rw [shiftedLeverage_zero, shiftedLeverage_zero]
        rw [Finset.sum_congr rfl fun k hk => by rw [hcongr k hk]]
        exact Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hF_ne : F.Nonempty := hH_ne.mono hHF
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 0
      rw [hF_rk] at hsum_lev
      have hW_tot : wNormSq q u = totalWQuartic u := by
        unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
      have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
        unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hW_tot, hWF_eq] at hsum_lev
      have hW_pos : 0 < totalWQuartic u :=
        Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ F, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo0) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 0 k ≤ ((3 - c.wLo / W_hi : ℚ) : ℝ) := by
        push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ hWF_le_cell
        have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
          calc ∑ i ∈ F, rppWQuartic (u i)
              ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        push_cast; exact h1
      rw [hF_card] at hwHi_F
      have hEdgeF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          (3 - c.wLo / W_hi) ((3 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by
        simpa [hF_card] using hEdgeF
      have h2g_F : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by simpa [hF_card] using hkF_g
      have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => hcaseA.mp h) hr1_0 hhF0 h2g_F
        (by simpa [hF_card] using hwHi_F) (fun i _ => shiftedLeverage_nonneg q hq V u F 0 i)
        hlev_F hEdgeF'
      simpa using hres
    · -- Rank-2 subset `H ⊆ F`: `|H| ≤ min (s2Skip - 1) (n - j)`!
      have hH_rk_eq : matroidRank V H = 2 := by omega
      rw [hH_rk_eq]
      have hH_lt_s2 : H.card < s2Skip := hno_big2 H hHF hH_rk_eq
      have hH_le_nj : H.card ≤ n - j := by
        have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk_eq]; exact hF_rk ▸ by decide)
        omega
      have hH_le_lim : H.card ≤ min (s2Skip - 1) (n - j) := by omega
      have hpair := hEdge2 (H.card - 2) (by omega)
      have hadd2 : H.card - 2 + 2 = H.card := by omega
      rw [hadd2] at hpair
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hH_ne 0
      rw [hH_rk_eq] at hsum_lev
      have hW_pos : 0 < wNormSq q u := by
        have h1 : wNormSq q u = totalWQuartic u := by
          unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1]; exact Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
      have hWH_nn : 0 ≤ subsetWeight q u H := subsetWeight_nonneg hq u H
      have hlev_2 : ∑ k ∈ H, shiftedLeverage q hq V u H 0 k ≤ ((2 : ℚ) : ℝ) := by
        have hdiv_nn : 0 ≤ subsetWeight q u H / wNormSq q u := div_nonneg hWH_nn hW_pos.le
        push_cast; linarith
      have hwHi_H : ∑ i ∈ H, rppWQuartic (u i) ≤
          ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        exact le_min (by push_cast; exact hWH_le_half) (hWH_le_F.trans hWF_le_cell)
      have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
        have hk_le : (H.card : ℚ) ≤ ((min (s2Skip - 1) (n - j) : ℕ) : ℚ) := by exact_mod_cast hH_le_lim
        have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
        nlinarith
      by_cases hk0H : k₀ ∈ H
      · have hcA_true : caseA = true := hcaseA.mpr (hHF hk0H)
        have hchk_use := hpair.1
        rw [hcA_true] at hchk_use hwHi_H
        have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_0 (by norm_num) h2g_H
          hwHi_H (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i) hlev_2 hchk_use
        simpa using hres
      · have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
          hr1_0 (by norm_num) h2g_H hwHi_H (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i)
          hlev_2 hpair.2
        simpa using hres


theorem rpp_sjm3_aniso3_skip_n3_sound {j s2Skip s3Skip : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    {M_v : ℝ} (hMv_pos : 0 < M_v)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hu_def : ∀ i, u i = (v i : ℝ) / M_v)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hs_eq : (coloopSet V).card = j - 3)
    (hno_big2 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 2 → H.card < s2Skip)
    (hno_big3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (z : Fin j → Fin n → ℤ)
    (hzV : ∀ i, (fun s => (z i s : ℝ)) ∈ V)
    (hV_span : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i, 0 < wNormSq (fun k => speedWeightQuartic (u k)) (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic (u s)) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic (u s)) (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff (fun s => speedWeightQuartic (u s))
          (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, h⟩))
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic (u s)) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 2, h⟩))
    {prevFs : List ℚ}
    (hprevFs : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤
        ∑ i : Fin (k + 1), wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩))
    {W_hi : ℚ} (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    {caseA : Bool} (hcaseA : caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ)
    {c : RppN2CellQ}
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (c.wHi : ℝ))
    (hchk : checkRppN3Sjm3Aniso3SkipQ n j s2Skip s3Skip W_hi caseA c = true) :
    (liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ) ≤
      ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ∨
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) := by
  unfold checkRppN3Sjm3Aniso3SkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hj4, hjn, hwLo_pos, hwLoHi, hW_hi_pos, hr1_0, hr2_0, hα0, hα1, hlam1,
    hr12_α, hbud2, hbud1, hkLim2_g, hkLim3_g, hkF_g⟩, hEdgeF⟩, hEdge2⟩, hEdge3⟩
  set q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hv_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [hu_def k, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  set S := coloopSet V
  set F := Sᶜ
  set t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hF_rk : matroidRank V F = 4 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hF_card : F.card = n - (j - 3) := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 3 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hv_pos hvV F 1).2 hF_ne rfl
    rw [hF_rk] at h; omega
  set p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
  by_cases hbig : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤
      (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (∑ i : Fin j, p i * t i)
  · left
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := Rat.cast_pos.mpr hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hab := anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
      hgs E₁ hE₁_le (Real.sqrt_pos.mpr hα0R) (by rw [Real.sqrt_le_one]; exact hα1R) hvV
    have hp0 : ∀ i, 0 ≤ p i := fun i => (hab.1 i).1
    have hp1 : ∀ i, p i ≤ 1 := fun i => (hab.1 i).2
    have hpsum : ∑ i : Fin j, p i ≤ 3 := by
      have hsum_eq : ∑ i : Fin j, p i = (Module.finrank ℝ E₁ : ℝ) := hab.2.1
      rw [hsum_eq]; exact_mod_cast hE₁_dim
    obtain ⟨a, b, c_idx, hab_lt, hbc_lt, htop3⟩ :=
      sum_mul_le_exists_top3_dim3 (by omega : 3 ≤ j) hp0 hp1 hpsum (fun i => (hb_pos i).le)
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) +
        (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) := by
      have hmul := mul_le_mul_of_nonneg_left htop3 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith
    exact lift_aniso3_hkz3_n3_exact_sound (by omega : 3 ≤ j) hb_pos hkz h3 hα0 hα1 hprevFs
      hab_lt hbc_lt hbind
  · right
    push Not at hbig
    set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
    have hα_le1 : α ≤ 1 := by rw [Real.sqrt_le_one]; exact hα1R
    have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
    have hr1_0R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_0
    have hr2_0R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_0
    have hr12_R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_α; push_cast at h; exact h
    have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
        (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
        let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
        ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
        Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
      intro θ hθ
      obtain ⟨_, _, z_sum, hzV', h1, h2⟩ :=
        anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
          hgs E₁ hE₁_le hα_pos hα_le1 hθ
      refine ⟨z_sum, hzV', ?_, ?_⟩
      · rw [hα_sq] at h1
        have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
            (c.r1 : ℝ) ^ 2 := by
          have : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          linarith
        nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
          norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
      · rw [hα_sq] at h2
        have hbound_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
            (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hbig.le (by positivity : (0 : ℝ) ≤ 1 / (c.alphaSq : ℝ))
          have hr1_eq : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          rw [hr1_eq] at hmul
          exact h2.trans hmul
        have hwy_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
          have hdiv : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
          linarith
        rw [← Real.sqrt_sq hr2_0R]; exact Real.sqrt_le_sqrt hwy_le
    have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR F 1 k = shiftedLeverage q hq V u F 1 k := fun k => by
      have hv_eq : vR = M_v • u := by ext i; simp [vR, hu_def i, mul_div_cancel₀ _ hMv_pos.ne']
      rw [hv_eq]; exact shiftedLeverage_smul q hq V u F 1 hMv_pos.ne' k
    have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
      (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
      (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_0R hr2_0R
      (fun k hkF => by
        have hkF' : k ∈ F := hkF
        simp only [hkF', ↓reduceIte]
        have hlev1 : shiftedLeverage q hq V vR F 1 k ≤ 1 := by
          rw [hlev_scale]
          have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV zero_le_one le_rfl hkF'
          have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
            div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
          linarith
        exact mul_le_of_le_one_right hr1_0R ((Real.sqrt_le_sqrt hlev1).trans_eq Real.sqrt_one))
      hround
      (fun i hi => by
        rw [hlev_scale]
        have hiF : i ∉ F := Finset.notMem_compl.mpr hi
        have hlev_le : shiftedLeverage q hq V u F 1 i ≤ 1 + (1 / 2 : ℝ) / (c.wLo : ℝ) := by
          have h1 := shiftedLeverage_le_off_subset hq V (fun s => (hu s).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
          have hwi : coordWeight q u i ≤ 1 / 2 := by
            simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
          have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
            rw [hWF_eq]
            exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
              (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
          have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
              coordWeight q u i / subsetWeight q u F := by ring
          linarith
        have hqh : q i * shiftedLeverage q hq V u F 1 i ≤ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul (speedWeightQuartic_le_qMax (hu i).2) hlev_le
            (shiftedLeverage_nonneg q hq V u F 1 i) (by norm_num)
        have hbudR : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) ≤
            (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hbud2; push_cast at h; exact h
        have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i)) ^ 2 ≤
            (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u F 1 i))]
          nlinarith [sq_nonneg (c.r2 : ℝ)]
        have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) :=
          mul_nonneg hr2_0R (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) -
          (1 / 2 - 1 / ((n : ℝ) + 1)))])
      (fun k hk => by
        rw [hlev_scale]
        have hlev1 : shiftedLeverage q hq V u F 1 k ≤ 1 := by
          have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV zero_le_one le_rfl hk
          have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
            div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
          linarith
        have hqh : q k * shiftedLeverage q hq V u F 1 k ≤ 2 :=
          (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans
            (by linarith [speedWeightQuartic_le_qMax (hu k).2])
        have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hbud1; push_cast at h; exact h
        have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k)) ^ 2 ≤
            (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V u F 1 k))]
          nlinarith [sq_nonneg (c.r1 : ℝ)]
        have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) :=
          mul_nonneg hr1_0R (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) -
          (1 / 2 - 1 / ((n : ℝ) + 1)))])
      (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
      ?_
    -- Verify `hRpp_ge2` for any `H ⊆ F` with `2 ≤ matroidRank V H` (`rk(H) ∈ {2, 3, 4}`!)
    intro H hHF hH_rk2
    have hH_rk_le : matroidRank V H ≤ 4 := hF_rk ▸ matroidRank_mono V hHF
    have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) *
          Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
        ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkF' : k ∈ F := hHF hk
      simp only [hkF', ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2) : ℚ) : ℝ) := by
      cases hcA : caseA with
      | true =>
        simp only [↓reduceIte, Rat.cast_min]
        exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
        refine le_min hWF_hi ?_
        have hk0_notF : k₀ ∉ F := by intro h; exact Bool.false_ne_true (hcA ▸ hcaseA.mpr h)
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
    have hWH_le_cell : ∑ i ∈ H, rppWQuartic (u i) ≤
        ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)).trans hWF_le_cell)
      have h1 : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
        calc ∑ i ∈ H, rppWQuartic (u i)
            ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      push_cast; exact h1
    by_cases hH_rk4 : matroidRank V H = 4
    · -- Rank-4 subset `H ⊆ F`: bound via `F` (`∑_H ≤ ∑_F ≤ 4`, `∑_F h_1 ≤ 3`)!
      rw [hH_rk4]
      have hmono : ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
      rw [hF_rk] at hsum_lev
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((3 : ℚ) : ℝ) := by push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ hWF_le_cell
        have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
          calc ∑ i ∈ F, rppWQuartic (u i)
              ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        push_cast; exact h1
      have hEdgeF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          3 ((4 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hEdgeF
      have h2g_F : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 4 := by simpa [hF_card] using hkF_g
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => hcaseA.mp h) hr1_0 (by norm_num) h2g_F
        hwHi_F (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_F hEdgeF'
    · by_cases hH_rk3 : matroidRank V H = 3
      · -- Rank-3 subset `H ⊆ F`: `|H| ≤ min (s3Skip - 1) (min (n - j + 1) (kF - 1))`!
        rw [hH_rk3]
        have hH_ge3 : 3 ≤ H.card := by have := matroidRank_le_card V H; omega
        have hH_lt_s3 : H.card < s3Skip := hno_big3 H hHF hH_rk3
        have hH_le_nj1 : H.card ≤ n - j + 1 := by
          have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk3, hF_rk]; omega)
          omega
        have hH_lt_kF : H.card < F.card := by
          by_contra hge; push Not at hge
          have heq : H = F := Finset.eq_of_subset_of_card_le hHF hge
          rw [heq, hF_rk] at hH_rk3; omega
        have hH_le_lim : H.card ≤ min (s3Skip - 1) (min (n - j + 1) (n - (j - 3) - 1)) := by omega
        have hpair := hEdge3 (H.card - 3) (by omega)
        have hadd3 : H.card - 3 + 3 = H.card := by omega
        rw [hadd3] at hpair
        have hlev_3 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((3 : ℚ) : ℝ) := by
          have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hHF zero_le_one le_rfl
          rw [hH_rk3] at h; simpa using h
        have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by
          have hk_le : (H.card : ℚ) ≤ ((min (s3Skip - 1) (min (n - j + 1) (n - (j - 3) - 1)) : ℕ) : ℚ) := by
            exact_mod_cast hH_le_lim
          have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
          nlinarith
        by_cases hk0H : k₀ ∈ H
        · have hcA_true : caseA = true := hcaseA.mpr (hHF hk0H)
          have hchk_use := hpair.1; rw [hcA_true] at hchk_use hWH_le_cell
          simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_0 (by norm_num) h2g_H
            hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_3 hchk_use
        · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
            hr1_0 (by norm_num) h2g_H hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i)
            hlev_3 hpair.2
      · -- Rank-2 subset `H ⊆ F`: `|H| ≤ min (s2Skip - 1) (n - j)`!
        have hH_rk_eq : matroidRank V H = 2 := by omega
        rw [hH_rk_eq]
        have hH_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
        have hH_lt_s2 : H.card < s2Skip := hno_big2 H hHF hH_rk_eq
        have hH_le_nj : H.card ≤ n - j := by
          have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk_eq, hF_rk]; omega)
          omega
        have hH_le_lim : H.card ≤ min (s2Skip - 1) (n - j) := by omega
        have hpair := hEdge2 (H.card - 2) (by omega)
        have hadd2 : H.card - 2 + 2 = H.card := by omega
        rw [hadd2] at hpair
        have hlev_2 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by
          have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hHF zero_le_one le_rfl
          rw [hH_rk_eq] at h; simpa using h
        have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
          have hk_le : (H.card : ℚ) ≤ ((min (s2Skip - 1) (n - j) : ℕ) : ℚ) := by exact_mod_cast hH_le_lim
          have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
          nlinarith
        by_cases hk0H : k₀ ∈ H
        · have hcA_true : caseA = true := hcaseA.mpr (hHF hk0H)
          have hchk_use := hpair.1; rw [hcA_true] at hchk_use hWH_le_cell
          simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_0 (by norm_num) h2g_H
            hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_2 hchk_use
        · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
            hr1_0 (by norm_num) h2g_H hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i)
            hlev_2 hpair.2


private theorem matroidRank_flat_eq_one_ext_w4 (V : Submodule ℝ (Fin n → ℝ))
    (F E : Finset (Fin n)) (hF_rk : matroidRank V F = 1) (hFE : F ⊆ E) :
    let C := E.filter fun i => matroidRank V (insert i F) = 1
    F ⊆ C ∧ matroidRank V C = 1 := by
  intro C
  have hFC : F ⊆ C := fun i hi =>
    Finset.mem_filter.mpr ⟨hFE hi, by rw [Finset.insert_eq_of_mem hi]; exact hF_rk⟩
  refine ⟨hFC, ?_⟩
  have hind : ∀ s : Finset (Fin n), s ⊆ C → matroidRank V (F ∪ s) = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; rw [Finset.union_empty]; exact hF_rk
    | @insert a s _ ih =>
      intro hsC
      have ha_rk : matroidRank V (insert a F) = 1 := (Finset.mem_filter.mp (hsC (Finset.mem_insert_self a s))).2
      have hs_rk : matroidRank V (F ∪ s) = 1 := ih fun x hx => hsC (Finset.mem_insert_of_mem hx)
      have hsm := submodular_subspace_rank V (insert a F) (F ∪ s)
      have hunion : insert a F ∪ (F ∪ s) = F ∪ insert a s := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter_ge1 : 1 ≤ matroidRank V (insert a F ∩ (F ∪ s)) :=
        hF_rk ▸ matroidRank_mono V fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_left s hx⟩
      have hge1 : 1 ≤ matroidRank V (F ∪ insert a s) := hF_rk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hs_rk] at hsm; omega
  rw [← Finset.union_eq_right.mpr hFC]; exact hind C (Finset.Subset.refl C)

private theorem rpp_closure_of_aniso_shift_core_w4 {j : ℕ} (hj1 : 1 ≤ j) (_hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {Gstar : Finset (Fin n)} {lam : ℝ}
    (hGF : Gstar ⊆ (coloopSet V)ᶜ)
    (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1)
    (hG_ne : lam = 0 ∨ Gstar.Nonempty)
    {R₁ R₂ R_t3w : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRt3w : ∀ k ∈ (coloopSet V)ᶜ,
      (if k ∈ Gstar then R₁ else R₂) *
        Real.sqrt (shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k) ≤ R_t3w)
    (hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))
      ‖(flatShiftActiveSubspace q hq V (fun s => (v s : ℝ)) Gstar lam).starProjection
        (weightEquiv q hq y)‖ ≤ R₁ ∧
      Real.sqrt (wNormSq q y) ≤ R₂)
    (hS_bud : ∀ i ∈ coloopSet V,
      R₂ * Real.sqrt (q i * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam i) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (hG_le1 : ∀ k ∈ Gstar,
      R₁ * Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (hOff_le1 : ∀ k ∈ (coloopSet V)ᶜ \ Gstar,
      R₂ * Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (hRpp_rk1_or_G :
      (∀ C' ⊆ Gstar, matroidRank V C' = 1 →
        ∑ k ∈ C', (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ Gstar then R₁ else R₂) *
            Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) ≤ 1) →
      ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → 2 ≤ matroidRank V H →
        ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ Gstar then R₁ else R₂) *
            Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) ≤
          (matroidRank V H : ℝ))
    (hRpp_contract : ∀ C : Finset (Fin n), C ⊆ (coloopSet V)ᶜ → matroidRank V C = 1 →
      (∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x C) = 1 → x ∈ C) →
      1 < ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ Gstar then R₁ else R₂) *
          Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) →
      ((∀ C' ⊆ Gstar, matroidRank V C' = 1 →
        ∑ k ∈ C', (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ Gstar then R₁ else R₂) *
            Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) ≤ 1) ∨
       ∃ F0 ⊆ Gstar, F0.Nonempty ∧ F0 ⊆ C) →
      ∀ G' : Finset (Fin n), G' ⊆ (coloopSet V)ᶜ \ C → G'.Nonempty →
        ∑ k ∈ G', (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ Gstar then R₁ else R₂) *
            Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) ≤
          (matroidRank V (G' ∪ C) : ℝ) - 1) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      (∀ qC : ℝ, (∀ k ∈ C, q k ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) := by
  let g : ℝ := 1 / ((n : ℝ) + 1)
  have hg_nn : 0 ≤ g := by positivity
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  let S := coloopSet V
  let F := Sᶜ
  let rad : Fin n → ℝ := fun k => if k ∈ Gstar then R₁ else R₂
  have hrad_nn : ∀ k, 0 ≤ rad k := fun k => by dsimp [rad]; split_ifs <;> assumption
  let ℓ : Fin n → ℝ := fun k =>
    if k ∈ S then 1 else 2 * g + 2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)
  have hℓ_nn : ∀ k, 0 ≤ ℓ k := fun k => by
    dsimp only [ℓ]; split_ifs
    · norm_num
    · have := hrad_nn k; positivity
  have hℓ_le1_off : ∀ k ∉ S, ℓ k ≤ 1 := by
    intro k hkS
    dsimp only [ℓ]; simp only [hkS, ↓reduceIte, rad]
    by_cases hkG : k ∈ Gstar
    · simp only [hkG, ↓reduceIte]; linarith [hG_le1 k hkG]
    · simp only [hkG, ↓reduceIte]
      have hk_off : k ∈ F \ Gstar := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hkS, hkG⟩
      linarith [hOff_le1 k hk_off]
  -- Helper: given `θ ∈ V` with margins `dist1 (θ i) ≥ g + rad i * √(q_i h̃_i)` on `F` and `≥ 1/2` on `S`,
  -- anisotropic Babai rounding produces a lonely time `τ'` contradicting `hv : IsCounterexample v`!
  have hT1_aniso : ∀ θ ∈ V,
      (∀ k ∉ S, g + rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k) ≤ dist1 (θ k)) →
      (∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i)) → False := by
    intro θ hθV hθ_off hθ_on
    obtain ⟨z_sum, hyV, hnorm1, hnorm2⟩ := hround θ hθV
    let y_perp := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
    let τ' := wInner q (θ - fun s => (z_sum s : ℝ)) vR / wNormSq q vR +
      coloopShiftTime q vR Gstar lam y_perp
    have hshift_eq : coloopShiftMap q vR Gstar lam y_perp = (θ - fun s => (z_sum s : ℝ)) - τ' • vR :=
      (shiftedRounding_projOff q hq V hvV hyV Gstar lam).1
    have hy_mem : y_perp ∈ V ⊓ wOrthogonal q vR := wProjOff_mem_inf hq V hvV hyV
    refine hv.2 (hasLR_of_exists_dist1 ⟨τ', fun k => ?_⟩)
    have hdiff : |(θ k - (z_sum k : ℝ)) - τ' * vR k| ≤
        rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k) := by
      have hk_eq : (θ k - (z_sum k : ℝ)) - τ' * vR k = coloopShiftMap q vR Gstar lam y_perp k :=
        (congrFun hshift_eq k).symm
      rw [hk_eq]; dsimp only [rad]
      by_cases hkG : k ∈ Gstar
      · simp only [hkG, ↓reduceIte]
        exact (aniso_shiftedRounding_on_flat hq V vR Gstar lam hy_mem hkG).trans
          (mul_le_mul_of_nonneg_right hnorm1 (Real.sqrt_nonneg _))
      · simp only [hkG, ↓reduceIte]
        exact (shiftedRounding_of_coloopSplit q hq V vR Gstar lam hy_mem k).trans
          (mul_le_mul_of_nonneg_right hnorm2 (Real.sqrt_nonneg _))
    have htri : dist1 (θ k) ≤ dist1 (τ' * vR k) + |(θ k - (z_sum k : ℝ)) - τ' * vR k| := by
      have h1 := dist1_sub_le (θ k - (z_sum k : ℝ)) (τ' * vR k)
      have h2 : dist1 (θ k - (z_sum k : ℝ)) = dist1 (θ k) := by
        simpa [sub_eq_add_neg] using dist1_add_int (θ k) (-z_sum k)
      rw [h2] at h1; linarith
    by_cases hkS : k ∈ S
    · have hS_k := hS_bud k hkS
      have hnotG : k ∉ Gstar := fun h => (Finset.mem_compl.mp (hGF h)) hkS
      have hrad_k : rad k = R₂ := by simp [rad, hnotG]
      rw [hrad_k] at hdiff
      have hOn := hθ_on k hkS
      have hdist_eq : dist1 (τ' * (v k : ℝ)) = dist1 (τ' * vR k) := rfl
      rw [hdist_eq]; linarith
    · have hOff := hθ_off k hkS
      have hdist_eq : dist1 (τ' * (v k : ℝ)) = dist1 (τ' * vR k) := rfl
      rw [hdist_eq]; linarith
  have hfound_F0 : ∃ F0 : Finset (Fin n), F0 ⊆ F ∧ F0.Nonempty ∧ matroidRank V F0 = 1 ∧ 1 < ∑ i ∈ F0, ℓ i ∧
      ((∀ C' ⊆ Gstar, matroidRank V C' = 1 →
        ∑ k ∈ C', (2 * g + 2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) ≤ 1) ∨
       F0 ⊆ Gstar) := by
    by_cases hG1 : ∃ F0 ⊆ Gstar, matroidRank V F0 = 1 ∧
        1 < ∑ k ∈ F0, (2 * g + 2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k))
    · rcases hG1 with ⟨F0, hF0_G, hF0_rk1, hF0_gt⟩
      have hF0_sub : F0 ⊆ F := hF0_G.trans hGF
      have hF0_ne : F0.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, matroidRank_empty] at hF0_rk1; omega
      have hsum_eq : ∑ i ∈ F0, ℓ i = ∑ k ∈ F0, (2 * g + 2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) :=
        Finset.sum_congr rfl fun i hi => by dsimp only [ℓ]; simp [Finset.mem_compl.mp (hF0_sub hi)]
      exact ⟨F0, hF0_sub, hF0_ne, hF0_rk1, hsum_eq ▸ hF0_gt, Or.inr hF0_G⟩
    · have hnoG : ∀ C' ⊆ Gstar, matroidRank V C' = 1 →
          ∑ k ∈ C', (2 * g + 2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) ≤ 1 := by
        intro C' hC' hC'1; by_contra hgt; push Not at hgt; exact hG1 ⟨C', hC', hC'1, hgt⟩
      by_cases hindep : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ i ≤ (matroidRank V E : ℝ)
      · exfalso
        obtain ⟨ℓ', hℓ'_mem, hℓ'_ge⟩ := indep_polytope_le_convex_bases V ℓ hℓ_nn hindep
        have hmar' : HasTorusMargins V ℓ' := by
          rw [hV_intSpan] at hℓ'_mem ⊢
          exact hasTorusMargins_of_intSpan_mem_convexHull_bases B_int hℓ'_mem
        rcases (hmar'.mono hℓ'_ge) 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
        refine hT1_aniso θ hθV (fun k hkS => ?_) (fun i hiS => ?_)
        · have h1 := hθ_dist k
          have hdist : dist1 ((0 : Fin n → ℝ) k + θ k + (z_shift k : ℝ)) = dist1 (θ k) := by
            simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ k) (z_shift k)
          rw [hdist] at h1; dsimp only [ℓ] at h1; simp only [hkS, ↓reduceIte] at h1; linarith
        · have h1 := hθ_dist i
          have hdist : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
            simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
          rw [hdist] at h1; dsimp only [ℓ] at h1; simp only [hiS, ↓reduceIte] at h1; linarith
      · push Not at hindep
        rcases hindep with ⟨E, hE_viol⟩
        let F0 : Finset (Fin n) := E \ S
        have hF0_sub : F0 ⊆ F := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        have hsplit_E : ∑ i ∈ E, ℓ i = ((E ∩ S).card : ℝ) + ∑ i ∈ F0, ℓ i := by
          have hunion : (E ∩ S) ∪ F0 = E := by
            ext i; simp only [F0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hdisj : Disjoint (E ∩ S) F0 := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj]; congr 1
          have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by
            dsimp only [ℓ]; simp [(Finset.mem_inter.mp hi).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hrk_E := matroidRank_union_coloops V E
        have hF0_viol : (matroidRank V F0 : ℝ) < ∑ i ∈ F0, ℓ i := by
          rw [hsplit_E, hrk_E, Nat.cast_add] at hE_viol; linarith
        have hF0_ne : F0.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, matroidRank_empty, Finset.sum_empty, Nat.cast_zero] at hF0_viol; linarith
        have hF0_rk_pos : 1 ≤ matroidRank V F0 := one_le_matroidRank_of_pos_real hvR_pos hvV hF0_ne
        have hF0_rk1 : matroidRank V F0 = 1 := by
          by_contra hne
          have hge2 : 2 ≤ matroidRank V F0 := by omega
          have hsum_eq : ∑ i ∈ F0, ℓ i = ∑ k ∈ F0, (2 * g +
              2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) :=
            Finset.sum_congr rfl fun i hi => by
              dsimp only [ℓ]; simp [Finset.mem_compl.mp (hF0_sub hi)]
          rw [hsum_eq] at hF0_viol
          linarith [hRpp_rk1_or_G hnoG F0 hF0_sub hge2]
        rw [hF0_rk1, Nat.cast_one] at hF0_viol
        exact ⟨F0, hF0_sub, hF0_ne, hF0_rk1, hF0_viol, Or.inl hnoG⟩
  · rcases hfound_F0 with ⟨F0, hF0_sub, hF0_ne, hF0_rk1, hF0_viol, hG_or_F0⟩
    have hF0_card2 : 2 ≤ F0.card := by
      by_contra hlt2
      have h1 : F0.card = 1 := by have := hF0_ne.card_pos; omega
      rcases Finset.card_eq_one.mp h1 with ⟨i₀, hF0_eq⟩
      have hi₀_notS : i₀ ∉ S := Finset.mem_compl.mp (hF0_sub (hF0_eq ▸ Finset.mem_singleton_self i₀))
      rw [hF0_eq, Finset.sum_singleton] at hF0_viol
      linarith [hℓ_le1_off i₀ hi₀_notS]
    let C : Finset (Fin n) := F.filter fun i => matroidRank V (insert i F0) = 1
    have hFC_and_rk := matroidRank_flat_eq_one_ext_w4 V F0 F hF0_rk1 hF0_sub
    have hFC : F0 ⊆ C := hFC_and_rk.1
    have hC_rk : matroidRank V C = 1 := hFC_and_rk.2
    have hC_sub_F : C ⊆ F := Finset.filter_subset _ _
    have hC_flat : ∀ x ∈ F, matroidRank V (insert x C) = 1 → x ∈ C := fun x hxF hx1 => by
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      have h1 : 1 ≤ matroidRank V (insert x F0) := hF0_rk1 ▸ matroidRank_mono V (Finset.subset_insert x F0)
      have h2 : matroidRank V (insert x F0) ≤ matroidRank V (insert x C) :=
        matroidRank_mono V (Finset.insert_subset_insert x hFC)
      omega
    have hC_disj_S : Disjoint S C :=
      Finset.disjoint_left.mpr fun i hiS hiC => (Finset.mem_compl.mp (hC_sub_F hiC)) hiS
    have hC_card2 : 2 ≤ C.card := hF0_card2.trans (Finset.card_le_card hFC)
    have hC_card_le : C.card ≤ n - j := by
      have hsm := submodular_subspace_rank V C Cᶜ
      have hrk_u := matroidRank_univ_eq_finrank V
      rw [Finset.union_compl, hrk_u, hV_dim, hC_rk] at hsm
      have hle_Cc : matroidRank V Cᶜ ≤ Cᶜ.card := matroidRank_le_card V Cᶜ
      have hCc_card : Cᶜ.card = n - C.card := by rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hC_sum_gt1 : 1 < ∑ i ∈ C, ℓ i := by
      have h1 : ∑ i ∈ F0, ℓ i ≤ ∑ i ∈ C, ℓ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hFC fun i _ _ => hℓ_nn i
      linarith
    have hC_sum_eq : ∑ i ∈ C, ℓ i = ∑ k ∈ C, (2 * g +
        2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) :=
      Finset.sum_congr rfl fun i hi => by dsimp only [ℓ]; simp [Finset.mem_compl.mp (hC_sub_F hi)]
    refine ⟨C, hC_disj_S, hC_card2, hC_card_le, hC_rk, ?_⟩
    intro qC hqC hC_ok
    -- Contract `C` and apply `L3+` / `LRC C.card` identically to `rpp_closure_of_coloopLambda_qC`!
    have htorus_C : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) := by
      let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
      have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by dsimp [ℓ']; split_ifs; exact le_rfl; exact hℓ_nn i
      have hℓ'_rk : ∀ E' : Finset (Fin n), ∑ i ∈ E', ℓ' i ≤ (matroidRank (contractSubspace V C) E' : ℝ) := by
        intro E'
        let G' : Finset (Fin n) := (E' \ S) \ C
        have hsum_E' : ∑ i ∈ E', ℓ' i = ((E' ∩ S).card : ℝ) + ∑ i ∈ G', ℓ i := by
          have hunion : (E' ∩ S) ∪ (E' \ S) = E' := by
            ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hdisj1 : Disjoint (E' ∩ S) (E' \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj1]
          have hS_part : ∑ i ∈ E' ∩ S, ℓ' i = ((E' ∩ S).card : ℝ) := by
            have h1 : ∀ i ∈ E' ∩ S, ℓ' i = 1 := fun i hi => by
              have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
              have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj_S hiS
              simp [ℓ', ℓ, hiC, hiS]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hG_part : ∑ i ∈ E' \ S, ℓ' i = ∑ i ∈ G', ℓ i := by
            have hu2 : ((E' \ S) ∩ C) ∪ G' = E' \ S := by
              ext i; simp only [G', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hd2 : Disjoint ((E' \ S) ∩ C) G' := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            conv_lhs => rw [← hu2]
            rw [Finset.sum_union hd2]
            have hC0 : ∑ i ∈ (E' \ S) ∩ C, ℓ' i = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [ℓ', (Finset.mem_inter.mp hi).2]
            rw [hC0, zero_add]
            exact Finset.sum_congr rfl fun i hi => by simp [ℓ', (Finset.mem_sdiff.mp hi).2]
          rw [hS_part, hG_part]
        rw [hsum_E']
        -- `rk(V/C, E') = (E' ∩ S).card + rk(V, G' ∪ C) - 1`
        have hES_col : E' ∩ S ⊆ coloopSet (contractSubspace V C) := by
          intro i hi
          have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
          refine mem_coloopSet.mpr ⟨mem_coloopSet.mp hiS, fun k hkC => ?_⟩
          have hki : k ≠ i := fun h => Finset.disjoint_left.mp hC_disj_S hiS (h ▸ hkC)
          simp [Pi.single_eq_of_ne hki]
        have hrk_E' : (E' ∩ S).card + matroidRank (contractSubspace V C) G' ≤
            matroidRank (contractSubspace V C) E' := by
          have hsub_u : (E' ∩ S) ∪ G' ⊆ E' := Finset.union_subset Finset.inter_subset_left
            (Finset.sdiff_subset.trans Finset.sdiff_subset)
          have hmono := matroidRank_mono (contractSubspace V C) hsub_u
          have hcol := matroidRank_union_coloops (contractSubspace V C) ((E' ∩ S) ∪ G')
          have hES_sub : E' ∩ S ⊆ ((E' ∩ S) ∪ G') ∩ coloopSet (contractSubspace V C) := fun i hi =>
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi, hES_col hi⟩
          have hdisj_G' : G' ⊆ ((E' ∩ S) ∪ G') \ coloopSet (contractSubspace V C) := by
            intro i hi
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi, fun hcol_i => ?_⟩
            have hcol_V : i ∈ S := mem_coloopSet.mpr (mem_coloopSet.mp hcol_i).1
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hcol_V
          have h1 := Finset.card_le_card hES_sub
          have h2 := matroidRank_mono (contractSubspace V C) hdisj_G'
          omega
        by_cases hG'_emp : G' = ∅
        · rw [hG'_emp, Finset.sum_empty, add_zero]; exact_mod_cast (by omega : (E' ∩ S).card ≤ _)
        · have hG'_ne : G'.Nonempty := Finset.ne_empty_iff_nonempty.mp hG'_emp
          have hG'_sub_F : G' ⊆ F := fun i hi =>
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
          have hG'_sub_FC : G' ⊆ F \ C := fun i hi =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2,
              (Finset.mem_sdiff.mp hi).2⟩
          have hrk_G'C : matroidRank (contractSubspace V C) G' + 1 = matroidRank V (G' ∪ C) := by
            have h1 := matroidRank_contractSubspace V C G'
            rw [hC_rk] at h1
            omega
          have hG'_sum_eq : ∑ i ∈ G', ℓ i = ∑ k ∈ G', (2 * g +
              2 * rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k)) :=
            Finset.sum_congr rfl fun i hi => by
              dsimp only [ℓ]; simp [Finset.mem_compl.mp (hG'_sub_F hi)]
          have hbound := hRpp_contract C hC_sub_F hC_rk hC_flat (hC_sum_eq ▸ hC_sum_gt1)
            (hG_or_F0.imp id fun hF0G => ⟨F0, hF0G, hF0_ne, hFC⟩) G' hG'_sub_FC hG'_ne
          have hG'_le : ∑ i ∈ G', ℓ i ≤ (matroidRank (contractSubspace V C) G' : ℝ) := by
            have hcast : (matroidRank (contractSubspace V C) G' : ℝ) + 1 = (matroidRank V (G' ∪ C) : ℝ) := by
              exact_mod_cast hrk_G'C
            linarith
          have hcast2 : ((E' ∩ S).card : ℝ) + (matroidRank (contractSubspace V C) G' : ℝ) ≤
              (matroidRank (contractSubspace V C) E' : ℝ) := by exact_mod_cast hrk_E'
          linarith
      obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ := indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
      have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
        rw [hV_intSpan] at hℓ''_mem ⊢
        exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
      exact hmar''.mono hℓ''_ge
    -- Now pick `t₀ ∈ ℝ` via `LRC C.card` on `v|_C`, shift into `contractSubspace V C`, and close by `hT1_aniso`!
    have hv_inj := injective_of_counterexample_of_prev hprev hv
    let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let w : Fin C.card → ℕ := fun a => v (eC a).1
    have hw_pos : ∀ a, 0 < w a := fun a => hv.1 (eC a).1
    have hw_inj : Function.Injective w := fun a b hab => eC.injective (Subtype.ext (hv_inj hab))
    obtain ⟨t₀, _, ht₀⟩ := hprev C.card (by omega) w hw_inj hw_pos
    let x₀ : Fin n → ℝ := t₀ • vR
    rcases htorus_C x₀ with ⟨ϕ, hϕC, z_sh, hϕ_dist⟩
    have hϕV : ϕ ∈ V := hϕC.1
    have hϕ_zero : ∀ k ∈ C, ϕ k = 0 := hϕC.2
    let θ : Fin n → ℝ := x₀ + ϕ
    have hθV : θ ∈ V := V.add_mem (V.smul_mem t₀ hvV) hϕV
    refine hT1_aniso θ hθV (fun k hkS => ?_) (fun i hiS => ?_)
    · by_cases hkC : k ∈ C
      · have hdist_eq : dist1 (θ k) = dist1 (t₀ * (v k : ℝ)) := by
          simp [θ, x₀, vR, hϕ_zero k hkC]
        rw [hdist_eq]
        have ht₀_k : 1 / ((C.card : ℝ) + 1) ≤ dist1 (t₀ * (v k : ℝ)) := by
          have h1 := ht₀ (eC.symm ⟨k, hkC⟩)
          rw [dist1_eq_distToInt, mul_comm]
          simpa [w, eC.apply_symm_apply] using h1
        have hmul : rad k * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar lam k) ≤ Real.sqrt qC * R_t3w := by
          rw [Real.sqrt_mul (hq k).le]
          have h1 : rad k * (Real.sqrt (q k) * Real.sqrt (shiftedLeverage q hq V vR Gstar lam k)) =
              Real.sqrt (q k) * (rad k * Real.sqrt (shiftedLeverage q hq V vR Gstar lam k)) := by ring
          rw [h1]
          have h2 : rad k * Real.sqrt (shiftedLeverage q hq V vR Gstar lam k) ≤ R_t3w :=
            hRt3w k (Finset.mem_compl.mpr hkS)
          have h3 : Real.sqrt (q k) ≤ Real.sqrt qC := Real.sqrt_le_sqrt (hqC k hkC)
          exact mul_le_mul h3 h2 (mul_nonneg (hrad_nn k) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        linarith
      · have h1 := hϕ_dist k
        have hdist : dist1 (x₀ k + ϕ k + (z_sh k : ℝ)) = dist1 (θ k) := dist1_add_int (θ k) (z_sh k)
        rw [hdist] at h1; simp only [hkC, ↓reduceIte, ℓ, hkS] at h1; linarith
    · have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj_S hiS
      have h1 := hϕ_dist i
      have hdist : dist1 (x₀ i + ϕ i + (z_sh i : ℝ)) = dist1 (θ i) := dist1_add_int (θ i) (z_sh i)
      rw [hdist] at h1; simp only [hiC, ↓reduceIte, ℓ, hiS] at h1; linarith

/-- Public anisotropic-shift `R++` closure theorem (`rpp_closure_of_aniso_shift_qC`). -/

private theorem insert_inter_union_eq_w4 {α : Type*} [DecidableEq α] (x : α) (A B : Finset α) :
    insert x (A ∩ B) ∪ A = insert x A := by
  ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto

private theorem insert_inter_union_right_eq_w4 {α : Type*} [DecidableEq α] (x : α) (A B : Finset α) :
    insert x (A ∩ B) ∪ B = insert x B := by
  ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto

private theorem inter_union_sdiff_eq_w4 {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

set_option maxHeartbeats 800000 in
/-- **Soundness of `checkRppN2CellQ` (`rpp_n2_rank2_closure_qC`):**
For `j - s ≥ 4` and any rank-2 flat `G_* ⊆ F` (`|G_*| = kG`, `W_{G_*} ∈ [c.wLo, c.wHi]`), closes `V`
using anisotropic Babai (`λ = 0, d₁ = 2` via `liftAniso2Hkz3N3ExactQ` OR `λ = 1, d₁ = 1` via
`liftAniso1Hkz3N3Q`) and submodular flat bounds (`non_superset_flat_card_submodular` Parts 1 & 3)! -/
theorem rpp_n2_rank2_closure_n3_qC {j s kG : ℕ} (hjs3 : 2 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (Gstar : Finset (Fin n)) (hGF : Gstar ⊆ (coloopSet V)ᶜ)
    (hG_rk : matroidRank V Gstar = 2)
    (hG_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Gstar) = 2 → x ∈ Gstar)
    (hG_card : Gstar.card = kG)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ Gstar)
    (hcaseB : caseA = false → k₀ ∉ Gstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWG_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWG_hi : ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN2CellQ n j s kG W_hi caseA c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2CellQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _, hkG2, hkG_le, hWhi_pos, hwLo_nn, _, hlam0Q, hlam1Q, hlam_cases, hr1_nn, hr2_nn,
    hα0, hα1, hr12_sq, hr2_bud, hr1_bud, hhGUp_nn, h2kGg⟩, hchkG⟩, hall_sup⟩, hall_nonsup⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k =
      shiftedLeverage q hq V u Gstar (c.lam : ℝ) k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u Gstar (c.lam : ℝ) hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hG_ne : Gstar.Nonempty := Finset.card_pos.mp (by omega)
  have hlam01 : (0 : ℝ) ≤ (c.lam : ℝ) ∧ (c.lam : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hlam0Q, by exact_mod_cast hlam1Q⟩
  set E₁ := flatShiftActiveSubspace q hq V vR Gstar (c.lam : ℝ)
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR Gstar (c.lam : ℝ)
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_cases hlam1 : c.lam = 1
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 1 := by
          have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).2 hG_ne (by exact_mod_cast hlam1)
          rw [hG_rk] at h; omega
        have hp_sum1 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 1 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, htop1⟩ := sum_mul_le_exists_max_dim1 (by omega : 1 ≤ j)
          (fun i => (hp_b i).1) hp_sum1 (fun i => (hb_pos i).le)
        have hsingle : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a := by
            push_cast; exact hgt.le
          have hlb := lift_aniso1_hkz3_n3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF (a := a) hbind
          simp only [hlam1, ite_true] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop1 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 :=
          hG_rk ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).1
        have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
        have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso2_hkz3_n3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
          simp only [hlam1, ite_false] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hWG_eq : subsetWeight q u Gstar = ∑ i ∈ Gstar, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hlev_G_le1 : ∀ k ∈ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 1 := fun k hkG => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := Gstar) (lam := (c.lam : ℝ)) hlam01.1 hlam01.2 hkG
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  set hOffSingleR : ℝ := if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)
  have hhOff_ge1 : 1 ≤ hOffSingleR := by
    dsimp only [hOffSingleR]; by_cases hlam0 : c.lam = 0
    · simp [hlam0]
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hterm_nn : 0 ≤ (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by positivity
      linarith
  have hlev_off_le : ∀ i ∉ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ hOffSingleR := fun i hiG => by
    rw [hlev_scale]; dsimp only [hOffSingleR]
    by_cases hlam0 : c.lam = 0
    · simp only [hlam0, ite_true, Rat.cast_zero, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ i
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have h1' := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := Gstar) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hiG
      have hwi : coordWeight q u i ≤ 1 / 2 := by
        simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      have hwi_nn : 0 ≤ coordWeight q u i := div_nonneg (sq_nonneg _) (hq i).le
      have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hdiv : coordWeight q u i / subsetWeight q u Gstar ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        rw [hWG_eq]
        exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWG_lo)).trans
          (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWG_lo)
      have hsub_nn : 0 ≤ coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by
        have hWn : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hmul : (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) ≤
          (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have heq : coordWeight q u i * ((c.lam : ℝ) ^ 2 / subsetWeight q u Gstar - (1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) =
          (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) -
            coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by ring
      rw [heq] at h1'
      linarith [show (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) by ring]
  have hr1_le_r2 : (c.r1 : ℝ) ≤ (c.r2 : ℝ) := by
    have hsq : (c.r1 : ℝ) ^ 2 ≤ (c.r2 : ℝ) ^ 2 := by
      have h1 : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have h2 : (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 ≤ 1 * (c.r2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1R (sq_nonneg _)
      linarith
    have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    nlinarith [sq_nonneg ((c.r1 : ℝ) - (c.r2 : ℝ))]
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_G : ∀ k ∈ Gstar, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkG => by
    have hqh : q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_G_le1 k hkG) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_off : ∀ i ∉ Gstar, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiG => by
    have hqh : q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ 2 * hOffSingleR :=
      (mul_le_mul_of_nonneg_left (hlev_off_le i hiG) (hq i).le).trans
        (mul_le_mul_of_nonneg_right (speedWeightQuartic_le_qMax (hu i).2) (by linarith))
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * hOffSingleR ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud
        dsimp only [hOffSingleR]; split_ifs at h ⊢ <;> (push_cast at h; exact h)
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  -- Helper: margin sum on `Gstar` is `≤ 2`, and on any disjoint `A ⊆ F \ Gstar` matches Check 2/3a/3b!
  let mTerm : Fin n → ℝ := fun k => 2 * (1 / ((n : ℝ) + 1)) +
    2 * (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) *
      Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)
  have hmTerm_nn : ∀ k, 0 ≤ mTerm k := fun k => by
    dsimp [mTerm]; have : 0 ≤ (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) := by
      split_ifs <;> exact_mod_cast ‹_›
    positivity
  have hGstar_le2 : ∑ k ∈ Gstar, mTerm k ≤ 2 := by
    have hsum_eq : ∑ k ∈ Gstar, mTerm k = ∑ k ∈ Gstar, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_G : ∑ k ∈ Gstar, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
        ((1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
      have h1 := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hG_ne (c.lam : ℝ)
      rw [hG_rk, hWG_eq, hW_tot] at h1
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWG_lo hW_pos.le)
      have hsq_nn : 0 ≤ (1 - (c.lam : ℝ)) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u ≤ 1 - (c.wLo : ℝ) / (W_hi : ℝ)) hsq_nn
      push_cast; linarith
    have hwG_le : ∑ i ∈ Gstar, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      have hhalf : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((kG : ℚ) : ℝ) / 2 := by
        calc ∑ i ∈ Gstar, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((kG : ℚ) : ℝ) / 2 := by simp [hG_card, div_eq_mul_inv]
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_min]
        exact le_min hWG_hi (le_min (by push_cast; exact hhalf)
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
        refine le_min hWG_hi (le_min (by push_cast; exact hhalf) ?_)
        have hk0_notG : k₀ ∉ Gstar := hcaseB hca
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Gstar ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notG (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
    have h2g' : 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by rw [hG_card]; exact h2kGg
    have hchkG' : checkTangEdgeQ caseA Gstar.card c.r1
        (if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)))
        (1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi))
        ((2 - 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hG_card]; exact hchkG
    have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhGUp_nn h2g' hwG_le
      (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_G hchkG'
    simpa using hres
  have hwOff_le : ∀ A : Finset (Fin n), Disjoint A Gstar →
      ∑ i ∈ A, rppWQuartic (u i) ≤
        ((min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)) : ℚ) : ℝ) := by
    intro A hdisj
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · have hcast : (((A.card : ℚ) / 2 : ℚ) : ℝ) = (A.card : ℝ) / 2 := by push_cast; rfl
      rw [hcast]
      calc ∑ i ∈ A, rppWQuartic (u i)
          ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    · have hsum_union : ∑ i ∈ A, rppWQuartic (u i) + ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_max]
        refine le_max_of_le_right ?_
        have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
          have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (hcaseA hca)
          simpa [hk₀, rppWQuartic_one] using this
        have hmaxG : max (1 / 2 : ℝ) (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := max_le hwk0 hWG_lo
        push_cast; linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_max]
        refine le_max_of_le_right ?_; push_cast; linarith
  have hdisj_sum_le : ∀ (A : Finset (Fin n)) (rho : ℕ) (rhs : ℚ),
      Disjoint A Gstar → matroidRank V A ≤ rho →
      (2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ rhs) →
      let wA := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      (checkTangEdgeQ (!caseA) A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true ∧
       checkTangEdgeQ false A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true) →
      ∑ k ∈ A, mTerm k ≤ (rhs : ℝ) := by
    intro A rho rhs hdisj hrkA h2g wA hA hpair
    have hsum_eq : ∑ k ∈ A, mTerm k = ∑ k ∈ A, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by
        have hkG : k ∉ Gstar := Finset.disjoint_left.mp hdisj hk
        dsimp [mTerm]; simp only [hkG, ite_false, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisj
    have hhA_nn : (0 : ℚ) ≤ hA := by
      dsimp only [hA]; by_cases hlam0 : c.lam = 0
      · simp [hlam0]
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwA_nn : (0 : ℚ) ≤ wA := by
          dsimp only [wA]
          refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
          cases caseA <;> exact le_max_left 0 _
        exact add_nonneg (Nat.cast_nonneg rho) (div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le)
    have hlev_A : ∑ k ∈ A, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hA : ℝ) := by
      have h1 := sum_shiftedLeverage_disjoint_le hq V (fun k => (hu k).1) huV
        (G := Gstar) (H := A) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hdisj
      rw [hWA_eq, hWG_eq] at h1
      dsimp only [hA]
      have hsub0 : 0 ≤ ((1 - (c.lam : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
        have : 0 ≤ ∑ i ∈ A, rppWQuartic (u i) := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hrk_cast : (matroidRank V A : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrkA
      by_cases hlam0 : c.lam = 0
      · simp only [hlam0, ite_true, Rat.cast_zero] at h1 ⊢
        have hzero : ((0 : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) = 0 := by ring
        have hsub0' : 0 ≤ ((1 - (0 : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
          simpa [hlam0] using hsub0
        push_cast; linarith
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
        have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
          (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
            (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
        have hmul : (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) ≤
            (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        have hrew : ((c.lam : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) =
            (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) := by ring
        have hrew2 : (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) := by ring
        push_cast; linarith
    by_cases hk0A : k₀ ∈ A
    · have hca_false : caseA = false := by
        cases hca : caseA with
        | false => rfl
        | true => exact False.elim (Finset.disjoint_left.mp hdisj hk0A (hcaseA hca))
      have hchk1 := hpair.1; rw [hca_false] at hchk1
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0A) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hchk1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hpair.2
  -- Helper: flat closure bound for any flat `H ⊆ F` with `2 ≤ matroidRank V H`:
  -- (a) if `Gstar ⊆ H`, then `∑_H mTerm ≤ rk H`;
  -- (b) if `Disjoint H Gstar`, then `∑_H mTerm ≤ rk H`;
  -- (c) if `¬ Gstar ⊆ H` and `(H ∩ Gstar).Nonempty` and `H` is a flat, then `∑_{H \ Gstar} mTerm ≤ rk H - 1`!
  have hflat_sup_le : ∀ H : Finset (Fin n), H ⊆ F → Gstar ⊆ H → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hHF hGH
    have hrk_ge2 : 2 ≤ matroidRank V H := hG_rk ▸ matroidRank_mono V hGH
    have hrk_le : matroidRank V H ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V hHF
    by_cases hHEq : H = Gstar
    · rw [hHEq, hG_rk]; push_cast; exact hGstar_le2
    · by_cases hrk2 : matroidRank V H = 2
      · exfalso
        have hsub_ne : ¬ H ⊆ Gstar := fun h => hHEq (Finset.Subset.antisymm h hGH)
        rcases Finset.not_subset.mp hsub_ne with ⟨x, hxH, hxnotG⟩
        have h1 : 2 ≤ matroidRank V (insert x Gstar) := hG_rk ▸ matroidRank_mono V (Finset.subset_insert x Gstar)
        have h2 : matroidRank V (insert x Gstar) ≤ matroidRank V H := matroidRank_mono V (Finset.insert_subset hxH hGH)
        exact hxnotG (hG_flat x (hHF hxH) (by omega))
      · set rho := matroidRank V H
        have hrho3 : 3 ≤ rho := by omega
        set A := H \ Gstar
        have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
        have hA_ne : A.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hHEq (Finset.Subset.antisymm hemp hGH)
        have hA_card_pos : 1 ≤ A.card := hA_ne.card_pos
        have hA_card_le : A.card ≤ if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG := by
          have hcard_eq : A.card + kG = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hGH
            change A.card + Gstar.card = H.card at hcs; omega
          split_ifs with hlt
          · have hH_le := card_le_of_subset_core_rank_lt V hV_dim hHF (by change rho < matroidRank V F; omega)
            omega
          · have hH_le : H.card ≤ n - s := hF_card ▸ Finset.card_le_card hHF
            omega
        have hadd3 : rho - 3 + 3 = rho := by omega
        have hsup0 := hall_sup (rho - 3) (by omega)
        rw [hadd3] at hsup0
        have hsup := hsup0 (A.card - 1) (by omega)
        have hadd1 : A.card - 1 + 1 = A.card := by omega
        rw [hadd1] at hsup
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsup
        rcases hsup with ⟨⟨h2kHg, hchk_t⟩, hchk_f⟩ | ⟨⟨h2kAg, hchk_a1⟩, hchk_a2⟩
        · -- Direct `H` bound using `c.r1 ≤ c.r2` and `sum_shiftedLeverage_superset_le` (ANY `0 ≤ c.lam ≤ 1`)!
          have hcard_H : kG + A.card = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hGH
            change A.card + Gstar.card = H.card at hcs; omega
          have hsum_le_r2 : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [mTerm]; rw [hlev_scale k]; push_cast
            by_cases hkG : k ∈ Gstar
            · simp only [hkG, ite_true]
              have hsq_nn : 0 ≤ Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k) :=
                Real.sqrt_nonneg _
              nlinarith
            · simp only [hkG, ite_false]; exact le_rfl
          set wA : ℚ := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
          set tl : ℚ := if c.lam = 0 then 0 else c.lam ^ 2 * wA / c.wLo
          set hHTrue : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
          set hHFalse : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
          have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisjA
          have htl_nn : (0 : ℚ) ≤ tl := by
            dsimp only [tl]; by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwA_nn : (0 : ℚ) ≤ wA := by
                dsimp only [wA]
                refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
                cases caseA <;> exact le_max_left 0 _
              exact div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le
          have hrho1Q : (1 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast (by omega : 1 ≤ rho)
          have hhHTrue_nn : (0 : ℚ) ≤ hHTrue := by
            dsimp only [hHTrue]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hhHFalse_nn : (0 : ℚ) ≤ hHFalse := by
            dsimp only [hHFalse]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hWH_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have htl_le : (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) ≤ (tl : ℝ) := by
            dsimp only [tl]
            by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
              rw [hWA_eq, hWG_eq]
              have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
                (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
                  (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
              have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (c.lam : ℝ))
              push_cast; linarith [show (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) by ring]
          have hWH_ge_wLo : (c.wLo : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) :=
            hWG_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hGH fun i _ _ => rppWQuartic_nonneg (u i))
          have hWH_le_add : ∑ i ∈ H, rppWQuartic (u i) ≤ (c.wHi : ℝ) + (A.card : ℝ) / 2 := by
            have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
            rw [← hunion, Finset.sum_union hdisjA]
            have hA_half : ∑ i ∈ A, rppWQuartic (u i) ≤ (A.card : ℝ) / 2 := by
              calc ∑ i ∈ A, rppWQuartic (u i)
                  ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hWH_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          have hsup_base := sum_shiftedLeverage_superset_le hq V (fun k => (hu k).1) huV hG_ne hGH (c.lam : ℝ)
          change ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
            ((rho : ℝ) - 1) + (1 - (c.lam : ℝ)) ^ 2 * (1 - subsetWeight q u H / wNormSq q u) +
              (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) at hsup_base
          rw [hWH_eq, hW_tot] at hsup_base
          rw [hcard_H] at h2kHg hchk_t hchk_f
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_max : ((max (1 / 2) c.wLo : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
              rw [Rat.cast_max]; refine max_le ?_ hWH_ge_wLo
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hdiv : ((max (1 / 2) c.wLo : ℚ) : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u := by
              have hmax_nn : (0 : ℝ) ≤ ((max (1 / 2) c.wLo : ℚ) : ℝ) := by
                rw [Rat.cast_max]; exact le_max_of_le_left (by norm_num)
              exact (div_le_div_of_nonneg_left hmax_nn hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_max hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHTrue : ℝ) := by
              dsimp only [hHTrue]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - max (1 / 2) c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              exact le_min (by push_cast; exact hWH_half)
                (le_min (by push_cast; exact hWH_le_add)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr2_nn hhHTrue_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_t
            exact hsum_le_r2.trans (by simpa using hres)
          · have hca_f : caseA = false := by
              cases hca : caseA with
              | false => rfl
              | true => exact False.elim (hk0H (hGH (hcaseA hca)))
            simp only [hca_f, Bool.false_eq_true, false_or] at hchk_f
            have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
              (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_wLo hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHFalse : ℝ) := by
              dsimp only [hHFalse]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              refine le_min (by push_cast; exact hWH_half) (le_min (by push_cast; exact hWH_le_add) ?_)
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhHFalse_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_f
            exact hsum_le_r2.trans (by simpa using hres)
        · have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 2) hdisjA (matroidRank_mono V Finset.sdiff_subset)
            h2kAg ⟨hchk_a1, hchk_a2⟩
          have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
          rw [← hunion, Finset.sum_union hdisjA]
          push_cast at hA_le; linarith
  -- Cleanly state `hflat_bound_disj` and `hflat_bound_sdiff` FOR FLATS `H ⊆ F` (where `rk(H) = rk(F)` implies `H = F`, so `Gstar ⊆ H`!):
  have hflat_bound_disj : ∀ H : Finset (Fin n), H ⊆ F → (∀ x ∈ F, matroidRank V (insert x H) = matroidRank V H → x ∈ H) →
      2 ≤ matroidRank V H → Disjoint H Gstar → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hHF hH_flat hH2 hdisj
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by have := matroidRank_le_card V H; omega)
    have hH_notG : ¬ Gstar ⊆ H := fun h => by rcases hG_ne with ⟨x, hx⟩; exact Finset.disjoint_left.mp hdisj (h hx) hx
    have hrk_le : matroidRank V H ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V H = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHF; omega
      rcases hG_ne with ⟨x, hxG⟩
      have h1 : matroidRank V (insert x H) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hGF hxG) hHF)
      have h2 : j - s + 1 ≤ matroidRank V (insert x H) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x H)
      exact Finset.disjoint_left.mp hdisj (hH_flat x (hGF hxG) (by omega)) hxG
    have hH_card_le : H.card ≤ maxNonSupCardSubmod n j s kG (matroidRank V H) := by
      unfold maxNonSupCardSubmod
      split_ifs with hle
      · have hpart1 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHF
          hG_rk (by omega : kG ≤ Gstar.card) rfl).1
          (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp)
          (by change matroidRank V H + S.card + 2 ≤ j; omega)
        omega
      · have h1 : H.card + Gstar.card = (H ∪ Gstar).card := (Finset.card_union_of_disjoint hdisj).symm
        have h2 : (H ∪ Gstar).card ≤ n - s := hF_card ▸ Finset.card_le_card (Finset.union_subset hHF hGF)
        omega
    have hadd2 : matroidRank V H - 2 + 2 = matroidRank V H := by omega
    have hns0 := (hall_nonsup (matroidRank V H - 2) (by omega)).1
    rw [hadd2] at hns0
    have hH_pos : 1 ≤ H.card := hH_ne.card_pos
    have hns := hns0 (H.card - 1) (by omega)
    have hadd1 : H.card - 1 + 1 = H.card := by omega
    rw [hadd1] at hns
    exact hdisj_sum_le H (matroidRank V H) (matroidRank V H : ℚ) hdisj le_rfl hns.1.1 ⟨hns.1.2, hns.2⟩
  have hflat_bound_sdiff : ∀ H : Finset (Fin n), H ⊆ F → (∀ x ∈ F, matroidRank V (insert x H) = matroidRank V H → x ∈ H) →
      2 ≤ matroidRank V H → ¬ Gstar ⊆ H → (H ∩ Gstar).Nonempty →
      ∑ k ∈ H \ Gstar, mTerm k ≤ (matroidRank V H : ℝ) - 1 := by
    intro H hHF hH_flat hH2 hH_notG hmeet
    have hrk_le : matroidRank V H ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V H = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHF; omega
      apply hH_notG; intro x hxG
      have h1 : matroidRank V (insert x H) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hGF hxG) hHF)
      have h2 : j - s + 1 ≤ matroidRank V (insert x H) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x H)
      exact hH_flat x (hGF hxG) (by omega)
    set A := H \ Gstar
    by_cases hA_emp : A = ∅
    · rw [hA_emp, Finset.sum_empty]
      have : (2 : ℝ) ≤ (matroidRank V H : ℝ) := by exact_mod_cast hH2
      linarith
    · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
      have hA_card_le : A.card ≤ maxNonSupSdiffCardSubmod n j s kG (matroidRank V H) := by
        unfold maxNonSupSdiffCardSubmod
        split_ifs with hle
        · have hpart2 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHF
            hG_rk (by omega : kG ≤ Gstar.card) rfl).2.1 hmeet
            (by change matroidRank V H + S.card + 1 ≤ j; omega)
          change A.card + kG + 1 ≤ n + matroidRank V H - j at hpart2
          omega
        · have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
          have h1 : A.card + Gstar.card = (A ∪ Gstar).card := (Finset.card_union_of_disjoint hdisjA).symm
          have h2 : (A ∪ Gstar).card ≤ n - s :=
            hF_card ▸ Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset.trans hHF) hGF)
          omega
      have hadd2 : matroidRank V H - 2 + 2 = matroidRank V H := by omega
      have hns0 := (hall_nonsup (matroidRank V H - 2) (by omega)).2
      rw [hadd2] at hns0
      have hA_pos : 1 ≤ A.card := hA_ne.card_pos
      have hns := hns0 (A.card - 1) (by omega)
      have hadd1 : A.card - 1 + 1 = A.card := by omega
      rw [hadd1] at hns
      have hle := hdisj_sum_le A (matroidRank V H) ((matroidRank V H : ℚ) - 1) Finset.sdiff_disjoint
        (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
      push_cast at hle; exact hle
  -- Now invoke `rpp_closure_of_aniso_shift_core_w4`!
  refine rpp_closure_of_aniso_shift_core_w4 (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hGF hlam01.1 hlam01.2 (Or.inr hG_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r2 : ℝ) * Real.sqrt hOffSingleR)
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k _ => by
      by_cases hkG : k ∈ Gstar
      · simp only [hkG, ite_true]
        have h1 : Real.sqrt (shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlev_G_le1 k hkG)
        have h2 : (1 : ℝ) ≤ Real.sqrt hOffSingleR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhOff_ge1
        exact (mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1).trans
          (hr1_le_r2.trans (le_mul_of_one_le_right (by exact_mod_cast hr2_nn) h2))
      · simp only [hkG, ite_false]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlev_off_le k hkG)) (by exact_mod_cast hr2_nn))
    hround
    (fun i hiS => hbud_off i (fun h => (Finset.mem_compl.mp (hGF h)) hiS))
    hbud_G
    (fun k hk => hbud_off k (Finset.mem_sdiff.mp hk).2)
    ?_ ?_
  · -- `hRpp_rk1_or_G`: assuming `∀ C' ⊆ Gstar, rk C' = 1 → ∑_{C'} mTerm ≤ 1`, prove `∑_H mTerm ≤ rk H` for any `H ⊆ F` with `rk H ≥ 2`!
    intro hnoG H hHF hH2
    let Hcl := flatClosureIn V F H
    have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hHF
    have hHcl_sub_F : Hcl ⊆ F := Finset.filter_subset _ _
    have hHcl_rk : matroidRank V Hcl = matroidRank V H := matroidRank_flatClosureIn V hHF
    have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      have h1 : matroidRank V H ≤ matroidRank V (insert x H) := matroidRank_mono V (Finset.subset_insert x H)
      have h2 : matroidRank V (insert x H) ≤ matroidRank V (insert x Hcl) := matroidRank_mono V (Finset.insert_subset_insert x hH_sub_cl)
      omega
    have hsum_le : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
      Finset.sum_le_sum_of_subset_of_nonneg hH_sub_cl fun k _ _ => hmTerm_nn k
    refine hsum_le.trans (hHcl_rk ▸ ?_)
    by_cases hGH : Gstar ⊆ Hcl
    · exact hflat_sup_le Hcl hHcl_sub_F hGH
    · by_cases hdisj : Disjoint Hcl Gstar
      · exact hflat_bound_disj Hcl hHcl_sub_F hHcl_flat (hHcl_rk ▸ hH2) hdisj
      · have hmeet : (Hcl ∩ Gstar).Nonempty := Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
        have hsd := hflat_bound_sdiff Hcl hHcl_sub_F hHcl_flat (hHcl_rk ▸ hH2) hGH hmeet
        have hmeet_rk : matroidRank V (Hcl ∩ Gstar) = 1 := by
          have hge1 := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
          have hle2 : matroidRank V (Hcl ∩ Gstar) ≤ 2 := hG_rk ▸ matroidRank_mono V Finset.inter_subset_right
          by_contra hne1
          have heq2 : matroidRank V (Hcl ∩ Gstar) = 2 := by omega
          apply hGH; intro x hxG
          have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Gstar)) Hcl
          have h1 : matroidRank V (insert x (Hcl ∩ Gstar)) = 2 := by
            have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Gstar)) :=
              heq2 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Gstar))
            have hb : matroidRank V (insert x (Hcl ∩ Gstar)) ≤ 2 :=
              hG_rk ▸ matroidRank_mono V (Finset.insert_subset hxG Finset.inter_subset_right)
            omega
          have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := insert_inter_union_eq_w4 x Hcl Gstar
          have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
            Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
          have hge_int := heq2 ▸ matroidRank_mono V hinter
          have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
          rw [hunion, h1] at hsm
          exact hHcl_flat x (hGF hxG) (by omega)
        have hmeet_le1 : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ 1 := hnoG (Hcl ∩ Gstar) Finset.inter_subset_right hmeet_rk
        have hunion : (Hcl ∩ Gstar) ∪ (Hcl \ Gstar) = Hcl := inter_union_sdiff_eq_w4 Hcl Gstar
        have hd : Disjoint (Hcl ∩ Gstar) (Hcl \ Gstar) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hsum_split : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ Hcl ∩ Gstar, mTerm k + ∑ k ∈ Hcl \ Gstar, mTerm k := by
          rw [← Finset.sum_union hd, hunion]
        linarith
  · -- `hRpp_contract`: given rank-1 flat `C ⊆ F`, `1 < ∑_C mTerm`, `hnoG ∨ ∃ F0 ⊆ Gstar, F0.Nonempty ∧ F0 ⊆ C`,
    -- prove `∑_{G'} mTerm ≤ rk(G' ∪ C) - 1` for nonempty `G' ⊆ F \ C`!
    intro C hCF hCrk hCflat hCgt hCase G' hG' hG'_ne
    have hG'_subF : G' ⊆ F := hG'.trans Finset.sdiff_subset
    have hdisj_G'C : Disjoint G' C := Finset.disjoint_left.mpr fun i hi hiC => (Finset.mem_sdiff.mp (hG' hi)).2 hiC
    have hG'C_subF : G' ∪ C ⊆ F := Finset.union_subset hG'_subF hCF
    have hG'C_rk2 : 2 ≤ matroidRank V (G' ∪ C) := by
      rcases hG'_ne with ⟨i₀, hi₀⟩
      have hi₀_notC : i₀ ∉ C := (Finset.mem_sdiff.mp (hG' hi₀)).2
      have hne1 : matroidRank V (insert i₀ C) ≠ 1 := fun h => hi₀_notC (hCflat i₀ (hG'_subF hi₀) h)
      have hge1 : 1 ≤ matroidRank V (insert i₀ C) := hCrk ▸ matroidRank_mono V (Finset.subset_insert i₀ C)
      have hle := matroidRank_mono V (Finset.insert_subset (Finset.mem_union_left C hi₀) Finset.subset_union_right)
      omega
    let Hcl := flatClosureIn V F (G' ∪ C)
    have hsub_cl : G' ∪ C ⊆ Hcl := subset_flatClosureIn V hG'C_subF
    have hHcl_subF : Hcl ⊆ F := Finset.filter_subset _ _
    have hHcl_rk : matroidRank V Hcl = matroidRank V (G' ∪ C) := matroidRank_flatClosureIn V hG'C_subF
    have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      have h1 := matroidRank_mono V (Finset.subset_insert x (G' ∪ C))
      have h2 := matroidRank_mono V (Finset.insert_subset_insert x hsub_cl)
      omega
    by_cases hGH : Gstar ⊆ Hcl
    · have htot := hflat_sup_le Hcl hHcl_subF hGH
      have hsub_le : ∑ k ∈ G' ∪ C, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_cl fun k _ _ => hmTerm_nn k
      rw [Finset.sum_union hdisj_G'C] at hsub_le
      rw [hHcl_rk] at htot; linarith
    · by_cases hdisj : Disjoint Hcl Gstar
      · have htot := hflat_bound_disj Hcl hHcl_subF hHcl_flat (hHcl_rk ▸ hG'C_rk2) hdisj
        have hsub_le : ∑ k ∈ G' ∪ C, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_cl fun k _ _ => hmTerm_nn k
        rw [Finset.sum_union hdisj_G'C] at hsub_le
        rw [hHcl_rk] at htot; linarith
      · have hmeet : (Hcl ∩ Gstar).Nonempty := Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
        have hsd := hflat_bound_sdiff Hcl hHcl_subF hHcl_flat (hHcl_rk ▸ hG'C_rk2) hGH hmeet
        have hmeet_rk : matroidRank V (Hcl ∩ Gstar) = 1 := by
          have hge1 := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
          have hle2 : matroidRank V (Hcl ∩ Gstar) ≤ 2 := hG_rk ▸ matroidRank_mono V Finset.inter_subset_right
          by_contra hne1
          have heq2 : matroidRank V (Hcl ∩ Gstar) = 2 := by omega
          apply hGH; intro x hxG
          have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Gstar)) Hcl
          have h1 : matroidRank V (insert x (Hcl ∩ Gstar)) = 2 := by
            have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Gstar)) :=
              heq2 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Gstar))
            have hb : matroidRank V (insert x (Hcl ∩ Gstar)) ≤ 2 :=
              hG_rk ▸ matroidRank_mono V (Finset.insert_subset hxG Finset.inter_subset_right)
            omega
          have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := insert_inter_union_eq_w4 x Hcl Gstar
          have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
            Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
          have hge_int := heq2 ▸ matroidRank_mono V hinter
          have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
          rw [hunion, h1] at hsm
          exact hHcl_flat x (hGF hxG) (by omega)
        rcases hCase with hnoG | ⟨F0, hF0_G, hF0_ne, hF0_C⟩
        · have hmeet_le1 : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ 1 := hnoG (Hcl ∩ Gstar) Finset.inter_subset_right hmeet_rk
          have hunion : (Hcl ∩ Gstar) ∪ (Hcl \ Gstar) = Hcl := inter_union_sdiff_eq_w4 Hcl Gstar
          have hd : Disjoint (Hcl ∩ Gstar) (Hcl \ Gstar) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have htot : ∑ k ∈ Hcl, mTerm k ≤ (matroidRank V (G' ∪ C) : ℝ) := by
            have hsum_split : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ Hcl ∩ Gstar, mTerm k + ∑ k ∈ Hcl \ Gstar, mTerm k := by
              rw [← Finset.sum_union hd, hunion]
            rw [hHcl_rk] at hsd; linarith
          have hsub_le : ∑ k ∈ G' ∪ C, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_cl fun k _ _ => hmTerm_nn k
          rw [Finset.sum_union hdisj_G'C] at hsub_le; linarith
        · -- `F0 ⊆ Gstar ∩ C`, so `C ⊆ Gstar` (by submodularity on rank-2 flat `Gstar`) and `Hcl ∩ Gstar = C`!
          have hC_sub_G : C ⊆ Gstar := by
            intro x hxC
            have hA_ne : (C ∩ Gstar).Nonempty := hF0_ne.imp fun y hy => Finset.mem_inter.mpr ⟨hF0_C hy, hF0_G hy⟩
            have hA_rk1 : matroidRank V (C ∩ Gstar) = 1 := by
              have h1 := one_le_matroidRank_of_pos_real hvR_pos hvV hA_ne
              have h2 : matroidRank V (C ∩ Gstar) ≤ 1 := hCrk ▸ matroidRank_mono V Finset.inter_subset_left
              omega
            have hsm := submodular_subspace_rank V (insert x (C ∩ Gstar)) Gstar
            have h1 : matroidRank V (insert x (C ∩ Gstar)) = 1 := by
              have ha : 1 ≤ matroidRank V (insert x (C ∩ Gstar)) :=
                hA_rk1 ▸ matroidRank_mono V (Finset.subset_insert x (C ∩ Gstar))
              have hb : matroidRank V (insert x (C ∩ Gstar)) ≤ 1 :=
                hCrk ▸ matroidRank_mono V (Finset.insert_subset hxC Finset.inter_subset_left)
              omega
            have hunion : insert x (C ∩ Gstar) ∪ Gstar = insert x Gstar := insert_inter_union_right_eq_w4 x C Gstar
            have hinter : C ∩ Gstar ⊆ insert x (C ∩ Gstar) ∩ Gstar :=
              Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_right
            have hge_int := hA_rk1 ▸ matroidRank_mono V hinter
            have hge_ins := hG_rk ▸ matroidRank_mono V (Finset.subset_insert x Gstar)
            rw [hunion, h1, hG_rk] at hsm
            exact hG_flat x (hCF hxC) (by omega)
          have hmeet_eq_C : Hcl ∩ Gstar = C := by
            apply Finset.Subset.antisymm
            · intro x hx
              have hxF : x ∈ F := hGF (Finset.mem_inter.mp hx).2
              have hC_sub_meet : C ⊆ Hcl ∩ Gstar :=
                Finset.subset_inter (Finset.subset_union_right.trans hsub_cl) hC_sub_G
              have h1 : 1 ≤ matroidRank V (insert x C) := hCrk ▸ matroidRank_mono V (Finset.subset_insert x C)
              have h2 : matroidRank V (insert x C) ≤ 1 := hmeet_rk ▸ matroidRank_mono V (Finset.insert_subset hx hC_sub_meet)
              exact hCflat x hxF (by omega)
            · exact Finset.subset_inter (Finset.subset_union_right.trans hsub_cl) hC_sub_G
          have hG'_sub_sdiff : G' ⊆ Hcl \ Gstar := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hsub_cl (Finset.mem_union_left C hx),
              fun hxG => (Finset.mem_sdiff.mp (hG' hx)).2
                (hmeet_eq_C ▸ Finset.mem_inter.mpr ⟨hsub_cl (Finset.mem_union_left C hx), hxG⟩)⟩
          have hsub_le : ∑ k ∈ G', mTerm k ≤ ∑ k ∈ Hcl \ Gstar, mTerm k :=
            Finset.sum_le_sum_of_subset_of_nonneg hG'_sub_sdiff fun k _ _ => hmTerm_nn k
          rw [hHcl_rk] at hsd; linarith


theorem rpp_rank3_cell_sharp_n3_sound {j s kH skip2 : ℕ} (hjs3 : 3 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (Hstar : Finset (Fin n)) (hHF : Hstar ⊆ (coloopSet V)ᶜ)
    (hH_rk : matroidRank V Hstar = 3)
    (hH_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Hstar) = 3 → x ∈ Hstar)
    (hH_card : Hstar.card = kH)
    {W_hi m1Drop : ℚ} {prevFs : List ℚ} {caseA useMaxCard : Bool} {c : RppN2CellQ}
    (hmax3 : useMaxCard = true → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card ≤ kH)
    (hcaseA : caseA = true → k₀ ∈ Hstar)
    (hcaseB : caseA = false → k₀ ∉ Hstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWH_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWH_hi : ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN3Rank3CellSharpQ n j s kH skip2 W_hi m1Drop caseA useMaxCard c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN3Rank3CellSharpQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _, hkH3, hkH_le, hWhi_pos, hwLo_nn, _, hlam0Q, hlam1Q, hlam_cases,
    hr1_nn, hr2_nn, hα0, hα1, hr12_sq, hr2_bud, hr1_bud, hhHUp_nn, h2kHg, h2k2g, hm1_nn, hm1_le1⟩,
    hm1_chk⟩, hchkH⟩, hall_k2sub⟩, hall_sup⟩, hall_nonsup⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k =
      shiftedLeverage q hq V u Hstar (c.lam : ℝ) k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u Hstar (c.lam : ℝ) hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hH_ne : Hstar.Nonempty := Finset.card_pos.mp (by omega)
  have hlam01 : (0 : ℝ) ≤ (c.lam : ℝ) ∧ (c.lam : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hlam0Q, by exact_mod_cast hlam1Q⟩
  set E₁ := flatShiftActiveSubspace q hq V vR Hstar (c.lam : ℝ)
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR Hstar (c.lam : ℝ)
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_cases hlam1 : c.lam = 1
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := by
          have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Hstar (c.lam : ℝ)).2 hH_ne (by exact_mod_cast hlam1)
          rw [hH_rk] at h; omega
        have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
        have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso2_hkz3_n3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
          simp only [hlam1, ite_true] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 3 :=
          hH_rk ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Hstar (c.lam : ℝ)).1
        have hp_sum3 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 3 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, c_idx, hab, hbc, htop3⟩ := sum_mul_le_exists_top3_dim3 (by omega : 3 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum3 (fun i => (hb_pos i).le)
        have htri : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso3_hkz3_n3_exact_sound (by omega : 3 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbc hbind
          simp only [hlam1, ite_false] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop3 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hWH_eq : subsetWeight q u Hstar = ∑ i ∈ Hstar, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hlev_H_le1 : ∀ k ∈ Hstar, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k ≤ 1 := fun k hkH => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV hlam01.1 hlam01.2 hkH
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  set hOffSingleQ : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  set hOffSingleR : ℝ := if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)
  have hhOff_cast : (hOffSingleQ : ℝ) = hOffSingleR := by
    dsimp only [hOffSingleQ, hOffSingleR]; split_ifs <;> push_cast <;> rfl
  have hhOff_ge1 : 1 ≤ hOffSingleR := by
    dsimp only [hOffSingleR]; by_cases hlam0 : c.lam = 0
    · simp [hlam0]
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hterm_nn : 0 ≤ (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by positivity
      linarith
  have hlev_off_le : ∀ i ∉ Hstar, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i ≤ hOffSingleR := fun i hiH => by
    rw [hlev_scale]; dsimp only [hOffSingleR]
    by_cases hlam0 : c.lam = 0
    · simp only [hlam0, ite_true, Rat.cast_zero, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ i
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have h1' := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := Hstar) (lam := (c.lam : ℝ)) (Or.inr hH_ne) hiH
      have hwi : coordWeight q u i ≤ 1 / 2 := by
        simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hdiv : coordWeight q u i / subsetWeight q u Hstar ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        rw [hWH_eq]
        exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWH_lo)).trans
          (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWH_lo)
      have hsub_nn : 0 ≤ coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by
        have hWn : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        have hwi_nn : 0 ≤ coordWeight q u i := div_nonneg (sq_nonneg _) (hq i).le
        positivity
      have hmul : (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Hstar) ≤
          (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have heq : coordWeight q u i * ((c.lam : ℝ) ^ 2 / subsetWeight q u Hstar - (1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) =
          (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Hstar) -
            coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by ring
      rw [heq] at h1'
      linarith [show (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) by ring]
  have hr1_le_r2 : (c.r1 : ℝ) ≤ (c.r2 : ℝ) := by
    have hsq : (c.r1 : ℝ) ^ 2 ≤ (c.r2 : ℝ) ^ 2 := by
      have h1 : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have h2 : (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 ≤ 1 * (c.r2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1R (sq_nonneg _)
      linarith
    have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    nlinarith [sq_nonneg ((c.r1 : ℝ) - (c.r2 : ℝ))]
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_H : ∀ k ∈ Hstar, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkH => by
    have hqh : q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_H_le1 k hkH) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR Hstar (c.lam : ℝ) k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_off : ∀ i ∉ Hstar, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiH => by
    have hqh : q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i ≤ 2 * hOffSingleR :=
      (mul_le_mul_of_nonneg_left (hlev_off_le i hiH) (hq i).le).trans
        (mul_le_mul_of_nonneg_right (speedWeightQuartic_le_qMax (hu i).2) (by linarith))
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR Hstar (c.lam : ℝ) i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * hOffSingleR ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud
        rw [← hhOff_cast]; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  -- Early exit if any rank-1 class `C ⊆ Hstar` (`|C| ≥ 2`) already violates T3w at `R_t3w`!
  set R_t3w : ℝ := (c.r2 : ℝ) * Real.sqrt hOffSingleR
  by_cases hbad_rk1 : ∃ C : Finset (Fin n),
      Disjoint S C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))
  · exact hbad_rk1
  push Not at hbad_rk1
  -- Define `mTerm`
  let mTerm : Fin n → ℝ := fun k => 2 * (1 / ((n : ℝ) + 1)) +
    2 * (if k ∈ Hstar then (c.r1 : ℝ) else (c.r2 : ℝ)) *
      Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k)
  have hmTerm_nn : ∀ k, 0 ≤ mTerm k := fun k => by
    dsimp [mTerm]; have : 0 ≤ (if k ∈ Hstar then (c.r1 : ℝ) else (c.r2 : ℝ)) := by
      split_ifs <;> exact_mod_cast ‹_›
    positivity
  have hwHstar_le : ∑ i ∈ Hstar, rppWQuartic (u i) ≤
      ((if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
    have hhalf : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((kH : ℚ) : ℝ) / 2 := by
      calc ∑ i ∈ Hstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Hstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((kH : ℚ) : ℝ) / 2 := by simp [hH_card, div_eq_mul_inv]
    cases hca : caseA with
    | true =>
      simp only [ite_true, Rat.cast_min]
      exact le_min hWH_hi (le_min (by push_cast; exact hhalf)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
    | false =>
      simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
      refine le_min hWH_hi (le_min (by push_cast; exact hhalf) ?_)
      have hk0_notH : k₀ ∉ Hstar := hcaseB hca
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : Hstar ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notH (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      unfold totalWQuartic at hW_hi; push_cast; linarith
  -- (A) `∑_{Hstar} mTerm ≤ 3`
  have hHstar_le3 : ∑ k ∈ Hstar, mTerm k ≤ 3 := by
    have hsum_eq : ∑ k ∈ Hstar, mTerm k = ∑ k ∈ Hstar, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_H : ∑ k ∈ Hstar, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤
        ((2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
      have h1 := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hH_ne (c.lam : ℝ)
      rw [hH_rk, hWH_eq, hW_tot] at h1
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ Hstar, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWH_lo hW_pos.le)
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ i ∈ Hstar, rppWQuartic (u i)) / totalWQuartic u ≤ 1 - (c.wLo : ℝ) / (W_hi : ℝ)) (sq_nonneg (1 - (c.lam : ℝ)))
      push_cast; linarith
    have h2g' : 2 * (Hstar.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by rw [hH_card]; exact h2kHg
    have hchkH' : checkTangEdgeQ caseA Hstar.card c.r1
        (if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2)))
        (2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi))
        ((3 - 2 * (Hstar.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hH_card]; exact hchkH
    simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhHUp_nn h2g' hwHstar_le
      (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchkH'
  -- (B) Rank-2 subsets `G ⊆ Hstar`: `∑_G mTerm ≤ 2`
  have hsub2_le2 : ∀ G : Finset (Fin n), G ⊆ Hstar → matroidRank V G = 2 → ∑ k ∈ G, mTerm k ≤ 2 := by
    intro G hGH hG_rk
    have hG_ge2 : 2 ≤ G.card := by have := matroidRank_le_card V G; omega
    have hG_lt_kH : G.card < kH := by
      by_contra hge; push Not at hge
      have heq : G = Hstar := Finset.eq_of_subset_of_card_le hGH (by omega)
      rw [heq, hH_rk] at hG_rk; omega
    have hG_lt_s2 : G.card < skip2 := hno_big2 G (hGH.trans hHF) hG_rk
    have hG_le_nj : G.card ≤ n - j := by
      have hlt := card_le_of_subset_core_rank_lt V hV_dim (hGH.trans hHF) (by rw [hG_rk, hrk_F]; omega)
      omega
    have hG_le_lim : G.card ≤ min (kH - 1) (min (skip2 - 1) (n - j)) := by omega
    have hpair := hall_k2sub (G.card - 2) (by omega)
    have hadd2 : G.card - 2 + 2 = G.card := by omega
    rw [hadd2] at hpair
    have hsum_eq : ∑ k ∈ G, mTerm k = ∑ k ∈ G, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hGH hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_G : ∑ k ∈ G, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ ((2 : ℚ) : ℝ) := by
      have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hGH hlam01.1 hlam01.2
      rw [hG_rk] at h; simpa using h
    have hwG_le : ∑ i ∈ G, rppWQuartic (u i) ≤
        ((min ((G.card : ℚ) / 2) (if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2))) : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hGH fun i _ _ => rppWQuartic_nonneg (u i)).trans hwHstar_le)
      have h1 : ∑ i ∈ G, rppWQuartic (u i) ≤ (G.card : ℝ) / 2 := by
        calc ∑ i ∈ G, rppWQuartic (u i)
            ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      push_cast; exact h1
    have h2g_G : 2 * (G.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
      have hk_le : (G.card : ℚ) ≤ ((min (kH - 1) (min (skip2 - 1) (n - j)) : ℕ) : ℚ) := by exact_mod_cast hG_le_lim
      have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
      nlinarith
    by_cases hk0G : k₀ ∈ G
    · have hca_true : caseA = true := by
        cases hca : caseA with
        | true => rfl
        | false => exact False.elim (hcaseB hca (hGH hk0G))
      have hchk1 := hpair.1; rw [hca_true] at hchk1 hwG_le
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0G) hr1_nn (by norm_num) h2g_G
        hwG_le (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_G hchk1
    · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr1_nn (by norm_num) h2g_G
        hwG_le (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_G hpair.2
  -- (C) Rank-1 subsets `C ⊆ Hstar`: `∑_C mTerm ≤ m1Drop` via `sharp_rk1_inter_drop_sound`!
  have hsub1_le_m1 : ∀ C : Finset (Fin n), C ⊆ Hstar → C.Nonempty → matroidRank V C = 1 →
      ∑ k ∈ C, mTerm k ≤ (m1Drop : ℝ) := by
    intro C hCH hC_ne hC_rk
    have hsum_eq : ∑ k ∈ C, mTerm k = ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hCH hk, ite_true, hlev_scale k]; rfl
    rw [hsum_eq]
    have hrT3w_pos : 0 < c.r2 ^ 2 * hOffSingleQ := by
      unfold checkSharpRk1DropQ at hm1_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1_chk
      exact hm1_chk.1.2.1
    have hR_pos : 0 < R_t3w := by
      have hposR : (0 : ℝ) < ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) := by exact_mod_cast hrT3w_pos
      rw [Rat.cast_mul, Rat.cast_pow, hhOff_cast] at hposR
      have hr2_pos : 0 < (c.r2 : ℝ) := by
        have : (c.r2 : ℝ) ^ 2 > 0 := by nlinarith [hhOff_ge1]
        have hr2nn : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
        nlinarith
      exact mul_pos hr2_pos (Real.sqrt_pos.mpr (by linarith))
    have hR_sq : ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) ≤ R_t3w ^ 2 := by
      dsimp only [R_t3w]
      rw [mul_pow, Real.sq_sqrt (by linarith), Rat.cast_mul, Rat.cast_pow, hhOff_cast]
    have hC_le_kH : C.card ≤ kH := hH_card ▸ Finset.card_le_card hCH
    rcases sharp_rk1_inter_drop_sound hu V huV hCH hC_ne hC_rk hC_le_kH hlam01.1 hlam01.2
        hR_pos hR_sq hm1_chk with ⟨hC2, hviol⟩ | hle
    · exfalso
      have hC_le_nj : C.card ≤ n - j := by
        have hlt := card_le_of_subset_core_rank_lt V hV_dim (hCH.trans hHF) (by rw [hC_rk, hrk_F]; omega)
        omega
      have hdisjC : Disjoint S C := (disjoint_compl_right : Disjoint S Sᶜ).mono_right (hCH.trans hHF)
      obtain ⟨qC, hqC, hle_t3w⟩ := hbad_rk1 C hdisjC hC2 hC_le_nj hC_rk
      exact hviol qC hqC hle_t3w
    · exact hle
  -- (D) Helper for disjoint `A ⊆ F \ Hstar`
  have hwOff_le : ∀ A : Finset (Fin n), Disjoint A Hstar →
      ∑ i ∈ A, rppWQuartic (u i) ≤
        ((min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)) : ℚ) : ℝ) := by
    intro A hdisj
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · have hcast : (((A.card : ℚ) / 2 : ℚ) : ℝ) = (A.card : ℝ) / 2 := by push_cast; rfl
      rw [hcast]
      calc ∑ i ∈ A, rppWQuartic (u i)
          ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    · have hsum_union : ∑ i ∈ A, rppWQuartic (u i) + ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_max]
        refine le_max_of_le_right ?_
        have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
          have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (hcaseA hca)
          simpa [hk₀, rppWQuartic_one] using this
        have hmaxH : max (1 / 2 : ℝ) (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := max_le hwk0 hWH_lo
        push_cast; linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_max]
        refine le_max_of_le_right ?_; push_cast; linarith
  have hdisj_sum_le : ∀ (A : Finset (Fin n)) (rho : ℕ) (rhs : ℚ),
      Disjoint A Hstar → matroidRank V A ≤ rho →
      (2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ rhs) →
      let wA := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      (checkTangEdgeQ (!caseA) A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true ∧
       checkTangEdgeQ false A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true) →
      ∑ k ∈ A, mTerm k ≤ (rhs : ℝ) := by
    intro A rho rhs hdisj hrkA h2g wA hA hpair
    have hsum_eq : ∑ k ∈ A, mTerm k = ∑ k ∈ A, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by
        have hkH : k ∉ Hstar := Finset.disjoint_left.mp hdisj hk
        dsimp [mTerm]; simp only [hkH, ite_false, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisj
    have hhA_nn : (0 : ℚ) ≤ hA := by
      dsimp only [hA]; by_cases hlam0 : c.lam = 0
      · simp [hlam0]
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwA_nn : (0 : ℚ) ≤ wA := by
          dsimp only [wA]
          refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
          cases caseA <;> exact le_max_left 0 _
        exact add_nonneg (Nat.cast_nonneg rho) (div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le)
    have hlev_A : ∑ k ∈ A, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hA : ℝ) := by
      have h1 := sum_shiftedLeverage_disjoint_le hq V (fun k => (hu k).1) huV
        (G := Hstar) (H := A) (lam := (c.lam : ℝ)) (Or.inr hH_ne) hdisj
      rw [hWA_eq, hWH_eq] at h1
      dsimp only [hA]
      have hsub0 : 0 ≤ ((1 - (c.lam : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
        have : 0 ≤ ∑ i ∈ A, rppWQuartic (u i) := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hrk_cast : (matroidRank V A : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrkA
      by_cases hlam0 : c.lam = 0
      · simp only [hlam0, ite_true, Rat.cast_zero] at h1 ⊢
        have hzero : ((0 : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Hstar, rppWQuartic (u i) = 0 := by ring
        have hsub0' : 0 ≤ ((1 - (0 : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
          simpa [hlam0] using hsub0
        push_cast; linarith
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
        have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
          (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWH_lo)).trans
            (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWH_lo)
        have hmul : (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i))) ≤
            (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        have hrew : ((c.lam : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Hstar, rppWQuartic (u i) =
            (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i))) := by ring
        have hrew2 : (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) := by ring
        push_cast; linarith
    by_cases hk0A : k₀ ∈ A
    · have hca_false : caseA = false := by
        cases hca : caseA with
        | false => rfl
        | true => exact False.elim (Finset.disjoint_left.mp hdisj hk0A (hcaseA hca))
      have hchk1 := hpair.1; rw [hca_false] at hchk1
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0A) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_A hchk1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_A hpair.2
  -- (E) Supersets `H ⊇ Hstar`
  have hflat_sup_le : ∀ H : Finset (Fin n), H ⊆ F → Hstar ⊆ H → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hH2F hHH
    have hrk_ge3 : 3 ≤ matroidRank V H := hH_rk ▸ matroidRank_mono V hHH
    have hrk_le : matroidRank V H ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V hH2F
    by_cases hHEq : H = Hstar
    · rw [hHEq, hH_rk]; push_cast; exact hHstar_le3
    · by_cases hrk3 : matroidRank V H = 3
      · exfalso
        have hsub_ne : ¬ H ⊆ Hstar := fun h => hHEq (Finset.Subset.antisymm h hHH)
        rcases Finset.not_subset.mp hsub_ne with ⟨x, hxH, hxnotH⟩
        have h1 : 3 ≤ matroidRank V (insert x Hstar) := hH_rk ▸ matroidRank_mono V (Finset.subset_insert x Hstar)
        have h2 : matroidRank V (insert x Hstar) ≤ matroidRank V H := matroidRank_mono V (Finset.insert_subset hxH hHH)
        exact hxnotH (hH_flat x (hH2F hxH) (by omega))
      · set rho := matroidRank V H
        have hrho4 : 4 ≤ rho := by omega
        set A := H \ Hstar
        have hdisjA : Disjoint A Hstar := Finset.sdiff_disjoint
        have hA_ne : A.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hHEq (Finset.Subset.antisymm hemp hHH)
        have hA_card_pos : 1 ≤ A.card := hA_ne.card_pos
        have hA_card_le : A.card ≤ if rho ≤ j - s then n + rho - j - 2 - kH else n - s - kH := by
          have hcard_eq : A.card + kH = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hHH
            change A.card + Hstar.card = H.card at hcs; omega
          split_ifs with hlt
          · have hH_le := card_le_of_subset_core_rank_lt V hV_dim hH2F (by change rho < matroidRank V F; omega)
            omega
          · have hH_le : H.card ≤ n - s := hF_card ▸ Finset.card_le_card hH2F
            omega
        have hadd4 : rho - 4 + 4 = rho := by omega
        have hsup0 := hall_sup (rho - 4) (by omega)
        rw [hadd4] at hsup0
        have hsup := hsup0 (A.card - 1) (by omega)
        have hadd1 : A.card - 1 + 1 = A.card := by omega
        rw [hadd1] at hsup
        rcases hsup with ⟨⟨h2kHg_s, hchk_t⟩, hchk_f⟩ | ⟨⟨h2kAg, hchk_a1⟩, hchk_a2⟩
        · have hcard_H : kH + A.card = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hHH
            change A.card + Hstar.card = H.card at hcs; omega
          have hsum_le_r2 : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [mTerm]; rw [hlev_scale k]; push_cast
            by_cases hkH : k ∈ Hstar
            · simp only [hkH, ite_true]
              have hsq_nn : 0 ≤ Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k) :=
                Real.sqrt_nonneg _
              nlinarith
            · simp only [hkH, ite_false]; exact le_rfl
          set wA : ℚ := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
          set tl : ℚ := if c.lam = 0 then 0 else c.lam ^ 2 * wA / c.wLo
          set hHTrue : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
          set hHFalse : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
          have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisjA
          have htl_nn : (0 : ℚ) ≤ tl := by
            dsimp only [tl]; by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwA_nn : (0 : ℚ) ≤ wA := by
                dsimp only [wA]
                refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
                cases caseA <;> exact le_max_left 0 _
              exact div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le
          have hrho1Q : (1 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast (by omega : 1 ≤ rho)
          have hhHTrue_nn : (0 : ℚ) ≤ hHTrue := by
            dsimp only [hHTrue]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hhHFalse_nn : (0 : ℚ) ≤ hHFalse := by
            dsimp only [hHFalse]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hWH2_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have htl_le : (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Hstar) ≤ (tl : ℝ) := by
            dsimp only [tl]
            by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
              rw [hWA_eq, hWH_eq]
              have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
                (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWH_lo)).trans
                  (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWH_lo)
              have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (c.lam : ℝ))
              push_cast; linarith [show (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) by ring]
          have hWH_ge_wLo : (c.wLo : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) :=
            hWH_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hHH fun i _ _ => rppWQuartic_nonneg (u i))
          have hWH_le_add : ∑ i ∈ H, rppWQuartic (u i) ≤ (c.wHi : ℝ) + (A.card : ℝ) / 2 := by
            have hunion : A ∪ Hstar = H := Finset.sdiff_union_of_subset hHH
            rw [← hunion, Finset.sum_union hdisjA]
            have hA_half : ∑ i ∈ A, rppWQuartic (u i) ≤ (A.card : ℝ) / 2 := by
              calc ∑ i ∈ A, rppWQuartic (u i)
                  ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hWH_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          have hsup_base := sum_shiftedLeverage_superset_le hq V (fun k => (hu k).1) huV hH_ne hHH (c.lam : ℝ)
          change ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤
            ((rho : ℝ) - 1) + (1 - (c.lam : ℝ)) ^ 2 * (1 - subsetWeight q u H / wNormSq q u) +
              (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Hstar) at hsup_base
          rw [hWH2_eq, hW_tot] at hsup_base
          rw [hcard_H] at h2kHg_s hchk_t hchk_f
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_max : ((max (1 / 2) c.wLo : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
              rw [Rat.cast_max]; refine max_le ?_ hWH_ge_wLo
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hdiv : ((max (1 / 2) c.wLo : ℚ) : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u := by
              have hmax_nn : (0 : ℝ) ≤ ((max (1 / 2) c.wLo : ℚ) : ℝ) := by
                rw [Rat.cast_max]; exact le_max_of_le_left (by norm_num)
              exact (div_le_div_of_nonneg_left hmax_nn hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_max hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hHTrue : ℝ) := by
              dsimp only [hHTrue]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - max (1 / 2) c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              exact le_min (by push_cast; exact hWH_half)
                (le_min (by push_cast; exact hWH_le_add)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr2_nn hhHTrue_nn h2kHg_s hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchk_t
            exact hsum_le_r2.trans (by simpa using hres)
          · have hca_f : caseA = false := by
              cases hca : caseA with
              | false => rfl
              | true => exact False.elim (hk0H (hHH (hcaseA hca)))
            simp only [hca_f, Bool.false_eq_true, false_or] at hchk_f
            have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
              (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_wLo hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hHFalse : ℝ) := by
              dsimp only [hHFalse]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              refine le_min (by push_cast; exact hWH_half) (le_min (by push_cast; exact hWH_le_add) ?_)
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhHFalse_nn h2kHg_s hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchk_f
            exact hsum_le_r2.trans (by simpa using hres)
        · have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 3) hdisjA (matroidRank_mono V Finset.sdiff_subset)
            h2kAg ⟨hchk_a1, hchk_a2⟩
          have hunion : A ∪ Hstar = H := Finset.sdiff_union_of_subset hHH
          rw [← hunion, Finset.sum_union hdisjA]
          push_cast at hA_le; linarith
  -- (F) Invoke public `rpp_closure_of_aniso_shift_qC`!
  refine rpp_closure_of_aniso_shift_qC (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hHF hlam01.1 hlam01.2 (Or.inr hH_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := R_t3w)
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k _ => by
      by_cases hkH : k ∈ Hstar
      · simp only [hkH, ite_true]
        have h1 : Real.sqrt (shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlev_H_le1 k hkH)
        have h2 : (1 : ℝ) ≤ Real.sqrt hOffSingleR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhOff_ge1
        exact (mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1).trans
          (hr1_le_r2.trans (le_mul_of_one_le_right (by exact_mod_cast hr2_nn) h2))
      · simp only [hkH, ite_false]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlev_off_le k hkH)) (by exact_mod_cast hr2_nn))
    hround
    (fun i hiS => hbud_off i (fun h => (Finset.mem_compl.mp (hHF h)) hiS))
    hbud_H
    (fun k hk => hbud_off k (Finset.mem_sdiff.mp hk).2)
    ?_
  -- Verify `∑_{k ∈ H} mTerm k ≤ rk(H)` for every `H ⊆ F` with `2 ≤ matroidRank V H`!
  intro H hH2F hH2
  let Hcl := flatClosureIn V F H
  have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hH2F
  have hHcl_sub_F : Hcl ⊆ F := Finset.filter_subset _ _
  have hHcl_rk : matroidRank V Hcl = matroidRank V H := matroidRank_flatClosureIn V hH2F
  have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    have h1 : matroidRank V H ≤ matroidRank V (insert x H) := matroidRank_mono V (Finset.subset_insert x H)
    have h2 : matroidRank V (insert x H) ≤ matroidRank V (insert x Hcl) := matroidRank_mono V (Finset.insert_subset_insert x hH_sub_cl)
    omega
  have hsum_le : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
    Finset.sum_le_sum_of_subset_of_nonneg hH_sub_cl fun k _ _ => hmTerm_nn k
  refine hsum_le.trans (hHcl_rk ▸ ?_)
  by_cases hHH : Hstar ⊆ Hcl
  · exact hflat_sup_le Hcl hHcl_sub_F hHH
  · -- Non-superset flat `Hcl`: `rk(Hcl) ≤ j - s`!
    have hrk_le : matroidRank V Hcl ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V Hcl = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHcl_sub_F; omega
      apply hHH; intro x hxH
      have h1 : matroidRank V (insert x Hcl) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hHF hxH) hHcl_sub_F)
      have h2 : j - s + 1 ≤ matroidRank V (insert x Hcl) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x Hcl)
      exact hHcl_flat x (hHF hxH) (by omega)
    set rho := matroidRank V Hcl
    have hrho2 : 2 ≤ rho := hHcl_rk ▸ hH2
    have hns_row := hall_nonsup (rho - 2) (by omega)
    have hadd2 : rho - 2 + 2 = rho := by omega
    rw [hadd2] at hns_row
    have hsubmod := non_superset_rank3_flat_card_submodular V hV_dim hvR_pos hvV hHF hHcl_sub_F hH_rk (by omega : kH ≤ Hstar.card) rfl
    by_cases hdisj : Disjoint Hcl Hstar
    · -- Case 1: `Hcl ∩ Hstar = ∅`
      have hHcl_ne : Hcl.Nonempty := Finset.card_pos.mp (by have := matroidRank_le_card V Hcl; omega)
      have hcard_base : Hcl.card ≤ maxNonSupCardRank3 n j s kH rho := by
        unfold maxNonSupCardRank3
        split_ifs with hle
        · have h1 := hsubmod.1 (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp) (by change rho + S.card + 3 ≤ j; omega)
          omega
        · have h1 : Hcl.card + Hstar.card = (Hcl ∪ Hstar).card := (Finset.card_union_of_disjoint hdisj).symm
          have h2 : (Hcl ∪ Hstar).card ≤ n - s := hF_card ▸ Finset.card_le_card (Finset.union_subset hHcl_sub_F hHF)
          omega
      have hcard_cap : Hcl.card ≤
          (if rho = 2 then min (skip2 - 1) (maxNonSupCardRank3 n j s kH rho)
           else if rho = 3 ∧ useMaxCard = true then min kH (maxNonSupCardRank3 n j s kH rho)
           else maxNonSupCardRank3 n j s kH rho) := by
        by_cases hr2 : rho = 2
        · simp only [hr2, ↓reduceIte]
          have hlt := hno_big2 Hcl hHcl_sub_F hr2
          rw [hr2] at hcard_base; omega
        · simp only [hr2, ↓reduceIte]
          by_cases h3m : rho = 3 ∧ useMaxCard = true
          · rw [ite_eq_left h3m]
            have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
            omega
          · rw [ite_eq_right h3m]
            exact hcard_base
      have hns := hns_row.1.1 (Hcl.card - 1) (by have := hHcl_ne.card_pos; omega)
      have hadd1 : Hcl.card - 1 + 1 = Hcl.card := by have := hHcl_ne.card_pos; omega
      rw [hadd1] at hns
      exact hdisj_sum_le Hcl rho (rho : ℚ) hdisj le_rfl hns.1.1 ⟨hns.1.2, hns.2⟩
    · -- `(Hcl ∩ Hstar).Nonempty`: `rk(Hcl ∩ Hstar) ∈ {1, 2}` (cannot be 3 since `¬ Hstar ⊆ Hcl`!)
      have hmeet : (Hcl ∩ Hstar).Nonempty :=
        Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      have hmeet_rk_ge1 : 1 ≤ matroidRank V (Hcl ∩ Hstar) := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
      have hmeet_rk_le2 : matroidRank V (Hcl ∩ Hstar) ≤ 2 := by
        have hle3 : matroidRank V (Hcl ∩ Hstar) ≤ 3 := hH_rk ▸ matroidRank_mono V Finset.inter_subset_right
        by_contra hgt2
        have heq3 : matroidRank V (Hcl ∩ Hstar) = 3 := by omega
        apply hHH; intro x hxH
        have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Hstar)) Hcl
        have h1 : matroidRank V (insert x (Hcl ∩ Hstar)) = 3 := by
          have ha : 3 ≤ matroidRank V (insert x (Hcl ∩ Hstar)) :=
            heq3 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Hstar))
          have hb : matroidRank V (insert x (Hcl ∩ Hstar)) ≤ 3 :=
            hH_rk ▸ matroidRank_mono V (Finset.insert_subset hxH Finset.inter_subset_right)
          omega
        have hunion : insert x (Hcl ∩ Hstar) ∪ Hcl = insert x Hcl := by ext y; simp
        have hinter : Hcl ∩ Hstar ⊆ insert x (Hcl ∩ Hstar) ∩ Hcl :=
          Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
        have hge_int := heq3 ▸ matroidRank_mono V hinter
        have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
        rw [hunion, h1] at hsm
        exact hHcl_flat x (hHF hxH) (by omega)
      set A := Hcl \ Hstar
      have hsplit : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ A, mTerm k + ∑ k ∈ Hcl ∩ Hstar, mTerm k := by
        have hunion : A ∪ (Hcl ∩ Hstar) = Hcl := Finset.sdiff_union_inter Hcl Hstar
        have hdisj_ai : Disjoint A (Hcl ∩ Hstar) := Finset.disjoint_sdiff_inter Hcl Hstar
        conv_lhs => rw [← hunion, Finset.sum_union hdisj_ai]
      by_cases hmeet1 : matroidRank V (Hcl ∩ Hstar) = 1
      · -- Case 2: `rk(Hcl ∩ Hstar) = 1`
        have hI_le : ∑ k ∈ Hcl ∩ Hstar, mTerm k ≤ (m1Drop : ℝ) :=
          hsub1_le_m1 (Hcl ∩ Hstar) Finset.inter_subset_right hmeet hmeet1
        by_cases hA_emp : A = ∅
        · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
          have hm1R : (m1Drop : ℝ) ≤ 1 := by exact_mod_cast hm1_le1
          have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
          linarith
        · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
          have hA_base : A.card ≤ maxNonSupSdiff1Rank3 n j s kH rho := by
            unfold maxNonSupSdiff1Rank3
            split_ifs with hle
            · have h1 := hsubmod.2.1 hmeet (by change rho + S.card + 2 ≤ j; omega)
              omega
            · have h1 := hsubmod.2.2.2; change A.card + kH ≤ n - S.card at h1; omega
          have hA_cap : A.card ≤
              (if rho = 2 then min (skip2 - 2) (maxNonSupSdiff1Rank3 n j s kH rho)
               else if rho = 3 ∧ useMaxCard = true then min (kH - 1) (maxNonSupSdiff1Rank3 n j s kH rho)
               else maxNonSupSdiff1Rank3 n j s kH rho) := by
            have hA_lt_Hcl : A.card + 1 ≤ Hcl.card := by
              have hc : A.card + (Hcl ∩ Hstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Hstar
              have h1 := hmeet.card_pos; omega
            by_cases hr2 : rho = 2
            · simp only [hr2, ↓reduceIte]
              have hlt := hno_big2 Hcl hHcl_sub_F hr2
              rw [hr2] at hA_base; omega
            · simp only [hr2, ↓reduceIte]
              by_cases h3m : rho = 3 ∧ useMaxCard = true
              · rw [ite_eq_left h3m]
                have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
                omega
              · rw [ite_eq_right h3m]
                exact hA_base
          have hns := hns_row.1.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
          have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
          rw [hadd1] at hns
          have hA_le := hdisj_sum_le A rho ((rho : ℚ) - m1Drop) Finset.sdiff_disjoint
            (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
          rw [hsplit]; push_cast at hA_le; linarith
      · -- Case 3: `rk(Hcl ∩ Hstar) = 2` (so `rho ≥ 3` if `A.Nonempty`, else `Hcl ⊆ Hstar`!)
        have hmeet2 : matroidRank V (Hcl ∩ Hstar) = 2 := by omega
        have hI_le : ∑ k ∈ Hcl ∩ Hstar, mTerm k ≤ 2 :=
          hsub2_le2 (Hcl ∩ Hstar) Finset.inter_subset_right hmeet2
        by_cases hA_emp : A = ∅
        · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
          have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
          linarith
        · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
          have hrho3 : 3 ≤ rho := by
            by_contra hlt3
            have hr2 : rho = 2 := by omega
            rcases hA_ne with ⟨x, hxA⟩
            have hxHcl : x ∈ Hcl := (Finset.mem_sdiff.mp hxA).1
            have hxNotHs : x ∉ Hstar := (Finset.mem_sdiff.mp hxA).2
            -- Since `rk(Hcl) = 2 = rk(Hcl ∩ Hstar)` and `Hcl ∩ Hstar ⊆ Hstar` has rank 2, `Hcl ⊆ flatClosure(Hcl ∩ Hstar)`...
            -- Actually `Hcl` is a rank-2 flat, `Hcl ∩ Hstar` has rank 2, so `Hcl ∩ Hstar` spans `Hcl`!
            -- Wait: `x ∈ Hcl` has `rk(insert x (Hcl ∩ Hstar)) = 2`, so by submodularity with `Hstar`,
            -- `rk(insert x Hstar) = 3` -> `x ∈ Hstar`, contradiction!
            have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Hstar)) Hstar
            have h1 : matroidRank V (insert x (Hcl ∩ Hstar)) = 2 := by
              have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Hstar)) :=
                hmeet2 ▸ matroidRank_mono V (Finset.subset_insert x _)
              have hb : matroidRank V (insert x (Hcl ∩ Hstar)) ≤ 2 :=
                hr2 ▸ matroidRank_mono V (Finset.insert_subset hxHcl Finset.inter_subset_left)
              omega
            have hunion : insert x (Hcl ∩ Hstar) ∪ Hstar = insert x Hstar := by ext y; simp
            have hinter : Hcl ∩ Hstar ⊆ insert x (Hcl ∩ Hstar) ∩ Hstar :=
              Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_right
            have hge_int := hmeet2 ▸ matroidRank_mono V hinter
            have hge_ins := hH_rk ▸ matroidRank_mono V (Finset.subset_insert x Hstar)
            rw [hunion, h1, hH_rk] at hsm
            exact hxNotHs (hH_flat x (hHcl_sub_F hxHcl) (by omega))
          have hA_base : A.card ≤ maxNonSupSdiff2Rank3 n j s kH rho := by
            unfold maxNonSupSdiff2Rank3
            split_ifs with hle
            · have h1 := hsubmod.2.2.1 (by omega) (by change rho + S.card + 1 ≤ j; omega)
              omega
            · have h1 := hsubmod.2.2.2; change A.card + kH ≤ n - S.card at h1; omega
          have hA_cap : A.card ≤
              (if rho = 3 ∧ useMaxCard = true then min (kH - 2) (if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho)
               else if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho) := by
            have hnot2 : ¬ rho ≤ 2 := by omega
            simp only [hnot2, ↓reduceIte]
            have hA_lt2 : A.card + 2 ≤ Hcl.card := by
              have hc : A.card + (Hcl ∩ Hstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Hstar
              have h2 : 2 ≤ (Hcl ∩ Hstar).card := by have := matroidRank_le_card V (Hcl ∩ Hstar); omega
              omega
            by_cases h3m : rho = 3 ∧ useMaxCard = true
            · rw [ite_eq_left h3m]
              have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
              omega
            · rw [ite_eq_right h3m]
              exact hA_base
          have hns := hns_row.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
          have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
          rw [hadd1] at hns
          have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 2) Finset.sdiff_disjoint
            (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
          rw [hsplit]; push_cast at hA_le; linarith

/-- **Direct Soundness of `Rank3FlatShiftN3.checkRppN3Rank3CellQ` (`rpp_rank3_cell_n3_sound`):**
Clean corollary of `rpp_rank3_cell_sharp_n3_sound` at `m1Drop = 1`, `useMaxCard = false`. -/
theorem rpp_rank3_cell_n3_sound {j s kH skip2 : ℕ} (hjs3 : 3 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (Hstar : Finset (Fin n)) (hHF : Hstar ⊆ (coloopSet V)ᶜ)
    (hH_rk : matroidRank V Hstar = 3)
    (hH_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Hstar) = 3 → x ∈ Hstar)
    (hH_card : Hstar.card = kH)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ Hstar)
    (hcaseB : caseA = false → k₀ ∉ Hstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWH_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWH_hi : ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN3Rank3CellQ n j s kH skip2 W_hi caseA c = true)
    (hm1 : checkSharpRk1DropQ n kH c.r1
      (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo)) 1 = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  refine rpp_rank3_cell_sharp_n3_sound hjs3 hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar hHF hH_rk hH_flat
    hH_card (m1Drop := 1) (useMaxCard := false) (fun h => by cases h) hcaseA hcaseB hW_hi
    hWH_lo hWH_hi hprevF hS_lt ?_
  unfold checkRppN3Rank3CellQ at hchk
  unfold checkRppN3Rank3CellSharpQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
  rcases hchk with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨⟨⟨⟨⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    by norm_num, le_rfl⟩, hm1⟩, h2⟩, h3⟩, h4⟩, h5⟩


theorem rpp_n2_rank2_cell_sharp_n3_sound {j s kG s3Skip : ℕ} (hjs2 : 2 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (Gstar : Finset (Fin n)) (hGF : Gstar ⊆ (coloopSet V)ᶜ)
    (hG_rk : matroidRank V Gstar = 2)
    (hG_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Gstar) = 2 → x ∈ Gstar)
    (hG_card : Gstar.card = kG)
    {W_hi m1Drop : ℚ} {prevFs : List ℚ} {caseA useMaxCard : Bool} {c : RppN2CellQ}
    (hmax2 : useMaxCard = true → ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card ≤ kG)
    (hcaseA : caseA = true → k₀ ∈ Gstar)
    (hcaseB : caseA = false → k₀ ∉ Gstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWG_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWG_hi : ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN2CellSharpQ n j s kG s3Skip W_hi m1Drop caseA useMaxCard c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2CellSharpQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _, hkG2, hkG_le, hWhi_pos, hwLo_nn, _, hlam0Q, hlam1Q, hlam_cases,
    hr1_nn, hr2_nn, hα0, hα1, hr12_sq, hr2_bud, hr1_bud, hhGUp_nn, h2kGg, hm1_nn, hm1_le1⟩,
    hm1_chk⟩, hchkG⟩, hall_sup⟩, hall_nonsup⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k =
      shiftedLeverage q hq V u Gstar (c.lam : ℝ) k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u Gstar (c.lam : ℝ) hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hG_ne : Gstar.Nonempty := Finset.card_pos.mp (by omega)
  have hlam01 : (0 : ℝ) ≤ (c.lam : ℝ) ∧ (c.lam : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hlam0Q, by exact_mod_cast hlam1Q⟩
  set E₁ := flatShiftActiveSubspace q hq V vR Gstar (c.lam : ℝ)
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR Gstar (c.lam : ℝ)
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_cases hlam1 : c.lam = 1
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 1 := by
          have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).2 hG_ne (by exact_mod_cast hlam1)
          rw [hG_rk] at h; omega
        have hp_sum1 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 1 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, htop1⟩ := sum_mul_le_exists_max_dim1 (by omega : 1 ≤ j)
          (fun i => (hp_b i).1) hp_sum1 (fun i => (hb_pos i).le)
        have hsingle : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a := by
            push_cast; exact hgt.le
          have hlb := lift_aniso1_hkz3_n3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF (a := a) hbind
          simp only [hlam1, ite_true] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop1 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 :=
          hG_rk ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).1
        have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
        have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso2_hkz3_n3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
          simp only [hlam1, ite_false] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hWG_eq : subsetWeight q u Gstar = ∑ i ∈ Gstar, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hlev_G_le1 : ∀ k ∈ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 1 := fun k hkG => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV hlam01.1 hlam01.2 hkG
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  set hOffSingleQ : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  set hOffSingleR : ℝ := if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)
  have hhOff_cast : (hOffSingleQ : ℝ) = hOffSingleR := by
    dsimp only [hOffSingleQ, hOffSingleR]; split_ifs <;> push_cast <;> rfl
  have hhOff_ge1 : 1 ≤ hOffSingleR := by
    dsimp only [hOffSingleR]; by_cases hlam0 : c.lam = 0
    · simp [hlam0]
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hterm_nn : 0 ≤ (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by positivity
      linarith
  have hlev_off_le : ∀ i ∉ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ hOffSingleR := fun i hiG => by
    rw [hlev_scale]; dsimp only [hOffSingleR]
    by_cases hlam0 : c.lam = 0
    · simp only [hlam0, ite_true, Rat.cast_zero, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ i
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have h1' := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := Gstar) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hiG
      have hwi : coordWeight q u i ≤ 1 / 2 := by
        simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hdiv : coordWeight q u i / subsetWeight q u Gstar ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        rw [hWG_eq]
        exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWG_lo)).trans
          (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWG_lo)
      have hsub_nn : 0 ≤ coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by
        have hWn : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        have hwi_nn : 0 ≤ coordWeight q u i := div_nonneg (sq_nonneg _) (hq i).le
        positivity
      have hmul : (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) ≤
          (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have heq : coordWeight q u i * ((c.lam : ℝ) ^ 2 / subsetWeight q u Gstar - (1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) =
          (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) -
            coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by ring
      rw [heq] at h1'
      linarith [show (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) by ring]
  have hr1_le_r2 : (c.r1 : ℝ) ≤ (c.r2 : ℝ) := by
    have hsq : (c.r1 : ℝ) ^ 2 ≤ (c.r2 : ℝ) ^ 2 := by
      have h1 : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have h2 : (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 ≤ 1 * (c.r2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1R (sq_nonneg _)
      linarith
    have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    nlinarith [sq_nonneg ((c.r1 : ℝ) - (c.r2 : ℝ))]
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_G : ∀ k ∈ Gstar, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkG => by
    have hqh : q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_G_le1 k hkG) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_off : ∀ i ∉ Gstar, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiG => by
    have hqh : q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ 2 * hOffSingleR :=
      (mul_le_mul_of_nonneg_left (hlev_off_le i hiG) (hq i).le).trans
        (mul_le_mul_of_nonneg_right (speedWeightQuartic_le_qMax (hu i).2) (by linarith))
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * hOffSingleR ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud
        rw [← hhOff_cast]; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  set R_t3w : ℝ := (c.r2 : ℝ) * Real.sqrt hOffSingleR
  by_cases hbad_rk1 : ∃ C : Finset (Fin n),
      Disjoint S C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))
  · exact hbad_rk1
  push Not at hbad_rk1
  let mTerm : Fin n → ℝ := fun k => 2 * (1 / ((n : ℝ) + 1)) +
    2 * (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) *
      Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)
  have hmTerm_nn : ∀ k, 0 ≤ mTerm k := fun k => by
    dsimp [mTerm]; have : 0 ≤ (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) := by
      split_ifs <;> exact_mod_cast ‹_›
    positivity
  have hGstar_le2 : ∑ k ∈ Gstar, mTerm k ≤ 2 := by
    have hsum_eq : ∑ k ∈ Gstar, mTerm k = ∑ k ∈ Gstar, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_G : ∑ k ∈ Gstar, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
        ((1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
      have h1 := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hG_ne (c.lam : ℝ)
      rw [hG_rk, hWG_eq, hW_tot] at h1
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWG_lo hW_pos.le)
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u ≤ 1 - (c.wLo : ℝ) / (W_hi : ℝ)) (sq_nonneg (1 - (c.lam : ℝ)))
      push_cast; linarith
    have hwG_le : ∑ i ∈ Gstar, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      have hhalf : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((kG : ℚ) : ℝ) / 2 := by
        calc ∑ i ∈ Gstar, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((kG : ℚ) : ℝ) / 2 := by simp [hG_card, div_eq_mul_inv]
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_min]
        exact le_min hWG_hi (le_min (by push_cast; exact hhalf)
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
        refine le_min hWG_hi (le_min (by push_cast; exact hhalf) ?_)
        have hk0_notG : k₀ ∉ Gstar := hcaseB hca
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Gstar ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notG (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
    have h2g' : 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by rw [hG_card]; exact h2kGg
    have hchkG' : checkTangEdgeQ caseA Gstar.card c.r1
        (if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)))
        (1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi))
        ((2 - 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hG_card]; exact hchkG
    simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhGUp_nn h2g' hwG_le
      (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_G hchkG'
  have hsub1_le_m1 : ∀ C : Finset (Fin n), C ⊆ Gstar → C.Nonempty → matroidRank V C = 1 →
      ∑ k ∈ C, mTerm k ≤ (m1Drop : ℝ) := by
    intro C hCG hC_ne hC_rk
    have hsum_eq : ∑ k ∈ C, mTerm k = ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hCG hk, ite_true, hlev_scale k]; rfl
    rw [hsum_eq]
    have hrT3w_pos : 0 < c.r2 ^ 2 * hOffSingleQ := by
      unfold checkSharpRk1DropQ at hm1_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1_chk
      exact hm1_chk.1.2.1
    have hR_pos : 0 < R_t3w := by
      have hposR : (0 : ℝ) < ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) := by exact_mod_cast hrT3w_pos
      rw [Rat.cast_mul, Rat.cast_pow, hhOff_cast] at hposR
      have hr2_pos : 0 < (c.r2 : ℝ) := by
        have : (c.r2 : ℝ) ^ 2 > 0 := by nlinarith [hhOff_ge1]
        have hr2nn : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
        nlinarith
      exact mul_pos hr2_pos (Real.sqrt_pos.mpr (by linarith))
    have hR_sq : ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) ≤ R_t3w ^ 2 := by
      dsimp only [R_t3w]
      rw [mul_pow, Real.sq_sqrt (by linarith), Rat.cast_mul, Rat.cast_pow, hhOff_cast]
    have hC_le_kG : C.card ≤ kG := hG_card ▸ Finset.card_le_card hCG
    rcases sharp_rk1_inter_drop_sound hu V huV hCG hC_ne hC_rk hC_le_kG hlam01.1 hlam01.2
        hR_pos hR_sq hm1_chk with ⟨hC2, hviol⟩ | hle
    · exfalso
      have hC_le_nj : C.card ≤ n - j := by
        have hlt := card_le_of_subset_core_rank_lt V hV_dim (hCG.trans hGF) (by rw [hC_rk, hrk_F]; omega)
        omega
      have hdisjC : Disjoint S C := (disjoint_compl_right : Disjoint S Sᶜ).mono_right (hCG.trans hGF)
      obtain ⟨qC, hqC, hle_t3w⟩ := hbad_rk1 C hdisjC hC2 hC_le_nj hC_rk
      exact hviol qC hqC hle_t3w
    · exact hle
  have hwOff_le : ∀ A : Finset (Fin n), Disjoint A Gstar →
      ∑ i ∈ A, rppWQuartic (u i) ≤
        ((min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)) : ℚ) : ℝ) := by
    intro A hdisj
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · have hcast : (((A.card : ℚ) / 2 : ℚ) : ℝ) = (A.card : ℝ) / 2 := by push_cast; rfl
      rw [hcast]
      calc ∑ i ∈ A, rppWQuartic (u i)
          ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    · have hsum_union : ∑ i ∈ A, rppWQuartic (u i) + ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_max]
        refine le_max_of_le_right ?_
        have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
          have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (hcaseA hca)
          simpa [hk₀, rppWQuartic_one] using this
        have hmaxG : max (1 / 2 : ℝ) (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := max_le hwk0 hWG_lo
        push_cast; linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_max]
        refine le_max_of_le_right ?_; push_cast; linarith
  have hdisj_sum_le : ∀ (A : Finset (Fin n)) (rho : ℕ) (rhs : ℚ),
      Disjoint A Gstar → matroidRank V A ≤ rho →
      (2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ rhs) →
      let wA := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      (checkTangEdgeQ (!caseA) A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true ∧
       checkTangEdgeQ false A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true) →
      ∑ k ∈ A, mTerm k ≤ (rhs : ℝ) := by
    intro A rho rhs hdisj hrkA h2g wA hA hpair
    have hsum_eq : ∑ k ∈ A, mTerm k = ∑ k ∈ A, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by
        have hkG : k ∉ Gstar := Finset.disjoint_left.mp hdisj hk
        dsimp [mTerm]; simp only [hkG, ite_false, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisj
    have hhA_nn : (0 : ℚ) ≤ hA := by
      dsimp only [hA]; by_cases hlam0 : c.lam = 0
      · simp [hlam0]
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwA_nn : (0 : ℚ) ≤ wA := by
          dsimp only [wA]
          refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
          cases caseA <;> exact le_max_left 0 _
        exact add_nonneg (Nat.cast_nonneg rho) (div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le)
    have hlev_A : ∑ k ∈ A, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hA : ℝ) := by
      have h1 := sum_shiftedLeverage_disjoint_le hq V (fun k => (hu k).1) huV
        (G := Gstar) (H := A) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hdisj
      rw [hWA_eq, hWG_eq] at h1
      dsimp only [hA]
      have hsub0 : 0 ≤ ((1 - (c.lam : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
        have : 0 ≤ ∑ i ∈ A, rppWQuartic (u i) := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hrk_cast : (matroidRank V A : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrkA
      by_cases hlam0 : c.lam = 0
      · simp only [hlam0, ite_true, Rat.cast_zero] at h1 ⊢
        have hzero : ((0 : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) = 0 := by ring
        have hsub0' : 0 ≤ ((1 - (0 : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
          simpa [hlam0] using hsub0
        push_cast; linarith
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
        have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
          (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
            (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
        have hmul : (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) ≤
            (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        have hrew : ((c.lam : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) =
            (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) := by ring
        have hrew2 : (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) := by ring
        push_cast; linarith
    by_cases hk0A : k₀ ∈ A
    · have hca_false : caseA = false := by
        cases hca : caseA with
        | false => rfl
        | true => exact False.elim (Finset.disjoint_left.mp hdisj hk0A (hcaseA hca))
      have hchk1 := hpair.1; rw [hca_false] at hchk1
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0A) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hchk1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hpair.2
  have hflat_sup_le : ∀ H : Finset (Fin n), H ⊆ F → Gstar ⊆ H → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hHF hGH
    have hrk_ge2 : 2 ≤ matroidRank V H := hG_rk ▸ matroidRank_mono V hGH
    have hrk_le : matroidRank V H ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V hHF
    by_cases hHEq : H = Gstar
    · rw [hHEq, hG_rk]; push_cast; exact hGstar_le2
    · by_cases hrk2 : matroidRank V H = 2
      · exfalso
        have hsub_ne : ¬ H ⊆ Gstar := fun h => hHEq (Finset.Subset.antisymm h hGH)
        rcases Finset.not_subset.mp hsub_ne with ⟨x, hxH, hxnotG⟩
        have h1 : 2 ≤ matroidRank V (insert x Gstar) := hG_rk ▸ matroidRank_mono V (Finset.subset_insert x Gstar)
        have h2 : matroidRank V (insert x Gstar) ≤ matroidRank V H := matroidRank_mono V (Finset.insert_subset hxH hGH)
        exact hxnotG (hG_flat x (hHF hxH) (by omega))
      · set rho := matroidRank V H
        have hrho3 : 3 ≤ rho := by omega
        set A := H \ Gstar
        have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
        have hA_ne : A.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hHEq (Finset.Subset.antisymm hemp hGH)
        have hA_card_pos : 1 ≤ A.card := hA_ne.card_pos
        have hcard_eq : A.card + kG = H.card := by
          have hcs := Finset.card_sdiff_add_card_eq_card hGH
          change A.card + Gstar.card = H.card at hcs; omega
        have hA_card_le : A.card ≤
            (if rho = 3 ∧ rho ≤ j - s then min (s3Skip - 1 - kG) (if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG)
             else if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG) := by
          have hbase : A.card ≤ if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG := by
            split_ifs with hlt
            · have hH_le := card_le_of_subset_core_rank_lt V hV_dim hHF (by change rho < matroidRank V F; omega)
              omega
            · have hH_le : H.card ≤ n - s := hF_card ▸ Finset.card_le_card hHF
              omega
          by_cases h3lt : rho = 3 ∧ rho ≤ j - s
          · rw [ite_eq_left h3lt]
            have hlt_s3 := hno_big3 (by omega) H hHF h3lt.1
            omega
          · rw [ite_eq_right h3lt]
            exact hbase
        have hadd3 : rho - 3 + 3 = rho := by omega
        have hsup0 := hall_sup (rho - 3) (by omega)
        rw [hadd3] at hsup0
        have hsup := hsup0 (A.card - 1) (by omega)
        have hadd1 : A.card - 1 + 1 = A.card := by omega
        rw [hadd1] at hsup
        rcases hsup with ⟨⟨h2kHg, hchk_t⟩, hchk_f⟩ | ⟨⟨h2kAg, hchk_a1⟩, hchk_a2⟩
        · have hcard_H : kG + A.card = H.card := by omega
          have hsum_le_r2 : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [mTerm]; rw [hlev_scale k]; push_cast
            by_cases hkG : k ∈ Gstar
            · simp only [hkG, ite_true]
              have hsq_nn : 0 ≤ Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k) :=
                Real.sqrt_nonneg _
              nlinarith
            · simp only [hkG, ite_false]; exact le_rfl
          set wA : ℚ := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
          set tl : ℚ := if c.lam = 0 then 0 else c.lam ^ 2 * wA / c.wLo
          set hHTrue : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
          set hHFalse : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
          have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisjA
          have htl_nn : (0 : ℚ) ≤ tl := by
            dsimp only [tl]; by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwA_nn : (0 : ℚ) ≤ wA := by
                dsimp only [wA]
                refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
                cases caseA <;> exact le_max_left 0 _
              exact div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le
          have hrho1Q : (1 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast (by omega : 1 ≤ rho)
          have hhHTrue_nn : (0 : ℚ) ≤ hHTrue := by
            dsimp only [hHTrue]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hhHFalse_nn : (0 : ℚ) ≤ hHFalse := by
            dsimp only [hHFalse]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hWH_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have htl_le : (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) ≤ (tl : ℝ) := by
            dsimp only [tl]
            by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
              rw [hWA_eq, hWG_eq]
              have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
                (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
                  (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
              have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (c.lam : ℝ))
              push_cast; linarith [show (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) by ring]
          have hWH_ge_wLo : (c.wLo : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) :=
            hWG_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hGH fun i _ _ => rppWQuartic_nonneg (u i))
          have hWH_le_add : ∑ i ∈ H, rppWQuartic (u i) ≤ (c.wHi : ℝ) + (A.card : ℝ) / 2 := by
            have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
            rw [← hunion, Finset.sum_union hdisjA]
            have hA_half : ∑ i ∈ A, rppWQuartic (u i) ≤ (A.card : ℝ) / 2 := by
              calc ∑ i ∈ A, rppWQuartic (u i)
                  ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hWH_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          have hsup_base := sum_shiftedLeverage_superset_le hq V (fun k => (hu k).1) huV hG_ne hGH (c.lam : ℝ)
          change ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
            ((rho : ℝ) - 1) + (1 - (c.lam : ℝ)) ^ 2 * (1 - subsetWeight q u H / wNormSq q u) +
              (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) at hsup_base
          rw [hWH_eq, hW_tot] at hsup_base
          rw [hcard_H] at h2kHg hchk_t hchk_f
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_max : ((max (1 / 2) c.wLo : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
              rw [Rat.cast_max]; refine max_le ?_ hWH_ge_wLo
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hdiv : ((max (1 / 2) c.wLo : ℚ) : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u := by
              have hmax_nn : (0 : ℝ) ≤ ((max (1 / 2) c.wLo : ℚ) : ℝ) := by
                rw [Rat.cast_max]; exact le_max_of_le_left (by norm_num)
              exact (div_le_div_of_nonneg_left hmax_nn hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_max hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHTrue : ℝ) := by
              dsimp only [hHTrue]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - max (1 / 2) c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              exact le_min (by push_cast; exact hWH_half)
                (le_min (by push_cast; exact hWH_le_add)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr2_nn hhHTrue_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_t
            exact hsum_le_r2.trans (by simpa using hres)
          · have hca_f : caseA = false := by
              cases hca : caseA with
              | false => rfl
              | true => exact False.elim (hk0H (hGH (hcaseA hca)))
            simp only [hca_f, Bool.false_eq_true, false_or] at hchk_f
            have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
              (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_wLo hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHFalse : ℝ) := by
              dsimp only [hHFalse]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              refine le_min (by push_cast; exact hWH_half) (le_min (by push_cast; exact hWH_le_add) ?_)
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhHFalse_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_f
            exact hsum_le_r2.trans (by simpa using hres)
        · have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 2) hdisjA (matroidRank_mono V Finset.sdiff_subset)
            h2kAg ⟨hchk_a1, hchk_a2⟩
          have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
          rw [← hunion, Finset.sum_union hdisjA]
          push_cast at hA_le; linarith
  -- Invoke public `rpp_closure_of_aniso_shift_qC`!
  refine rpp_closure_of_aniso_shift_qC (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hGF hlam01.1 hlam01.2 (Or.inr hG_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := R_t3w)
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k _ => by
      by_cases hkG : k ∈ Gstar
      · simp only [hkG, ite_true]
        have h1 : Real.sqrt (shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlev_G_le1 k hkG)
        have h2 : (1 : ℝ) ≤ Real.sqrt hOffSingleR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhOff_ge1
        exact (mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1).trans
          (hr1_le_r2.trans (le_mul_of_one_le_right (by exact_mod_cast hr2_nn) h2))
      · simp only [hkG, ite_false]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlev_off_le k hkG)) (by exact_mod_cast hr2_nn))
    hround
    (fun i hiS => hbud_off i (fun h => (Finset.mem_compl.mp (hGF h)) hiS))
    hbud_G
    (fun k hk => hbud_off k (Finset.mem_sdiff.mp hk).2)
    ?_
  intro H hHF hH2
  let Hcl := flatClosureIn V F H
  have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hHF
  have hHcl_sub_F : Hcl ⊆ F := Finset.filter_subset _ _
  have hHcl_rk : matroidRank V Hcl = matroidRank V H := matroidRank_flatClosureIn V hHF
  have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    have h1 : matroidRank V H ≤ matroidRank V (insert x H) := matroidRank_mono V (Finset.subset_insert x H)
    have h2 : matroidRank V (insert x H) ≤ matroidRank V (insert x Hcl) := matroidRank_mono V (Finset.insert_subset_insert x hH_sub_cl)
    omega
  have hsum_le : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
    Finset.sum_le_sum_of_subset_of_nonneg hH_sub_cl fun k _ _ => hmTerm_nn k
  refine hsum_le.trans (hHcl_rk ▸ ?_)
  by_cases hGH : Gstar ⊆ Hcl
  · exact hflat_sup_le Hcl hHcl_sub_F hGH
  · have hrk_le : matroidRank V Hcl ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V Hcl = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHcl_sub_F; omega
      apply hGH; intro x hxG
      have h1 : matroidRank V (insert x Hcl) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hGF hxG) hHcl_sub_F)
      have h2 : j - s + 1 ≤ matroidRank V (insert x Hcl) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x Hcl)
      exact hHcl_flat x (hGF hxG) (by omega)
    set rho := matroidRank V Hcl
    have hrho2 : 2 ≤ rho := hHcl_rk ▸ hH2
    have hns_row := hall_nonsup (rho - 2) (by omega)
    have hadd2 : rho - 2 + 2 = rho := by omega
    rw [hadd2] at hns_row
    by_cases hdisj : Disjoint Hcl Gstar
    · have hHcl_ne : Hcl.Nonempty := Finset.card_pos.mp (by have := matroidRank_le_card V Hcl; omega)
      have hcard_base : Hcl.card ≤ maxNonSupCardSubmod n j s kG rho := by
        unfold maxNonSupCardSubmod
        split_ifs with hle
        · have hpart1 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHcl_sub_F
            hG_rk (by omega : kG ≤ Gstar.card) rfl).1
            (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp)
            (by change rho + S.card + 2 ≤ j; omega)
          omega
        · have h1 : Hcl.card + Gstar.card = (Hcl ∪ Gstar).card := (Finset.card_union_of_disjoint hdisj).symm
          have h2 : (Hcl ∪ Gstar).card ≤ n - s := hF_card ▸ Finset.card_le_card (Finset.union_subset hHcl_sub_F hGF)
          omega
      have hcard_cap : Hcl.card ≤
          (if rho = 2 ∧ useMaxCard = true then min kG (maxNonSupCardSubmod n j s kG rho)
           else if rho = 3 then min (s3Skip - 1) (maxNonSupCardSubmod n j s kG rho)
           else maxNonSupCardSubmod n j s kG rho) := by
        by_cases h2m : rho = 2 ∧ useMaxCard = true
        · rw [ite_eq_left h2m]
          have hle := hmax2 h2m.2 Hcl hHcl_sub_F h2m.1
          omega
        · rw [ite_eq_right h2m]
          by_cases hr3 : rho = 3
          · simp only [hr3, ↓reduceIte]
            have hlt := hno_big3 (by omega) Hcl hHcl_sub_F hr3
            rw [hr3] at hcard_base; omega
          · simp only [hr3, ↓reduceIte]; exact hcard_base
      have hns := hns_row.1 (Hcl.card - 1) (by have := hHcl_ne.card_pos; omega)
      have hadd1 : Hcl.card - 1 + 1 = Hcl.card := by have := hHcl_ne.card_pos; omega
      rw [hadd1] at hns
      exact hdisj_sum_le Hcl rho (rho : ℚ) hdisj le_rfl hns.1.1 ⟨hns.1.2, hns.2⟩
    · have hmeet : (Hcl ∩ Gstar).Nonempty :=
        Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      have hmeet_rk : matroidRank V (Hcl ∩ Gstar) = 1 := by
        have hge1 := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
        have hle2 : matroidRank V (Hcl ∩ Gstar) ≤ 2 := hG_rk ▸ matroidRank_mono V Finset.inter_subset_right
        by_contra hne1
        have heq2 : matroidRank V (Hcl ∩ Gstar) = 2 := by omega
        apply hGH; intro x hxG
        have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Gstar)) Hcl
        have h1 : matroidRank V (insert x (Hcl ∩ Gstar)) = 2 := by
          have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Gstar)) :=
            heq2 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Gstar))
          have hb : matroidRank V (insert x (Hcl ∩ Gstar)) ≤ 2 :=
            hG_rk ▸ matroidRank_mono V (Finset.insert_subset hxG Finset.inter_subset_right)
          omega
        have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := by ext y; simp
        have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
          Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
        have hge_int := heq2 ▸ matroidRank_mono V hinter
        have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
        rw [hunion, h1] at hsm
        exact hHcl_flat x (hGF hxG) (by omega)
      have hI_le : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ (m1Drop : ℝ) :=
        hsub1_le_m1 (Hcl ∩ Gstar) Finset.inter_subset_right hmeet hmeet_rk
      set A := Hcl \ Gstar
      have hsplit : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ A, mTerm k + ∑ k ∈ Hcl ∩ Gstar, mTerm k := by
        have hunion : A ∪ (Hcl ∩ Gstar) = Hcl := Finset.sdiff_union_inter Hcl Gstar
        have hdisj_ai : Disjoint A (Hcl ∩ Gstar) := Finset.disjoint_sdiff_inter Hcl Gstar
        conv_lhs => rw [← hunion, Finset.sum_union hdisj_ai]
      by_cases hA_emp : A = ∅
      · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
        have hm1R : (m1Drop : ℝ) ≤ 1 := by exact_mod_cast hm1_le1
        have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
        linarith
      · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
        have hA_base : A.card ≤ maxNonSupSdiffCardSubmod n j s kG rho := by
          unfold maxNonSupSdiffCardSubmod
          split_ifs with hle
          · have hpart2 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHcl_sub_F
              hG_rk (by omega : kG ≤ Gstar.card) rfl).2.1 hmeet
              (by change rho + S.card + 1 ≤ j; omega)
            change A.card + kG + 1 ≤ n + rho - j at hpart2; omega
          · have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
            have h1 : A.card + Gstar.card = (A ∪ Gstar).card := (Finset.card_union_of_disjoint hdisjA).symm
            have h2 : (A ∪ Gstar).card ≤ n - s :=
              hF_card ▸ Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset.trans hHcl_sub_F) hGF)
            omega
        have hA_cap : A.card ≤
            (if rho = 2 ∧ useMaxCard = true then min (kG - 1) (maxNonSupSdiffCardSubmod n j s kG rho)
             else if rho = 3 then min (s3Skip - 2) (maxNonSupSdiffCardSubmod n j s kG rho)
             else maxNonSupSdiffCardSubmod n j s kG rho) := by
          have hA_lt_Hcl : A.card + 1 ≤ Hcl.card := by
            have hc : A.card + (Hcl ∩ Gstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Gstar
            have h1 := hmeet.card_pos; omega
          by_cases h2m : rho = 2 ∧ useMaxCard = true
          · rw [ite_eq_left h2m]
            have hle := hmax2 h2m.2 Hcl hHcl_sub_F h2m.1
            omega
          · rw [ite_eq_right h2m]
            by_cases hr3 : rho = 3
            · simp only [hr3, ↓reduceIte]
              have hlt := hno_big3 (by omega) Hcl hHcl_sub_F hr3
              rw [hr3] at hA_base; omega
            · simp only [hr3, ↓reduceIte]; exact hA_base
        have hns := hns_row.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
        have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
        rw [hadd1] at hns
        have hA_le := hdisj_sum_le A rho ((rho : ℚ) - m1Drop) Finset.sdiff_disjoint
          (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
        rw [hsplit]; push_cast at hA_le; linarith

end UpgradedAnisoCellsN3


/-! ### §3.1  Upgraded Deep Rank-2 & Rank-3 Flat Cascade (3-Step HKZ-3 Lifts) -/

section UpgradedFlatCascadeN3

def checkRppN3Rank2FjDeepN3Q (j : ℕ) (Fj : ℚ) (prevFs : List ℚ)
    (entries : List RppN3Rank2EntryDeep) : Bool :=
  entries.all fun ent =>
    (ent.cellsA ++ ent.cellsB).all fun c =>
      let cc := c.cell
      decide (Fj ≤ (if cc.lam = 1 then liftAniso1Hkz3N3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
        else liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs))


def checkRppN3Rank3FjDeepN3Q (j : ℕ) (Fj : ℚ) (prevFs : List ℚ)
    (entries : List RppN3Rank3EntryDeep) : Bool :=
  entries.all fun ent =>
    (ent.cellsA ++ ent.cellsB).all fun c =>
      let cc := c.cell
      decide (Fj ≤ (if cc.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
        else liftAniso3Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs))

private theorem tailGeListWfFloor_le_subset_not_k0_w4 {n : ℕ} {u : Fin n → ℝ} {k₀ : Fin n}
    {geList : List (ℕ × ℚ)} (hge : TailGeListValid u k₀ geList)
    {H : Finset (Fin n)} (hk0H : k₀ ∉ H) :
    ((tailGeListWfFloor geList (n - H.card) : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
  unfold tailGeListWfFloor
  have hfold : ∀ (l : List (ℕ × ℚ)) (acc : ℚ),
      TailGeListValid u k₀ l →
      (acc : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) →
      ((l.foldl (fun a p => if n - H.card ≤ p.1 then max a p.2 else a) acc : ℚ) : ℝ) ≤
        ∑ i ∈ H, rppWQuartic (u i) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hval hacc
      refine ih _ (fun q hq => hval q (List.mem_cons_of_mem p hq)) ?_
      dsimp only; split_ifs with hle
      · rw [Rat.cast_max]; refine max_le hacc ?_
        have hp := hval p List.mem_cons_self
        have hH_le : H.card ≤ n := (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)
        have hcard_le : n - p.1 ≤ H.card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_le
        have hk0_notT : k₀ ∉ T := fun hk => hk0H (hT_sub hk)
        exact (hp.2.2.2 T hT_card hk0_notT).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ => rppWQuartic_nonneg (u i))
      · exact hacc
  exact hfold geList 0 hge (by simpa using Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))

private theorem lift_t3w_cell_radius_w4 {n : ℕ} {v : Fin n → ℕ} {k₀ : Fin n} {C : Finset (Fin n)}
    {c : RppN2CellQ} {rT3wSq : ℚ}
    (hr2_nn : (0 : ℚ) ≤ c.r2)
    (hlam_c : c.lam = 0 ∨ 0 < c.wLo)
    (hle : c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)
    (hnot : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
        1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) :
    ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  intro qC hqC hqle
  have hh_nn : (0 : ℝ) ≤ if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by
    by_cases h0 : c.lam = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hlam_c.resolve_left h0
      positivity
  have hr_le : (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) ≤
      Real.sqrt (rT3wSq : ℝ) := by
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hh_nn]
    have hR : ((c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) : ℚ) : ℝ) ≤ (rT3wSq : ℝ) :=
      Rat.cast_le.mpr hle
    by_cases h0 : c.lam = 0
    · simp only [h0, ite_true, mul_one] at hR ⊢; exact_mod_cast hR
    · simp only [h0, ite_false] at hR ⊢
      push_cast at hR; exact hR
  exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg _)).trans hqle)

/-- Soundness of `checkRppN3Rank2CoverDeepQ` (supporting both `.base` and `.sharp` rank-2 cells,
using `exists_max_card_rank_flat` to supply `hmax2` automatically!). -/
theorem rpp_n3_deep_rank2_cover_closure_n3_qC {n j s s3Skip skipMinK : ℕ}
    (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (hs_lt : s < j)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (G : Finset (Fin n)) (hGF : G ⊆ (coloopSet V)ᶜ) (hG_rk : matroidRank V G = 2) (hG_skip : skipMinK ≤ G.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {entries : List RppN3Rank2EntryDeep}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN3Rank2CoverDeepQ n j s s3Skip W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN3Rank2FjDeepN3Q j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Gstar, hGstarF, hGstar_rk, hG_le_star, hGstar_flat, hGstar_max⟩ :=
    exists_max_card_rank_flat hGF hG_rk
  have hGstar_ge2 : 2 ≤ Gstar.card := by have := matroidRank_le_card V Gstar; omega
  have hGstar_ge_skip : skipMinK ≤ Gstar.card := hG_skip.trans hG_le_star
  have hGstar_le_n : Gstar.card ≤ n := (Finset.card_le_univ Gstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN3Rank2CoverDeepQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs2 : 2 ≤ j - s := by by_contra h; simp [h] at hcov
  have hrk_F : matroidRank V (coloopSet V)ᶜ = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V at h
    omega
  have hGstar_le : Gstar.card ≤ n - j := by
    have hlt := card_le_of_subset_core_rank_lt V hV_dim hGstarF (by rw [hGstar_rk, hrk_F]; omega)
    omega
  have hnot_gt : ¬ (skipMinK > n - j) := by omega
  simp only [hjs2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 2 skipMinK
  have hoff : Gstar.card - kLo < (n - j) + 1 - kLo := by omega
  have hent_chk := hcov (Gstar.card - kLo) hoff
  have hkG_eq : kLo + (Gstar.card - kLo) = Gstar.card := by omega
  rw [hkG_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kG == Gstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN3Rank2FjDeepN3Q at hFj
    simp only [List.all_eq_true, decide_eq_true_eq] at hFj
    have hFj_ent := hFj ent hent_mem
    set M_v : ℝ := (v k₀ : ℝ)
    have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
    have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
       (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
    have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
    have hWG_le_kG : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (Gstar.card : ℝ) / 2 := by
      calc ∑ i ∈ Gstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Gstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (Gstar.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hWG_ge_W : (W_lo : ℝ) - ((n - Gstar.card : ℕ) : ℝ) / 2 ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
      have hcompl_card : Gstarᶜ.card = n - Gstar.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gstarᶜ, rppWQuartic (u i) ≤ ((n - Gstar.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gstarᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gstarᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - Gstar.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : ∑ i ∈ Gstar, rppWQuartic (u i) + ∑ i ∈ Gstarᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl Gstar (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    have hWG_le_W : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
    have hdispatch : ∀ (caseA : Bool) (c : RppN3Rank2CellDeep),
        (caseA = true → k₀ ∈ Gstar) → (caseA = false → k₀ ∉ Gstar) →
        (c.cell.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) →
        ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (c.cell.wHi : ℝ) →
        checkRppN3Rank2CellDeepQ n j s Gstar.card s3Skip W_hi rT3wSq caseA c = true →
        Fj ≤ (if c.cell.lam = 1 then liftAniso1Hkz3N3Q j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs
              else liftAniso2Hkz3N3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs) →
        ∃ C : Finset (Fin n),
          Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
          ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
            ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro caseA c hca hcb hlo hhi hcell_ok hcell_Fj
      cases c with
      | base cc =>
        unfold checkRppN3Rank2CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso1Hkz3N3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_n3_qC hjs2 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq Gstar
          hGstarF hGstar_rk hGstar_flat rfl hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN2CellQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius_w4 hc_meta.1 hc_meta.2 hc_t3w hnot⟩
      | sharp cc m1Drop useMaxCard =>
        unfold checkRppN3Rank2CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso1Hkz3N3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_cell_sharp_n3_sound hjs2 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big3 Gstar
          hGstarF hGstar_rk hGstar_flat rfl (fun _ => hGstar_max) hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN2CellSharpQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius_w4 hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    by_cases hk0G : k₀ ∈ Gstar
    · have hWG_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWG_ge_half) (by push_cast; exact hWG_ge_W)
      have hhiA : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) hWG_le_W
      rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch true c (fun _ => hk0G) (fun h => by cases h) hclo hchi
        (hallA c hc_mem) (hFj_ent c (List.mem_append_left ent.cellsB hc_mem))
    · have hWG_ge_fl := tailGeListWfFloor_le_subset_not_k0_w4 hge hk0G
      have hWG_le_sub : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Gstar ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0G (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; linarith
      have hloB : ((max (tailGeListWfFloor geList (n - Gstar.card)) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le hWG_ge_fl (by push_cast; exact hWG_ge_W)
      have hhiB : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) (by push_cast; exact hWG_le_sub)
      rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch false c (fun h => by cases h) (fun _ => hk0G) hclo hchi
        (hallB c hc_mem) (hFj_ent c (List.mem_append_right ent.cellsA hc_mem))

/-- Soundness of `checkRppN3Rank3CoverDeepQ` (supporting both `.base` and `.sharp` rank-3 cells,
using `exists_max_card_rank_flat` to supply `hmax3` automatically!). -/
theorem rpp_n3_deep_rank3_cover_closure_n3_qC {n j s skip2 skipMinK : ℕ}
    (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (_hs_lt : s < j)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (H : Finset (Fin n)) (hHF : H ⊆ (coloopSet V)ᶜ) (hH_rk : matroidRank V H = 3) (hH_skip : skipMinK ≤ H.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {entries : List RppN3Rank3EntryDeep}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN3Rank3CoverDeepQ n j s skip2 W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN3Rank3FjDeepN3Q j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Hstar, hHstarF, hHstar_rk, hH_le_star, hHstar_flat, hHstar_max⟩ :=
    exists_max_card_rank_flat hHF hH_rk
  have hHstar_ge3 : 3 ≤ Hstar.card := by have := matroidRank_le_card V Hstar; omega
  have hHstar_ge_skip : skipMinK ≤ Hstar.card := hH_skip.trans hH_le_star
  have hHstar_le_n : Hstar.card ≤ n := (Finset.card_le_univ Hstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN3Rank3CoverDeepQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs3 : 3 ≤ j - s := by by_contra h; simp [h] at hcov
  have hrk_F : matroidRank V (coloopSet V)ᶜ = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V at h
    omega
  have hHstar_le : Hstar.card ≤ n - j + 1 := by
    have hlt := card_le_of_subset_core_rank_lt V hV_dim hHstarF (by rw [hHstar_rk, hrk_F]; omega)
    omega
  have hnot_gt : ¬ (skipMinK > n - j + 1) := by omega
  simp only [hjs3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 3 skipMinK
  have hoff : Hstar.card - kLo < (n - j + 1) + 1 - kLo := by omega
  have hent_chk := hcov (Hstar.card - kLo) hoff
  have hkH_eq : kLo + (Hstar.card - kLo) = Hstar.card := by omega
  rw [hkH_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kH == Hstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN3Rank3FjDeepN3Q at hFj
    simp only [List.all_eq_true, decide_eq_true_eq] at hFj
    have hFj_ent := hFj ent hent_mem
    set M_v : ℝ := (v k₀ : ℝ)
    have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
    have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
       (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
    have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
    have hWH_le_kH : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (Hstar.card : ℝ) / 2 := by
      calc ∑ i ∈ Hstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Hstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (Hstar.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hWH_ge_W : (W_lo : ℝ) - ((n - Hstar.card : ℕ) : ℝ) / 2 ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
      have hcompl_card : Hstarᶜ.card = n - Hstar.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Hstarᶜ, rppWQuartic (u i) ≤ ((n - Hstar.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Hstarᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Hstarᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - Hstar.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : ∑ i ∈ Hstar, rppWQuartic (u i) + ∑ i ∈ Hstarᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl Hstar (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    have hWH_le_W : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
    have hdispatch : ∀ (caseA : Bool) (c : RppN3Rank3CellDeep),
        (caseA = true → k₀ ∈ Hstar) → (caseA = false → k₀ ∉ Hstar) →
        (c.cell.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) →
        ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (c.cell.wHi : ℝ) →
        checkRppN3Rank3CellDeepQ n j s Hstar.card skip2 W_hi rT3wSq caseA c = true →
        Fj ≤ (if c.cell.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs
              else liftAniso3Hkz3N3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs) →
        ∃ C : Finset (Fin n),
          Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
          ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
            ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro caseA c hca hcb hlo hhi hcell_ok hcell_Fj
      cases c with
      | base cc =>
        unfold checkRppN3Rank3CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨⟨hc_ok, hm1_ok⟩, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso3Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_rank3_cell_n3_sound hjs3 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar
          hHstarF hHstar_rk hHstar_flat rfl hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok hm1_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN3Rank3CellQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius_w4 hc_meta.1 hc_meta.2 hc_t3w hnot⟩
      | sharp cc m1Drop useMaxCard =>
        unfold checkRppN3Rank3CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso2Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso3Hkz3N3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_rank3_cell_sharp_n3_sound hjs3 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar
          hHstarF hHstar_rk hHstar_flat rfl (fun _ => hHstar_max) hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN3Rank3CellSharpQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius_w4 hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    by_cases hk0H : k₀ ∈ Hstar
    · have hWH_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Hstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Hstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWH_ge_half) (by push_cast; exact hWH_ge_W)
      have hhiA : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((min ((Hstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_kH) hWH_le_W
      rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch true c (fun _ => hk0H) (fun h => by cases h) hclo hchi
        (hallA c hc_mem) (hFj_ent c (List.mem_append_left ent.cellsB hc_mem))
    · have hWH_ge_fl := tailGeListWfFloor_le_subset_not_k0_w4 hge hk0H
      have hWH_le_sub : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Hstar ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; linarith
      have hloB : ((max (tailGeListWfFloor geList (n - Hstar.card)) (W_lo - ((n - Hstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Hstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le hWH_ge_fl (by push_cast; exact hWH_ge_W)
      have hhiB : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((min ((Hstar.card : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_kH) (by push_cast; exact hWH_le_sub)
      rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch false c (fun h => by cases h) (fun _ => hk0H) hclo hchi
        (hallB c hc_mem) (hFj_ent c (List.mem_append_right ent.cellsA hc_mem))

/-- Pure-rational check for the `(s2Skip, s2Rank2, s3Skip, s3Rank3, rank3First)` flat cascade. -/
def checkDeepFlatCascadeQ (n j s : ℕ) (W_lo W_hi rT3wSq : ℚ) (geList : List (ℕ × ℚ))
    (s2Skip : ℕ) (s2Rank2 : List RppN3Rank2EntryDeep)
    (s3Skip : ℕ) (s3Rank3 : List RppN3Rank3EntryDeep) (rank3First : Bool) : Bool :=
  if rank3First then
    checkRppN3Rank3CoverDeepQ n j s (n + 1) W_lo W_hi rT3wSq geList s3Skip s3Rank3 &&
    checkRppN3Rank2CoverDeepQ n j s s3Skip W_lo W_hi rT3wSq geList s2Skip s2Rank2
  else
    checkRppN3Rank2CoverDeepQ n j s (n + 1) W_lo W_hi rT3wSq geList s2Skip s2Rank2 &&
    checkRppN3Rank3CoverDeepQ n j s s2Skip W_lo W_hi rT3wSq geList s3Skip s3Rank3

/-- Soundness of the bi-directional `rank3First` flat cascade: either closes via a heavy rank-2
or rank-3 flat cover, OR establishes BOTH `hno_big2` (`|G| < s2Skip`) and `hno_big3` (`|H| < s3Skip`). -/
theorem rpp_n3_deep_flat_cascade_n3_qC {n j s s2Skip s3Skip : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (hs_lt : s < j)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {s2Rank2 : List RppN3Rank2EntryDeep} {s3Rank3 : List RppN3Rank3EntryDeep} {rank3First : Bool}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcas : checkDeepFlatCascadeQ n j s W_lo W_hi rT3wSq geList s2Skip s2Rank2 s3Skip s3Rank3 rank3First = true)
    (hFj2 : checkRppN3Rank2FjDeepN3Q j Fj prevFs s2Rank2 = true)
    (hFj3 : checkRppN3Rank3FjDeepN3Q j Fj prevFs s3Rank3 = true) :
    (∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∨
    ((∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip) ∧
     (∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)) := by
  unfold checkDeepFlatCascadeQ at hcas
  cases rank3First with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true] at hcas
    rcases hcas with ⟨hcov3, hcov2⟩
    by_cases hH_big : ∃ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ ∧ matroidRank V H = 3 ∧ s3Skip ≤ H.card
    · rcases hH_big with ⟨H, hHF, hHrk, hHskip⟩
      have htriv2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < n + 1 :=
        fun G _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ G).trans_eq (Fintype.card_fin n))
      exact Or.inl (rpp_n3_deep_rank3_cover_closure_n3_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq htriv2
        H hHF hHrk hHskip hW_lo hW_hi hge hprevF hS_lt hcov3 hFj3)
    · have hno3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip := by
        intro H hHF hHrk; by_contra hle; exact hH_big ⟨H, hHF, hHrk, by omega⟩
      by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
      · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
        exact Or.inl (rpp_n3_deep_rank2_cover_closure_n3_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq (fun _ => hno3)
          G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hcov2 hFj2)
      · have hno2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
          intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
        exact Or.inr ⟨hno2, hno3⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcas
    rcases hcas with ⟨hcov2, hcov3⟩
    by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
    · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
      have htriv3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < n + 1 :=
        fun _ H _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ H).trans_eq (Fintype.card_fin n))
      exact Or.inl (rpp_n3_deep_rank2_cover_closure_n3_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq htriv3
        G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hcov2 hFj2)
    · have hno2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
        intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
      by_cases hH_big : ∃ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ ∧ matroidRank V H = 3 ∧ s3Skip ≤ H.card
      · rcases hH_big with ⟨H, hHF, hHrk, hHskip⟩
        exact Or.inl (rpp_n3_deep_rank3_cover_closure_n3_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno2
          H hHF hHrk hHskip hW_lo hW_hi hge hprevF hS_lt hcov3 hFj3)
      · have hno3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip := by
          intro H hHF hHrk; by_contra hle; exact hH_big ⟨H, hHF, hHrk, by omega⟩
        exact Or.inr ⟨hno2, hno3⟩

end UpgradedFlatCascadeN3



/-! ## §4  Purely-Isotropic `Vor2D` (`vor2dCert16N3`) & `QuarticRppN3DeepHkz3Entry` -/

section RppN3DeepHkz3

/-- Predicate identifying isotropic `.iso` cells in `RppN3WfCell`. -/
def RppN3WfCell.isIso : RppN3WfCell → Bool
  | .iso _ _ _ => true
  | _ => false

/-- Predicate identifying isotropic `.iso` cells in `RppN3Sjm3WfCell`. -/
def RppN3Sjm3WfCell.isIso : RppN3Sjm3WfCell → Bool
  | .iso _ _ _ => true
  | _ => false

/-- Returns `true` when an `.anisoN3Deep` / `.anisoN3DeepHkz3` entry NEVER invokes anisotropic
Babai or rank-2/rank-3 flat covers on any active `s ∈ [0, min sMax (j - 1)]`, so **zero-loss**
`vor2dCert16N3` (`mode == .vor2D`) pooling is 100% sound via `rpp_anisoN3Deep_pureIso_closure_qC`! -/
def isPureIsoAnisoN3Deep (n j sMax s0Skip2 : ℕ)
    (coloopRows : List RppN3DeepColoopRow)
    (sjm3Row : Option RppN3DeepSjm3Row)
    (sjm2Row : Option RppN3DeepSjm2Row)
    (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)) : Bool :=
  let sDirectMax := sDirectMaxAnisoN3Deep j sMax sjm3Row sjm2Row sjm1Row
  decide (n - j + (if j ≤ 1 then 1 else 0) < s0Skip2) &&
  (List.range sDirectMax).all (fun idx =>
    let s := idx + 1
    let row := coloopRows.getD idx ⟨[], [], n + 1, [], n + 1, [], false⟩
    decide (n - j + (if j ≤ s + 1 then 1 else 0) < row.s2Skip)) &&
  (match sjm3Row with
    | none => true
    | some row =>
      if 4 ≤ j ∧ j - 3 ≤ sMax then
        decide (n - j < row.s2Skip) &&
        row.cellsA.all RppN3Sjm3WfCell.isIso &&
        row.cellsB.all RppN3Sjm3WfCell.isIso
      else true) &&
  (match sjm2Row with
    | none => true
    | some row =>
      if 3 ≤ j ∧ j - 2 ≤ sMax then
        decide (n - j < row.s2Skip) &&
        row.cellsA.all RppN3WfCell.isIso &&
        row.cellsB.all RppN3WfCell.isIso
      else true) &&
  (match sjm1Row with
    | none => true
    | some (cA, cB) =>
      if 2 ≤ j ∧ j - 1 ≤ sMax then
        cA.all RppN3WfCell.isIso && cB.all RppN3WfCell.isIso
      else true)

/-- Upgraded 3-step HKZ-3 `Fj` lift check for `RppN3WfCell` (uses `liftAniso{1,2,3}Hkz3N3*`
and `checkLiftCoupledD1Hkz3N3Q`; preserves `j = 2, 3` coupled lifts verbatim since `L ≤ 3`). -/
def checkRppN3WfCellFjN3Q (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) : RppN3WfCell → Bool
  | .iso _ _ _ => true
  | .aniso1 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso2 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso2Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso3 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso1Coupled c cells =>
    decide (2 ≤ j ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    cells.all (fun cl => decide (cl.sPrevLb ≤ prevFs.getD (j - 2) 0)) &&
    checkLiftCoupledD1Hkz3N3Q j (4 * c.r1 ^ 2) c.alphaSq Fj prevFs cells
  | .aniso1CoupledJ2 c A1 B1 cells =>
    decide (j = 2 ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    checkLiftJ2Hkz3CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq A1 B1 0 Fj cells
  | .aniso2CoupledJ3 c cells =>
    decide (j = 3 ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    cells.all (fun cl => decide (cl.t0Lb ≤ prevFs.getD 0 0)) &&
    checkLiftJ3D2CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq Fj cells

/-- Upgraded 3-step HKZ-3 `Fj` lift check for `RppN3Sjm3WfCell`. -/
def checkRppN3Sjm3WfCellFjN3Q (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) : RppN3Sjm3WfCell → Bool
  | .iso _ _ _ => true
  | .aniso3Sjm3 c =>
    decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso3Hkz3N3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)

/-- Unified Wave N3-W4 `R++` table entry (100% backward-compatible superset of `QuarticRppN3DeepEntry`):
- `.deep e`: full `QuarticRppN3DeepEntry` passthrough (tags `0..3` verbatim), PLUS zero-loss `Vor2D`
  (`vor2dCert16N3`) whenever `e` is a purely-isotropic `.anisoN3Deep` entry!
- `.anisoN3DeepHkz3`: tag `4`, identical payload and `check` to tag `3` (`.anisoN3Deep`), upgraded
  to 3-step HKZ-3 anisotropic lifts (`hkz3TailConstN3`, `hkz3AdjConstN3Exact`, `hkz3Adj3ConstN3`)
  PLUS zero-loss `Vor2D` (`vor2dCert16N3`) whenever purely isotropic! -/
inductive QuarticRppN3DeepHkz3Entry where
  | deep (e : QuarticRppN3DeepEntry)
  | anisoN3DeepHkz3 (j sMax : ℕ) (r_rad r_t3w_sq : ℚ)
      (s0Skip2 : ℕ) (s0Rank2 : List RppN3Rank2EntryDeep)
      (s0Skip3 : ℕ) (s0Rank3 : List RppN3Rank3EntryDeep) (s0Rank3First : Bool)
      (coloopRows : List RppN3DeepColoopRow)
      (sjm3Row : Option RppN3DeepSjm3Row)
      (sjm2Row : Option RppN3DeepSjm2Row)
      (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell))
  deriving DecidableEq, Repr

def QuarticRppN3DeepHkz3Entry.j : QuarticRppN3DeepHkz3Entry → ℕ
  | .deep e => e.j
  | .anisoN3DeepHkz3 j _ _ _ _ _ _ _ _ _ _ _ _ => j

def QuarticRppN3DeepHkz3Entry.sMax : QuarticRppN3DeepHkz3Entry → ℕ
  | .deep e => e.sMax
  | .anisoN3DeepHkz3 _ sMax _ _ _ _ _ _ _ _ _ _ _ => sMax

def QuarticRppN3DeepHkz3Entry.effT3wFj (Fj : ℚ) : QuarticRppN3DeepHkz3Entry → ℚ
  | .deep e => e.effT3wFj Fj
  | .anisoN3DeepHkz3 _ _ _ r_t3w_sq _ _ _ _ _ _ _ _ _ => max Fj (4 * r_t3w_sq)

def QuarticRppN3DeepHkz3Entry.isIgn : QuarticRppN3DeepHkz3Entry → Bool
  | .deep e => e.isIgn
  | .anisoN3DeepHkz3 _ _ _ _ _ _ _ _ _ _ _ _ _ => false

def QuarticRppN3DeepHkz3Entry.isPureIso (n : ℕ) : QuarticRppN3DeepHkz3Entry → Bool
  | .deep (.anisoN3Deep j sMax _ _ s0Skip2 _ _ _ _ coloopRows sjm3Row sjm2Row sjm1Row) =>
      isPureIsoAnisoN3Deep n j sMax s0Skip2 coloopRows sjm3Row sjm2Row sjm1Row
  | .anisoN3DeepHkz3 j sMax _ _ s0Skip2 _ _ _ _ coloopRows sjm3Row sjm2Row sjm1Row =>
      isPureIsoAnisoN3Deep n j sMax s0Skip2 coloopRows sjm3Row sjm2Row sjm1Row
  | _ => false

def QuarticRppN3DeepHkz3Entry.check (n : ℕ) (W_lo W_hi : ℚ) (geList : List (ℕ × ℚ)) :
    QuarticRppN3DeepHkz3Entry → Bool
  | .deep e => e.check n W_lo W_hi geList
  | .anisoN3DeepHkz3 j sMax r_rad r_t3w_sq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First
      coloopRows sjm3Row sjm2Row sjm1Row =>
    (QuarticRppN3DeepEntry.anisoN3Deep j sMax r_rad r_t3w_sq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First
      coloopRows sjm3Row sjm2Row sjm1Row).check n W_lo W_hi geList

def QuarticRppN3DeepHkz3Entry.checkFjBound (Fj : ℚ) (prevFs : List ℚ) :
    QuarticRppN3DeepHkz3Entry → Bool
  | .deep e => e.checkFjBound Fj prevFs
  | .anisoN3DeepHkz3 j sMax r_rad _ _ s0Rank2 _ s0Rank3 _ coloopRows sjm3Row sjm2Row sjm1Row =>
    decide (0 ≤ Fj ∧ Fj ≤ 4 * r_rad ^ 2) &&
    checkRppN3Rank2FjDeepN3Q j Fj prevFs s0Rank2 &&
    checkRppN3Rank3FjDeepN3Q j Fj prevFs s0Rank3 &&
    coloopRows.all (fun row =>
      checkRppN3Rank2FjDeepN3Q j Fj prevFs row.s2Rank2 &&
      checkRppN3Rank3FjDeepN3Q j Fj prevFs row.s3Rank3) &&
    (match sjm3Row with
      | none => true
      | some row =>
        if 4 ≤ j ∧ j - 3 ≤ sMax then
          (row.cellsA ++ row.cellsB).all (checkRppN3Sjm3WfCellFjN3Q j Fj prevFs) &&
          checkRppN3Rank2FjDeepN3Q j Fj prevFs row.s2Rank2 &&
          checkRppN3Rank3FjDeepN3Q j Fj prevFs row.s3Rank3
        else true) &&
    (match sjm2Row with
      | none => true
      | some row =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          (row.cellsA ++ row.cellsB).all (checkRppN3WfCellFjN3Q j Fj prevFs) &&
          checkRppN3Rank2FjDeepN3Q j Fj prevFs row.s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cA, cB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          (cA ++ cB).all (checkRppN3WfCellFjN3Q j Fj prevFs)
        else true)

set_option maxHeartbeats 1200000 in
/-- **Zero-Loss Purely-Isotropic `Vor2D` Soundness (`rpp_anisoN3Deep_pureIso_closure_qC`):**
When an `.anisoN3Deep` (tag `3`) or `.anisoN3DeepHkz3` (tag `4`) entry satisfies
`isPureIsoAnisoN3Deep = true`, it closes `V` using ONLY `hround` (at radius `R` with `R² ≤ Fj / 4`),
requiring NO `S_j < F_j` sum bound and NO anisotropic lifts — so it is 100% sound under BOTH
`vor2dCert16N3` (`mode == .vor2D`) AND `hkz3CertC16` (`mode == .hkz3`)! -/
theorem rpp_anisoN3Deep_pureIso_closure_qC {n j sMax : ℕ} {r_rad r_t3w_sq : ℚ}
    {s0Skip2 : ℕ} {s0Rank2 : List RppN3Rank2EntryDeep}
    {s0Skip3 : ℕ} {s0Rank3 : List RppN3Rank3EntryDeep} {s0Rank3First : Bool}
    {coloopRows : List RppN3DeepColoopRow}
    {sjm3Row : Option RppN3DeepSjm3Row}
    {sjm2Row : Option RppN3DeepSjm2Row}
    {sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ sMax)
    {W_lo W_hi Fj : ℚ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hFj_4r : Fj ≤ 4 * r_rad ^ 2)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {geList : List (ℕ × ℚ)} (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z_sum k : ℝ))) ≤ R ^ 2)
    (hchk : (QuarticRppN3DeepEntry.anisoN3Deep j sMax r_rad r_t3w_sq s0Skip2 s0Rank2
      s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row).check n W_lo W_hi geList = true)
    (hpure : isPureIsoAnisoN3Deep n j sMax s0Skip2 coloopRows sjm3Row sjm2Row sjm1Row = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold QuarticRppN3DeepEntry.check at hchk
  unfold isPureIsoAnisoN3Deep at hpure
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hpure
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, _, hr_rad_nn, _, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, _⟩, hrows_chk⟩, hsjm3_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
  rcases hpure with ⟨⟨⟨⟨hs0_pure, hrows_pure⟩, hsjm3_pure⟩, hsjm2_pure⟩, hsjm1_pure⟩
  have hRR_global : R ≤ (r_rad : ℝ) := by
    have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
    have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
    nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
  have hQ_col_global : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • (fun k => (v k : ℝ)) := by ext k; simp [u, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ (F' : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F' lam k = shiftedLeverage q hq V u F' lam k := fun F' lam k => by
    have hv_eq : (fun i => (v i : ℝ)) = M_v • u := by ext i; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u F' lam hMv_pos.ne' k
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  have hg2 : 2 * (1 / ((n : ℚ) + 1)) ≤ 1 := by
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [mul_div_assoc', mul_one, div_le_one (by linarith)]; linarith
  have hvac_rk2 : ∀ (s sk : ℕ), (coloopSet V).card = s →
      n - j + (if j ≤ s + 1 then 1 else 0) < sk →
      ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < sk := by
    intro s sk hSeq hsk G hGF hGrk
    by_cases hjs : j ≤ s + 1
    · simp only [hjs, ↓reduceIte] at hsk
      have hG_le : G.card ≤ (coloopSet V)ᶜ.card := Finset.card_le_card hGF
      have hFc : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
      have hS_lt_j : s ≤ j - 1 := by
        have hcr := coloop_card_add_core_rank V
        have hF_rk : matroidRank V G ≤ matroidRank V (coloopSet V)ᶜ := matroidRank_mono V hGF
        rw [hV_dim, hSeq] at hcr; omega
      omega
    · simp only [hjs, ↓reduceIte, Nat.add_zero] at hsk
      have hcr := coloop_card_add_core_rank V
      rw [hV_dim, hSeq] at hcr
      have hlt := card_le_of_subset_core_rank_lt V hV_dim hGF (by rw [hGrk]; omega)
      rw [hGrk] at hlt; omega
  have hWF_bounds_of : ∀ (s : ℕ), (coloopSet V).card = s →
      ((tailGeListWfFloor geList s : ℚ) : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      (W_lo : ℝ) - (s : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - s : ℕ) : ℝ) / 2 := by
    intro s hSeq
    have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
    refine ⟨by rw [← hSeq]; exact tailGeListWfFloor_le hk₀ V hge, ?_, ?_⟩
    · have hS_le_w : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ (s : ℝ) / 2 := by
        calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
            ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (s : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
      have hsplit : ∑ i ∈ coloopSet V, rppWQuartic (u i) + ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl (coloopSet V) (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    · calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
          ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
  -- 1. `s = j - 1` branch (purely `.iso`)
  by_cases hbr1 : (coloopSet V).card = j - 1 ∧ 2 ≤ j ∧ j - 1 ≤ sMax ∧ sjm1Row.isSome
  · rcases hbr1 with ⟨hSeq, hj2, hsle1, hsome1⟩
    cases sjm1Row with
    | none => simp at hsome1
    | some p1 =>
      rcases p1 with ⟨cellsA, cellsB⟩
      simp only [hj2, hsle1, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm1_chk hsjm1_pure
      rcases hsjm1_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
      have hS1 : 1 ≤ (coloopSet V).card := by omega
      have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
      have hclose1 : ∀ (caseA : Bool) (cell : RppN3WfCell),
          (caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ) →
          (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
          ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
          checkRppN3Sjm1WfCellQ n j (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
          RppN3WfCell.isIso cell = true →
          ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
            matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
              ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
        intro caseA cell hca hclo hchi hcell_ok hiso
        cases cell with
        | iso wLo wHi lam =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
            (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
            (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
            (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
          exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
              intro _
              refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
              · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
              · intro G hGF hG2; simp_rw [hlev_scale]
                have hns : ¬ (matroidRank V G = 2 ∧ n + 1 ≤ G.card) := fun h => by
                  have hle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n); omega
                simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
        | _ => simp [RppN3WfCell.isIso] at hiso
      obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 1) hSeq
      by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
      · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
          rw [hk₀, rppWQuartic_one] at h1; exact h1
        have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max]
          exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hclose1 true cell (by simp [hk0F]) hclo hchi (hallA cell hcell_mem) (hsjm1_pure.1 cell hcell_mem)
      · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
          exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
        rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hclose1 false cell (by simp [hk0F]) hclo hchi (hallB cell hcell_mem) (hsjm1_pure.2 cell hcell_mem)
  -- 2. `s = j - 2` branch (purely `.iso` + vacuous `s2Skip`)
  · by_cases hbr2 : (coloopSet V).card = j - 2 ∧ 3 ≤ j ∧ j - 2 ≤ sMax ∧ sjm2Row.isSome
    · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2⟩
      cases sjm2Row with
      | none => simp at hsome2
      | some p2 =>
        rcases p2 with ⟨cellsA, cellsB, s2Skip, s2Rank2⟩
        simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm2_chk hsjm2_pure
        rcases hsjm2_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, _⟩
        rcases hsjm2_pure with ⟨⟨hs2_sk, hs2_isoA⟩, hs2_isoB⟩
        have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip :=
          hvac_rk2 (j - 2) s2Skip hSeq (by
            have hnot : ¬ (j ≤ j - 2 + 1) := by omega
            rw [ite_eq_right hnot, Nat.add_zero]
            exact decide_eq_true_eq.mp hs2_sk)
        have hS1 : 1 ≤ (coloopSet V).card := by omega
        have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
        have hclose2 : ∀ (caseA : Bool) (cell : RppN3WfCell),
            (caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ) →
            (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
            checkRppN3Sjm2WfCellQ n j s2Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
            RppN3WfCell.isIso cell = true →
            ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
              matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
          intro caseA cell hca hclo hchi hcell_ok hiso
          cases cell with
          | iso wLo wHi lam =>
            unfold checkRppN3Sjm2WfCellQ at hcell_ok
            have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
              (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
              (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
              (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
            exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
              B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                intro _
                refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                · intro G hGF hG2; simp_rw [hlev_scale]
                  have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => by
                    have := hno_big2 G hGF h.1; omega
                  simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
          | _ => simp [RppN3WfCell.isIso] at hiso
        obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 2) hSeq
        by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
        · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
            rw [hk₀, rppWQuartic_one] at h1; exact h1
          have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            rw [Rat.cast_max, Rat.cast_max]
            exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
          have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
            rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
          rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
          exact hclose2 true cell (by simp [hk0F]) hclo hchi (hallA cell hcell_mem) (hs2_isoA cell hcell_mem)
        · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
            exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
          have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
            rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
            have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
            rw [hk₀, rppWQuartic_one] at h1
            have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
              Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
            unfold totalWQuartic at hW_hi; push_cast; linarith
          rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
          exact hclose2 false cell (by simp [hk0F]) hclo hchi (hallB cell hcell_mem) (hs2_isoB cell hcell_mem)
    -- 3. `s = j - 3` branch (purely `.iso` + vacuous `s2Skip`)
    · by_cases hbr3 : (coloopSet V).card = j - 3 ∧ 4 ≤ j ∧ j - 3 ≤ sMax ∧ sjm3Row.isSome
      · rcases hbr3 with ⟨hSeq, hj4, hsle3, hsome3⟩
        cases sjm3Row with
        | none => simp at hsome3
        | some p3 =>
          rcases p3 with ⟨cellsA, cellsB, s2Skip, _, s3Skip, _, _⟩
          simp only [hj4, hsle3, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm3_chk hsjm3_pure
          rcases hsjm3_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, _⟩
          rcases hsjm3_pure with ⟨⟨hs3_sk, hs3_isoA⟩, hs3_isoB⟩
          have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip :=
            hvac_rk2 (j - 3) s2Skip hSeq (by
              have hnot : ¬ (j ≤ j - 3 + 1) := by omega
              rw [ite_eq_right hnot, Nat.add_zero]
              exact decide_eq_true_eq.mp hs3_sk)
          have hS1 : 1 ≤ (coloopSet V).card := by omega
          have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
          have hclose3 : ∀ (caseA : Bool) (cell : RppN3Sjm3WfCell),
              (caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ) →
              (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
              checkRppN3Sjm3WfCellQ n j s2Skip s3Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
              RppN3Sjm3WfCell.isIso cell = true →
              ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
                matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                  ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
            intro caseA cell hca hclo hchi hcell_ok hiso
            cases cell with
            | iso wLo wHi lam =>
              unfold checkRppN3Sjm3WfCellQ at hcell_ok
              have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
                (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wLo] using hclo))
                (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
              exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => by
                      have := hno_big2 G hGF h.1; omega
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
            | aniso3Sjm3 _ => simp [RppN3Sjm3WfCell.isIso] at hiso
          obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 3) hSeq
          by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
          · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
              rw [hk₀, rppWQuartic_one] at h1; exact h1
            have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max]
              exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
              rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
            rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hclose3 true cell (by simp [hk0F]) hclo hchi (hallA cell hcell_mem) (hs3_isoA cell hcell_mem)
          · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
              exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hclose3 false cell (by simp [hk0F]) hclo hchi (hallB cell hcell_mem) (hs3_isoB cell hcell_mem)
      -- 4. `s = 0`, `1 ≤ s ≤ sDirectMax`, or `s = j` (purely isotropic + vacuous `s2Skip`)
      · by_cases hS_lt_j : (coloopSet V).card < j
        · by_cases hS_emp : coloopSet V = ∅
          · have hSeq0 : (coloopSet V).card = 0 := by rw [hS_emp, Finset.card_empty]
            have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s0Skip2 :=
              hvac_rk2 0 s0Skip2 hSeq0 (by simpa using hs0_pure)
            exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
              B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                intro _
                refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                  fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
                intro G hGF hG2; simp_rw [shiftedLeverage_zero]
                have hns : ¬ (matroidRank V G = 2 ∧ s0Skip2 ≤ G.card) := fun h => by
                  have := hno_big2 G hGF h.1; omega
                simpa [hg_cast, q, u, M_v] using
                  checkRppS0TangSkipQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2 hns)
          · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
            have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j
            have hidx : (coloopSet V).card - 1 < sDirectMaxAnisoN3Deep j sMax sjm3Row sjm2Row sjm1Row := by
              unfold sDirectMaxAnisoN3Deep
              dsimp only
              have hle_hi : (coloopSet V).card ≤ min sMax (j - 1) := by omega
              have hle1 : (coloopSet V).card ≤
                  (if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)) := by
                split_ifs with h1
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  have hne : (coloopSet V).card ≠ j - 1 := fun heq => hbr1 ⟨heq, h1.1.2, by omega, h1.2⟩
                  omega
                · exact hle_hi
              set hi1 := if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)
              have hle2 : (coloopSet V).card ≤
                  (if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1) := by
                split_ifs with h2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  have hne : (coloopSet V).card ≠ j - 2 := fun heq => hbr2 ⟨heq, h2.1.2, by omega, h2.2⟩
                  omega
                · exact hle1
              set hi2 := if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1
              have hle3 : (coloopSet V).card ≤
                  (if hi2 = j - 3 && 4 ≤ j && sjm3Row.isSome then hi2 - 1 else hi2) := by
                split_ifs with h3
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
                  have hne : (coloopSet V).card ≠ j - 3 := fun heq => hbr3 ⟨heq, h3.1.2, by omega, h3.2⟩
                  omega
                · exact hle2
              omega
            have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
            have hrow_pure := hrows_pure ((coloopSet V).card - 1) hidx
            have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
            rw [hs_eq] at hrow_chk hrow_pure
            set s := (coloopSet V).card
            set row := coloopRows.getD (s - 1) ⟨[], [], n + 1, [], n + 1, [], false⟩
            have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < row.s2Skip :=
              hvac_rk2 s row.s2Skip rfl hrow_pure
            have hrow_tang := hrow_chk.1
            unfold checkColoopLambdaTangRowSkipQ at hrow_tang
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_tang
            rcases hrow_tang with ⟨⟨⟨⟨_, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
            obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of s rfl
            exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
              B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                intro _
                by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
                · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                    have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                    rw [hk₀, rppWQuartic_one] at h1; exact h1
                  have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                      subsetWeight q u (coloopSet V)ᶜ := by
                    rw [hWF_eq, Rat.cast_max, Rat.cast_max]
                    exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
                  have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                    rw [hWF_eq, Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
                  rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                  have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                    (caseA := true) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                    (hallA cell hcell_mem)
                  refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                      have := hno_big2 G hGF h.1; omega
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns
                · have hWF_le_sub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
                    rw [hWF_eq]
                    have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                    rw [hk₀, rppWQuartic_one] at h1
                    have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                      Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                    unfold totalWQuartic at hW_hi; linarith
                  have hloB : ((max (max 0 (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                      subsetWeight q u (coloopSet V)ᶜ := by
                    rw [hWF_eq, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                    exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
                  have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                    rw [Rat.cast_min]; exact le_min (by rw [hWF_eq]; push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_sub)
                  rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                  have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                    (caseA := false) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                    (hallB cell hcell_mem)
                  refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                      have := hno_big2 G hGF h.1; omega
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
        · exact rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (fun hlt => (hS_lt_j hlt).elim)

set_option maxHeartbeats 1200000 in
/-- **Master Soundness of `QuarticRppN3DeepHkz3Entry.anisoN3DeepHkz3` (`rpp_anisoN3DeepHkz3_closure_qC`):**
Dispatches `s = j - 1`, `s = j - 2`, `s = j - 3` (including `checkRppN3Sjm3Aniso3SkipQ`),
`s = 0`, and `1 ≤ s ≤ sDirectMax`, with bi-directional `rank3First` heavy rank-2/rank-3
flat cascades (`checkRppN2CellSharpQ`, `checkRppN3Rank3CellQ`, `checkRppN3Rank3CellSharpQ`). -/
theorem rpp_anisoN3DeepHkz3_closure_qC {n j sMax : ℕ} {r_rad r_t3w_sq : ℚ}
    {s0Skip2 : ℕ} {s0Rank2 : List RppN3Rank2EntryDeep}
    {s0Skip3 : ℕ} {s0Rank3 : List RppN3Rank3EntryDeep} {s0Rank3First : Bool}
    {coloopRows : List RppN3DeepColoopRow}
    {sjm3Row : Option RppN3DeepSjm3Row}
    {sjm2Row : Option RppN3DeepSjm2Row}
    {sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ sMax)
    {W_lo W_hi Fj : ℚ} {prevFs : List ℚ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {geList : List (ℕ × ℚ)} (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z_sum k : ℝ))) ≤ R ^ 2)
    (hchk : (QuarticRppN3DeepHkz3Entry.anisoN3DeepHkz3 j sMax r_rad r_t3w_sq s0Skip2 s0Rank2
      s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row).check n W_lo W_hi geList = true)
    (hFj_ok : (QuarticRppN3DeepHkz3Entry.anisoN3DeepHkz3 j sMax r_rad r_t3w_sq s0Skip2 s0Rank2
      s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row).checkFjBound Fj prevFs = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold QuarticRppN3DeepHkz3Entry.check QuarticRppN3DeepEntry.check at hchk
  unfold QuarticRppN3DeepHkz3Entry.checkFjBound at hFj_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hFj_ok
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, _, hr_rad_nn, hrt3w_nn, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, hs0_cas⟩, hrows_chk⟩, hsjm3_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
  rcases hFj_ok with ⟨⟨⟨⟨⟨⟨⟨hFj_nn, hFj_4r⟩, hs0_Fj2⟩, hs0_Fj3⟩, hrows_Fj⟩, hsjm3_Fj⟩, hsjm2_Fj⟩, hsjm1_Fj⟩
  have hlift_t3w : ∀ {C : Finset (Fin n)} {r0 : ℝ}, r0 ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) →
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * r0 ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) →
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
    intro C r0 hr0 hnot qC hqC hle
    exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr0 (Real.sqrt_nonneg _)).trans hle)
  have hrt3w_le_eff : Real.sqrt (r_t3w_sq : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : (4 * r_t3w_sq : ℚ) ≤ max Fj (4 * r_t3w_sq) := le_max_right _ _
    have h2 : (4 * (r_t3w_sq : ℝ)) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr h1
      simp only [Rat.cast_mul, Rat.cast_ofNat] at h; exact h
    linarith
  have hR_le_eff : R ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    rw [← Real.sqrt_sq hR0]; refine Real.sqrt_le_sqrt ?_
    have h2 : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
    linarith [hR_sq]
  have hRR_global : R ≤ (r_rad : ℝ) := by
    have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
    have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
    nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
  have hQ_col_global : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hr1_le_eff : ∀ {r1 : ℚ}, 0 ≤ r1 → 4 * r1 ^ 2 ≤ Fj →
      (r1 : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    intro r1 hr1_0 h4r1
    have hr1R : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr1_0
    rw [← Real.sqrt_sq hr1R]; refine Real.sqrt_le_sqrt ?_
    have h1 := Rat.cast_le (K := ℝ).mpr h4r1; push_cast at h1
    have h2 : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
    linarith
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • (fun k => (v k : ℝ)) := by ext k; simp [u, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ (F' : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F' lam k = shiftedLeverage q hq V u F' lam k := fun F' lam k => by
    have hv_eq : (fun i => (v i : ℝ)) = M_v • u := by ext i; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u F' lam hMv_pos.ne' k
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  have hg2 : 2 * (1 / ((n : ℚ) + 1)) ≤ 1 := by
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [mul_div_assoc', mul_one, div_le_one (by linarith)]; linarith
  have hWF_bounds_of : ∀ (s : ℕ), (coloopSet V).card = s →
      ((tailGeListWfFloor geList s : ℚ) : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      (W_lo : ℝ) - (s : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - s : ℕ) : ℝ) / 2 := by
    intro s hSeq
    have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
    refine ⟨by rw [← hSeq]; exact tailGeListWfFloor_le hk₀ V hge, ?_, ?_⟩
    · have hS_le_w : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ (s : ℝ) / 2 := by
        calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
            ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (s : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
      have hsplit : ∑ i ∈ coloopSet V, rppWQuartic (u i) + ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl (coloopSet V) (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    · calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
          ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
  -- 1. `s = j - 1` branch
  by_cases hbr1 : (coloopSet V).card = j - 1 ∧ 2 ≤ j ∧ j - 1 ≤ sMax ∧ sjm1Row.isSome
  · rcases hbr1 with ⟨hSeq, hj2, hsle1, hsome1⟩
    cases sjm1Row with
    | none => simp at hsome1
    | some p1 =>
      rcases p1 with ⟨cellsA, cellsB⟩
      simp only [hj2, hsle1, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm1_chk hsjm1_Fj
      rcases hsjm1_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
      have hS1 : 1 ≤ (coloopSet V).card := by omega
      have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
      have hdispatch1 : ∀ (caseA : Bool) (cell : RppN3WfCell),
          (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
          (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
          ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
          checkRppN3Sjm1WfCellQ n j (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
          checkRppN3WfCellFjN3Q j Fj prevFs cell = true →
          ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
            matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
              ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
        intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
        cases cell with
        | iso wLo wHi lam =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
            (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
            (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
            (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
          have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
              intro _
              refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
              · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
              · intro G hGF hG2; simp_rw [hlev_scale]
                have hns : ¬ (matroidRank V G = 2 ∧ n + 1 ≤ G.card) := fun h => by
                  have hle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n); omega
                simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
          rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
        | aniso1 c1 =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjN3Q at hcell_Fj
          simp only [decide_eq_true_eq] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_sjm1_aniso1_closure_n3_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
        | aniso2 c1 =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjN3Q at hcell_Fj
          simp only [decide_eq_true_eq] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_sjm1_aniso2_closure_n3_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso2Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
        | aniso3 _ => simp [checkRppN3Sjm1WfCellQ] at hcell_ok
        | aniso1Coupled c1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjN3Q at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_sjm1_aniso1_coupled_closure_n3_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
        | aniso1CoupledJ2 c1 A1 B1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjN3Q at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok hcell_Fj
          rcases hcell_ok with ⟨hj_eq2, hcell_ok⟩
          subst hj_eq2
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm1_aniso1_coupledJ2_closure_qC hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.2) hnot⟩
        | aniso2CoupledJ3 c1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjN3Q at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_ok hcell_Fj
          rcases hcell_ok with ⟨hj_eq3, hcell_ok⟩
          subst hj_eq3
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm1_aniso2_coupledJ3_closure_qC hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso2Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
      obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 1) hSeq
      by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
      · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
          rw [hk₀, rppWQuartic_one] at h1; exact h1
        have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max]
          exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hdispatch1 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
          (hallA cell hcell_mem) (hsjm1_Fj cell (List.mem_append_left cellsB hcell_mem))
      · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
          exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
        rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hdispatch1 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
          (hallB cell hcell_mem) (hsjm1_Fj cell (List.mem_append_right cellsA hcell_mem))
  -- 2. `s = j - 2` branch (with sharpened rank-2 cover!)
  · by_cases hbr2 : (coloopSet V).card = j - 2 ∧ 3 ≤ j ∧ j - 2 ≤ sMax ∧ sjm2Row.isSome
    · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2⟩
      cases sjm2Row with
      | none => simp at hsome2
      | some p2 =>
        rcases p2 with ⟨cellsA, cellsB, s2Skip, s2Rank2⟩
        simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm2_chk hsjm2_Fj
        rcases hsjm2_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs2_r2⟩
        rcases hsjm2_Fj with ⟨hs2_wfFj, hs2_r2Fj⟩
        by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
        · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
          have htriv3 : 3 ≤ j - (j - 2) → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < n + 1 :=
            fun _ H _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ H).trans_eq (Fintype.card_fin n))
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_deep_rank2_cover_closure_n3_qC hj1 hjn (by omega) hprev hv k₀ hmax
            z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
            hSeq htriv3 G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs2_r2 hs2_r2Fj
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
        · have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
            intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
          have hS1 : 1 ≤ (coloopSet V).card := by omega
          have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
          have hdispatch2 : ∀ (caseA : Bool) (cell : RppN3WfCell),
              (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
              (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
              checkRppN3Sjm2WfCellQ n j s2Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
              checkRppN3WfCellFjN3Q j Fj prevFs cell = true →
              ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
                matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                  ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                    1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
            intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
            cases cell with
            | iso wLo wHi lam =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
                (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
                (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
              have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => by
                      have := hno_big2 G hGF h.1; omega
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
            | aniso1 _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso2 c2 =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjN3Q at hcell_Fj
              simp only [decide_eq_true_eq] at hcell_Fj
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_sjm2_skip_closure_n3_qC hj3 hjn hprev hv k₀ hmax z B_int V
                hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hG_big
                hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
              have hr1_0 : 0 ≤ c2.r1 := by
                unfold checkRppN2Sjm2Aniso2SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact hcell_ok.1.1.2.2.2.2.2.1
              exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            | aniso3 c3 =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjN3Q at hcell_Fj
              simp only [decide_eq_true_eq] at hcell_Fj
              have hres := rpp_sjm2_aniso3_skip_n3_sound hprev hv hMv_pos hu (fun _ => rfl) hk₀
                B_int V hV_intSpan hV_dim hvV hSeq hno_big2 z hzV hV_span_z bStar hb_pos horth hgs
                ht_kz ht_hkz3 hprevF hW_hi (by cases caseA <;> simp_all) hclo hchi hcell_ok
              rcases hres with hge_lift | ⟨C, h1, h2, h3, h4, hnot⟩
              · have hle_lift : (Fj : ℝ) ≤ (liftAniso3Hkz3N3ExactQ j (4 * c3.r1 ^ 2) c3.alphaSq prevFs : ℝ) :=
                  Rat.cast_le.mpr hcell_Fj.2
                linarith
              · have hr1_0 : 0 ≤ c3.r1 := by
                  unfold checkRppN3Sjm2Aniso3SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                  exact hcell_ok.1.1.2.2.2.2.2.1
                exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            | aniso1Coupled _ _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso1CoupledJ2 _ _ _ _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso2CoupledJ3 c2 cells =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjN3Q at hcell_Fj
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_ok hcell_Fj
              rcases hcell_ok with ⟨hj_eq3, hcell_ok⟩
              subst hj_eq3
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm2_aniso2_coupledJ3_closure_qC hjn hprev hv k₀ hmax z B_int V
                hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hno_big2
                hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
              have hr1_0 : 0 ≤ c2.r1 := by
                unfold checkRppN2Sjm2Aniso2SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact hcell_ok.1.1.2.2.2.2.2.1
              exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
          obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 2) hSeq
          by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
          · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
              rw [hk₀, rppWQuartic_one] at h1; exact h1
            have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max]
              exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
              rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
            rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hdispatch2 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
              (hallA cell hcell_mem) (hs2_wfFj cell (List.mem_append_left cellsB hcell_mem))
          · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
              exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hdispatch2 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
              (hallB cell hcell_mem) (hs2_wfFj cell (List.mem_append_right cellsA hcell_mem))
    -- 3. `s = j - 3` branch (Wave N3-W2: `checkRppN3Sjm3Aniso3SkipQ` + Rank-2/Rank-3 cascade!)
    · by_cases hbr3 : (coloopSet V).card = j - 3 ∧ 4 ≤ j ∧ j - 3 ≤ sMax ∧ sjm3Row.isSome
      · rcases hbr3 with ⟨hSeq, hj4, hsle3, hsome3⟩
        cases sjm3Row with
        | none => simp at hsome3
        | some p3 =>
          rcases p3 with ⟨cellsA, cellsB, s2Skip, s2Rank2, s3Skip, s3Rank3, r3First⟩
          simp only [hj4, hsle3, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm3_chk hsjm3_Fj
          rcases hsjm3_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs3_cas⟩
          rcases hsjm3_Fj with ⟨⟨hs3_wfFj, hs3_r2Fj⟩, hs3_r3Fj⟩
          rcases rpp_n3_deep_flat_cascade_n3_qC hj1 hjn (by omega) hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
            hSeq hW_lo hW_hi hge hprevF hS_lt hs3_cas hs3_r2Fj hs3_r3Fj with
            ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, hno_big3⟩
          · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
          · have hS1 : 1 ≤ (coloopSet V).card := by omega
            have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
            have hdispatch3 : ∀ (caseA : Bool) (cell : RppN3Sjm3WfCell),
                (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
                (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
                checkRppN3Sjm3WfCellQ n j s2Skip s3Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
                checkRppN3Sjm3WfCellFjN3Q j Fj prevFs cell = true →
                ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
                  matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                    ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                      1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
              intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
              cases cell with
              | iso wLo wHi lam =>
                unfold checkRppN3Sjm3WfCellQ at hcell_ok
                have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
                  (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                  (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wLo] using hclo))
                  (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
                have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                  B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                    intro _
                    refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => by
                        have := hno_big2 G hGF h.1; omega
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
                rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
                exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
              | aniso3Sjm3 c3 =>
                unfold checkRppN3Sjm3WfCellQ at hcell_ok
                unfold checkRppN3Sjm3WfCellFjN3Q at hcell_Fj
                simp only [decide_eq_true_eq] at hcell_Fj
                have hres := rpp_sjm3_aniso3_skip_n3_sound hprev hv hMv_pos hu (fun _ => rfl) hk₀
                  B_int V hV_intSpan hV_dim hvV hSeq hno_big2 hno_big3 z hzV hV_span_z bStar
                  hb_pos horth hgs ht_kz ht_hkz3 hprevF hW_hi (by cases caseA <;> simp_all) hclo hchi hcell_ok
                rcases hres with hge_lift | ⟨C, h1, h2, h3, h4, hnot⟩
                · have hle_lift : (Fj : ℝ) ≤ (liftAniso3Hkz3N3ExactQ j (4 * c3.r1 ^ 2) c3.alphaSq prevFs : ℝ) :=
                    Rat.cast_le.mpr hcell_Fj.2
                  linarith
                · have hr1_0 : 0 ≤ c3.r1 := by
                    unfold checkRppN3Sjm3Aniso3SkipQ at hcell_ok
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                    exact hcell_ok.1.1.1.2.2.2.2.2.1
                  exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 3) hSeq
            by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
            · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                rw [hk₀, rppWQuartic_one] at h1; exact h1
              have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max]
                exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
              rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch3 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
                (hallA cell hcell_mem) (hs3_wfFj cell (List.mem_append_left cellsB hcell_mem))
            · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
                have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                rw [hk₀, rppWQuartic_one] at h1
                have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                  Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                unfold totalWQuartic at hW_hi; push_cast; linarith
              rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch3 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
                (hallB cell hcell_mem) (hs3_wfFj cell (List.mem_append_right cellsA hcell_mem))
      -- 4. `s = 0` or `1 ≤ s ≤ sDirectMax` (coloop-tangent + deep rank-2/rank-3 cascade!)
      · by_cases hS_lt_j : (coloopSet V).card < j
        · by_cases hS_emp : coloopSet V = ∅
          · have hSeq0 : (coloopSet V).card = 0 := by rw [hS_emp, Finset.card_empty]
            rcases rpp_n3_deep_flat_cascade_n3_qC hj1 hjn (by omega) hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              hSeq0 hW_lo hW_hi hge hprevF hS_lt hs0_cas hs0_Fj2 hs0_Fj3 with
              ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, _⟩
            · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
            · have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                    fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
                  intro G hGF hG2; simp_rw [shiftedLeverage_zero]
                  have hns : ¬ (matroidRank V G = 2 ∧ s0Skip2 ≤ G.card) := fun h => by
                    have := hno_big2 G hGF h.1; omega
                  simpa [hg_cast, q, u, M_v] using
                    checkRppS0TangSkipQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
          · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
            have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j
            have hidx : (coloopSet V).card - 1 < sDirectMaxAnisoN3Deep j sMax sjm3Row sjm2Row sjm1Row := by
              unfold sDirectMaxAnisoN3Deep
              dsimp only
              have hle_hi : (coloopSet V).card ≤ min sMax (j - 1) := by omega
              have hle1 : (coloopSet V).card ≤
                  (if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)) := by
                split_ifs with h1
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  have hne : (coloopSet V).card ≠ j - 1 := fun heq => hbr1 ⟨heq, h1.1.2, by omega, h1.2⟩
                  omega
                · exact hle_hi
              set hi1 := if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)
              have hle2 : (coloopSet V).card ≤
                  (if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1) := by
                split_ifs with h2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  have hne : (coloopSet V).card ≠ j - 2 := fun heq => hbr2 ⟨heq, h2.1.2, by omega, h2.2⟩
                  omega
                · exact hle1
              set hi2 := if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1
              have hle3 : (coloopSet V).card ≤
                  (if hi2 = j - 3 && 4 ≤ j && sjm3Row.isSome then hi2 - 1 else hi2) := by
                split_ifs with h3
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
                  have hne : (coloopSet V).card ≠ j - 3 := fun heq => hbr3 ⟨heq, h3.1.2, by omega, h3.2⟩
                  omega
                · exact hle2
              omega
            have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
            have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
            rw [hs_eq] at hrow_chk
            set s := (coloopSet V).card
            set row := coloopRows.getD (s - 1) ⟨[], [], n + 1, [], n + 1, [], false⟩
            have hrow_Fj : checkRppN3Rank2FjDeepN3Q j Fj prevFs row.s2Rank2 = true ∧
                checkRppN3Rank3FjDeepN3Q j Fj prevFs row.s3Rank3 = true := by
              by_cases hlt : s - 1 < coloopRows.length
              · have hmem : row ∈ coloopRows := by
                  dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
                exact hrows_Fj row hmem
              · have hdef : row = ⟨[], [], n + 1, [], n + 1, [], false⟩ := by
                  dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                rw [hdef]; exact ⟨rfl, rfl⟩
            rcases rpp_n3_deep_flat_cascade_n3_qC hj1 hjn hS_lt_j hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              rfl hW_lo hW_hi hge hprevF hS_lt hrow_chk.2 hrow_Fj.1 hrow_Fj.2 with
              ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, _⟩
            · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
            · have hrow_tang := hrow_chk.1
              unfold checkColoopLambdaTangRowSkipQ at hrow_tang
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_tang
              rcases hrow_tang with ⟨⟨⟨⟨_, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
              obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of s rfl
              have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
                  · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                      have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                      rw [hk₀, rppWQuartic_one] at h1; exact h1
                    have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                        subsetWeight q u (coloopSet V)ᶜ := by
                      rw [hWF_eq, Rat.cast_max, Rat.cast_max]
                      exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
                    have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                      rw [hWF_eq, Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
                    rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                    have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                      (caseA := true) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                      (hallA cell hcell_mem)
                    refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                        have := hno_big2 G hGF h.1; omega
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns
                  · have hWF_le_sub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
                      rw [hWF_eq]
                      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                      rw [hk₀, rppWQuartic_one] at h1
                      have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                        Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                      unfold totalWQuartic at hW_hi; linarith
                    have hloB : ((max (max 0 (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                        subsetWeight q u (coloopSet V)ᶜ := by
                      rw [hWF_eq, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                      exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
                    have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                      rw [Rat.cast_min]; exact le_min (by rw [hWF_eq]; push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_sub)
                    rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                    have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                      (caseA := false) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                      (hallB cell hcell_mem)
                    refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                        have := hno_big2 G hGF h.1; omega
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
        · have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (fun hlt => (hS_lt_j hlt).elim)
          rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩

end RppN3DeepHkz3

/-! ## §3  Unified Wave N3-W2 Sharded Ladder Types & Checkers -/

section N3DeepHkz3ShardedLadder

/-- Pure-rational check for `QuarticLevelAdvanceN3` against a `QuarticRppN3DeepHkz3Entry` table. -/
def checkQuarticLevelAdvanceN3DeepHkz3 (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (prevFs : List ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppN3DeepHkz3Entry) (adv : QuarticLevelAdvanceN3) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then n - j - 1 else n - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    let modeOk := match rpp with
      | .deep (.n3 (.ign _)) => true
      | .deep (.n3 (.n2 (.ign _))) => true
      | .deep (.n3 _) => mode == .hkz3
      | .deep (.anisoN3Deep _ _ _ _ _ _ _ _ _ _ _ _ _) => mode == .hkz3 || rpp.isPureIso n
      | .anisoN3DeepHkz3 _ _ _ _ _ _ _ _ _ _ _ _ _ => mode == .hkz3 || rpp.isPureIso n
    let effFj := rpp.effT3wFj Fj
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax) && modeOk &&
    rpp.checkFjBound Fj prevFs &&
    (List.range (kMax - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ n k effFj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) =>
        let boostOk := !witnessRequiresUncondBoost w || rpp.isIgn
        let rhoOk := match w with
          | .n2 (.ign (.rhoT3wDmax _)) | .n2 (.ign (.rhoT3wPdd _ _)) => decide (effFj ≤ Fj)
          | _ => true
        boostOk && rhoOk &&
        w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList pddCtx

def checkQuarticStageStepN3DeepHkz3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepHkz3Entry)
    (curr : QuarticStageRow) (step : QuarticStageStepN3) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  let B0 := min bPrior curr.B_stage
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  checkCellRowN3 mode n step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkQuarticLevelAdvanceN3DeepHkz3 mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        curr.row.Fs tailLeCtx geList pddCtx rppTable adv

def checkQuarticStageStepsN3DeepHkz3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepHkz3Entry)
    (curr : QuarticStageRow) : List QuarticStageStepN3 → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior B_lower tailLeCtx geList pddCtx rppTable curr step &&
    checkQuarticStageStepsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower tailLeCtx geList pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsN3DeepHkz3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepHkz3Entry)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepN3)
    (bPrior : ℚ) : List QuarticLadderRoundN3 → Bool
  | [] =>
    checkQuarticStageStepsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      tailLeCtx geList pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def checkQuarticCellChainN3DeepHkz3 (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppN3DeepHkz3Entry)
    (c : QuarticCellChainN3Cert) : Bool :=
  let m := n - 1 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    checkCellRowN3 c.mode n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticLadderRoundsN3DeepHkz3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

/-- Complete sound Wave N3-W2 certificate for one `W`-interval `[lo, hi]`. -/
structure WIntervalChainN3DeepHkz3 where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppN3DeepHkz3Entry
  cells : List QuarticCellChainN3Cert
  overflowCell : QuarticCellChainN3Cert
  deriving DecidableEq, Repr

def checkCapCoverN3DeepHkz3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainN3DeepHkz3) : Bool :=
  decide (cap 0 0 = 0 ∧ 1 ≤ r_hi ∧ r_hi ≤ n - 2) &&
  (List.range r_hi).all (fun rIdx =>
    let r := rIdx + 1
    (List.range (n - r)).all fun aOff =>
      let a := r + 1 + aOff
      let d := cap r a
      decide (d = 0) ||
      iv.cells.any (fun c => decide (c.r = r ∧ d ≤ c.dCell ∧ n - a ≤ c.sMax))) &&
  decide (iv.overflowCell.r = r_hi ∧ (maxOddLe n) ^ r_hi ≤ iv.overflowCell.dCell ∧
    n - 1 - r_hi ≤ iv.overflowCell.sMax)

def checkWIntervalChainN3DeepHkz3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainN3DeepHkz3) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppN3DeepHkz3Entry.check n iv.lo iv.hi geList) &&
  checkCapCoverN3DeepHkz3 n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainN3DeepHkz3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainN3DeepHkz3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable iv.overflowCell

theorem checkWIntervalChainN3DeepHkz3_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainN3DeepHkz3}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppN3DeepHkz3Entry.check n iv.lo iv.hi geList) = true)
    (hcov : checkCapCoverN3DeepHkz3 n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainN3DeepHkz3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainN3DeepHkz3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true := by
  unfold checkWIntervalChainN3DeepHkz3; simp [hhw, hrpp, hcov, hcells, hover]

/-- Single layer in a bi-directional telescoping `TailLe / TailGe` cascade over `[reg.lo, reg.hi]`. -/
structure WTailLayerN3DeepHkz3 where
  s_cut : ℕ
  w_cut : ℚ
  closeTailLe : Bool := false
  chains : List WIntervalChainN3DeepHkz3
  deriving DecidableEq, Repr

structure WRegionN3DeepHkz3 where
  lo : ℚ
  hi : ℚ
  layers : List WTailLayerN3DeepHkz3
  deriving DecidableEq, Repr

def WRegionN3DeepHkz3.uncut (lo hi : ℚ) (chains : List WIntervalChainN3DeepHkz3) : WRegionN3DeepHkz3 :=
  ⟨lo, hi, [⟨0, 0, false, chains⟩]⟩

def checkWTailLayersN3DeepHkz3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (regLo regHi : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)) :
    List WTailLayerN3DeepHkz3 → Bool
  | [] => false
  | layer :: rest =>
    if layer.s_cut = 0 then
      let effHi := effRegHi regHi tailLeCtx
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx)
    else if layer.closeTailLe then
      let leCtx := some (layer.s_cut, layer.w_cut)
      let effHi := effRegHi regHi leCtx
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower leCtx geList pddCtx) &&
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
        ((layer.s_cut, layer.w_cut) :: geList) rest
    else
      let effHi := effRegHi regHi tailLeCtx
      let geNext := (layer.s_cut, layer.w_cut) :: geList
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geNext pddCtx) &&
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
        (some (layer.s_cut, layer.w_cut)) geList rest

def checkWRegionN3DeepHkz3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (reg : WRegionN3DeepHkz3) : Bool :=
  checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower pddCtx reg.lo reg.hi none [] reg.layers

/-- Independent Wave N3-W2 `W`-interval shard. -/
structure N3DeepHkz3Shard where
  regions : List WRegionN3DeepHkz3
  deriving DecidableEq, Repr

def N3DeepHkz3Shard.check (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (sh : N3DeepHkz3Shard) : Bool :=
  sh.regions.all (checkWRegionN3DeepHkz3 n r_hi cap bPrior B_scen B_round pddCtx)

/-- Single global descending-`B` Wave N3-W2 round composed from an arbitrary list of `N3DeepHkz3Shard`s. -/
structure N3DeepHkz3ShardedRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  shards : List N3DeepHkz3Shard
  deriving DecidableEq, Repr

def N3DeepHkz3ShardedRound.allRegions (rd : N3DeepHkz3ShardedRound) : List WRegionN3DeepHkz3 :=
  rd.shards.flatMap (·.regions)

def N3DeepHkz3ShardedRoundValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bPrior : Option ℚ) (rd : N3DeepHkz3ShardedRound) : Prop :=
  1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
  checkWCoverQuartic n (rd.allRegions.map fun reg => (reg.lo, reg.hi)) = true ∧
  ∀ sh ∈ rd.shards, sh.check n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx = true

def N3DeepHkz3ShardedLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (B_final : ℚ) : Option ℚ → List N3DeepHkz3ShardedRound → Prop
  | none, [] => False
  | some bPrior, [] => bPrior ≤ B_final
  | bPrior, rd :: rest =>
    N3DeepHkz3ShardedRoundValid n cap pddCtx bPrior rd ∧
    N3DeepHkz3ShardedLadderValid n cap pddCtx B_final (some rd.B_round) rest

/-! ### §3.1  PDD Monotonicity Transfer (`N1 ≤ N2`) -/

private theorem checkPddLogCertQ_mono_w4 {k N1 N2 gVal m_c k_c c_c d_c : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bThresh : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkPddLogCertQ k N1 facs1 gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs2 gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk, hg, hd, hpos⟩, hB⟩, hlt⟩
  have hpdd_le : gVal ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (gVal ^ (k - 1)) hle
  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hpos hpdd_le⟩, hB⟩, ?_⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ m_c * (c_c + d_c) ^ k_c) hpdd_le)

private theorem checkStage2LagrangePddRowEtaQ_mono_w4 {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B0 B_tgt row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk, hGp, hdc, hpos, hth, hlag, hlam⟩, hB0⟩, hlt⟩, hsp⟩, huc⟩
  have hpdd_le : row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (row.Gp ^ (k - 1)) hle
  refine ⟨⟨⟨⟨⟨hk, hGp, hdc, lt_of_lt_of_le hpos hpdd_le, hth, hlag, hlam⟩, hB0⟩, ?_⟩, hsp⟩, huc⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) hpdd_le)

private theorem checkPddLadderBucketsEtaQ_mono_w4 {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curD gTop : ℕ} {bs : List Stage2LagrangePddBucket},
      checkPddLadderBucketsEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B_lower curD gTop bs = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B_lower curD gTop bs = true
  | _, _, [], h => h
  | curD, gTop, b :: rest, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_w4 hle hrest⟩
    split_ifs at hpdd ⊢ with hd1
    · exact hpdd
    · exact checkPddLogCertQ_mono_w4 hle hpdd

private theorem witness_fused_check_mono_w4 {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {w : QuarticStage2WitnessFused}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N1, facs1)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N2, facs2)) = true := by
  cases w with
  | n2 w2 =>
    cases w2 with
    | ign w0 =>
      cases w0 with
      | dmax _ _ => exact h
      | rhoT3wDmax _ => exact h
      | wComplDmax _ => exact h
      | coloopComplement => exact h
      | pdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_w4 hle h.2⟩
      | rhoT3wPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_w4 hle h.1.2⟩, h.2⟩
      | wComplPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_w4 hle h.1.2⟩, h.2⟩
      | pddLadder _ row =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_w4 hle h.2⟩
        cases ht : row.topPdd with
        | none => simpa [ht] using h.1.2
        | some p =>
          rcases p with ⟨mT, kT, cT, dT⟩
          rw [ht] at h; exact checkPddLogCertQ_mono_w4 hle h.1.2
    | tailGeDmax _ _ _ => exact h
    | tailGePdd _ _ _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2TailGePddRowEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_w4 hle h.2.1.2⟩, h.2.2⟩⟩
    | tailLeLagrangeDmax _ _ => exact h
    | tailLeLagrangePdd _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2LagrangeTailLePddEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_w4 hle h.2.1.2⟩, h.2.2⟩⟩
  | t3wBoostUncond _ => exact h
  | t3wBoostSharp _ _ => exact h
  | rhoT3wBoostSharpDmax _ _ _ => exact h
  | rhoT3wBoostSharpPdd _ _ _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkRhoT3wBoostSharpPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_w4 hle h.1.2⟩, h.2⟩
  | branchCoupledDmax _ _ => exact h
  | branchCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2BranchCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_w4 hle h.2.1.2⟩, h.2.2⟩⟩
  | tailLeLagrangeCoupledDmax _ _ => exact h
  | tailLeLagrangeCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2LagrangeTailLeCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_w4 hle h.2.1.2⟩, h.2.2⟩⟩

private theorem checkStageStepsN3DeepHkz3_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3DeepHkz3Entry}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepN3},
      checkQuarticStageStepsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable curr steps = true →
      checkQuarticStageStepsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsN3DeepHkz3 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkStageStepsN3DeepHkz3_mono hle h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepN3DeepHkz3 at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have hc := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with h1 | h2
    · exact Or.inl h1
    · right
      cases hfind : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hfind] at h2
      | some adv =>
        simp only [hfind, Bool.and_eq_true] at h2 ⊢
        refine ⟨h2.1, ?_⟩
        have ha := h2.2
        unfold checkQuarticLevelAdvanceN3DeepHkz3 at ha ⊢
        cases hrpp : rppTable[adv.rppIdx]? with
        | none => simp [hrpp] at ha
        | some rpp =>
          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht3w | hw
          · exact Or.inl ht3w
          · right
            cases hwf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hwf] at hw
            | some pw =>
              simp only [hwf, Bool.and_eq_true] at hw ⊢
              exact ⟨hw.1, witness_fused_check_mono_w4 (hle (off + 2)) hw.2⟩

private theorem checkLadderRoundsN3DeepHkz3_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3DeepHkz3Entry}
    {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepN3}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundN3},
      checkQuarticLadderRoundsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsN3DeepHkz3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => checkStageStepsN3DeepHkz3_mono hle h
  | bPrior, rd :: rest, h => by
    unfold checkQuarticLadderRoundsN3DeepHkz3 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkStageStepsN3DeepHkz3_mono hle h.1, checkLadderRoundsN3DeepHkz3_mono hle h.2⟩

private theorem checkCellChainN3DeepHkz3_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepHkz3Entry}
    {c : QuarticCellChainN3Cert}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkQuarticCellChainN3DeepHkz3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList
      (some (N1, facs1)) hwTable rppTable c = true) :
    checkQuarticCellChainN3DeepHkz3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList
      (some (N2, facs2)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainN3DeepHkz3 at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkLadderRoundsN3DeepHkz3_mono hle h.2⟩

private theorem checkWIntervalChainN3DeepHkz3_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {iv : WIntervalChainN3DeepHkz3}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList
      (some (N1, facs1)) iv = true) :
    checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList
      (some (N2, facs2)) iv = true := by
  unfold checkWIntervalChainN3DeepHkz3 at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun c hc => checkCellChainN3DeepHkz3_mono hle (h.1.2 c hc)⟩,
    checkCellChainN3DeepHkz3_mono hle h.2⟩

private theorem checkWTailLayersN3DeepHkz3_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {layers : List WTailLayerN3DeepHkz3},
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx geList layers = true →
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx geList layers = true
  | _, _, [], h => h
  | tailLeCtx, geList, layer :: rest, h => by
    unfold checkWTailLayersN3DeepHkz3 at h ⊢
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => checkWIntervalChainN3DeepHkz3_mono hle (h.2 iv hiv)⟩
    · simp only [hs0, ite_false] at h ⊢
      cases hcl : layer.closeTailLe
      · simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3DeepHkz3_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3DeepHkz3_mono hle h.2⟩
      · simp only [hcl, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3DeepHkz3_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3DeepHkz3_mono hle h.2⟩

theorem n3DeepHkz3Shard_check_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_round : ℚ} {sh : N3DeepHkz3Shard}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : sh.check n r_hi cap bPrior B_scen B_round (some (N1, facs1)) = true) :
    sh.check n r_hi cap bPrior B_scen B_round (some (N2, facs2)) = true := by
  unfold N3DeepHkz3Shard.check checkWRegionN3DeepHkz3 at h ⊢
  simp only [List.all_eq_true] at h ⊢
  exact fun reg hreg => checkWTailLayersN3DeepHkz3_mono hle (h reg hreg)

theorem n3DeepHkz3ShardedLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {B_final : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : Option ℚ} {rounds : List N3DeepHkz3ShardedRound},
      N3DeepHkz3ShardedLadderValid n cap (some (N1, facs1)) B_final bPrior rounds →
      N3DeepHkz3ShardedLadderValid n cap (some (N2, facs2)) B_final bPrior rounds
  | none, [], h => h
  | some _, [], h => h
  | bPrior, rd :: rest, h => by
    cases bPrior <;> (
      unfold N3DeepHkz3ShardedLadderValid at h ⊢
      rcases h with ⟨⟨hr1, hrle, hB, hcov, hsh⟩, hrest⟩
      exact ⟨⟨hr1, hrle, hB, hcov, fun sh hm => n3DeepHkz3Shard_check_mono_pdd hle (hsh sh hm)⟩,
        n3DeepHkz3ShardedLadderValid_mono_pdd hle hrest⟩)

/-! ## §4  Master Wave N3-W2 Soundness Proof -/

private theorem hgs_restrict_w4 {n j m : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hm_le : m ≤ n - 1) (k : Fin j) :
    wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
      Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  have hk := hgs ⟨k.1, by omega⟩
  refine Submodule.span_mono ?_ hk
  rintro x ⟨i, hi, rfl⟩
  have hik : i.1 < k.1 := hi
  exact ⟨⟨i.1, by omega⟩, Fin.lt_def.mpr hik, rfl⟩

private theorem sum_Iic_eq_sum_prefix_w4 {m : ℕ} (tSeq : Fin m → ℝ) (jIdx : Fin m) :
    ∑ i ∈ Finset.Iic jIdx, tSeq i = ∑ i : Fin (jIdx.1 + 1), tSeq ⟨i.1, by omega⟩ := by
  refine Finset.sum_bij (fun i _ => ⟨i.1, by have := Finset.mem_Iic.mp (by assumption : i ∈ Finset.Iic jIdx); omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; refine ⟨⟨b.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), Fin.ext rfl⟩

private theorem gcd_le_subsetDmaxN3_w4 {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < (subsetDmaxTableN2 n).length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ (subsetDmaxTableN2 n).getD e 1 := by
  by_cases h17 : n = 17
  · subst h17; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_17_ok
  by_cases h18 : n = 18
  · subst h18; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_18_ok
  by_cases h19 : n = 19
  · subst h19; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_19_ok
  by_cases h20 : n = 20
  · subst h20; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_20_ok
  have htab : subsetDmaxTableN2 n = subsetDmaxTable n := by
    unfold subsetDmaxTableN2; split <;> first | omega | rfl
  rw [htab]; exact gcd_le_subsetDmax_n hn11 hn20 hprev hv hprim hce

private theorem lamHi_le_of_prod_lb_w4 {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (_hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h; exact h
  rw [div_le_iff₀ hprod_pos]
  have h1 : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    have h2 : (dCell : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m :=
      (le_div_iff₀ hS_pos).mpr hlamR
    linarith [show (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) =
      (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m by ring]
  have hlam_nn : (0 : ℝ) ≤ (lamHi : ℝ) := by
    have h0 : (0 : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := le_trans (by positivity) hlamR
    exact nonneg_of_mul_nonneg_left h0 hp_posR
  exact h1.trans (mul_le_mul_of_nonneg_left hprod_lb hlam_nn)

private theorem hgauss_restrict_w4 {n m j : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hm : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  obtain ⟨r_i, μ, hmem, hμ, hgl⟩ := hgauss ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩ (by dsimp; omega)
  refine ⟨r_i, μ, ?_, hμ, hgl⟩
  have heq : (fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩} =
      (fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i} := by
    ext x; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_trans hl i.isLt⟩, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_of_lt_of_le l.isLt hjm⟩, hl, rfl⟩
  rwa [heq] at hmem

set_option maxHeartbeats 1600000 in
private theorem cell_chain_contradiction_n3DeepHkz3 {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun c : Fin r => fun i : Fin n => (h c i : ℝ)))
    (hh_v : ∀ c : Fin r, ∑ i : Fin n, h c i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepHkz3Entry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3DeepHkz3Entry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert}
    (hr_eq : c.r = r)
    (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (c₀ : Fin r) (l : Fin m), ∑ i : Fin n, h c₀ i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hcell_ok : checkQuarticCellChainN3DeepHkz3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  have hm_eq : n - 1 - c.r = m := by omega
  unfold checkQuarticCellChainN3DeepHkz3 at hcell_ok
  rw [hm_eq] at hcell_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hcell_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcell_ok
    rcases hcell_ok with ⟨⟨⟨⟨_, _, hm0, _, hwr, hinit_r, hinit_m, hX_posQ, hXH_ge⟩, hinit_ok⟩, hinit_Fs⟩, hrounds_ok⟩
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos _
    obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
      exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
    let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
    let tBound : Fin m → ℝ := fun jIdx =>
      match c.mode with
      | .vor2D => dpVorPrefix tSeq jIdx
      | .hkz3 => ∑ l ∈ Finset.Iic jIdx, tSeq l
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := Rat.cast_pos.mpr hX_posQ
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have h2 : 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hXH_ge; push_cast at h'; exact h'
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2DN3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_Fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_w4 (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_w4 (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_w4 (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_w4 (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3DeepHkz3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcok hcsat hsteps
        unfold checkQuarticStageStepsN3DeepHkz3 at hsteps
        have hle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hsteps
        have hlt := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcsat
        have h1 : (curr.B_stage : ℝ) ≤ (B_end : ℝ) := Rat.cast_le.mpr hle
        have h2 : (B_end : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr hBend
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3DeepHkz3 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3DeepHkz3 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hall_j⟩
        have hB_curr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hB_curr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l := hrow_prod_lb curr.row curr.B_stage hcm hcok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hj_branch := hall_j jIdx.1 jIdx.isLt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_branch
          rcases hj_branch with hle | hadv_branch
          · exact (Rat.cast_le.mpr hle).trans (hcurr_sat jIdx)
          · by_contra hlt_tb; push Not at hlt_tb
            cases hfind_adv : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind_adv] at hadv_branch
            | some adv =>
              simp only [hfind_adv, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              unfold checkQuarticLevelAdvanceN3DeepHkz3 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j_eq, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                set j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := Nat.succ_pos _
                have hjm : j ≤ m := jIdx.isLt
                have hjn2 : j ≤ n - 2 := by omega
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                have hrpp_j_eq : rpp.j = j := by omega
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 => simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (hgauss_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega)) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                -- Dispatch on `rpp : QuarticRppN3DeepHkz3Entry`!
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | deep ed =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases hed : ed with
                    | n3 e3 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      cases he3 : e3 with
                      | ign e0 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                        simp only [QuarticRppN3DeepHkz3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                          QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                        have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                        have hRR : R ≤ (e0.r_rad : ℝ) := by
                          have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                            have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                          nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                        obtain ⟨C, h1, h2, h3, _, h5, hnot_pt, hnot_ed⟩ :=
                          rpp_entry_closure_boost_uncond e0 hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                        have hnot_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                            ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                          intro qC hqC
                          refine hnot_pt qC (fun i hi => ?_)
                          have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                            have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                              unfold classWeightShareQuartic
                              exact div_nonneg (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                                (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                            linarith
                          nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                        exact ⟨C, h1, h2, h3, h5, R, hR0,
                          by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                            QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                          hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                      | n2 e2 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        cases he2 : e2 with
                        | ign e0 =>
                          rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                          simp only [QuarticRppN3DeepHkz3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                            QuarticRppN3Entry.checkFjBound, QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                          have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                          have hRR : R ≤ (e0.r_rad : ℝ) := by
                            have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                              have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                            nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                          exact ⟨C, h1, h2, h3, h4, R, hR0,
                            by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                              QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                            hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                        | aniso _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; dsimp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                            QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj]
                          exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                        | anisoFull _ _ _ _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                          have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                            have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                              rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                            linarith
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                              QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                      | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        simp only [QuarticRppN3DeepHkz3Entry.j, QuarticRppN3DeepEntry.j, QuarticRppN3Entry.j] at hrpp_j_eq
                        subst hrpp_j_eq
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                            QuarticRppN3Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, hnot,
                          fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn,
                            QuarticRppN3Entry.isIgn] at h⟩
                        simp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                          QuarticRppN3Entry.effT3wFj]
                        exact (Real.sq_sqrt (by linarith)).le
                    | anisoN3Deep j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      simp only [QuarticRppN3DeepHkz3Entry.j, QuarticRppN3DeepEntry.j] at hrpp_j_eq
                      subst hrpp_j_eq
                      simp only [Bool.or_eq_true] at hmodeOk
                      rcases hmodeOk with hmode_hkz_b | hpure_ok
                      · have hmode_hkz : c.mode = .hkz3 := by simpa using hmode_hkz_b
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, hnot,
                          fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn] at h⟩
                        simp only [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj]
                        exact (Real.sq_sqrt (by linarith)).le
                      · have hFj_4r : step.next.row.Fs.getD jIdx.1 0 ≤ 4 * r0 ^ 2 := by
                          unfold QuarticRppN3DeepHkz3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact hFj_ok.1.1.1.1.1.1.2
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_pureIso_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hR_sq_Fj hFj_4r
                          hW_lo hW_hi hge hround hrpp_ok hpure_ok
                        have hR_le_eff : R ^ 2 ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4 := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        exact ⟨C, h1, h2, h3, h4, R, hR0,
                          by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj] using hR_le_eff,
                          hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn, QuarticRppN3DeepEntry.isIgn] at h⟩
                  | anisoN3DeepHkz3 j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    simp only [QuarticRppN3DeepHkz3Entry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    simp only [Bool.or_eq_true] at hmodeOk
                    rcases hmodeOk with hmode_hkz_b | hpure_ok
                    · have hmode_hkz : c.mode = .hkz3 := by simpa using hmode_hkz_b
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3DeepHkz3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_w4 hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        unfold QuarticRppN3DeepHkz3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn] at h⟩
                      simp only [QuarticRppN3DeepHkz3Entry.effT3wFj]
                      exact (Real.sq_sqrt (by linarith)).le
                    · have hFj_4r : step.next.row.Fs.getD jIdx.1 0 ≤ 4 * r0 ^ 2 := by
                        unfold QuarticRppN3DeepHkz3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact hFj_ok.1.1.1.1.1.1.2
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_pureIso_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hR_sq_Fj hFj_4r
                        hW_lo hW_hi hge hround hrpp_ok hpure_ok
                      have hR_le_eff : R ^ 2 ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4 := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      exact ⟨C, h1, h2, h3, h4, R, hR0,
                        by simpa [QuarticRppN3DeepHkz3Entry.effT3wFj] using hR_le_eff,
                        hnot, fun h => by simp [QuarticRppN3DeepHkz3Entry.isIgn] at h⟩
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC, hC_boost⟩
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_w4 tSeq jIdx
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)))
                    (t3w_fj_closed_of_check hReff0 hReff_sq ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find, Bool.and_eq_true] at hs2_branch
                    rcases hs2_branch with ⟨⟨hboostOk, hrhoOk⟩, hs2_branch⟩
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l := Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | n2 w2 =>
                      rw [hw_c] at hrhoOk hs2_branch
                      cases hw2 : w2 with
                      | ign w0 =>
                        rw [hw2] at hrhoOk hs2_branch
                        cases hw0 : w0 with
                        | dmax M_th2 row =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                          have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_dmax
                          have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                            bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                            hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
                        | pdd M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check,
                              hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                            rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                            have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                            rw [hr_eq, hj_eq_adv] at hrow_pdd
                            exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                              Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                              h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                              (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                        | rhoT3wDmax M_th2 =>
                          rw [hw0] at hrhoOk hs2_branch
                          simp only [decide_eq_true_eq] at hrhoOk
                          have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                            hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                          rw [hj_eq_adv] at hrho_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2RhoT3wEtaQ at hrho_ok; exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
                          have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hReff0 hReff_sq_Fj hW_hi hd_le
                            (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
                        | rhoT3wPdd M_th2 row =>
                          rw [hw0] at hrhoOk hs2_branch
                          simp only [decide_eq_true_eq] at hrhoOk
                          have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                            hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                              QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                            rw [hj_eq_adv] at hs2_branch
                            have hMth_pos : 0 < M_th2 := by
                              unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hs2_branch
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                            exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                              facs hfacs_pdd hdvd_pdd C rfl hReff0 hReff_sq_Fj hW_hi
                              (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hs2_branch
                        | pddLadder M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs2_branch
                            rcases hs2_branch with ⟨⟨⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, ⟨_, _⟩⟩, htop_ok⟩, hbuckets⟩
                            rw [hr_eq, hj_eq_adv] at hbuckets
                            have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                              fun b hb => lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
                            by_cases hge_g : row.gTop ≤ C.gcd v
                            · cases htp : row.topPdd with
                              | none =>
                                rw [htp] at htop_ok
                                rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, _, _, he_lt, hgTop_eq⟩
                                have hdle := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                                  (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                                omega
                              | some tc =>
                                rcases tc with ⟨mT, kT, cT, dT⟩
                                rw [htp] at htop_ok
                                have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                  facs hfacs_pdd hdvd_pdd C rfl hge_g htop_ok
                                linarith
                            · have hd_pos : 1 ≤ C.gcd v := by
                                rcases hC_ne with ⟨i₀, hi₀⟩
                                exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
                              rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbuckets with
                                ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
                              have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
                                by_cases h1 : b.dLo ≤ 1
                                · simp only [h1, ↓reduceIte] at hpdd_ok
                                  exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hBlb
                                · simp only [h1, ↓reduceIte] at hpdd_ok
                                  exact (pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                    facs hfacs_pdd hdvd_pdd C rfl hdlo_le hpdd_ok).le
                              let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
                              exact stage2_lagrange_dmax_eta_closed (row := drow) (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
                                h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi hdhi_ge (hshare_fn M_th2 hMth_pos)
                                (hlam_all b hb_mem) hb_lb hdrow_ok
                        | wComplDmax M_th2 =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hwc_ok⟩
                          rw [hj_eq_adv] at hwc_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2WComplEtaQ at hwc_ok; exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
                          have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                            (hshare_fn M_th2 hMth_pos) hwc_ok
                        | wComplPdd M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                              QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                            rw [hj_eq_adv] at hs2_branch
                            have hMth_pos : 0 < M_th2 := by
                              unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hs2_branch
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                            exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                              facs hfacs_pdd hdvd_pdd C rfl hW_lo (hshare_fn M_th2 hMth_pos) hB0_log hs2_branch
                        | coloopComplement =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨hC_eq, hsj⟩
                          rw [hj_eq_adv] at hC_eq hsj
                          have hge_c := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_props.2.1 C hC_eq hC_rk
                          omega
                      | tailGeDmax M_th2 s_t W_cut =>
                        rw [hw2] at hs2_branch
                        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hn11, hn20, he_lt, hmem_ge⟩, hcut_ok⟩
                        rw [hj_eq_adv] at hcut_ok
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2TailGeDmaxEtaQ at hcut_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.1.1
                        have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_tailGe_dmax_eta_closed hv.1 k₀ hmax C rfl (hge _ hmem_ge).2.2.2 hW_hi
                          hd_le (hshare_fn M_th2 hMth_pos) hcut_ok
                      | tailGePdd M_th2 s_t W_cut row =>
                        rw [hw2] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨hmem_ge, hcut_ok⟩
                          rw [hj_eq_adv] at hcut_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2TailGePddRowEtaQ checkStage2TailGeDmaxEtaQ at hcut_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.2.1.1
                          exact stage2_tailGe_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd
                            C rfl (hge _ hmem_ge).2.2.2 hW_hi (hshare_fn M_th2 hMth_pos) hB0_log hcut_ok
                      | tailLeLagrangeDmax M_th2 row =>
                        rw [hw2] at hs2_branch
                        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                        have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                        have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_lagrange_tailLe_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                          bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                          hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
                      | tailLeLagrangePdd M_th2 row =>
                        rw [hw2] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
                          have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                          exact stage2_lagrange_tailLe_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                            Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                            h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                            (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok
                    | t3wBoostUncond cuts =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      exact t3wBoost_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hs2_branch
                    | t3wBoostSharp cutsA cutsB =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      exact t3wBoostSharp_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hs2_branch
                    | rhoT3wBoostSharpDmax M_th2 cutsA cutsB =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                      rw [hj_eq_adv] at hrho_ok
                      have hM_pos : 0 < M_th2 := by
                        unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
                      have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hd_le
                        (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
                    | rhoT3wBoostSharpPdd M_th2 cutsA cutsB row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        simp only [hpdd_eq] at hs2_branch
                        unfold checkRhoT3wBoostSharpPddRowEtaQ at hs2_branch
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hGp2, hpdd_cert⟩, hrho_ok⟩
                        rw [hj_eq_adv] at hrho_ok
                        have hM_pos : 0 < M_th2 := by
                          unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        by_cases hge_g : row.Gp ≤ C.gcd v
                        · have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hge_g hpdd_cert
                          linarith
                        · exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi (by omega)
                            (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
                    | branchCoupledDmax M_th2 row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨⟨hM_pos, hn11, hn20, _, _, he_lt, hp_pos⟩, hlam_both⟩, hbr_ok⟩
                      rw [hr_eq, hj_eq_adv] at hbr_ok
                      unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
                      simp only [Bool.and_eq_true] at hlam_both
                      have hlam_a : ∀ lagB cert lamHi uCert, row.branchA = .lagMemC lagB cert lamHi uCert →
                          D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                        intro lagB cert lamHi uCert heq
                        have hq := hlam_both.1; rw [heq] at hq
                        exact lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hlam_b : ∀ lagB cert lamHi uCert, row.lagNotC = some (lagB, cert, lamHi, uCert) →
                          D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                        intro lagB cert lamHi uCert heq
                        have hq := hlam_both.2; rw [heq] at hq
                        exact lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_branch_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
                        hd_le (hshare_fn M_th2 hM_pos) hlam_a hlam_b hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
                    | branchCoupledPdd M_th2 row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨⟨hM_pos, hp_pos⟩, hlam_both⟩, hbr_ok⟩
                        rw [hr_eq, hj_eq_adv] at hbr_ok
                        unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
                        simp only [Bool.and_eq_true] at hlam_both
                        have hlam_a : ∀ lagB cert lamHi uCert, row.core.branchA = .lagMemC lagB cert lamHi uCert →
                            D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                          intro lagB cert lamHi uCert heq
                          have hq := hlam_both.1; rw [heq] at hq
                          exact lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        have hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
                            D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                          intro lagB cert lamHi uCert heq
                          have hq := hlam_both.2; rw [heq] at hq
                          exact lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        exact stage2_branch_coupled_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
                          (hshare_fn M_th2 hM_pos) hlam_a hlam_b hB0_log hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
                    | tailLeLagrangeCoupledDmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessFused.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                      have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                      have hd_le := gcd_le_subsetDmaxN3_w4 hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_lagrange_tailLe_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
                    | tailLeLagrangeCoupledPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessFused.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessFused.check, hpdd_eq,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
                        have hlam_le := lamHi_le_of_prod_lb_w4 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                        exact stage2_lagrange_tailLe_coupled_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                          (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN3) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN3DeepHkz3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbCur hok
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbCur hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hok
      | cons rd rest ih =>
        intro bPriorCur hbCur hok
        unfold checkQuarticLadderRoundsN3DeepHkz3 at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge_mid; push Not at hge_mid
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbCur hge_mid
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hmin_lt : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbCur hlt_mid
        exact ih (min bPriorCur rd.B_mid) hmin_lt hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

private theorem interval_contradiction_n3DeepHkz3 {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {iv : WIntervalChainN3DeepHkz3}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3DeepHkz3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3DeepHkz3 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3DeepHkz3 at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_n3DeepHkz3 hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe hge hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_n3DeepHkz3 hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3DeepHkz3 {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerN3DeepHkz3) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3DeepHkz3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3DeepHkz3] at hchk
  | layer :: rest, tailLeCtx, geList, hsn_opt, htailLe, hge, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have heff_hi : ∀ ctx, tailLeBoundValid n ctx → TailLeValid u k₀ ctx →
        totalWQuartic u ≤ ((effRegHi regHi ctx : ℚ) : ℝ) := fun ctx hsn htl => by
      cases ctx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn htl)
    unfold checkWTailLayersN3DeepHkz3 at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3DeepHkz3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe hge hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ite_false] at hchk
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          exact tailLayers_contradiction_n3DeepHkz3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepHkz3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb (tailLeCtx := some (layer.s_cut, layer.w_cut)) hle_c hge hpdd hI_lo hI_hi (hall iv hiv_mem)
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepHkz3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3DeepHkz3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- **Wave N3-W2 Sharded Round Soundness (`log_speedProd_lt_of_n3DeepHkz3_sharded_round`):** -/
theorem log_speedProd_lt_of_n3DeepHkz3_sharded_round {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3DeepHkz3ShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3DeepHkz3ShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcover, hshards⟩
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rcases List.mem_flatMap.mp hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold N3DeepHkz3Shard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3DeepHkz3 hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- **Wave N3-W2 Multi-Round Sharded Ladder Soundness (`log_speedProd_lt_of_n3DeepHkz3_sharded_ladder`):** -/
theorem log_speedProd_lt_of_n3DeepHkz3_sharded_ladder {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List N3DeepHkz3ShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3DeepHkz3ShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3DeepHkz3ShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3DeepHkz3_sharded_round hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3DeepHkz3_sharded_ladder hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

private theorem lonelyRunnerPosInt_N3DeepHkz3_core {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3DeepHkz3ShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3DeepHkz3_sharded_ladder hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Wave N3-W2 Top-Level Endpoint 1 (`lonelyRunnerPosInt_of_n3DeepHkz3_ladder_log_lb`):** -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_log_lb {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ)
    (hladder : N3DeepHkz3ShardedLadderValid n cap none B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_N3DeepHkz3_core hn hprev cap hcap rounds B_target none hladder
    (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Wave N3-W2 Top-Level Endpoint 2 (`lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert`):**
100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`), zero-`hcell`, zero-`hcone`
sharded Wave N3-W2 theorem accepting arbitrary `pc.D`, `facs`, `cap : HasCapSound n cap`,
`B_target`, and `rounds : List N3DeepHkz3ShardedRound` (unifying ALL `QCert3` rules PLUS
`checkRppN3Sjm3Aniso3SkipQ`, `checkRppN3Rank3CellQ`, `checkRppN3Rank3CellSharpQ`, and
`checkRppN2CellSharpQ`). -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_N3DeepHkz3_core hn hprev cap hcap rounds B_target
    (some (pc.primes.prod, facs)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩⟩

/-- **Wave N3-W2 Top-Level Endpoint 3 (`lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepHkz3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepHkz3ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert hn hprev cap hcap rounds B_target pc facs
    hprime hfacs hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end N3DeepHkz3ShardedLadder

/-! ## §6  Fast `decide +kernel` Unit Tests (Strict Tag-4 Win & Pure-Isotropic `Vor2D` Win) -/

section SmokeTestsN3DeepHkz3

/-- Unit test 1: Strict 3-step HKZ-3 constant & anisotropic lift wins over legacy `QuarticN2Kernel`
and `Rank3FlatShiftN3` constants (`L = 13`, `j = 6` `liftAniso1`, and `j = 4` `liftAniso2`). -/
theorem smoke_hkz3_n3_lifts_strict_improvement :
    hkz3TailConst 13 < hkz3TailConstN3 13 ∧
    hkz3AdjConst 13 < hkz3AdjConstN3 13 ∧
    hkz3AdjConstN3 13 < hkz3AdjConstN3Exact 13 ∧
    hkz3Adj3Const 13 < hkz3Adj3ConstN3 13 ∧
    liftAniso1Hkz3Q 6 (1 / 10000) (1 / 10) [1 / 5000, 1 / 4000, 1 / 3500, 1 / 3200, 1 / 3000] <
      liftAniso1Hkz3N3Q 6 (1 / 10000) (1 / 10) [1 / 5000, 1 / 4000, 1 / 3500, 1 / 3200, 1 / 3000] ∧
    liftAniso2Hkz3ExactQ 4 (1 / 10000) (1 / 10) [1 / 6000, 1 / 5000, 1 / 4500] <
      liftAniso2Hkz3N3ExactQ 4 (1 / 10000) (1 / 10) [1 / 6000, 1 / 5000, 1 / 4500] := by
  decide +kernel

/-- Unit test 2: Concrete `(j = 4, Fj = 6 / 25000, prevFs)` where tag `3` (`.deep (.anisoN3Deep ...)`)
returns `false` on `checkFjBound` while tag `4` (`.anisoN3DeepHkz3 ...`, identical payload!) passes
BOTH `check` AND `checkFjBound`! -/
theorem smoke_tag3_false_tag4_true :
    let isoRow : RppN3DeepColoopRow :=
      ⟨[⟨1 / 2, 2, 0⟩], [⟨1 / 4, 2, 0⟩], 20, [], 20, [], false⟩
    let c1 : RppN2CellQ := ⟨1 / 4, 2, 1, 1 / 10, 1 / 200, 1 / 50⟩
    let e3 : QuarticRppN3DeepHkz3Entry :=
      .deep (.anisoN3Deep 4 3 (1 / 100) (1 / 10000) 20 [] 20 [] false
        [isoRow, isoRow] none none (some ([.aniso1 c1], [.aniso1 c1])))
    let e4 : QuarticRppN3DeepHkz3Entry :=
      .anisoN3DeepHkz3 4 3 (1 / 100) (1 / 10000) 20 [] 20 [] false
        [isoRow, isoRow] none none (some ([.aniso1 c1], [.aniso1 c1]))
    let prevFs : List ℚ := [1 / 5000, 1 / 4000, 1 / 3500]
    let Fj : ℚ := 6 / 25000
    e3.check 19 (7 / 4) 2 [] = true ∧
    e4.check 19 (7 / 4) 2 [] = true ∧
    e3.checkFjBound Fj prevFs = false ∧
    e4.checkFjBound Fj prevFs = true := by
  decide +kernel

/-- Unit test 3: Concrete purely-isotropic `.anisoN3DeepHkz3` entry (`eIso.isPureIso 19 = true`)
and `m = 2` `CellRowHkz3` where `.hkz3` returns `false` while `.vor2D` (`vor2dCert16N3`) returns
`true` on BOTH `checkCellRowN3` AND `checkQuarticStageStepN3DeepHkz3`! Also confirms a
non-purely-isotropic `.anisoN3DeepHkz3` entry (`eAniso.isPureIso 19 = false`) is rejected under
`.vor2D`. -/
theorem smoke_pure_iso_vor2d_win :
    let eIso : QuarticRppN3DeepHkz3Entry :=
      .anisoN3DeepHkz3 2 0 (1 / 200) 0 20 [] 20 [] false [] none none none
    let eAniso : QuarticRppN3DeepHkz3Entry :=
      .anisoN3DeepHkz3 2 0 (1 / 200) 0 10 [] 20 [] false [] none none none
    let rowCurr : CellRowHkz3 :=
      ⟨16, 2, 1, 1 / 1000000000000, [1 / 20000, 1 / 10000], [5000, 10000], [5000, 24000000], 1, ⟨1, 1, 0⟩⟩
    let rowNext : CellRowHkz3 :=
      ⟨16, 2, 1, 1 / 1000000000000, [1 / 20000, 1 / 10000], [5000, 10000], [5000, 24800000], 1, ⟨1, 1, 0⟩⟩
    let step : QuarticStageStepN3 := ⟨⟨1, rowNext⟩, []⟩
    let advIso : QuarticLevelAdvanceN3 := ⟨1, 0, []⟩
    eIso.isPureIso 19 = true ∧
    eAniso.isPureIso 19 = false ∧
    eIso.check 19 (3 / 2) 2 [] = true ∧
    checkCellRowN3 .hkz3 19 1 rowNext = false ∧
    checkCellRowN3 .vor2D 19 1 rowNext = true ∧
    checkQuarticStageStepN3DeepHkz3 .hkz3 19 16 2 1 0 (1 / 1000000000000) (3 / 2) 2 1 1 none [] none
      [eIso] ⟨1, rowCurr⟩ step = false ∧
    checkQuarticStageStepN3DeepHkz3 .vor2D 19 16 2 1 0 (1 / 1000000000000) (3 / 2) 2 1 1 none [] none
      [eIso] ⟨1, rowCurr⟩ step = true ∧
    checkQuarticLevelAdvanceN3DeepHkz3 .vor2D 19 16 2 1 0 5000 (3 / 2) 2 (1 / 10000) 1 1
      [1 / 20000, 1 / 10000] none [] none [eIso] advIso = true ∧
    checkQuarticLevelAdvanceN3DeepHkz3 .vor2D 19 16 2 1 0 5000 (3 / 2) 2 (1 / 10000) 1 1
      [1 / 20000, 1 / 10000] none [] none [eAniso] advIso = false := by
  decide +kernel

end SmokeTestsN3DeepHkz3

end LonelyRunner.QuarticN3DeepHkz3LiftKernel
