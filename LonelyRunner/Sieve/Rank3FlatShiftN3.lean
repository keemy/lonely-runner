module

public import LonelyRunner.Sieve.QuarticN2Kernel

@[expose] public section

/-!
# Wave N3 Track #3: Rank-3 Submodular Flat Shift & Multi-Level Prefix Coupling (`Rank3FlatShiftN3`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `admit`,
`0` `native_decide`) module layered cleanly on top of `QuarticN2Kernel.lean`:

1. **§1 `Rank3SubmodularUniqueness`:**
   - `rank3_flat_sum_card_le_submodular` and `unique_rank3_flat_submodular`: for coloop-free core
     `F = (coloopSet V)ᶜ` of rank `r_F = j - s + 1 ≥ 6` (`j - s ≥ 5`), exact submodular uniqueness
     threshold `kUniqRank3Submod` for heavy rank-3 flats `H_* ⊆ F`.
   - `non_superset_rank3_flat_card_submodular`: sharp 3-case non-superset size caps
     (`H ∩ H_* = ∅`, `rk(H ∩ H_*) ≥ 1`, `rk(H ∩ H_*) ≥ 2`) plus unconditional `|H \ H_*| + k_* ≤ n - s`.
2. **§2 `Hkz3Aniso3Lift`:**
   - `sum_mul_le_exists_top3_dim3`: top-3 linear-combination bound for `d₁ = 3`.
   - `hkz3Adj3Const` (`c_adj3(3) = 1`, `c_adj3(L) = 1 + (1/4)(c_tail(L-2) - 1)`) and
     `hkz3_adj3_sum_ge`: `(hkz3Adj3Const L : ℝ) * (t 0 + t 1 + t 2) ≤ ∑ i, t i`.
   - `liftAniso3Hkz3ExactQ` and `lift_aniso3_hkz3_exact_sound`: exact 3-coordinate `(a < b < c)`
     anisotropic HKZ-3 lift (delivers `-3.4` to `-11.9` nats across `k = 18..21`).
3. **§3 `Rank3AnisoRppCheckers`:**
   - `checkRppN3Sjm2Aniso3SkipQ` + `rpp_sjm2_aniso3_skip_sound`: pure-rational checker and
     soundness for `s = j - 2`, `λ = 0`, `dim E₁(F, 0) ≤ 3` (the dominant N3 nat win).
   - `checkRppN3Sjm3Aniso3SkipQ` + `checkRppN3Rank3CellQ`: pure-rational checkers for
     `s = j - 3` (`λ = 1`, `dim E₁ ≤ 3`) and heavy rank-3 flats `H_*` (`λ = 1` → `d₁ = 2`,
     `λ ∈ [0, 1)` → `d₁ = 3`).
4. **§4 `MultiLevelPrefixCoupling`:**
   - `babai_prefix_proj_bound`: exact Cauchy–Schwarz prefix projection bound
     `4 ‖P_{E₁}(∑_{i < m} c_i g_i)‖² ≤ (∑_{i < m} p_i) * (∑_{i < m} ‖g_i‖²)` for `|c_i| ≤ 1/2`.
   - `checkLiftCoupledD1Hkz3Q` + `lift_coupled_d1_hkz3_sound`: generalizes
     `lift_j2_hkz3_coupled_sound` to arbitrary `j ≥ 2` (`j = 2, 3, 4, ...`) for `d₁ = 1`.
   - `checkLiftJ3D2CoupledQ` + `lift_j3_d2_hkz3_coupled_sound`: exact coupled `j = 3, d₁ = 2`
     anisotropic lift coupling `p_0` to `t_0`.
-/

namespace LonelyRunner.Rank3FlatShiftN3

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.TorusRpp
open LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel

/-! ## §1  Rank-3 Submodular Flat Uniqueness & Non-Superset Caps -/

section Rank3SubmodularUniqueness

variable {n : ℕ}

/-- Submodular uniqueness threshold for rank-3 flats in a coloop-free core `F` with `j - s ≥ 5`
(`r_F = j - s + 1 ≥ 6`), given an upper bound `k2Max` on the size of rank-2 flats in `F`. -/
def kUniqRank3Submod (n j k2Max : ℕ) : ℕ :=
  max ((n - j + 5) / 2 + 1) ((n - j + 2 + k2Max) / 2 + 1)

/-- Sharper uniqueness threshold when `j - s ≥ 6` (`r_F ≥ 7`). -/
def kUniqRank3SubmodDeep (n j k2Max : ℕ) : ℕ :=
  max ((n - j + 4) / 2 + 1) ((n - j + 2 + k2Max) / 2 + 1)

/-- Non-superset size cap for `H ∩ H_* = ∅` (`rk(H_*) = 3`, `|H_*| ≥ kStar`, `rk(H) = rho`). -/
def maxNonSupCardRank3 (n j s kStar rho : ℕ) : ℕ :=
  if rho + 3 ≤ j - s then n + rho + 1 - j - kStar else n - s - kStar

/-- Non-superset sdiff cap for `rk(H ∩ H_*) ≥ 1` (`|H \ H_*| ≤ ...`). -/
def maxNonSupSdiff1Rank3 (n j s kStar rho : ℕ) : ℕ :=
  if rho + 2 ≤ j - s then n + rho - j - kStar else n - s - kStar

/-- Non-superset sdiff cap for `rk(H ∩ H_*) ≥ 2` (`|H \ H_*| ≤ ...`). -/
def maxNonSupSdiff2Rank3 (n j s kStar rho : ℕ) : ℕ :=
  if rho + 1 ≤ j - s then n + rho - j - 1 - kStar else n - s - kStar

/-- **Rank-3 Submodular Flat Sum Bound (`rank3_flat_sum_card_le_submodular`):**
In the coloop-free core `F = (coloopSet V)ᶜ` of a loop-free subspace `V` (`finrank ℝ V = j + 1`,
`v ∈ V` strictly positive) with `j - s ≥ 5` (`r_F ≥ 6`), any two rank-3 flats `H₁, H₂ ⊆ F` with
`matroidRank V (H₁ ∩ H₂) ≤ 2`, `(matroidRank V (H₁ ∩ H₂) = 1 → (H₁ ∩ H₂).card ≤ 1)`, and
`(matroidRank V (H₁ ∩ H₂) = 2 → (H₁ ∩ H₂).card ≤ k2Max)` satisfy:
1. `H₁.card + H₂.card ≤ max (n - j + 5) (n - j + 2 + k2Max)` (for `j - s ≥ 5`), and
2. `H₁.card + H₂.card ≤ max (n - j + 4) (n - j + 2 + k2Max)` (when `j - s ≥ 6`). -/
theorem rank3_flat_sum_card_le_submodular {j k2Max : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    (hj_s : 5 ≤ j - (coloopSet V).card)
    {H₁ H₂ : Finset (Fin n)}
    (hH₁F : H₁ ⊆ (coloopSet V)ᶜ) (hH₂F : H₂ ⊆ (coloopSet V)ᶜ)
    (hH₁_rk : matroidRank V H₁ = 3) (hH₂_rk : matroidRank V H₂ = 3)
    (hinter_rk : matroidRank V (H₁ ∩ H₂) ≤ 2)
    (hno_par : matroidRank V (H₁ ∩ H₂) = 1 → (H₁ ∩ H₂).card ≤ 1)
    (hk2 : matroidRank V (H₁ ∩ H₂) = 2 → (H₁ ∩ H₂).card ≤ k2Max) :
    H₁.card + H₂.card ≤ max (n - j + 5) (n - j + 2 + k2Max) ∧
    (6 ≤ j - (coloopSet V).card →
      H₁.card + H₂.card ≤ max (n - j + 4) (n - j + 2 + k2Max)) := by
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : S.card + matroidRank V F = j + 1 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hF_card : F.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hU_sub : H₁ ∪ H₂ ⊆ F := Finset.union_subset hH₁F hH₂F
  have hU_le_F : (H₁ ∪ H₂).card ≤ F.card := Finset.card_le_card hU_sub
  have hsm := submodular_subspace_rank V H₁ H₂
  have hie := Finset.card_union_add_card_inter H₁ H₂
  have hj_le_n : j + 1 ≤ n := by
    have hle := Submodule.finrank_le V
    rw [hV_dim, Module.finrank_pi, Fintype.card_fin] at hle
    exact hle
  by_cases hemp : (H₁ ∩ H₂).card = 0
  · constructor
    · by_cases h6 : 6 ≤ j - S.card
      · have hU_rk_lt : matroidRank V (H₁ ∪ H₂) < matroidRank V F := by omega
        have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
        omega
      · omega
    · intro h6
      have hU_rk_lt : matroidRank V (H₁ ∪ H₂) < matroidRank V F := by omega
      have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
      omega
  · have hne : (H₁ ∩ H₂).Nonempty := Finset.card_pos.mp (by omega)
    have hrk_i_ge1 : 1 ≤ matroidRank V (H₁ ∩ H₂) := one_le_matroidRank_of_pos_real hv hvV hne
    have hU_rk_lt : matroidRank V (H₁ ∪ H₂) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    by_cases hrk1 : matroidRank V (H₁ ∩ H₂) = 1
    · have hcard1 := hno_par hrk1
      constructor <;> [omega; (intro _; omega)]
    · have hrk2 : matroidRank V (H₁ ∩ H₂) = 2 := by omega
      have hcard2 := hk2 hrk2
      constructor <;> [omega; (intro _; omega)]

/-- **Rank-3 Submodular Flat Uniqueness (`unique_rank3_flat_submodular`):**
Any two closed rank-3 flats `H₁, H₂ ⊆ F` of size `≥ kUniqRank3Submod n j k2Max` must be equal! -/
theorem unique_rank3_flat_submodular {j k2Max : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    (hj_s : 5 ≤ j - (coloopSet V).card)
    {H₁ H₂ : Finset (Fin n)}
    (hH₁F : H₁ ⊆ (coloopSet V)ᶜ) (hH₂F : H₂ ⊆ (coloopSet V)ᶜ)
    (hH₁_rk : matroidRank V H₁ = 3) (hH₂_rk : matroidRank V H₂ = 3)
    (hH₁_big : kUniqRank3Submod n j k2Max ≤ H₁.card)
    (hH₂_big : kUniqRank3Submod n j k2Max ≤ H₂.card)
    (hinter_of_ne : H₁ ≠ H₂ → matroidRank V (H₁ ∩ H₂) ≤ 2)
    (hno_par : matroidRank V (H₁ ∩ H₂) = 1 → (H₁ ∩ H₂).card ≤ 1)
    (hk2 : matroidRank V (H₁ ∩ H₂) = 2 → (H₁ ∩ H₂).card ≤ k2Max) :
    H₁ = H₂ := by
  by_contra hne
  have hsum := (rank3_flat_sum_card_le_submodular V hV_dim hv hvV hj_s hH₁F hH₂F hH₁_rk hH₂_rk
    (hinter_of_ne hne) hno_par hk2).1
  unfold kUniqRank3Submod at hH₁_big hH₂_big
  omega

/-- **Non-Superset Rank-3 Flat Cardinality Bounds (`non_superset_rank3_flat_card_submodular`):**
Let `Hstar ⊆ F = (coloopSet V)ᶜ` be a rank-3 flat with `kStar ≤ Hstar.card`, and `H ⊆ F` any
rank-`rho` subset:
1. If `H ∩ Hstar = ∅` and `rho + s + 3 ≤ j`: `H.card + kStar ≤ n + rho + 1 - j`.
2. If `(H ∩ Hstar).Nonempty` (so `rk ≥ 1`) and `rho + s + 2 ≤ j`:
   `(H \ Hstar).card + kStar ≤ n + rho - j`.
3. If `2 ≤ matroidRank V (H ∩ Hstar)` and `rho + s + 1 ≤ j`:
   `(H \ Hstar).card + kStar + 1 ≤ n + rho - j`.
4. Unconditionally: `(H \ Hstar).card + kStar ≤ n - s`. -/
theorem non_superset_rank3_flat_card_submodular {j kStar rho : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {Hstar H : Finset (Fin n)}
    (hHF : Hstar ⊆ (coloopSet V)ᶜ) (hH2F : H ⊆ (coloopSet V)ᶜ)
    (hHstar_rk : matroidRank V Hstar = 3) (hHstar_card : kStar ≤ Hstar.card)
    (hH_rk : matroidRank V H = rho) :
    ((H ∩ Hstar).card = 0 → rho + (coloopSet V).card + 3 ≤ j →
      H.card + kStar ≤ n + rho + 1 - j) ∧
    ((H ∩ Hstar).Nonempty → rho + (coloopSet V).card + 2 ≤ j →
      (H \ Hstar).card + kStar ≤ n + rho - j) ∧
    (2 ≤ matroidRank V (H ∩ Hstar) → rho + (coloopSet V).card + 1 ≤ j →
      (H \ Hstar).card + kStar + 1 ≤ n + rho - j) ∧
    ((H \ Hstar).card + kStar ≤ n - (coloopSet V).card) := by
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : S.card + matroidRank V F = j + 1 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hU_sub : H ∪ Hstar ⊆ F := Finset.union_subset hH2F hHF
  have hsm := submodular_subspace_rank V H Hstar
  have hie := Finset.card_union_add_card_inter H Hstar
  have hsdiff_eq : (H \ Hstar).card + Hstar.card = (H ∪ Hstar).card := by
    have hunion : (H \ Hstar) ∪ Hstar = H ∪ Hstar := Finset.sdiff_union_self_eq_union
    rw [← hunion, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
  have hF_card : F.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hU_le_F : (H ∪ Hstar).card ≤ F.card := Finset.card_le_card hU_sub
  have hj_le_n : j + 1 ≤ n := by
    have hle := Submodule.finrank_le V
    rw [hV_dim, Module.finrank_pi, Fintype.card_fin] at hle
    exact hle
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro hemp hrho
    change rho + S.card + 3 ≤ j at hrho
    have hU_rk_lt : matroidRank V (H ∪ Hstar) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    omega
  · intro hne hrho
    change rho + S.card + 2 ≤ j at hrho
    have hrk_i : 1 ≤ matroidRank V (H ∩ Hstar) := one_le_matroidRank_of_pos_real hv hvV hne
    have hU_rk_lt : matroidRank V (H ∪ Hstar) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    omega
  · intro hrk2 hrho
    change rho + S.card + 1 ≤ j at hrho
    have hU_rk_lt : matroidRank V (H ∪ Hstar) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    omega

end Rank3SubmodularUniqueness

/-! ## §2  3D Anisotropic HKZ-3 Lift (`liftAniso3Hkz3ExactQ`) -/

section Hkz3Aniso3Lift

/-- **Top-3 Linear-Combination Bound (`sum_mul_le_exists_top3_dim3`):**
If `3 ≤ j`, `p_i ∈ [0, 1]`, `∑_i p_i ≤ 3`, and `0 ≤ t_i`, then
`∃ a b c : Fin j, a < b ∧ b < c ∧ ∑_i p_i * t_i ≤ t a + t b + t c`. -/
theorem sum_mul_le_exists_top3_dim3 {j : ℕ} (hj : 3 ≤ j) {p t : Fin j → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hpsum : ∑ i : Fin j, p i ≤ 3)
    (ht0 : ∀ i, 0 ≤ t i) :
    ∃ a b c : Fin j, a < b ∧ b < c ∧ ∑ i : Fin j, p i * t i ≤ t a + t b + t c := by
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ t
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h1_ne : (Finset.univ.erase i₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image (Finset.univ.erase i₁) t h1_ne
  have hne12 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_mem).1
  have h2_ne : ((Finset.univ.erase i₁).erase i₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi₂_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₃, hi₃_mem, hi₃_max⟩ :=
    Finset.exists_max_image ((Finset.univ.erase i₁).erase i₂) t h2_ne
  have hne32 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃_mem).1
  have hne31 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃_mem).2).1
  set S2 : Finset (Fin j) := (Finset.univ.erase i₁).erase i₂
  have hbound : ∑ i : Fin j, p i * t i ≤ t i₁ + t i₂ + t i₃ := by
    have hsp1 : ∑ i : Fin j, p i * t i = p i₁ * t i₁ + ∑ i ∈ Finset.univ.erase i₁, p i * t i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hsp2 : ∑ i ∈ Finset.univ.erase i₁, p i * t i = p i₂ * t i₂ + ∑ i ∈ S2, p i * t i := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂_mem]
    have hpsp1 : p i₁ + ∑ i ∈ Finset.univ.erase i₁, p i = ∑ i : Fin j, p i :=
      Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₁)
    have hpsp2 : p i₂ + ∑ i ∈ S2, p i = ∑ i ∈ Finset.univ.erase i₁, p i :=
      Finset.add_sum_erase (Finset.univ.erase i₁) p hi₂_mem
    have hrest : ∑ i ∈ S2, p i * t i ≤ (∑ i ∈ S2, p i) * t i₃ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hi₃_max i hi) (hp0 i)
    have ht21 : t i₂ ≤ t i₁ := hi₁_max i₂ (Finset.mem_univ i₂)
    have ht32 : t i₃ ≤ t i₂ := hi₂_max i₃ (Finset.mem_erase.mp hi₃_mem).2
    have ht31 : t i₃ ≤ t i₁ := ht32.trans ht21
    have hsum_er_le : ∑ i ∈ S2, p i ≤ 3 - p i₁ - p i₂ := by linarith
    have h1 : (∑ i ∈ S2, p i) * t i₃ ≤ (3 - p i₁ - p i₂) * t i₃ :=
      mul_le_mul_of_nonneg_right hsum_er_le (ht0 i₃)
    have h2 : (1 - p i₁) * t i₃ ≤ (1 - p i₁) * t i₁ :=
      mul_le_mul_of_nonneg_left ht31 (by linarith [hp1 i₁])
    have h3 : (1 - p i₂) * t i₃ ≤ (1 - p i₂) * t i₂ :=
      mul_le_mul_of_nonneg_left ht32 (by linarith [hp1 i₂])
    linarith
  -- Sort the three distinct indices `{i₁, i₂, i₃}` into `a < b < c`
  rcases lt_or_gt_of_ne hne12 with h21 | h12
  · rcases lt_or_gt_of_ne hne32 with h32 | h23
    · exact ⟨i₃, i₂, i₁, h32, h21, by linarith⟩
    · rcases lt_or_gt_of_ne hne31 with h31 | h13
      · exact ⟨i₂, i₃, i₁, h23, h31, by linarith⟩
      · exact ⟨i₂, i₁, i₃, h21, h13, by linarith⟩
  · rcases lt_or_gt_of_ne hne31 with h31 | h13
    · exact ⟨i₃, i₁, i₂, h31, h12, by linarith⟩
    · rcases lt_or_gt_of_ne hne32 with h32 | h23
      · exact ⟨i₁, i₃, i₂, h13, h32, by linarith⟩
      · exact ⟨i₁, i₂, i₃, h12, h23, hbound⟩

/-- Exact rational HKZ-3 adjacent-triple lower-bound constant `c_adj3(L)`:
`c_adj3(3) = 1`, `c_adj3(L) = 1 + (1 / 4) * (c_tail(L - 2) - 1)` for `L ≥ 4`. -/
def hkz3Adj3Const : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | L + 4 => 1 + (1 / 4) * (hkz3TailConst (L + 2) - 1)

theorem hkz3Adj3Const_ge_one : ∀ L : ℕ, 3 ≤ L → (1 : ℚ) ≤ hkz3Adj3Const L
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num [hkz3Adj3Const]
  | L + 4, _ => by
    have ht := hkz3TailConst_ge_one (L + 2) (by omega)
    unfold hkz3Adj3Const
    linarith

theorem hkz3Adj3Const_pos {L : ℕ} (hL : 3 ≤ L) : (0 : ℚ) < hkz3Adj3Const L :=
  lt_of_lt_of_le (by norm_num) (hkz3Adj3Const_ge_one L hL)

/-- **HKZ-3 Adjacent-Triple Sum Inequality (`hkz3_adj3_sum_ge`):**
For any HKZ-3 sequence `t : Fin L → ℝ` (`3 ≤ L`),
`(hkz3Adj3Const L : ℝ) * (t 0 + t 1 + t 2) ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_adj3_sum_ge {L : ℕ} (hL : 3 ≤ L) (t : Fin L → ℝ)
    (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3Adj3Const L : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩) ≤
      ∑ i : Fin L, t i := by
  match L with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 =>
    rw [Fin.sum_univ_three]
    norm_num [hkz3Adj3Const]
  | L' + 4 =>
    let t' : Fin (L' + 2) → ℝ := fun i => t ⟨i.1 + 2, by omega⟩
    have htail := hkz3_tail_sum_ge (L := L' + 2) (by omega) t'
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
    -- From `3 t_1 ≤ 4 t_2` and `t_0² ≤ 2 t_1 t_2`, we get `t_0 ≤ (5/3) t_2` and `t_0 + t_1 + t_2 ≤ 4 t_2`!
    have ht0_le : 3 * t ⟨0, by omega⟩ ≤ 5 * t ⟨2, by omega⟩ := by
      have hsq : (3 * t ⟨0, by omega⟩) ^ 2 ≤ (5 * t ⟨2, by omega⟩) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (3 * t ⟨0, by omega⟩ - 5 * t ⟨2, by omega⟩)]
    have htriple : t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩ ≤ 4 * t ⟨2, by omega⟩ := by
      linarith
    have hsum : ∑ i : Fin (L' + 4), t i =
        t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + ∑ i : Fin (L' + 2), t' i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail_eq : ∑ i : Fin (L' + 2), t i.succ.succ = ∑ i : Fin (L' + 2), t' i :=
        Finset.sum_congr rfl fun i _ => congrArg t (Fin.ext (by simp [Fin.succ]))
      have h0_eq : t 0 = t ⟨0, by omega⟩ := rfl
      have h1_eq : t (0 : Fin (L' + 3)).succ = t ⟨1, by omega⟩ := rfl
      rw [htail_eq, h0_eq, h1_eq]; ring
    have hc_ge1 : (1 : ℝ) ≤ (hkz3TailConst (L' + 2) : ℝ) := by
      exact_mod_cast hkz3TailConst_ge_one (L' + 2) (by omega)
    have ht'0 : t' ⟨0, by omega⟩ = t ⟨2, by omega⟩ := rfl
    rw [ht'0] at htail
    rw [hsum]
    change ((1 + (1 / 4 : ℚ) * (hkz3TailConst (L' + 2) - 1) : ℚ) : ℝ) *
      (t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩) ≤ _
    push_cast
    nlinarith

/-- Sub-block slice corollary of `hkz3_adj_sum_ge`: for any `a + 1 < b ≤ j`,
`(hkz3AdjConst (b - a) : ℝ) * (t a + t (a + 1)) ≤ ∑_{i ∈ [a, b)} t_i`. -/
theorem hkz3_subblock_adj_sum_ge {j a b : ℕ} (hab : a + 1 < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3AdjConst (b - a) : ℝ) * (t ⟨a, by omega⟩ + t ⟨a + 1, by omega⟩) ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_adj_sum_ge (L := b - a) (by omega) t'
    (fun i => hpos ⟨a + i.1, by omega⟩)
    (fun i hi => by
      have h1 := hkz ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx] using h1)
    (fun i hi => by
      have h1 := h3 ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + i.1 + 2, by omega⟩ : Fin j) = ⟨a + (i.1 + 2), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx1, hidx2] using h1)
  simpa [t'] using h

/-- Sub-block slice corollary of `hkz3_adj3_sum_ge`: for any `a + 2 < b ≤ j`,
`(hkz3Adj3Const (b - a) : ℝ) * (t a + t (a + 1) + t (a + 2)) ≤ ∑_{i ∈ [a, b)} t_i`. -/
theorem hkz3_subblock_adj3_sum_ge {j a b : ℕ} (hab : a + 2 < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3Adj3Const (b - a) : ℝ) * (t ⟨a, by omega⟩ + t ⟨a + 1, by omega⟩ + t ⟨a + 2, by omega⟩) ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_adj3_sum_ge (L := b - a) (by omega) t'
    (fun i => hpos ⟨a + i.1, by omega⟩)
    (fun i hi => by
      have h1 := hkz ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx] using h1)
    (fun i hi => by
      have h1 := h3 ⟨a + i.1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨a + i.1 + 1, by omega⟩ : Fin j) = ⟨a + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + i.1 + 2, by omega⟩ : Fin j) = ⟨a + (i.1 + 2), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [t', hidx1, hidx2] using h1)
  simpa [t'] using h

/-- Exact rational lower bound on `S_j` for a fixed triple `(a, b, c)` (`0 ≤ a < b < c < j`) in
`d₁ = 3` anisotropic Babai (`c3 ≤ α² S_j + (1 - α²) (t_a + t_b + t_c)`), handling all 4 adjacency
patterns sharply with prefix floors `prevFs`. -/
def liftAniso3TripleQ (j a b c : ℕ) (c3 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  let Fb := if b = 0 then 0 else prevFs.getD (b - 1) 0
  let Fc := if c = 0 then 0 else prevFs.getD (c - 1) 0
  if b = a + 1 ∧ c = b + 1 then
    let c3k := hkz3Adj3Const (j - a)
    (c3 + ((1 - alphaSq) / c3k) * Fa) / (alphaSq + (1 - alphaSq) / c3k)
  else if b = a + 1 then
    let cab := hkz3AdjConst (c - a)
    let cc := hkz3TailConst (j - c)
    if cc ≤ cab then
      (c3 + (1 - alphaSq) * (Fa / cab + Fc * (1 / cc - 1 / cab))) / (alphaSq + (1 - alphaSq) / cc)
    else
      (c3 + ((1 - alphaSq) / cab) * Fa) / (alphaSq + (1 - alphaSq) / cab)
  else if c = b + 1 then
    let ca := hkz3TailConst (b - a)
    let cbc := hkz3AdjConst (j - b)
    if cbc ≤ ca then
      (c3 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cbc - 1 / ca))) / (alphaSq + (1 - alphaSq) / cbc)
    else
      (c3 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)
  else
    let ca := hkz3TailConst (b - a)
    let cb := hkz3TailConst (c - b)
    let cc := hkz3TailConst (j - c)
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

/-- Exact `(a, b, c)` (`0 ≤ a < b < c < j`) minimum over all triples for `d₁ = 3` HKZ-3 lift. -/
def liftAniso3Hkz3ExactQ (j : ℕ) (c3 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  if j < 3 then 0
  else
    let triples := (List.range j).flatMap fun a =>
      (List.range (j - (a + 1))).flatMap fun off1 =>
        let b := a + 1 + off1
        (List.range (j - (b + 1))).map fun off2 => (a, b, b + 1 + off2)
    match triples with
    | [] => 0
    | t0 :: rest =>
      rest.foldl (fun acc tr => min acc (liftAniso3TripleQ j tr.1 tr.2.1 tr.2.2 c3 alphaSq prevFs))
        (liftAniso3TripleQ j t0.1 t0.2.1 t0.2.2 c3 alphaSq prevFs)

private theorem foldl_min_le_init_n3 {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem_n3 {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) {x : β} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (foldl_min_le_init_n3 f ys (min init (f x))).trans (min_le_right _ _)
    · exact ih (min init (f y)) hmem

private theorem liftAniso3Hkz3ExactQ_le_triple {j a b c : ℕ} (hj : 3 ≤ j)
    (hab : a < b) (hbc : b < c) (hcj : c < j)
    (c3 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso3Hkz3ExactQ j c3 alphaSq prevFs ≤ liftAniso3TripleQ j a b c c3 alphaSq prevFs := by
  have hlist_le : ∀ (f : ℕ × ℕ × ℕ → ℚ) (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ), p ∈ l →
      (match l with | [] => 0 | p0 :: rest => rest.foldl (fun acc q => min acc (f q)) (f p0)) ≤ f p := by
    intro f l p hp
    cases l with
    | nil => cases hp
    | cons p0 rest =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact foldl_min_le_init_n3 f rest (f p)
      · exact foldl_min_le_mem_n3 f rest (f p0) hrest
  unfold liftAniso3Hkz3ExactQ
  have hnotlt : ¬ j < 3 := by omega
  simp only [hnotlt, ↓reduceIte]
  refine hlist_le (fun tr => liftAniso3TripleQ j tr.1 tr.2.1 tr.2.2 c3 alphaSq prevFs) _ (a, b, c) ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b - (a + 1), List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨c - (b + 1), List.mem_range.mpr (by omega), ?_⟩
  refine Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))

private theorem fin_sum_split {j m : ℕ} (hm : m ≤ j) (t : Fin j → ℝ) :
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

private theorem fin_prefix_split {j a b : ℕ} (hab : a ≤ b) (hbj : b ≤ j) (t : Fin j → ℝ) :
    ∑ i : Fin b, t ⟨i.1, by omega⟩ =
      (∑ i : Fin a, t ⟨i.1, by omega⟩) + ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  have h := fin_sum_split (j := b) (m := a) hab (fun i => t ⟨i.1, by omega⟩)
  simpa using h

private theorem prefix_floor_le {j m : ℕ} (hm : m < j) {t : Fin j → ℝ}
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

/-- **Soundness of `liftAniso3Hkz3ExactQ` (`lift_aniso3_hkz3_exact_sound`):**
For any HKZ-3 sequence `t : Fin j → ℝ` (`3 ≤ j`), valid prefix floors `prevFs`, `0 < α² ≤ 1`,
and any triple `a < b < c` with `c3 ≤ α² S_j + (1 - α²) (t a + t b + t c)`, we have
`(liftAniso3Hkz3ExactQ j c3 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i`! -/
theorem lift_aniso3_hkz3_exact_sound {j : ℕ} (hj : 3 ≤ j)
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
    (liftAniso3Hkz3ExactQ j c3 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_tr := liftAniso3Hkz3ExactQ_le_triple hj hab hbc c.isLt c3 alphaSq prevFs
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
  have hFa : (FaQ : ℝ) ≤ Sa := by simpa [FaQ, apply_ite] using prefix_floor_le (t := t) a.isLt hprev
  have hFb : (FbQ : ℝ) ≤ Sb := by simpa [FbQ, apply_ite] using prefix_floor_le (t := t) b.isLt hprev
  have hFc : (FcQ : ℝ) ≤ Sc := by simpa [FcQ, apply_ite] using prefix_floor_le (t := t) c.isLt hprev
  have hSb_le_Sc : Sb ≤ Sc := by
    have hsp := fin_prefix_split (le_of_lt hbc) c.isLt.le t
    have hnn : 0 ≤ ∑ i : Fin (c.1 - b.1), t ⟨b.1 + i.1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ => (hpos _).le
    linarith
  have hSc_le_Sj : Sc ≤ Sj := by
    have hsp := fin_sum_split c.isLt.le t
    have hnn : 0 ≤ ∑ i : Fin (j - c.1), t ⟨c.1 + i.1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ => (hpos _).le
    linarith
  have hSb_le_Sj : Sb ≤ Sj := hSb_le_Sc.trans hSc_le_Sj
  unfold liftAniso3TripleQ
  dsimp only
  -- Split on the 4 adjacency cases explicitly
  by_cases h123 : b.1 = a.1 + 1 ∧ c.1 = b.1 + 1
  · simp only [h123, ↓reduceIte]
    rcases h123 with ⟨hba, hcb⟩
    set c3k : ℝ := (hkz3Adj3Const (j - a.1) : ℝ)
    have hc3_pos : 0 < c3k := Rat.cast_pos.mpr (hkz3Adj3Const_pos (L := j - a.1) (by omega))
    have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / c3k := by
      have : 0 ≤ (1 - (alphaSq : ℝ)) / c3k := div_nonneg (by linarith) hc3_pos.le; linarith
    have hsp := fin_sum_split a.isLt.le t
    have hadj3 := hkz3_subblock_adj3_sum_ge (a := a.1) (b := j) (by omega) le_rfl t hpos hkz h3
    have heq_t : t ⟨a.1, by omega⟩ + t ⟨a.1 + 1, by omega⟩ + t ⟨a.1 + 2, by omega⟩ =
        t a + t b + t c := by
      have hb_eq : (⟨a.1 + 1, by omega⟩ : Fin j) = b := Fin.ext hba.symm
      have hc_eq : (⟨a.1 + 2, by omega⟩ : Fin j) = c := Fin.ext (show a.1 + 2 = c.1 by omega)
      rw [hb_eq, hc_eq]
    rw [heq_t] at hadj3
    have htabc : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / c3k := by
      rw [le_div_iff₀ hc3_pos]; linarith
    have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / c3k) * (FaQ : ℝ) ≤
        Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / c3k) := by
      have h1 := mul_le_mul_of_nonneg_left htabc (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / c3k) =
        ((1 - (alphaSq : ℝ)) / c3k) * (Sj - (FaQ : ℝ)) by ring]
    change (((c3 + ((1 - alphaSq) / hkz3Adj3Const (j - a.1)) * FaQ) /
      (alphaSq + (1 - alphaSq) / hkz3Adj3Const (j - a.1)) : ℚ) : ℝ) ≤ Sj
    push_cast
    exact (div_le_iff₀ hden_pos).mpr hineq
  · simp only [h123, ↓reduceIte]
    by_cases h12 : b.1 = a.1 + 1
    · simp only [h12, ↓reduceIte]
      have hcb_ne : c.1 ≠ b.1 + 1 := fun h => h123 ⟨h12, h⟩
      have hsp_ac := fin_prefix_split (le_of_lt (lt_trans hab hbc)) c.isLt.le t
      have hsp_cj := fin_sum_split c.isLt.le t
      have hadj := hkz3_subblock_adj_sum_ge (a := a.1) (b := c.1) (by omega) c.isLt.le t hpos hkz h3
      have htail_c := hkz3_subblock_tail_sum_ge (a := c.1) (b := j) c.isLt le_rfl t hpos hkz h3
      have heq_ab : t ⟨a.1, by omega⟩ + t ⟨a.1 + 1, by omega⟩ = t a + t b := by
        have hb_eq : (⟨a.1 + 1, by omega⟩ : Fin j) = b := Fin.ext h12.symm
        rw [hb_eq]
      rw [heq_ab] at hadj
      set cab : ℝ := (hkz3AdjConst (c.1 - a.1) : ℝ)
      set cc : ℝ := (hkz3TailConst (j - c.1) : ℝ)
      have hcab_pos : 0 < cab := Rat.cast_pos.mpr (hkz3AdjConst_pos (L := c.1 - a.1) (by omega))
      have hcc_pos : 0 < cc := Rat.cast_pos.mpr (hkz3TailConst_pos (L := j - c.1) (by omega))
      have htab : t a + t b ≤ (Sc - (FaQ : ℝ)) / cab := by rw [le_div_iff₀ hcab_pos]; linarith
      have htc : t c ≤ (Sj - Sc) / cc := by
        rw [le_div_iff₀ hcc_pos]; linarith [show t ⟨c.1, by omega⟩ = t c from rfl]
      by_cases hcc_le : hkz3TailConst (j - c.1) ≤ hkz3AdjConst (c.1 - a.1)
      · simp only [hcc_le, ↓reduceIte]
        have hcc_leR : cc ≤ cab := Rat.cast_le.mpr hcc_le
        have hinv_le : 1 / cab - 1 / cc ≤ 0 := by
          have := one_div_le_one_div_of_le hcc_pos hcc_leR; linarith
        have hsum_le : t a + t b + t c ≤ Sj / cc - (FaQ : ℝ) / cab - (FcQ : ℝ) * (1 / cc - 1 / cab) := by
          have h1 : (Sc - (FaQ : ℝ)) / cab + (Sj - Sc) / cc =
              Sj / cc - (FaQ : ℝ) / cab + (1 / cab - 1 / cc) * Sc := by ring
          have h2 : (1 / cab - 1 / cc) * Sc ≤ (1 / cab - 1 / cc) * (FcQ : ℝ) :=
            mul_le_mul_of_nonpos_left hFc hinv_le
          linarith
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
          have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le; linarith
        have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / cab + (FcQ : ℝ) * (1 / cc - 1 / cab)) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
          have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * (Sj / cc - (FaQ : ℝ) / cab -
              (FcQ : ℝ) * (1 / cc - 1 / cab)) +
              (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / cab + (FcQ : ℝ) * (1 / cc - 1 / cab)) =
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
          linarith
        change (((c3 + (1 - alphaSq) * (FaQ / hkz3AdjConst (c.1 - a.1) +
          FcQ * (1 / hkz3TailConst (j - c.1) - 1 / hkz3AdjConst (c.1 - a.1)))) /
          (alphaSq + (1 - alphaSq) / hkz3TailConst (j - c.1)) : ℚ) : ℝ) ≤ Sj
        push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
      · simp only [hcc_le, ↓reduceIte]
        have hcab_lt : cab < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le)
        have hinv_nn : 0 ≤ 1 / cab - 1 / cc := by
          have := one_div_le_one_div_of_le hcab_pos hcab_lt.le; linarith
        have hsum_le : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / cab := by
          have h1 : (Sc - (FaQ : ℝ)) / cab + (Sj - Sc) / cc =
              Sj / cc - (FaQ : ℝ) / cab + (1 / cab - 1 / cc) * Sc := by ring
          have h2 : (1 / cab - 1 / cc) * Sc ≤ (1 / cab - 1 / cc) * Sj :=
            mul_le_mul_of_nonneg_left hSc_le_Sj hinv_nn
          have h3 : Sj / cc - (FaQ : ℝ) / cab + (1 / cab - 1 / cc) * Sj = (Sj - (FaQ : ℝ)) / cab := by ring
          linarith
        have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cab := by
          have : 0 ≤ (1 - (alphaSq : ℝ)) / cab := div_nonneg (by linarith) hcab_pos.le; linarith
        have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / cab) * (FaQ : ℝ) ≤
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cab) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
          linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / cab) =
            ((1 - (alphaSq : ℝ)) / cab) * (Sj - (FaQ : ℝ)) by ring]
        change (((c3 + ((1 - alphaSq) / hkz3AdjConst (c.1 - a.1)) * FaQ) /
          (alphaSq + (1 - alphaSq) / hkz3AdjConst (c.1 - a.1)) : ℚ) : ℝ) ≤ Sj
        push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
    · simp only [h12, ↓reduceIte]
      by_cases h23 : c.1 = b.1 + 1
      · simp only [h23, ↓reduceIte]
        have hsp_ab := fin_prefix_split (le_of_lt hab) b.isLt.le t
        have hsp_bj := fin_sum_split b.isLt.le t
        have htail_a := hkz3_subblock_tail_sum_ge (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
        have hadj_bc := hkz3_subblock_adj_sum_ge (a := b.1) (b := j) (by omega) le_rfl t hpos hkz h3
        have heq_bc : t ⟨b.1, by omega⟩ + t ⟨b.1 + 1, by omega⟩ = t b + t c := by
          have hc_eq : (⟨b.1 + 1, by omega⟩ : Fin j) = c := Fin.ext h23.symm
          rw [hc_eq]
        rw [heq_bc] at hadj_bc
        set ca : ℝ := (hkz3TailConst (b.1 - a.1) : ℝ)
        set cbc : ℝ := (hkz3AdjConst (j - b.1) : ℝ)
        have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConst_pos (L := b.1 - a.1) (by omega))
        have hcbc_pos : 0 < cbc := Rat.cast_pos.mpr (hkz3AdjConst_pos (L := j - b.1) (by omega))
        have hta : t a ≤ (Sb - (FaQ : ℝ)) / ca := by
          rw [le_div_iff₀ hca_pos]; linarith [show t ⟨a.1, by omega⟩ = t a from rfl]
        have htbc : t b + t c ≤ (Sj - Sb) / cbc := by rw [le_div_iff₀ hcbc_pos]; linarith
        by_cases hcbc_le : hkz3AdjConst (j - b.1) ≤ hkz3TailConst (b.1 - a.1)
        · simp only [hcbc_le, ↓reduceIte]
          have hcbc_leR : cbc ≤ ca := Rat.cast_le.mpr hcbc_le
          have hinv_le : 1 / ca - 1 / cbc ≤ 0 := by
            have := one_div_le_one_div_of_le hcbc_pos hcbc_leR; linarith
          have hsum_le : t a + t b + t c ≤ Sj / cbc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cbc - 1 / ca) := by
            have h1 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cbc =
                Sj / cbc - (FaQ : ℝ) / ca + (1 / ca - 1 / cbc) * Sb := by ring
            have h2 : (1 / ca - 1 / cbc) * Sb ≤ (1 / ca - 1 / cbc) * (FbQ : ℝ) :=
              mul_le_mul_of_nonpos_left hFb hinv_le
            linarith
          have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc := by
            have : 0 ≤ (1 - (alphaSq : ℝ)) / cbc := div_nonneg (by linarith) hcbc_pos.le; linarith
          have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cbc - 1 / ca)) ≤
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
            have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * (Sj / cbc - (FaQ : ℝ) / ca -
                (FbQ : ℝ) * (1 / cbc - 1 / ca)) +
                (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cbc - 1 / ca)) =
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cbc) := by ring
            linarith
          change (((c3 + (1 - alphaSq) * (FaQ / hkz3TailConst (b.1 - a.1) +
            FbQ * (1 / hkz3AdjConst (j - b.1) - 1 / hkz3TailConst (b.1 - a.1)))) /
            (alphaSq + (1 - alphaSq) / hkz3AdjConst (j - b.1)) : ℚ) : ℝ) ≤ Sj
          push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
        · simp only [hcbc_le, ↓reduceIte]
          have hca_lt : ca < cbc := Rat.cast_lt.mpr (lt_of_not_ge hcbc_le)
          have hinv_nn : 0 ≤ 1 / ca - 1 / cbc := by
            have := one_div_le_one_div_of_le hca_pos hca_lt.le; linarith
          have hsum_le : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / ca := by
            have h1 : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cbc =
                Sj / cbc - (FaQ : ℝ) / ca + (1 / ca - 1 / cbc) * Sb := by ring
            have h2 : (1 / ca - 1 / cbc) * Sb ≤ (1 / ca - 1 / cbc) * Sj :=
              mul_le_mul_of_nonneg_left hSb_le_Sj hinv_nn
            have h3 : Sj / cbc - (FaQ : ℝ) / ca + (1 / ca - 1 / cbc) * Sj = (Sj - (FaQ : ℝ)) / ca := by ring
            linarith
          have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
            have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le; linarith
          have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
              Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
            linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
              ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
          change (((c3 + ((1 - alphaSq) / hkz3TailConst (b.1 - a.1)) * FaQ) /
            (alphaSq + (1 - alphaSq) / hkz3TailConst (b.1 - a.1)) : ℚ) : ℝ) ≤ Sj
          push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
      · simp only [h23, ↓reduceIte]
        have hsp_ab := fin_prefix_split (le_of_lt hab) b.isLt.le t
        have hsp_bc := fin_prefix_split (le_of_lt hbc) c.isLt.le t
        have hsp_cj := fin_sum_split c.isLt.le t
        have htail_a := hkz3_subblock_tail_sum_ge (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
        have htail_b := hkz3_subblock_tail_sum_ge (a := b.1) (b := c.1) hbc c.isLt.le t hpos hkz h3
        have htail_c := hkz3_subblock_tail_sum_ge (a := c.1) (b := j) c.isLt le_rfl t hpos hkz h3
        set ca : ℝ := (hkz3TailConst (b.1 - a.1) : ℝ)
        set cb : ℝ := (hkz3TailConst (c.1 - b.1) : ℝ)
        set cc : ℝ := (hkz3TailConst (j - c.1) : ℝ)
        have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConst_pos (L := b.1 - a.1) (by omega))
        have hcb_pos : 0 < cb := Rat.cast_pos.mpr (hkz3TailConst_pos (L := c.1 - b.1) (by omega))
        have hcc_pos : 0 < cc := Rat.cast_pos.mpr (hkz3TailConst_pos (L := j - c.1) (by omega))
        have hta : t a ≤ (Sb - (FaQ : ℝ)) / ca := by
          rw [le_div_iff₀ hca_pos]; linarith [show t ⟨a.1, by omega⟩ = t a from rfl]
        have htb : t b ≤ (Sc - Sb) / cb := by
          rw [le_div_iff₀ hcb_pos]; linarith [show t ⟨b.1, by omega⟩ = t b from rfl]
        have htc : t c ≤ (Sj - Sc) / cc := by
          rw [le_div_iff₀ hcc_pos]; linarith [show t ⟨c.1, by omega⟩ = t c from rfl]
        have hsum_raw : t a + t b + t c ≤
            Sj / cc - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb + (1 / cb - 1 / cc) * Sc := by
          have hring : (Sb - (FaQ : ℝ)) / ca + (Sc - Sb) / cb + (Sj - Sc) / cc =
              Sj / cc - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb + (1 / cb - 1 / cc) * Sc := by ring
          linarith
        by_cases hcb_le : hkz3TailConst (c.1 - b.1) ≤ hkz3TailConst (b.1 - a.1)
        · simp only [hcb_le, ↓reduceIte]
          have hcb_leR : cb ≤ ca := Rat.cast_le.mpr hcb_le
          by_cases hcc_le1 : hkz3TailConst (j - c.1) ≤ hkz3TailConst (c.1 - b.1)
          · simp only [hcc_le1, ↓reduceIte]
            have hcc_leR : cc ≤ cb := Rat.cast_le.mpr hcc_le1
            have h1 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * (FbQ : ℝ) :=
              mul_le_mul_of_nonpos_left hFb (by linarith [one_div_le_one_div_of_le hcb_pos hcb_leR])
            have h2 : (1 / cb - 1 / cc) * Sc ≤ (1 / cb - 1 / cc) * (FcQ : ℝ) :=
              mul_le_mul_of_nonpos_left hFc (by linarith [one_div_le_one_div_of_le hcc_pos hcc_leR])
            have hsum_le : t a + t b + t c ≤
                Sj / cc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) - (FcQ : ℝ) * (1 / cc - 1 / cb) := by
              linarith
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le; linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) *
                ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca) + (FcQ : ℝ) * (1 / cc - 1 / cb)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) *
                  (Sj / cc - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) - (FcQ : ℝ) * (1 / cc - 1 / cb)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca) + (FcQ : ℝ) * (1 / cc - 1 / cb)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / hkz3TailConst (b.1 - a.1) +
              FbQ * (1 / hkz3TailConst (c.1 - b.1) - 1 / hkz3TailConst (b.1 - a.1)) +
              FcQ * (1 / hkz3TailConst (j - c.1) - 1 / hkz3TailConst (c.1 - b.1)))) /
              (alphaSq + (1 - alphaSq) / hkz3TailConst (j - c.1)) : ℚ) : ℝ) ≤ Sj
            push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
          · simp only [hcc_le1, ↓reduceIte]
            have hcb_ltR : cb < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le1)
            have h1 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * (FbQ : ℝ) :=
              mul_le_mul_of_nonpos_left hFb (by linarith [one_div_le_one_div_of_le hcb_pos hcb_leR])
            have h2 : (1 / cb - 1 / cc) * Sc ≤ (1 / cb - 1 / cc) * Sj :=
              mul_le_mul_of_nonneg_left hSc_le_Sj (by linarith [one_div_le_one_div_of_le hcb_pos hcb_ltR.le])
            have hsum_le : t a + t b + t c ≤ Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) := by
              have hr : Sj / cc + (1 / cb - 1 / cc) * Sj = Sj / cb := by ring
              linarith
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cb := div_nonneg (by linarith) hcb_pos.le; linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) *
                  (Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / hkz3TailConst (b.1 - a.1) +
              FbQ * (1 / hkz3TailConst (c.1 - b.1) - 1 / hkz3TailConst (b.1 - a.1)))) /
              (alphaSq + (1 - alphaSq) / hkz3TailConst (c.1 - b.1)) : ℚ) : ℝ) ≤ Sj
            push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
        · simp only [hcb_le, ↓reduceIte]
          have hca_ltR : ca < cb := Rat.cast_lt.mpr (lt_of_not_ge hcb_le)
          by_cases hcc_le2 : hkz3TailConst (j - c.1) ≤ hkz3TailConst (b.1 - a.1)
          · simp only [hcc_le2, ↓reduceIte]
            have hcc_leR : cc ≤ ca := Rat.cast_le.mpr hcc_le2
            have h1 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * Sc :=
              mul_le_mul_of_nonneg_left hSb_le_Sc (by linarith [one_div_le_one_div_of_le hca_pos hca_ltR.le])
            have hcomb : (1 / ca - 1 / cb) * Sc + (1 / cb - 1 / cc) * Sc = (1 / ca - 1 / cc) * Sc := by ring
            have h2 : (1 / ca - 1 / cc) * Sc ≤ (1 / ca - 1 / cc) * (FcQ : ℝ) :=
              mul_le_mul_of_nonpos_left hFc (by linarith [one_div_le_one_div_of_le hcc_pos hcc_leR])
            have hsum_le : t a + t b + t c ≤ Sj / cc - (FaQ : ℝ) / ca - (FcQ : ℝ) * (1 / cc - 1 / ca) := by
              linarith
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / cc := div_nonneg (by linarith) hcc_pos.le; linarith
            have hineq : (c3 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FcQ : ℝ) * (1 / cc - 1 / ca)) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              have hr : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) *
                  (Sj / cc - (FaQ : ℝ) / ca - (FcQ : ℝ) * (1 / cc - 1 / ca)) +
                  (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FcQ : ℝ) * (1 / cc - 1 / ca)) =
                  Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cc) := by ring
              linarith
            change (((c3 + (1 - alphaSq) * (FaQ / hkz3TailConst (b.1 - a.1) +
              FcQ * (1 / hkz3TailConst (j - c.1) - 1 / hkz3TailConst (b.1 - a.1)))) /
              (alphaSq + (1 - alphaSq) / hkz3TailConst (j - c.1)) : ℚ) : ℝ) ≤ Sj
            push_cast; exact (div_le_iff₀ hden_pos).mpr hineq
          · simp only [hcc_le2, ↓reduceIte]
            have hca_ltC : ca < cc := Rat.cast_lt.mpr (lt_of_not_ge hcc_le2)
            have h1 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * Sc :=
              mul_le_mul_of_nonneg_left hSb_le_Sc (by linarith [one_div_le_one_div_of_le hca_pos hca_ltR.le])
            have hcomb : (1 / ca - 1 / cb) * Sc + (1 / cb - 1 / cc) * Sc = (1 / ca - 1 / cc) * Sc := by ring
            have h2 : (1 / ca - 1 / cc) * Sc ≤ (1 / ca - 1 / cc) * Sj :=
              mul_le_mul_of_nonneg_left hSc_le_Sj (by linarith [one_div_le_one_div_of_le hca_pos hca_ltC.le])
            have hsum_le : t a + t b + t c ≤ (Sj - (FaQ : ℝ)) / ca := by
              have hr : Sj / cc - (FaQ : ℝ) / ca + (1 / ca - 1 / cc) * Sj = (Sj - (FaQ : ℝ)) / ca := by ring
              linarith
            have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
              have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le; linarith
            have hineq : (c3 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
                Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
              linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
                ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
            change (((c3 + ((1 - alphaSq) / hkz3TailConst (b.1 - a.1)) * FaQ) /
              (alphaSq + (1 - alphaSq) / hkz3TailConst (b.1 - a.1)) : ℚ) : ℝ) ≤ Sj
            push_cast; exact (div_le_iff₀ hden_pos).mpr hineq

end Hkz3Aniso3Lift

/-! ## §3  Rank-3 & `s = j - 2` (`λ = 0`, `d₁ = 3`) Rational `R++` Checkers -/

section Rank3AnisoRppCheckers

variable {n : ℕ}

/-- **Pure-rational `s = j - 2` (`λ = 0`, `dim E₁(F, 0) ≤ 3`) `R++` Cell Checker (`checkRppN3Sjm2Aniso3SkipQ`):**
Works at ALL `W_F ≥ 0` (including `W_F → 0`!) with zero `1 / W_F` blowup, skipping rank-2 flats
of size `≥ s2Skip` (handled by the rank-2 flat branch). Delivers `-3.4` to `-11.9` nats across
`k = 18..21` when lifted via `liftAniso3Hkz3ExactQ`! -/
def checkRppN3Sjm2Aniso3SkipQ (n j s2Skip : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 2
  let kF : ℕ := n - s
  let kLim2 : ℕ := min (s2Skip - 1) (n - j)
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  let hF0 : ℚ := 3 - c.wLo / W_hi
  decide (3 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 0 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hF0 ∧
    2 * (kLim2 : ℚ) * g ≤ 2 ∧
    2 * (kF : ℚ) * g ≤ 3) &&
  checkTangEdgeQ caseA kF c.r1 (min ((kF : ℚ) / 2) wHiCell) hF0 ((3 - 2 * (kF : ℚ) * g) ^ 2) &&
  (List.range (kLim2 - 1)).all (fun off =>
    let k := off + 2
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2))

/-- Pure-rational `s = j - 3` (`λ = 1`, `dim E₁(F, 1) ≤ 3`) `R++` Cell Checker. -/
def checkRppN3Sjm3Aniso3SkipQ (n j s2Skip s3Skip : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 3
  let kF : ℕ := n - s
  let kLim2 : ℕ := min (s2Skip - 1) (n - j)
  let kLim3 : ℕ := min (s3Skip - 1) (min (n - j + 1) (kF - 1))
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  decide (4 ≤ j ∧ j ≤ n - 2 ∧ 0 < c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * (1 + (1 / 2) / c.wLo) ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    2 * (kLim2 : ℚ) * g ≤ 2 ∧
    2 * (kLim3 : ℚ) * g ≤ 3 ∧
    2 * (kF : ℚ) * g ≤ 4) &&
  checkTangEdgeQ caseA kF c.r1 (min ((kF : ℚ) / 2) wHiCell) 3 ((4 - 2 * (kF : ℚ) * g) ^ 2) &&
  (List.range (kLim2 - 1)).all (fun off =>
    let k := off + 2
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2)) &&
  (List.range (kLim3 - 2)).all (fun off =>
    let k := off + 3
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 3 ((3 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 3 ((3 - 2 * (k : ℚ) * g) ^ 2))

/-- **Unified Wave N3 Heavy Rank-3 Flat Rational Cell Checker (`checkRppN3Rank3CellQ`):**
Checks an anisotropic `RppN2CellQ` (`lam = 1` with `d₁ = 2` OR `lam ∈ [0, 1)` with `d₁ = 3`) on a
closed rank-3 flat `H_* ⊆ F` (`|H_*| = kH`, `W_{H_*} ∈ [c.wLo, c.wHi]`, `caseA := k₀ ∈ H_*`) when
every rank-2 flat in `F` has size `< skip2`. -/
def checkRppN3Rank3CellQ (n j s kH skip2 : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let wHHi : ℚ := if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi)
                  else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2))
  let wOffHi : ℚ := if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)
  let hOffSingle : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  let hHUp : ℚ := 2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi)
  let k2SubMax : ℕ := min (kH - 1) (min (skip2 - 1) (n - j))
  decide (3 ≤ j - s ∧ j ≤ n - 2 ∧ 3 ≤ kH ∧ kH ≤ n - j + 1 ∧ 0 < W_hi ∧
    0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ (c.lam = 0 ∨ 0 < c.wLo) ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * hOffSingle ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hHUp ∧ 2 * (kH : ℚ) * g ≤ 3 ∧ 2 * (k2SubMax : ℚ) * g ≤ 2) &&
  -- 1. `H = H_*` (`rk = 3`) and rank-2 subsets `G ⊆ H_*` at small radius `r1`
  checkTangEdgeQ caseA kH c.r1 wHHi hHUp ((3 - 2 * (kH : ℚ) * g) ^ 2) &&
  (List.range (k2SubMax - 1)).all (fun off =>
    let k2 := off + 2
    checkTangEdgeQ caseA k2 c.r1 (min ((k2 : ℚ) / 2) wHHi) 2 ((2 - 2 * (k2 : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k2 c.r1 (min ((k2 : ℚ) / 2) wHHi) 2 ((2 - 2 * (k2 : ℚ) * g) ^ 2)) &&
  -- 2. Supersets `H ⊇ H_*` (`rk = ρ ∈ [4, j - s + 1]`)
  (List.range (j - s - 2)).all (fun off =>
    let rho := off + 4
    let maxA := if rho ≤ j - s then n + rho - j - 2 - kH else n - s - kH
    (List.range maxA).all fun aOff =>
      let kA := aOff + 1
      let kTot := kH + kA
      let wA := min ((kA : ℚ) / 2) wOffHi
      let tl := if c.lam = 0 then (0 : ℚ) else c.lam ^ 2 * wA / c.wLo
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      let wHTrue := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) W_hi)
      let wHFalse := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) (W_hi - 1 / 2))
      let hHTrue := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
      let hHFalse := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
      let directOk :=
        decide (2 * (kTot : ℚ) * g ≤ (rho : ℚ)) &&
        checkTangEdgeQ true kTot c.r2 wHTrue hHTrue (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2) &&
        (caseA || checkTangEdgeQ false kTot c.r2 wHFalse hHFalse (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2))
      let splitOk :=
        decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 3) &&
        checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 3 - 2 * (kA : ℚ) * g) ^ 2) &&
        checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 3 - 2 * (kA : ℚ) * g) ^ 2)
      directOk || splitOk) &&
  -- 3. Non-supersets `H` (`¬ (H_* ⊆ H)`, `rk = ρ ∈ [2, j - s]`): 3 cases (`rk(H ∩ H_*) ∈ {0, 1, 2}`)
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 2
    let maxDisj := if rho = 2 then min (skip2 - 1) (maxNonSupCardRank3 n j s kH rho)
                   else maxNonSupCardRank3 n j s kH rho
    let maxSd1 := if rho = 2 then min (skip2 - 2) (maxNonSupSdiff1Rank3 n j s kH rho)
                  else maxNonSupSdiff1Rank3 n j s kH rho
    let maxSd2 := if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho
    ((List.range maxDisj).all fun dOff =>
      let kD := dOff + 1
      let wD := min ((kD : ℚ) / 2) wOffHi
      let hD := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wD / c.wLo
      decide (2 * (kD : ℚ) * g ≤ (rho : ℚ)) &&
      checkTangEdgeQ (!caseA) kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2)) &&
    ((List.range maxSd1).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 1) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 1 - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 1 - 2 * (kA : ℚ) * g) ^ 2)) &&
    ((List.range maxSd2).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 2) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2)))

/-- **Soundness of `checkRppN3Sjm2Aniso3SkipQ` (`rpp_sjm2_aniso3_skip_sound`):**
When `s = j - 2` (`rk(F) = 3`), `W_F ∈ [c.wLo, c.wHi]`, `caseA ↔ k₀ ∈ F`, and every rank-2 subset
`H ⊆ F` has `|H| < s2Skip`, a passing `checkRppN3Sjm2Aniso3SkipQ` cell proves that EITHER
`S_j ≥ liftAniso3Hkz3ExactQ j (4 * c.r1^2) c.alphaSq prevFs` OR there exists a rank-1 class
`C ⊆ F` (`2 ≤ |C| ≤ n - j`) violating `qC`-aware `T3w` at radius `c.r1`! -/
theorem rpp_sjm2_aniso3_skip_sound {j s2Skip : ℕ}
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
    (liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ) ≤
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
    exact lift_aniso3_hkz3_exact_sound hj3 hb_pos hkz h3 hα0 hα1 hprevFs hab_lt hbc_lt hbind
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

end Rank3AnisoRppCheckers

/-! ## §4  Multi-Level Prefix Coupling (`j = 1 -> 2 -> 3 -> 4`) -/

section MultiLevelPrefixCoupling

/-- **Babai Prefix Projection Bound (`babai_prefix_proj_bound`):**
For any pairwise orthogonal nonzero Gram–Schmidt vectors `g : Fin j → E`, subspace
`E₁ ≤ span(range g)` with `p_i = ‖E₁.starProjection (g i)‖² / ‖g i‖²`, prefix length `m ≤ j`,
and ANY Babai coefficients `c : Fin m → ℝ` with `|c i| ≤ 1 / 2`:
1. `4 * ‖E₁.starProjection (∑ i : Fin m, c i • g ⟨i, _⟩)‖² ≤ (∑ i : Fin m, p ⟨i, _⟩) * (∑ i : Fin m, ‖g ⟨i, _⟩‖²)`,
2. `4 * ‖∑ i : Fin m, c i • g ⟨i, _⟩‖² ≤ ∑ i : Fin m, ‖g ⟨i, _⟩‖²`. -/
theorem babai_prefix_proj_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j m : ℕ} (hm : m ≤ j) (g : Fin j → E)
    (hg_pos : ∀ i, 0 < ‖g i‖ ^ 2)
    (horth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (g i) (g k) = 0)
    (E₁ : Submodule ℝ E)
    (c : Fin m → ℝ) (hc : ∀ i, |c i| ≤ 1 / 2) :
    let p : Fin j → ℝ := fun i => ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2
    4 * ‖E₁.starProjection (∑ i : Fin m, c i • g ⟨i.1, by omega⟩)‖ ^ 2 ≤
      (∑ i : Fin m, p ⟨i.1, by omega⟩) * (∑ i : Fin m, ‖g ⟨i.1, by omega⟩‖ ^ 2) ∧
    4 * ‖∑ i : Fin m, c i • g ⟨i.1, by omega⟩‖ ^ 2 ≤ ∑ i : Fin m, ‖g ⟨i.1, by omega⟩‖ ^ 2 := by
  intro p
  constructor
  · -- Triangle inequality + Cauchy–Schwarz
    have htri : ‖E₁.starProjection (∑ i : Fin m, c i • g ⟨i.1, by omega⟩)‖ ≤
        (1 / 2 : ℝ) * ∑ i : Fin m, ‖E₁.starProjection (g ⟨i.1, by omega⟩)‖ := by
      rw [map_sum, Finset.mul_sum]
      calc ‖∑ i : Fin m, E₁.starProjection (c i • g ⟨i.1, by omega⟩)‖
          ≤ ∑ i : Fin m, ‖E₁.starProjection (c i • g ⟨i.1, by omega⟩)‖ := norm_sum_le _ _
        _ = ∑ i : Fin m, |c i| * ‖E₁.starProjection (g ⟨i.1, by omega⟩)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin m, (1 / 2 : ℝ) * ‖E₁.starProjection (g ⟨i.1, by omega⟩)‖ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    have hcs : (∑ i : Fin m, ‖E₁.starProjection (g ⟨i.1, by omega⟩)‖) ^ 2 ≤
        (∑ i : Fin m, p ⟨i.1, by omega⟩) * (∑ i : Fin m, ‖g ⟨i.1, by omega⟩‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun i => Real.sqrt (p ⟨i.1, by omega⟩)) (fun i => ‖g ⟨i.1, by omega⟩‖)
      have hL : ∑ i : Fin m, Real.sqrt (p ⟨i.1, by omega⟩) * ‖g ⟨i.1, by omega⟩‖ =
          ∑ i : Fin m, ‖E₁.starProjection (g ⟨i.1, by omega⟩)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hgn : 0 < ‖g ⟨i.1, by omega⟩‖ := by
          have := hg_pos ⟨i.1, by omega⟩; nlinarith [norm_nonneg (g ⟨i.1, by omega⟩)]
        dsimp only [p]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hgn.le,
          div_mul_cancel₀ _ hgn.ne']
      have hR1 : ∑ i : Fin m, (Real.sqrt (p ⟨i.1, by omega⟩)) ^ 2 = ∑ i : Fin m, p ⟨i.1, by omega⟩ :=
        Finset.sum_congr rfl fun i _ =>
          Real.sq_sqrt (div_nonneg (sq_nonneg _) (hg_pos ⟨i.1, by omega⟩).le)
      rw [hL, hR1] at h1; exact h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow] at hsq
    nlinarith
  · -- Pythagoras for orthogonal vectors
    have horth_ne : ∀ i k : Fin m, i ≠ k →
        inner ℝ (c i • g ⟨i.1, by omega⟩) (c k • g ⟨k.1, by omega⟩) = 0 := by
      intro i k hne
      rw [real_inner_smul_left, real_inner_smul_right]
      have hne' : (⟨i.1, by omega⟩ : Fin j) ≠ ⟨k.1, by omega⟩ := fun h =>
        hne (Fin.ext (by simpa using congrArg Fin.val h))
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [horth hlt, mul_zero, mul_zero]
      · rw [real_inner_comm, horth hgt, mul_zero, mul_zero]
    have hpyth : ∀ s : Finset (Fin m),
        ‖∑ i ∈ s, c i • g ⟨i.1, by omega⟩‖ ^ 2 = ∑ i ∈ s, ‖c i • g ⟨i.1, by omega⟩‖ ^ 2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
        have h0 : inner ℝ (c a • g ⟨a.1, by omega⟩) (∑ i ∈ s, c i • g ⟨i.1, by omega⟩) = 0 := by
          rw [inner_sum]
          exact Finset.sum_eq_zero fun i hi => horth_ne a i (fun h => ha (h ▸ hi))
        rw [h0]; ring
    rw [hpyth Finset.univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hci : 4 * |c i| ^ 2 ≤ 1 := by
      have h1 := hc i; nlinarith [abs_nonneg (c i)]
    nlinarith [sq_nonneg ‖g ⟨i.1, by omega⟩‖]

/-- Rational cell for general-`j` (`j ≥ 2`), `d₁ = 1` multi-level prefix coupling
(`q = ∑_{i < j-1} p_i = 1 - p_{j-1} ∈ [qLo, qHi]`). -/
structure CoupledD1CellQ where
  qLo : ℚ
  qHi : ℚ
  sPrevLb : ℚ   -- certified lower bound on `S_{j-1}` valid for all `q ≤ qHi` (e.g. `max F_{j-1} (coupled_sm(qHi))`)
  deriving DecidableEq, Repr

/-- Pure-rational check that one `CoupledD1CellQ` certifies `Sj_lb ≤ S_j` for all
`q = 1 - p_{j-1} ∈ [c.qLo, c.qHi]` under HKZ-3 on `t : Fin j → ℝ`, `prevFs`, and
`c1 ≤ α² S_j + (1 - α²) ∑_{i < j} p_i t_i`. -/
def checkCoupledD1CellQ (j : ℕ) (c1 alphaSq Sj_lb : ℚ) (prevFs : List ℚ) (c : CoupledD1CellQ) : Bool :=
  let Fjm1 := if j < 2 then 0 else prevFs.getD (j - 2) 0
  let Fjm2 := if j < 3 then 0 else prevFs.getD (j - 3) 0
  decide (2 ≤ j ∧ 0 ≤ c.qLo ∧ c.qLo ≤ c.qHi ∧ c.qHi ≤ 1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1 ∧ 0 ≤ c.sPrevLb) &&
  if c.qHi ≤ 1 / 2 then
    decide (Sj_lb * (alphaSq + (1 - alphaSq) * (1 - c.qLo)) ≤
      c1 + (1 - alphaSq) * (1 - 2 * c.qHi) * max Fjm1 c.sPrevLb)
  else
    decide (1 / 2 ≤ c.qLo ∧
      Sj_lb * (alphaSq + (1 - alphaSq) * (3 + c.qHi) / 7) ≤
        c1 + (1 - alphaSq) * ((3 + c.qHi) / 7) * Fjm2) &&
    (List.range (j - 2)).all fun a =>
      let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
      let ca := hkz3TailConst (j - 1 - a)
      let okLow := decide (Sj_lb * (alphaSq + (1 - alphaSq) * (1 - c.qLo)) ≤
        c1 + (1 - alphaSq) * ((c.qHi / ca) * Fa + ((1 - c.qLo) - c.qHi / ca) * Fjm1))
      let okHigh := decide (Sj_lb * (alphaSq + (1 - alphaSq) * (c.qHi / ca)) ≤
        c1 + (1 - alphaSq) * ((c.qHi / ca) * Fa))
      if c.qHi / ca ≤ 1 - c.qHi then okLow
      else if 1 - c.qLo ≤ c.qHi / ca then okHigh
      else okLow && okHigh

def checkCoupledD1CoverAux (cur : ℚ) : List CoupledD1CellQ → Bool
  | [] => decide (1 ≤ cur)
  | c :: rest => decide (c.qLo ≤ cur ∧ c.qLo ≤ c.qHi) && checkCoupledD1CoverAux (max cur c.qHi) rest

def checkLiftCoupledD1Hkz3Q (j : ℕ) (c1 alphaSq Sj_lb : ℚ) (prevFs : List ℚ)
    (cells : List CoupledD1CellQ) : Bool :=
  decide (2 ≤ j ∧ 0 < alphaSq ∧ alphaSq ≤ 1 ∧ 0 ≤ Sj_lb) &&
  checkCoupledD1CoverAux 0 cells &&
  cells.all (checkCoupledD1CellQ j c1 alphaSq Sj_lb prevFs)

private theorem exists_coupledD1Cell_of_cover :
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
      rcases exists_coupledD1Cell_of_cover hrest hmax hq1 with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.qHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- **Multi-Level Prefix Coupling Theorem (`lift_coupled_d1_hkz3_sound`, `j = 2, 3, 4, ...`):**
Generalizes `lift_j2_hkz3_coupled_sound` to ARBITRARY `j ≥ 2` for `d₁ = 1`!
Given HKZ-3 `t : Fin j → ℝ`, `p : Fin j → ℝ` (`0 ≤ p i`, `∑ p i ≤ 1`), valid prefix floors
`prevFs`, a coupled `(j - 1)`-level lower bound `hcouple` certifying `(c.sPrevLb : ℝ) ≤ S_{j-1}`
whenever `q := ∑_{i < j-1} p_i ≤ c.qHi`, and `c1 ≤ α² S_j + (1 - α²) ∑ p_i t_i`,
proves `(Sj_lb : ℝ) ≤ S_j`! -/
theorem lift_coupled_d1_hkz3_sound {j : ℕ} {c1 alphaSq Sj_lb : ℚ}
    {prevFs : List ℚ} {cells : List CoupledD1CellQ}
    (hchk : checkLiftCoupledD1Hkz3Q j c1 alphaSq Sj_lb prevFs cells = true)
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
  unfold checkLiftCoupledD1Hkz3Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hj2, hα0, hα1, hSj0⟩, hcov⟩, hall⟩
  set Sj : ℝ := ∑ i : Fin j, t i
  set Sjm1 : ℝ := ∑ i : Fin (j - 1), t ⟨i.1, by omega⟩
  set tLast : ℝ := t ⟨j - 1, by omega⟩
  set q : ℝ := ∑ i : Fin (j - 1), p ⟨i.1, by omega⟩
  set pLast : ℝ := p ⟨j - 1, by omega⟩
  have hS_split : Sj = Sjm1 + tLast := by
    have h := fin_sum_split (j := j) (m := j - 1) (by omega) t
    have h1 : ∑ i : Fin (j - (j - 1)), t ⟨j - 1 + i.1, by omega⟩ = tLast := by
      have hlen : j - (j - 1) = 1 := by omega
      have hcard : (Finset.univ : Finset (Fin (j - (j - 1)))) = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hcard, Finset.sum_singleton]; rfl
    linarith
  have hp_split : ∑ i : Fin j, p i = q + pLast := by
    have h := fin_sum_split (j := j) (m := j - 1) (by omega) p
    have h1 : ∑ i : Fin (j - (j - 1)), p ⟨j - 1 + i.1, by omega⟩ = pLast := by
      have hcard : (Finset.univ : Finset (Fin (j - (j - 1)))) = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hcard, Finset.sum_singleton]; rfl
    linarith
  have hpt_split : ∑ i : Fin j, p i * t i =
      (∑ i : Fin (j - 1), p ⟨i.1, by omega⟩ * t ⟨i.1, by omega⟩) + pLast * tLast := by
    have h := fin_sum_split (j := j) (m := j - 1) (by omega) (fun i => p i * t i)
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
    rcases exists_coupledD1Cell_of_cover hcov (by exact_mod_cast hq0) hq1 with hle | hex
    · cases cells with
      | nil => unfold checkCoupledD1CoverAux at hcov; norm_num at hcov
      | cons c0 rest =>
        unfold checkCoupledD1CoverAux at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        have hc0_lo : (c0.qLo : ℝ) ≤ 0 := by exact_mod_cast hcov.1.1
        have hc0_hi : (0 : ℝ) ≤ (c0.qHi : ℝ) := by
          have := hall c0 List.mem_cons_self
          unfold checkCoupledD1CellQ at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact_mod_cast this.1.2.1.trans this.1.2.2.1
        have hq_eq : q = 0 := le_antisymm (by simpa using hle) hq0
        exact ⟨c0, List.mem_cons_self, by linarith, by linarith⟩
    · exact hex
  rcases hcell with ⟨c, hc_mem, hc_lo, hc_hi⟩
  have hc_ok := hall c hc_mem
  unfold checkCoupledD1CellQ at hc_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
  rcases hc_ok with ⟨⟨_, hqLo0, hqLoHi, hqHi1, _, _, hsPrev0⟩, hbranch⟩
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
    have hq_half : q ≤ 1 / 2 := hc_hi.trans hqHi_half
    set smLbQ : ℚ := max Fjm1Q c.sPrevLb
    have hsm_lb : (smLbQ : ℝ) ≤ Sjm1 := by
      dsimp only [smLbQ]; rw [Rat.cast_max]; exact max_le hFjm1_le (hcouple c hc_mem hhalf hc_hi)
    have hsm_nn : (0 : ℝ) ≤ (smLbQ : ℝ) := by
      dsimp only [smLbQ]; rw [Rat.cast_max]; exact le_trans (by exact_mod_cast hsPrev0) (le_max_right _ _)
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
      have h : (Sj_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.qLo : ℝ))) ≤
          (c1 : ℝ) + (1 - (alphaSq : ℝ)) * (1 - 2 * (c.qHi : ℝ)) * (smLbQ : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hbranch
        simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h'
      exact h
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
        have h1 := fin_prefix_split (j := j) (a := j - 2) (b := j - 1) (by omega) (by omega) t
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
        have h3 : t ⟨j - 2, by omega⟩ + tLast ≤ Sj - (Fjm2Q : ℝ) := by linarith
        have h4 : 0 ≤ (3 + (c.qHi : ℝ)) / 7 := by
          have : (0 : ℝ) ≤ (c.qHi : ℝ) := by exact_mod_cast hqLo0.trans hqLoHi
          linarith
        have h5 := mul_le_mul_of_nonneg_left h3 h4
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
    · -- `a.1 < j - 2`
      have ha_lt : a.1 < j - 2 := by omega
      have hbr_a := h_rest a.1 ha_lt
      have hsp_a := fin_prefix_split (j := j) (a := a.1) (b := j - 1) (by omega) (by omega) t
      have htail_a := hkz3_subblock_tail_sum_ge (a := a.1) (b := j - 1) (by omega) (by omega) t hpos hkz h3
      set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
      have hFa : (FaQ : ℝ) ≤ ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
        simpa [FaQ, apply_ite] using prefix_floor_le (t := t) (show a.1 < j by omega) hprev
      set ca : ℝ := (hkz3TailConst (j - 1 - a.1) : ℝ)
      have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConst_pos (L := j - 1 - a.1) (by omega))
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
        have hr : (c.qHi : ℝ) * ((Sjm1 - (FaQ : ℝ)) / ca) + (1 - q) * (Sj - Sjm1) =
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

/-- Rational cell for coupled `j = 3, d₁ = 2` (`p₀ ∈ [pLo, pHi]`, `p₀ + p₁ + p₂ ≤ 2`). -/
structure CoupledJ3D2CellQ where
  pLo : ℚ
  pHi : ℚ
  t0Lb : ℚ  -- certified lower bound on `t₀` valid for all `p₀ ≤ pHi` (e.g. `max F₁ (coupled_s1(pHi))`)
  deriving DecidableEq, Repr

def checkCoupledJ3D2CellQ (F1 c2 alphaSq S3_lb : ℚ) (c : CoupledJ3D2CellQ) : Bool :=
  let t0 := max F1 c.t0Lb
  decide (0 ≤ c.pLo ∧ c.pLo ≤ c.pHi ∧ c.pHi ≤ 1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1 ∧ 0 ≤ c.t0Lb ∧
    (S3_lb * (1 - (1 - alphaSq) * c.pLo / 4) ≤ c2 ∨
     S3_lb ≤ c2 + (1 - alphaSq) * (1 - c.pHi) * t0) ∧
    S3_lb ≤ c2 + (1 - alphaSq) * (1 - c.pHi / 4) * t0)

def checkCoupledJ3D2CoverAux (cur : ℚ) : List CoupledJ3D2CellQ → Bool
  | [] => decide (1 ≤ cur)
  | c :: rest => decide (c.pLo ≤ cur ∧ c.pLo ≤ c.pHi) && checkCoupledJ3D2CoverAux (max cur c.pHi) rest

def checkLiftJ3D2CoupledQ (F1 c2 alphaSq S3_lb : ℚ) (cells : List CoupledJ3D2CellQ) : Bool :=
  decide (0 ≤ F1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1) &&
  checkCoupledJ3D2CoverAux 0 cells &&
  cells.all (checkCoupledJ3D2CellQ F1 c2 alphaSq S3_lb)

private theorem exists_coupledJ3D2Cell_of_cover :
    ∀ {cells : List CoupledJ3D2CellQ} {cur : ℚ},
      checkCoupledJ3D2CoverAux cur cells = true →
      ∀ {p : ℝ}, (cur : ℝ) ≤ p → p ≤ 1 →
        p ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.pLo : ℝ) ≤ p ∧ p ≤ (c.pHi : ℝ)
  | [], cur, hchk, p, _, hp1 => by
    unfold checkCoupledJ3D2CoverAux at hchk
    have hle : (1 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hchk
    exact Or.inl (hp1.trans hle)
  | c :: rest, cur, hchk, p, hcur, hp1 => by
    unfold checkCoupledJ3D2CoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hpc : p ≤ (c.pHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hcur, hpc⟩
    · push Not at hpc
      have hmax : ((max cur c.pHi : ℚ) : ℝ) ≤ p := by rw [Rat.cast_max]; exact max_le hcur hpc.le
      rcases exists_coupledJ3D2Cell_of_cover hrest hmax hp1 with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.pHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- **Coupled `j = 3, d₁ = 2` HKZ-3 Lift (`lift_j3_d2_hkz3_coupled_sound`):**
Given `0 < t₀, t₁, t₂` with `3 t₀ ≤ 4 t₁`, `3 t₁ ≤ 4 t₂`, `t₀² ≤ 2 t₁ t₂`,
`p₀, p₁, p₂ ∈ [0, 1]` with `p₀ + p₁ + p₂ ≤ 2`, `F₁ ≤ t₀`, coupled lower bound
`c.t0Lb ≤ t₀` whenever `p₀ ≤ c.pHi`, and
`c2 ≤ α² (t₀ + t₁ + t₂) + (1 - α²) (p₀ t₀ + p₁ t₁ + p₂ t₂)`,
proves `(S3_lb : ℝ) ≤ t₀ + t₁ + t₂`! -/
theorem lift_j3_d2_hkz3_coupled_sound {F1 c2 alphaSq S3_lb : ℚ}
    {cells : List CoupledJ3D2CellQ}
    (hchk : checkLiftJ3D2CoupledQ F1 c2 alphaSq S3_lb cells = true)
    {t0 t1 t2 p0 p1 p2 : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hkz01 : 3 * t0 ≤ 4 * t1) (hkz12 : 3 * t1 ≤ 4 * t2) (h3 : t0 ^ 2 ≤ 2 * t1 * t2)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ 1) (_hp1 : 0 ≤ p1) (hp11 : p1 ≤ 1)
    (_hp2 : 0 ≤ p2) (hp21 : p2 ≤ 1) (hpsum : p0 + p1 + p2 ≤ 2)
    (hF1 : (F1 : ℝ) ≤ t0)
    (hcouple : ∀ c ∈ cells, p0 ≤ (c.pHi : ℝ) → (c.t0Lb : ℝ) ≤ t0)
    (hbind : (c2 : ℝ) ≤ (alphaSq : ℝ) * (t0 + t1 + t2) +
      (1 - (alphaSq : ℝ)) * (p0 * t0 + p1 * t1 + p2 * t2)) :
    (S3_lb : ℝ) ≤ t0 + t1 + t2 := by
  unfold checkLiftJ3D2CoupledQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hF10, hα0, hα1⟩, hcov⟩, hall⟩
  have hcell : ∃ c ∈ cells, (c.pLo : ℝ) ≤ p0 ∧ p0 ≤ (c.pHi : ℝ) := by
    rcases exists_coupledJ3D2Cell_of_cover hcov (by exact_mod_cast hp0) hp01 with hle | hex
    · cases cells with
      | nil => unfold checkCoupledJ3D2CoverAux at hcov; norm_num at hcov
      | cons c0 rest =>
        unfold checkCoupledJ3D2CoverAux at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        have hc0_lo : (c0.pLo : ℝ) ≤ 0 := by exact_mod_cast hcov.1.1
        have hc0_hi : (0 : ℝ) ≤ (c0.pHi : ℝ) := by
          have := hall c0 List.mem_cons_self
          unfold checkCoupledJ3D2CellQ at this
          simp only [decide_eq_true_eq] at this
          exact_mod_cast this.1.trans this.2.1
        have hp0_eq : p0 = 0 := le_antisymm (by simpa using hle) hp0
        exact ⟨c0, List.mem_cons_self, by linarith, by linarith⟩
    · exact hex
  rcases hcell with ⟨c, hc_mem, hc_lo, hc_hi⟩
  have hc_ok := hall c hc_mem
  unfold checkCoupledJ3D2CellQ at hc_ok
  simp only [decide_eq_true_eq] at hc_ok
  rcases hc_ok with ⟨hpLo0, hpLoHi, hpHi1, _, _, ht0Lb0, hbr1, hbr2⟩
  set S3 : ℝ := t0 + t1 + t2
  have hS3_pos : 0 < S3 := by linarith
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set t0LbQ : ℚ := max F1 c.t0Lb
  have ht0_lb : (t0LbQ : ℝ) ≤ t0 := by
    dsimp only [t0LbQ]; rw [Rat.cast_max]; exact max_le hF1 (hcouple c hc_mem hc_hi)
  have ht0_nn : (0 : ℝ) ≤ (t0LbQ : ℝ) := by
    dsimp only [t0LbQ]; rw [Rat.cast_max]; exact le_trans (by exact_mod_cast hF10) (le_max_left _ _)
  have hpLo0R : (0 : ℝ) ≤ (c.pLo : ℝ) := by exact_mod_cast hpLo0
  have hpHi1R : (c.pHi : ℝ) ≤ 1 := by exact_mod_cast hpHi1
  by_cases h12 : t2 ≤ t1
  · -- Branch 1 (`t2 ≤ t1`): `p₀ t₀ + p₁ t₁ + p₂ t₂ ≤ (1 - p₀/4) S₃` AND `≤ S₃ - (1 - p₀) t₀`
    have hpt_a : p0 * t0 + p1 * t1 + p2 * t2 ≤ S3 - (1 - p0) * t0 := by
      have h1 : p1 * t1 + p2 * t2 ≤ t1 + t2 := by nlinarith
      linarith
    have hpt_b : p0 * t0 + p1 * t1 + p2 * t2 ≤ (1 - p0 / 4) * S3 := by
      have h12_sum : p1 * t1 + p2 * t2 ≤ t1 + (1 - p0) * t2 := by nlinarith
      have hadj3 : 4 * (t0 + t1) ≤ 3 * S3 := by
        by_cases hcase : 4 * t0 ≤ 5 * t1
        · linarith
        · push Not at hcase; nlinarith
      nlinarith
    rcases hbr1 with hbr1a | hbr1b
    · have hbrR : (S3_lb : ℝ) * (1 - (1 - (alphaSq : ℝ)) * (c.pLo : ℝ) / 4) ≤ (c2 : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hbr1a; push_cast at h; exact h
      have hden_pos : 0 < 1 - (1 - (alphaSq : ℝ)) * (c.pLo : ℝ) / 4 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hpt_b (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      have hstep : (1 - (alphaSq : ℝ)) * (c.pLo : ℝ) / 4 * S3 ≤ (1 - (alphaSq : ℝ)) * (p0 / 4) * S3 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hS3_pos.le
      have hcomb : (S3_lb : ℝ) * (1 - (1 - (alphaSq : ℝ)) * (c.pLo : ℝ) / 4) ≤
          S3 * (1 - (1 - (alphaSq : ℝ)) * (c.pLo : ℝ) / 4) := by linarith
      exact le_of_mul_le_mul_right hcomb hden_pos
    · have hbrR : (S3_lb : ℝ) ≤ (c2 : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ)) * (t0LbQ : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hbr1b
        simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one] using h
      have hmul := mul_le_mul_of_nonneg_left hpt_a (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      have hstep1 : (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ)) * (t0LbQ : ℝ) ≤
          (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ)) * t0 :=
        mul_le_mul_of_nonneg_left ht0_lb (by nlinarith)
      have hstep2 : (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ)) * t0 ≤
          (1 - (alphaSq : ℝ)) * (1 - p0) * t0 :=
        mul_le_mul_of_nonneg_right (by nlinarith) ht0.le
      linarith
  · -- Branch 2 (`t1 < t2`): `p₀ t₀ + p₁ t₁ + p₂ t₂ ≤ S₃ - (1 - p₀/4) t₀`
    push Not at h12
    have hpt_c : p0 * t0 + p1 * t1 + p2 * t2 ≤ S3 - (1 - p0 / 4) * t0 := by
      have h12_sum : p1 * t1 + p2 * t2 ≤ (1 - p0) * t1 + t2 := by nlinarith
      nlinarith
    have hbrR : (S3_lb : ℝ) ≤ (c2 : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ) / 4) * (t0LbQ : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hbr2
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have hmul := mul_le_mul_of_nonneg_left hpt_c (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
    have hstep1 : (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ) / 4) * (t0LbQ : ℝ) ≤
        (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ) / 4) * t0 :=
      mul_le_mul_of_nonneg_left ht0_lb (by nlinarith)
    have hstep2 : (1 - (alphaSq : ℝ)) * (1 - (c.pHi : ℝ) / 4) * t0 ≤
        (1 - (alphaSq : ℝ)) * (1 - p0 / 4) * t0 :=
      mul_le_mul_of_nonneg_right (by nlinarith) ht0.le
    linarith

end MultiLevelPrefixCoupling

end LonelyRunner.Rank3FlatShiftN3

