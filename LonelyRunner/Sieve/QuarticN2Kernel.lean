module

public import LonelyRunner.Sieve.QuarticIgnitionBridge

@[expose] public section

/-!
# Wave N2 Pure-Kernel Quartic Analytic Push & Sharded Delta Module (`QuarticN2Kernel`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`,
`0` `hcell`, `0` `hcone`) module layered cleanly on top of `QuarticIgnitionBridge.lean`,
`Hkz3Pooling.lean`, `ColoopLambdaShift.lean`, and `QuarticColoopBridge.lean`, strictly following
`ideas/RESEARCH_n1b_analytic_push.md` and `ideas/RESEARCH_n1c_k20_21_close.md`:

1. **§1  `SubmodularFlatUniqueness`:**
   - `unique_rank2_flat_submodular`: for coloop-free core `F = (coloopSet V)ᶜ` of rank
     `r_F = j - s + 1 ≥ 5` (`j - s ≥ 4`), any two distinct rank-2 flats `G₁ ≠ G₂ ⊆ F`
     with `|G₁ ∩ G₂| ≤ 1` satisfy `|G₁| + |G₂| ≤ n - j + 2`, so any rank-2 flat with
     `|G_*| ≥ (n - j) / 2 + 2` is strictly unique.
   - `non_superset_flat_card_submodular`: for any rank-`ρ` flat `H ⊆ F` not containing `G_*`,
     bounds both `|H| ≤ n + ρ - j - k_*` (when `|H ∩ G_*| ≤ 1`, `ρ ≤ j - s - 2`) and
     unconditionally `|H \ G_*| ≤ n + ρ - j - 1 - k_*` (when `(H ∩ G_*).Nonempty`, `ρ ≤ j - s - 1`).
2. **§2  `Hkz3AnisoLift`:**
   - `anisotropic_babai_subspace_bound` (3-line Pythagoras via `D_α` deformation, ZERO basis
     re-reduction!): for `L_j = E₁ ⊕_⊥ E₂` (`0 < α ≤ 1`, `dim E₁ = d₁ ∈ {1, 2}`),
     `4 ‖P_{E₁} y‖² ≤ α² S_j + (1 - α²) ∑_{top d₁} t_i` and `4 ‖y‖² ≤ (1 / α²)(...)`.
   - 2-line inductive `hkz3_tail_sum_ge` (`c_tail(1)=1, c_tail(2)=7/4, c_tail(3)=29/12,
     c_tail(L)=1+(3/4) c_tail(L-1)`) and `hkz3_adj_sum_ge` (`c_adj(2)=1, c_adj(3)=4/3,
     c_adj(L)=1+(3/7)(c_tail(L-1)-1)`).
   - `lift_aniso1_hkz3_sound`, exact `(a, b)` `lift_aniso2_hkz3_exact_sound`, and coupled
     `j = 1 / j = 2` `lift_j2_hkz3_coupled_sound` (Theorem B).
3. **§3  `Rank2FlatShift`:**
   - Master shifted-leverage theorem `sum_shiftedLeverage_general_le` generalizing
     `ColoopLambdaShift.coloopShiftMap` to an arbitrary subset/rank-2 flat `G_*` (`dim E₁ = 1`
     at `λ = 1`, `dim E₁ = 2` at `λ = 0`, plus direct `dim E₁ = 2` on `s = j - 1` and `s = j - 2`).
   - Decidable rational checker `checkRppN2CellQ` and `QuarticRppN2Entry` supporting exact `sMax`.
4. **§4  `Stage2Tail`:**
   - `stage2_tailGe_classWeight_closed` (Theorem S2-A, reusing `tail_ge_of_tailGe`: `ρ_hi * W_hi < W_cut`).
   - `stage2_lagrange_tailLe_closed` (Theorem S2-B: 4-block partition `A, B_blk, D, E` with
     `μ_A = max(μ_C, μ_T)` reusing existing `LagrangeMinCert` / `LagrangeMoutCert` tables) +
     telescoping `TailLe / TailGe` cascade checker for Stage-2.
5. **§5  Composable Sharded Delta Endpoint:**
   - `log_speedProd_lt_of_n2_sharded_round`, `log_speedProd_lt_of_n2_sharded_ladder`, and
     `lonelyRunnerPosInt_N2_of_primeCert` enabling 16 independent `W`-interval shard files per `k`.
-/

namespace LonelyRunner.QuarticN2Kernel

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.Voronoi2DPooling
open LonelyRunner.TorusRpp
open LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore
open LonelyRunner.PddWaste
open LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticIgnitionBridge

/-! ## §1  Submodular Flat Uniqueness (`ideas/RESEARCH_n1b_analytic_push.md §2.1`) -/

section SubmodularFlatUniqueness

variable {n : ℕ}

/-- Uniqueness threshold `(n - j) / 2 + 2`: any rank-2 flat `G_* ⊆ F` with `|G_*| ≥ kUniq`
cannot coexist with another distinct rank-2 flat `G₂ ⊆ F` of size `≥ kUniq` meeting `G_*` in at
most one coordinate (when `j - s ≥ 4`). -/
def kUniqRank2Submod (n j : ℕ) : ℕ :=
  (n - j) / 2 + 2

/-- Upper bound on `|H|` for a non-superset rank-`ρ` flat `H ⊆ F` meeting `G_*` in at most one
coordinate (`|G_*| ≥ kStar`). -/
def maxNonSupCardSubmod (n j s kStar rho : ℕ) : ℕ :=
  if rho ≤ j - s - 2 then n + rho - j - kStar else n - s - kStar

/-- Unconditional upper bound on `|H \ G_*|` for a non-superset rank-`ρ` flat `H ⊆ F` with
`(H ∩ G_*).Nonempty` (`|G_*| ≥ kStar`). Valid without any `no_par` assumption! -/
def maxNonSupSdiffCardSubmod (n j s kStar rho : ℕ) : ℕ :=
  if rho ≤ j - s - 1 then n + rho - j - 1 - kStar else n - s - kStar

/-- Helper: `matroidRank V Finset.univ = finrank ℝ V`. -/
theorem matroidRank_univ_eq_finrank (V : Submodule ℝ (Fin n → ℝ)) :
    matroidRank V Finset.univ = Module.finrank ℝ V := by
  unfold matroidRank
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Finset.univ → ℝ) :=
    { toFun := restrictToF Finset.univ
      map_add' := (restrictToF Finset.univ).map_add'
      map_smul' := (restrictToF Finset.univ).map_smul'
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Module.finrank ℝ (V.map e.toLinearMap) = Module.finrank ℝ V
  exact LinearEquiv.finrank_map_eq e V

/-- Helper: in a subspace `V` containing a strictly positive vector `v`, every nonempty subset
`A : Finset (Fin n)` has `1 ≤ matroidRank V A` (i.e. `V` is loop-free). -/
theorem one_le_matroidRank_of_pos_real {V : Submodule ℝ (Fin n → ℝ)}
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {A : Finset (Fin n)} (hA : A.Nonempty) :
    1 ≤ matroidRank V A := by
  rcases hA with ⟨i₀, hi₀⟩
  have hmem : restrictToF A v ∈ V.map (restrictToF A) := ⟨v, hvV, rfl⟩
  have hne : restrictToF A v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i₀, hi₀⟩
    exact (hv i₀).ne' this
  have hnt : Nontrivial (V.map (restrictToF A)) := ⟨⟨⟨_, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- Core rank identity: `(coloopSet V).card + matroidRank V (coloopSet V)ᶜ = finrank ℝ V`. -/
theorem coloop_card_add_core_rank (V : Submodule ℝ (Fin n → ℝ)) :
    (coloopSet V).card + matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V := by
  have h := matroidRank_union_coloops V Finset.univ
  have hdiff : Finset.univ \ coloopSet V = (coloopSet V)ᶜ := by ext i; simp
  rw [matroidRank_univ_eq_finrank, Finset.univ_inter, hdiff] at h
  omega

/-- Core proper-subset cardinality bound: in the coloop-free core `F = (coloopSet V)ᶜ` of a
subspace `V` (`finrank ℝ V = j + 1`), every subset `A ⊆ F` with `matroidRank V A < matroidRank V F`
satisfies `A.card + 2 ≤ n - j + matroidRank V A`. -/
theorem card_le_of_subset_core_rank_lt {j : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {A : Finset (Fin n)} (hAF : A ⊆ (coloopSet V)ᶜ)
    (hA_rk : matroidRank V A < matroidRank V (coloopSet V)ᶜ) :
    A.card + 2 ≤ n - j + matroidRank V A := by
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : S.card + matroidRank V F = j + 1 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hF_card : F.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hFA_card : (F \ A).card = F.card - A.card := Finset.card_sdiff_of_subset hAF
  have hstrict : matroidRank V F + 1 ≤ matroidRank V A + (F \ A).card := by
    by_contra hlt
    push Not at hlt
    have hFA_ne : (F \ A).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hEq : A = F := Finset.Subset.antisymm hAF hemp
      rw [hEq] at hA_rk; omega
    rcases hFA_ne with ⟨i₀, hi₀⟩
    have hi₀F : i₀ ∈ F := (Finset.mem_sdiff.mp hi₀).1
    have hi₀notA : i₀ ∉ A := (Finset.mem_sdiff.mp hi₀).2
    have hB_sub : F.erase i₀ = A ∪ ((F \ A).erase i₀) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxne, hxF⟩
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr ⟨hxne, hxF, hxA⟩
      · rintro (hxA | ⟨hxne, hxF, _⟩)
        · exact ⟨fun h => hi₀notA (h ▸ hxA), hAF hxA⟩
        · exact ⟨hxne, hxF⟩
    have hsm1 := submodular_subspace_rank V A ((F \ A).erase i₀)
    have hdisj_rk : matroidRank V (F.erase i₀) ≤ matroidRank V A + ((F \ A).erase i₀).card := by
      rw [hB_sub]
      have hcard_le := matroidRank_le_card V ((F \ A).erase i₀)
      omega
    have herase_card : ((F \ A).erase i₀).card + 1 = (F \ A).card :=
      Finset.card_erase_add_one hi₀
    have hrk_Fer : matroidRank V (F.erase i₀) < matroidRank V F := by omega
    have hUi_sdiff : (Finset.univ.erase i₀) \ S = F.erase i₀ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl, F]
    have hUi_inter : (Finset.univ.erase i₀) ∩ S = S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun hxS => ⟨fun h => (Finset.mem_compl.mp hi₀F) (h ▸ hxS), hxS⟩⟩
    have hrk_Ui := matroidRank_union_coloops V (Finset.univ.erase i₀)
    rw [hUi_inter, hUi_sdiff] at hrk_Ui
    let Ui : Finset (Fin n) := Finset.univ.erase i₀
    let f : V →ₗ[ℝ] (Ui → ℝ) := (restrictToF Ui).domRestrict V
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_domRestrict] at hrn
    change matroidRank V (Finset.univ.erase i₀) + Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ V at hrn
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by omega
    have hker_nontriv : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨⟨x, hxV⟩, hx_ker⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker f)
    have hx_zero_ne : ∀ k ≠ i₀, x k = 0 := by
      intro k hk
      have hmem : (⟨x, hxV⟩ : V) ∈ LinearMap.ker f := hx_ker
      rw [LinearMap.mem_ker] at hmem
      exact congrFun hmem ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    have hxi₀_ne : x i₀ ≠ 0 := by
      intro h0
      apply hx_ne
      apply Subtype.ext; apply Subtype.ext
      ext k
      by_cases hk : k = i₀
      · rw [hk]; exact h0
      · exact hx_zero_ne k hk
    have hsingle : Pi.single i₀ (1 : ℝ) ∈ V := by
      have heq : Pi.single i₀ (1 : ℝ) = (x i₀)⁻¹ • x := by
        ext k
        by_cases hk : k = i₀
        · subst hk; simp [hxi₀_ne]
        · simp [Pi.single_eq_of_ne hk, hx_zero_ne k hk]
      rw [heq]
      exact V.smul_mem _ hxV
    exact (Finset.mem_compl.mp hi₀F) (mem_coloopSet.mpr hsingle)
  have hA_le_F : A.card ≤ F.card := Finset.card_le_card hAF
  have hS_le_n : S.card ≤ n := by
    have := Finset.card_le_univ S; simpa using this
  omega

/-- **Submodular Rank-2 Flat Sum Bound (`rank2_flat_sum_card_le_submodular`):**
In the coloop-free core `F = (coloopSet V)ᶜ` of a loop-free subspace `V` (`finrank ℝ V = j + 1`,
`v ∈ V` strictly positive) with `j - s ≥ 4` (i.e. `r_F = j - s + 1 ≥ 5`), any two rank-2 flats
`G₁, G₂ ⊆ F` with `(G₁ ∩ G₂).card ≤ 1` satisfy `G₁.card + G₂.card ≤ n - j + 2`. -/
theorem rank2_flat_sum_card_le_submodular {j : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    (hj_s : 4 ≤ j - (coloopSet V).card)
    {G₁ G₂ : Finset (Fin n)}
    (hG₁F : G₁ ⊆ (coloopSet V)ᶜ) (hG₂F : G₂ ⊆ (coloopSet V)ᶜ)
    (hG₁_rk : matroidRank V G₁ = 2) (hG₂_rk : matroidRank V G₂ = 2)
    (hinter : (G₁ ∩ G₂).card ≤ 1) :
    G₁.card + G₂.card ≤ n - j + 2 := by
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : S.card + matroidRank V F = j + 1 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hU_sub : G₁ ∪ G₂ ⊆ F := Finset.union_subset hG₁F hG₂F
  have hsm := submodular_subspace_rank V G₁ G₂
  have hS_le_j : S.card + 4 ≤ j := by omega
  have hU_rk_lt : matroidRank V (G₁ ∪ G₂) < matroidRank V F := by omega
  have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
  have hie := Finset.card_union_add_card_inter G₁ G₂
  by_cases hemp : (G₁ ∩ G₂).card = 0
  · omega
  · have hne : (G₁ ∩ G₂).Nonempty := Finset.card_pos.mp (by omega)
    have hrk_i : 1 ≤ matroidRank V (G₁ ∩ G₂) := one_le_matroidRank_of_pos_real hv hvV hne
    omega

/-- **Submodular Rank-2 Flat Uniqueness (`unique_rank2_flat_submodular`):**
Under `j - s ≥ 4` (core rank `r_F = j - s + 1 ≥ 5`) and loop-freeness (`v ∈ V, v > 0`),
if `G₁, G₂ ⊆ F` are closed rank-2 flats in `F` (so `G₁ ≠ G₂` implies `matroidRank V (G₁ ∩ G₂) ≤ 1`),
and `V` has no rank-1 parallel class of size `≥ 2` in `F` (more generally `(G₁ ∩ G₂).card ≤ 1`
whenever `G₁ ≠ G₂`), then any two rank-2 flats of size `≥ (n - j) / 2 + 2` must be EQUAL! -/
theorem unique_rank2_flat_submodular {j : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    (hj_s : 4 ≤ j - (coloopSet V).card)
    {G₁ G₂ : Finset (Fin n)}
    (hG₁F : G₁ ⊆ (coloopSet V)ᶜ) (hG₂F : G₂ ⊆ (coloopSet V)ᶜ)
    (hG₁_rk : matroidRank V G₁ = 2) (hG₂_rk : matroidRank V G₂ = 2)
    (hG₁_big : kUniqRank2Submod n j ≤ G₁.card) (hG₂_big : kUniqRank2Submod n j ≤ G₂.card)
    (hinter_of_ne : G₁ ≠ G₂ → (G₁ ∩ G₂).card ≤ 1) :
    G₁ = G₂ := by
  by_contra hne
  have hsum := rank2_flat_sum_card_le_submodular V hV_dim hv hvV hj_s hG₁F hG₂F hG₁_rk hG₂_rk
    (hinter_of_ne hne)
  unfold kUniqRank2Submod at hG₁_big hG₂_big
  omega

/-- **Non-Superset Flat Cardinality Bound (`non_superset_flat_card_submodular`):**
Let `G_* ⊆ F = (coloopSet V)ᶜ` be a rank-2 flat with `kStar ≤ G_*.card`, and let `H ⊆ F` be any
rank-`ρ` subset NOT containing `G_*` (with `G_*` closed in `F`, or simply `matroidRank V (H ∩ G_*) ≤ 1`,
and `matroidRank V H = ρ`):
1. If `H ∩ G_* = ∅` and `ρ ≤ j - s - 2`: `H.card ≤ n + ρ - j - kStar` (unconditional!).
2. If `(H ∩ G_*).card ≤ 1` and `ρ ≤ j - s - 2`: `H.card ≤ n + ρ - j - kStar`.
3. **Unconditional decomposition (NO `no_par` needed!):** If `(H ∩ G_*).Nonempty` and
   `ρ ≤ j - s - 1` (with `matroidRank V (H ∩ G_*) = 1`), then
   `(H \ G_*).card + kStar ≤ n + ρ - j - 1` (so `(H \ G_*).card ≤ n + ρ - j - 1 - kStar`).
4. For arbitrary `H ⊆ F` (including `ρ = j - s`): `(H \ G_*).card + kStar ≤ n - (coloopSet V).card`. -/
theorem non_superset_flat_card_submodular {j kStar rho : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (hV_dim : Module.finrank ℝ V = j + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {Gstar H : Finset (Fin n)}
    (hGF : Gstar ⊆ (coloopSet V)ᶜ) (hHF : H ⊆ (coloopSet V)ᶜ)
    (hG_rk : matroidRank V Gstar = 2) (hG_card : kStar ≤ Gstar.card)
    (hH_rk : matroidRank V H = rho) :
    ((H ∩ Gstar).card ≤ 1 → rho + (coloopSet V).card + 2 ≤ j →
      H.card + kStar ≤ n + rho - j) ∧
    ((H ∩ Gstar).Nonempty → rho + (coloopSet V).card + 1 ≤ j →
      (H \ Gstar).card + kStar + 1 ≤ n + rho - j) ∧
    ((H \ Gstar).card + kStar ≤ n - (coloopSet V).card) := by
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : S.card + matroidRank V F = j + 1 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hU_sub : H ∪ Gstar ⊆ F := Finset.union_subset hHF hGF
  have hsm := submodular_subspace_rank V H Gstar
  have hie := Finset.card_union_add_card_inter H Gstar
  have hsdiff_eq : (H \ Gstar).card + Gstar.card = (H ∪ Gstar).card := by
    have hunion : (H \ Gstar) ∪ Gstar = H ∪ Gstar := Finset.sdiff_union_self_eq_union
    rw [← hunion, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
  have hF_card : F.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hU_le_F : (H ∪ Gstar).card ≤ F.card := Finset.card_le_card hU_sub
  have hj_le_n : j + 1 ≤ n := by
    have hle := Submodule.finrank_le V
    rw [hV_dim, Module.finrank_pi, Fintype.card_fin] at hle
    exact hle
  refine ⟨?_, ?_, by omega⟩
  · intro hinter hrho
    change rho + S.card + 2 ≤ j at hrho
    have hU_rk_lt : matroidRank V (H ∪ Gstar) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    by_cases hemp : (H ∩ Gstar).card = 0
    · omega
    · have hne : (H ∩ Gstar).Nonempty := Finset.card_pos.mp (by omega)
      have hrk_i : 1 ≤ matroidRank V (H ∩ Gstar) := one_le_matroidRank_of_pos_real hv hvV hne
      omega
  · intro hne hrho
    change rho + S.card + 1 ≤ j at hrho
    have hrk_i : 1 ≤ matroidRank V (H ∩ Gstar) := one_le_matroidRank_of_pos_real hv hvV hne
    have hU_rk_lt : matroidRank V (H ∪ Gstar) < matroidRank V F := by omega
    have hU_card := card_le_of_subset_core_rank_lt V hV_dim hU_sub hU_rk_lt
    omega

end SubmodularFlatUniqueness

/-! ## §2  Anisotropic Babai Rounding & HKZ-3 Tail/Adjacent Lifts (`ideas/RESEARCH_n1b_analytic_push.md §2.2–2.3`) -/

section Hkz3AnisoLift

variable {n : ℕ}

/-- Anisotropic diagonal deformation `D_α(x) = x + (1 / α - 1) • P_{E₁}(x)` on `EuclideanSpace ℝ (Fin n)`.
Scales components in `E₁` by `1 / α` and leaves components in `E₁ᗮ` unchanged. -/
noncomputable def anisoDeform (E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.id + (1 / α - 1) • E₁.starProjection.toLinearMap

/-- **3-Line Pythagoras for `anisoDeform` (`norm_sq_anisoDeform`):**
`‖D_α(x)‖² = ‖x‖² + (1 / α² - 1) * ‖P_{E₁}(x)‖²`. -/
theorem norm_sq_anisoDeform (E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {α : ℝ} (hα : α ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ‖anisoDeform E₁ α x‖ ^ 2 =
      ‖x‖ ^ 2 + (1 / α ^ 2 - 1) * ‖E₁.starProjection x‖ ^ 2 := by
  set x₁ := E₁.starProjection x
  set x₂ := x - x₁
  have hx_eq : x = x₁ + x₂ := (add_sub_cancel x₁ x).symm
  have hD_eq : anisoDeform E₁ α x = (1 / α) • x₁ + x₂ := by
    simp only [anisoDeform, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, x₁, x₂]
    module
  have horth : inner ℝ x₁ x₂ = 0 :=
    (Submodule.mem_orthogonal E₁ x₂).mp (Submodule.sub_starProjection_mem_orthogonal x) x₁
      (Submodule.starProjection_apply_mem E₁ x)
  have hx_norm : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    conv_lhs => rw [hx_eq]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hD_norm : ‖anisoDeform E₁ α x‖ ^ 2 = (1 / α) ^ 2 * ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [hD_eq, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hD_norm, hx_norm]
  field_simp [hα]
  ring

/-- Immediate consequences of `norm_sq_anisoDeform` for `0 < α ≤ 1`:
`‖P_{E₁}(x)‖² ≤ α² * ‖D_α(x)‖²` and `‖x‖² ≤ ‖D_α(x)‖²`. -/
theorem norm_proj_and_full_le_anisoDeform (E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖E₁.starProjection x‖ ^ 2 ≤ α ^ 2 * ‖anisoDeform E₁ α x‖ ^ 2 ∧
    ‖x‖ ^ 2 ≤ ‖anisoDeform E₁ α x‖ ^ 2 := by
  have hid := norm_sq_anisoDeform E₁ hα0.ne' x
  have hproj_le : ‖E₁.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    set x₁ := E₁.starProjection x
    set x₂ := x - x₁
    have horth : inner ℝ x₁ x₂ = 0 :=
      (Submodule.mem_orthogonal E₁ x₂).mp (Submodule.sub_starProjection_mem_orthogonal x) x₁
        (Submodule.starProjection_apply_mem E₁ x)
    have hx_norm : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      conv_lhs => rw [show x = x₁ + x₂ from (add_sub_cancel x₁ x).symm]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖x₂‖]
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hα2_le1 : α ^ 2 ≤ 1 := by nlinarith
  have hcoeff_nn : 0 ≤ 1 / α ^ 2 - 1 := by
    rw [sub_nonneg, one_le_div hα2_pos]; exact hα2_le1
  have hmul : α ^ 2 * ‖anisoDeform E₁ α x‖ ^ 2 =
      α ^ 2 * ‖x‖ ^ 2 + (1 - α ^ 2) * ‖E₁.starProjection x‖ ^ 2 := by
    rw [hid]; field_simp [hα0.ne']
  constructor
  · nlinarith
  · rw [hid]
    linarith [mul_nonneg hcoeff_nn (sq_nonneg ‖E₁.starProjection x‖)]

/-- Parseval trace identity: for pairwise orthogonal nonzero vectors `g : Fin j → E` spanning `K`
and any subspace `E₁ ≤ K`, setting `p i = ‖E₁.starProjection (g i)‖² / ‖g i‖²` satisfies
`p i ∈ [0, 1]` and `∑ i, p i = (Module.finrank ℝ E₁ : ℝ)`. -/
theorem sum_proj_fraction_eq_finrank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (g : Fin j → E)
    (hg_pos : ∀ i, 0 < ‖g i‖ ^ 2)
    (horth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (g i) (g k) = 0)
    (E₁ : Submodule ℝ E) (hE₁ : E₁ ≤ Submodule.span ℝ (Set.range g)) :
    (∀ i, 0 ≤ ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 ∧
          ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 ≤ 1) ∧
    ∑ i : Fin j, ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 = (Module.finrank ℝ E₁ : ℝ) := by
  have hg_norm_pos : ∀ i, 0 < ‖g i‖ := fun i => by
    have h := hg_pos i; nlinarith [norm_nonneg (g i)]
  have horth_ne : ∀ i k : Fin j, i ≠ k → inner ℝ (g i) (g k) = 0 := by
    intro i k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact horth h
    · rw [real_inner_comm]; exact horth h
  let u : Fin j → E := fun i => (‖g i‖)⁻¹ • g i
  have hu_on : Orthonormal ℝ u := by
    refine ⟨fun i => ?_, fun {i k} hne => ?_⟩
    · simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hg_norm_pos i)]
      exact inv_mul_cancel₀ (hg_norm_pos i).ne'
    · simp only [u, real_inner_smul_left, real_inner_smul_right, horth_ne i k hne, mul_zero]
  let K := Submodule.span ℝ (Set.range g)
  have hspan_u : Submodule.span ℝ (Set.range u) = K := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have heq : g i = ‖g i‖ • u i := by
        simp [u, smul_smul, mul_inv_cancel₀ (hg_norm_pos i).ne']
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hu_mem : ∀ i, u i ∈ K := fun i => hspan_u ▸ Submodule.subset_span ⟨i, rfl⟩
  let uK : Fin j → K := fun i => ⟨u i, hu_mem i⟩
  have huK_on : Orthonormal ℝ uK := hu_on
  have huK_li : LinearIndependent ℝ uK := huK_on.linearIndependent
  have huK_span : ⊤ ≤ Submodule.span ℝ (Set.range uK) := by
    rintro ⟨x, hx⟩ _
    rw [← hspan_u] at hx
    have hmap : (Submodule.span ℝ (Set.range uK)).map K.subtype = Submodule.span ℝ (Set.range u) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  let bK : OrthonormalBasis (Fin j) ℝ K := OrthonormalBasis.mk huK_on huK_span
  let bE₁ : OrthonormalBasis (Fin (Module.finrank ℝ E₁)) ℝ E₁ := stdOrthonormalBasis ℝ E₁
  constructor
  · intro i
    refine ⟨div_nonneg (sq_nonneg _) (hg_pos i).le, (div_le_one (hg_pos i)).mpr ?_⟩
    have h1 := E₁.norm_starProjection_apply_le (g i)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have hterm : ∀ i : Fin j,
        ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 =
          ∑ a : Fin (Module.finrank ℝ E₁), (inner ℝ (u i) (bE₁ a : E)) ^ 2 := by
      intro i
      have hproj_u : E₁.starProjection (u i) = (‖g i‖)⁻¹ • E₁.starProjection (g i) := by
        simp [u]
      have hnorm_u : ‖E₁.starProjection (u i)‖ ^ 2 = ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 := by
        rw [hproj_u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hg_norm_pos i), mul_pow,
          inv_pow, div_eq_inv_mul]
      rw [← hnorm_u]
      let w : E₁ := E₁.orthogonalProjectionOnto (u i)
      have hw_norm : ‖E₁.starProjection (u i)‖ ^ 2 = ‖w‖ ^ 2 := rfl
      rw [hw_norm, ← bE₁.sum_sq_inner_right w]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : inner ℝ (bE₁ a) w = inner ℝ (u i) (bE₁ a : E) := by
        rw [real_inner_comm]
        change inner ℝ (E₁.starProjection (u i)) (bE₁ a : E) = inner ℝ (u i) (bE₁ a : E)
        have hsub : inner ℝ (u i - E₁.starProjection (u i)) (bE₁ a : E) = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal E₁ _).mp (Submodule.sub_starProjection_mem_orthogonal (u i))
            (bE₁ a : E) (bE₁ a).2
        rw [inner_sub_left] at hsub
        linarith
      rw [hinner]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum_a : ∀ a : Fin (Module.finrank ℝ E₁),
        ∑ i : Fin j, (inner ℝ (u i) (bE₁ a : E)) ^ 2 = 1 := by
      intro a
      let eaK : K := ⟨(bE₁ a : E), hE₁ (bE₁ a).2⟩
      have hparse := bK.sum_sq_inner_right eaK
      have hea_norm : ‖eaK‖ ^ 2 = 1 := by
        have h1 : ‖bE₁ a‖ = 1 := bE₁.orthonormal.1 a
        change ‖(bE₁ a : E)‖ ^ 2 = 1
        have h2 : ‖(bE₁ a : E)‖ = 1 := h1
        rw [h2]; norm_num
      rw [hea_norm] at hparse
      have hcongr : ∀ i : Fin j, inner ℝ (bK i) eaK = inner ℝ (u i) (bE₁ a : E) := fun i => by
        rw [OrthonormalBasis.coe_mk]
        rfl
      simp_rw [hcongr] at hparse
      exact hparse
    simp_rw [hsum_a]
    simp

/-- **Anisotropic Babai Subspace Bound (`anisotropic_babai_subspace_bound`, ZERO Basis Re-Reduction!):**
For any positive metric `q`, subspace `V` (`v ∈ V`), `j` integer vectors `z : Fin j → Fin n → ℤ`
in `V` with `wInner q`-orthogonal Gram–Schmidt vectors `bStar : Fin j → Fin n → ℝ` spanning
`L_j = V ⊓ wOrthogonal q v` (`t_i = wNormSq q (bStar i) > 0`), any subspace
`E₁ ≤ weightedSubspace q hq L_j`, and any anisotropy parameter `0 < α ≤ 1`:
for EVERY `θ ∈ V`, running `WeightedRounding.babai_nearest_plane` directly on `D_α(Φ(wProjOff q v (z i)))`
produces an integer vector `z_sum : Fin n → ℤ` with `y := wProjOff q v (θ - z_sum) ∈ L_j` such that
1. `4 * ‖E₁.starProjection (Φ y)‖² ≤ α² * S_j + (1 - α²) * ∑ i, p_i * t_i`, and
2. `4 * wNormSq q y ≤ (1 / α²) * (α² * S_j + (1 - α²) * ∑ i, p_i * t_i)`,
where `S_j = ∑ i, t_i` and `p_i = ‖E₁.starProjection (Φ (bStar i))‖² / t_i ∈ [0, 1]` satisfies
`∑ i, p_i = finrank ℝ E₁`! -/
theorem anisotropic_babai_subspace_bound {j : ℕ}
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin j → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : v ∈ V)
    (hzV : ∀ i, (fun s => (z i s : ℝ)) ∈ V)
    (hV_span : V ≤ Submodule.span ℝ
      (insert v (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i, 0 < wNormSq q (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q v (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hE₁ : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q v))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {θ : Fin n → ℝ} (hθ : θ ∈ V) :
    let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
    let p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    (∑ i : Fin j, p i = (Module.finrank ℝ E₁ : ℝ)) ∧
    ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q v (θ - fun s => (z_sum s : ℝ))
      4 * ‖E₁.starProjection (weightEquiv q hq y)‖ ^ 2 ≤
        α ^ 2 * (∑ i : Fin j, t i) + (1 - α ^ 2) * (∑ i : Fin j, p i * t i) ∧
      4 * wNormSq q y ≤
        (1 / α ^ 2) * (α ^ 2 * (∑ i : Fin j, t i) + (1 - α ^ 2) * (∑ i : Fin j, p i * t i)) := by
  intro t p
  let Φ := weightEquiv q hq
  let b0 : Fin j → Fin n → ℝ := fun i => wProjOff q v (fun s => (z i s : ℝ))
  let b : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (b0 i)
  let g : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (bStar i)
  have hg_norm : ∀ i, ‖g i‖ ^ 2 = t i := fun i => (wNormSq_eq_norm_sq q hq (bStar i)).symm
  have hg_pos : ∀ i, 0 < ‖g i‖ ^ 2 := fun i => by rw [hg_norm]; exact hb_pos i
  have hg_orth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (g i) (g k) = 0 := fun i k hik => by
    rw [← wInner_eq_inner q hq]; exact horth hik
  have hgs_E : ∀ k : Fin j, b k - g k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}) := by
    intro k
    have hk := Submodule.mem_map_of_mem (f := Φ.toLinearMap) (hgs k)
    rw [Submodule.map_span] at hk
    have heq : (Φ.toLinearMap '' (b0 '' {i : Fin j | i < k})) = b '' {i : Fin j | i < k} := by
      ext y; simp [b, Φ]
    rw [heq] at hk
    simpa [b, g, Φ, map_sub] using hk
  -- Show `weightedSubspace q hq (V ⊓ wOrthogonal q v) ≤ span(range g)`
  have hK_le : weightedSubspace q hq (V ⊓ wOrthogonal q v) ≤ Submodule.span ℝ (Set.range g) := by
    rw [← span_range_eq_span_bStar b g hgs_E]
    rintro _ ⟨y, ⟨hyV, hy_orth⟩, rfl⟩
    have hproj_y : wProjOff q v y = y := by
      unfold wProjOff
      have h0 : wInner q y v = 0 := by rw [wInner_comm]; exact hy_orth
      simp [h0]
    have hy_span : y ∈ Submodule.span ℝ (insert v (Set.range fun i : Fin j => fun s => (z i s : ℝ))) :=
      hV_span hyV
    rw [Submodule.mem_span_insert] at hy_span
    rcases hy_span with ⟨c₀, y₀, hy₀, rfl⟩
    have hpy_eq : wProjOff q v (c₀ • v + y₀) = wProjOff q v y₀ := by
      unfold wProjOff
      by_cases hv0 : wNormSq q v = 0
      · have h0 : v = 0 := (wNormSq_eq_zero_iff hq).mp hv0
        simp [h0]
      · ext k
        simp only [wInner_add_left, wInner_smul_left, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        change c₀ * v k + y₀ k - (c₀ * wNormSq q v + wInner q y₀ v) / wNormSq q v * v k =
          y₀ k - wInner q y₀ v / wNormSq q v * v k
        field_simp [hv0]; ring
    rw [← hproj_y, hpy_eq]
    -- `y₀ ∈ span(range z) → Φ(wProjOff q v y₀) ∈ span(range b)`
    let L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x => Φ (wProjOff q v x)
        map_add' := fun x₁ x₂ => by
          have : wProjOff q v (x₁ + x₂) = wProjOff q v x₁ + wProjOff q v x₂ := by
            ext k; simp [wProjOff, wInner_add_left]; ring
          rw [this, map_add]
        map_smul' := fun r x => by
          have : wProjOff q v (r • x) = r • wProjOff q v x := by
            ext k; simp [wProjOff, wInner_smul_left]; ring
          rw [this, map_smul]; rfl }
    have hmem : L y₀ ∈ (Submodule.span ℝ (Set.range fun i : Fin j => fun s => (z i s : ℝ))).map L :=
      Submodule.mem_map_of_mem hy₀
    rw [Submodule.map_span] at hmem
    have himg : L '' (Set.range fun i : Fin j => fun s => (z i s : ℝ)) = Set.range b := by
      ext w; simp [L, b, b0, Φ]
    rwa [himg] at hmem
  -- Parseval trace identity on `p`
  have hparse := sum_proj_fraction_eq_finrank g hg_pos hg_orth E₁ (hE₁.trans hK_le)
  have hp_eq : ∀ i, p i = ‖E₁.starProjection (g i)‖ ^ 2 / ‖g i‖ ^ 2 := fun i => by
    simp only [p, g, hg_norm, Φ]
  refine ⟨fun i => by rw [hp_eq i]; exact hparse.1 i,
          by simp_rw [hp_eq]; exact hparse.2, ?_⟩
  -- Deformed basis `b' = D_α ∘ b` and exact Gram–Schmidt `b'Star` (ZERO basis re-reduction!)
  let D := anisoDeform E₁ α
  let b' : Fin j → EuclideanSpace ℝ (Fin n) := fun i => D (b i)
  let P_pref : Fin j → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun k => Submodule.span ℝ (b' '' {i : Fin j | i < k})
  let b'Star : Fin j → EuclideanSpace ℝ (Fin n) :=
    fun k => b' k - (P_pref k).starProjection (b' k)
  have hgs' : ∀ k : Fin j, b' k - b'Star k ∈ P_pref k := by
    intro k
    have heq : b' k - b'Star k = (P_pref k).starProjection (b' k) := sub_sub_cancel _ _
    rw [heq]
    exact Submodule.starProjection_apply_mem (P_pref k) (b' k)
  have horth' : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (b'Star i) (b'Star k) = 0 := by
    intro i k hik
    have hmem_span : b'Star i ∈ P_pref k := by
      have h1 : b'Star i ∈ Submodule.span ℝ (b'Star '' {m : Fin j | m ≤ i}) :=
        Submodule.subset_span ⟨i, Set.mem_ofPred.mpr le_rfl, rfl⟩
      rw [← span_prefix_eq_span_bStar b' b'Star hgs' i] at h1
      exact Submodule.span_mono (Set.image_mono fun m hm => lt_of_le_of_lt hm hik) h1
    exact (Submodule.mem_orthogonal (P_pref k) (b'Star k)).mp
      (Submodule.sub_starProjection_mem_orthogonal (b' k)) (b'Star i) hmem_span
  -- Projection optimality: `‖b'Star k‖² ≤ ‖D (g k)‖² = t k + (1 / α² - 1) * p k * t k`
  have hb'Star_le : ∀ k : Fin j,
      ‖b'Star k‖ ^ 2 ≤ t k + (1 / α ^ 2 - 1) * (p k * t k) := by
    intro k
    have hdiff_mem : b' k - D (g k) ∈ P_pref k := by
      have h1 : D (b k - g k) ∈ (Submodule.span ℝ (b '' {i : Fin j | i < k})).map D :=
        Submodule.mem_map_of_mem (hgs_E k)
      rw [Submodule.map_span] at h1
      have himg : D '' (b '' {i : Fin j | i < k}) = b' '' {i : Fin j | i < k} := by
        ext w; simp [b']
      rw [himg, map_sub] at h1
      exact h1
    have hproj_eq : b'Star k = D (g k) - (P_pref k).starProjection (D (g k)) := by
      have hfix : (P_pref k).starProjection (b' k - D (g k)) = b' k - D (g k) :=
        Submodule.starProjection_eq_self_iff.mpr hdiff_mem
      have hsub : (P_pref k).starProjection (b' k) - (P_pref k).starProjection (D (g k)) =
          b' k - D (g k) := by rw [← map_sub, hfix]
      dsimp only [b'Star]
      have hadd : (P_pref k).starProjection (b' k) =
          b' k - D (g k) + (P_pref k).starProjection (D (g k)) := eq_add_of_sub_eq hsub
      rw [hadd]
      abel
    have hle_Dg : ‖b'Star k‖ ^ 2 ≤ ‖D (g k)‖ ^ 2 := by
      rw [hproj_eq]
      set u₁ := (P_pref k).starProjection (D (g k))
      set u₂ := D (g k) - u₁
      have ho : inner ℝ u₁ u₂ = 0 :=
        (Submodule.mem_orthogonal (P_pref k) u₂).mp (Submodule.sub_starProjection_mem_orthogonal _)
          u₁ (Submodule.starProjection_apply_mem _ _)
      have hpy : ‖D (g k)‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
        conv_lhs => rw [show D (g k) = u₁ + u₂ from (add_sub_cancel u₁ _).symm]
        rw [norm_add_sq_real, ho, mul_zero, add_zero]
      linarith [sq_nonneg ‖u₁‖]
    have hDg_eq : ‖D (g k)‖ ^ 2 = t k + (1 / α ^ 2 - 1) * (p k * t k) := by
      rw [norm_sq_anisoDeform E₁ hα0.ne' (g k), hg_norm k]
      have hpt : p k * t k = ‖E₁.starProjection (g k)‖ ^ 2 :=
        div_mul_cancel₀ _ (hb_pos k).ne'
      rw [hpt]
    exact hle_Dg.trans_eq hDg_eq
  -- Apply `WeightedRounding.babai_nearest_plane` on `D (Φ (wProjOff q v θ))`
  let xθ := Φ (wProjOff q v θ)
  have hxθ_span : xθ ∈ Submodule.span ℝ (Set.range b) := by
    rw [span_range_eq_span_bStar b g hgs_E]
    exact hK_le (Submodule.mem_map_of_mem (wProjOff_mem_inf hq V hvV hθ))
  have hDxθ_span : D xθ ∈ Submodule.span ℝ (Set.range b') := by
    have h1 : D xθ ∈ (Submodule.span ℝ (Set.range b)).map D := Submodule.mem_map_of_mem hxθ_span
    rw [Submodule.map_span] at h1
    have himg : D '' Set.range b = Set.range b' := by ext w; simp [b']
    rwa [himg] at h1
  obtain ⟨c, hc⟩ := babai_nearest_plane b' b'Star horth' hgs' hDxθ_span
  let z_sum : Fin n → ℤ := fun s => ∑ i : Fin j, c i * z i s
  refine ⟨z_sum, ?_, ?_⟩
  · have hcast : (fun s => (z_sum s : ℝ)) = ∑ i : Fin j, (c i : ℝ) • (fun s => (z i s : ℝ)) := by
      ext s; simp [z_sum]
    rw [hcast]
    exact V.sub_mem hθ (V.sum_mem fun i _ => V.smul_mem _ (hzV i))
  · intro y
    have hy_eq : Φ y = xθ - ∑ i : Fin j, (c i : ℝ) • b i := by
      have hw_sum : ∀ f : Fin j → (Fin n → ℝ),
          wInner q (∑ i : Fin j, f i) v = ∑ i : Fin j, wInner q (f i) v := by
        intro f
        unfold wInner
        simp only [Finset.sum_apply, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_comm
      have hproj_sub : y = wProjOff q v θ - ∑ i : Fin j, (c i : ℝ) • b0 i := by
        have hcast : (fun s => (z_sum s : ℝ)) = ∑ i : Fin j, (c i : ℝ) • (fun s => (z i s : ℝ)) := by
          ext s; simp [z_sum]
        dsimp only [y]
        rw [hcast]
        ext k
        simp only [wProjOff, b0, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          wInner_sub_left]
        rw [hw_sum]
        simp_rw [wInner_smul_left, mul_sub]
        rw [Finset.sum_sub_distrib, sub_div, sub_mul, Finset.sum_div, Finset.sum_mul]
        have hsum_k : ∑ i : Fin j, (c i : ℝ) * (wInner q (fun s => (z i s : ℝ)) v / wNormSq q v * v k) =
            ∑ i : Fin j, (c i : ℝ) * wInner q (fun s => (z i s : ℝ)) v / wNormSq q v * v k :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_k]; ring
      rw [hproj_sub, map_sub, map_sum]
      simp_rw [map_smul]; rfl
    have hDy_eq : D (Φ y) = D xθ - ∑ i : Fin j, (c i : ℝ) • b' i := by
      rw [hy_eq, map_sub, map_sum]
      simp_rw [map_smul]; rfl
    have hDy_le : ‖D (Φ y)‖ ^ 2 ≤
        (1 / 4 : ℝ) * (∑ i : Fin j, (t i + (1 / α ^ 2 - 1) * (p i * t i))) := by
      rw [hDy_eq]
      exact hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb'Star_le i) (by norm_num))
    have h4a_le : 4 * α ^ 2 * ‖D (Φ y)‖ ^ 2 ≤
        α ^ 2 * (∑ i : Fin j, t i) + (1 - α ^ 2) * (∑ i : Fin j, p i * t i) := by
      have hα2_nn : 0 ≤ 4 * α ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hDy_le hα2_nn
      have hrhs : 4 * α ^ 2 * ((1 / 4 : ℝ) * ∑ i : Fin j, (t i + (1 / α ^ 2 - 1) * (p i * t i))) =
          α ^ 2 * (∑ i : Fin j, t i) + (1 - α ^ 2) * (∑ i : Fin j, p i * t i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        field_simp [hα0.ne']
      linarith
    have hboth := norm_proj_and_full_le_anisoDeform E₁ hα0 hα1 (Φ y)
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
    refine ⟨by linarith [hboth.1], ?_⟩
    rw [wNormSq_eq_norm_sq q hq y]
    have hfull : 4 * ‖Φ y‖ ^ 2 ≤ 4 * ‖D (Φ y)‖ ^ 2 := by linarith [hboth.2]
    have hdiv : 4 * ‖D (Φ y)‖ ^ 2 ≤
        (1 / α ^ 2) * (α ^ 2 * (∑ i : Fin j, t i) + (1 - α ^ 2) * (∑ i : Fin j, p i * t i)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hα2_pos]
      linarith
    exact hfull.trans hdiv

/-- Linear-combination maximum bound for `d₁ = 1`:
if `p_i ∈ [0, 1]` and `∑_i p_i ≤ 1`, then `∃ a : Fin j, ∑_i p_i * t_i ≤ t a` (for `0 < j`). -/
theorem sum_mul_le_exists_max_dim1 {j : ℕ} (hj : 0 < j) {p t : Fin j → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : Fin j, p i ≤ 1) (ht0 : ∀ i, 0 ≤ t i) :
    ∃ a : Fin j, ∑ i : Fin j, p i * t i ≤ t a := by
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ t
    ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  calc ∑ i : Fin j, p i * t i
      ≤ ∑ i : Fin j, p i * t a := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ha_max i (Finset.mem_univ i)) (hp0 i)
    _ = (∑ i : Fin j, p i) * t a := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * t a := mul_le_mul_of_nonneg_right hpsum (ht0 a)
    _ = t a := one_mul _

/-- Linear-combination top-2 bound for `d₁ = 2`:
if `2 ≤ j`, `p_i ∈ [0, 1]`, `∑_i p_i ≤ 2`, and `0 ≤ t_i`, then
`∃ a b : Fin j, a < b ∧ ∑_i p_i * t_i ≤ t a + t b`. -/
theorem sum_mul_le_exists_top2_dim2 {j : ℕ} (hj : 2 ≤ j) {p t : Fin j → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hpsum : ∑ i : Fin j, p i ≤ 2)
    (ht0 : ∀ i, 0 ≤ t i) :
    ∃ a b : Fin j, a < b ∧ ∑ i : Fin j, p i * t i ≤ t a + t b := by
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ t
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have her_ne : (Finset.univ.erase i₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image (Finset.univ.erase i₁) t her_ne
  have hne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_mem).1
  have hbound : ∑ i : Fin j, p i * t i ≤ t i₁ + t i₂ := by
    have hsplit : ∑ i : Fin j, p i * t i = p i₁ * t i₁ + ∑ i ∈ Finset.univ.erase i₁, p i * t i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hpsum_split : p i₁ + ∑ i ∈ Finset.univ.erase i₁, p i = ∑ i : Fin j, p i :=
      Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₁)
    have hrest : ∑ i ∈ Finset.univ.erase i₁, p i * t i ≤
        (∑ i ∈ Finset.univ.erase i₁, p i) * t i₂ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hi₂_max i hi) (hp0 i)
    have hti2_le : t i₂ ≤ t i₁ := hi₁_max i₂ (Finset.mem_univ i₂)
    have hsum_er_le : ∑ i ∈ Finset.univ.erase i₁, p i ≤ 2 - p i₁ := by linarith
    have hstep : p i₁ * t i₁ + (∑ i ∈ Finset.univ.erase i₁, p i) * t i₂ ≤ t i₁ + t i₂ := by
      have h1 : (∑ i ∈ Finset.univ.erase i₁, p i) * t i₂ ≤ (2 - p i₁) * t i₂ :=
        mul_le_mul_of_nonneg_right hsum_er_le (ht0 i₂)
      have h2 : (1 - p i₁) * t i₂ ≤ (1 - p i₁) * t i₁ :=
        mul_le_mul_of_nonneg_left hti2_le (by linarith [hp1 i₁])
      linarith
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i₂, i₁, hlt, by linarith⟩
  · exact ⟨i₁, i₂, hgt, hbound⟩

/-! ### §2.2  2-Line Inductive HKZ-3 Tail & Adjacent Sum Constants (`hkz3TailConst`, `hkz3AdjConst`) -/

/-- Exact rational HKZ-3 tail-sum lower-bound constant `c_tail(L)`:
`c_tail(1) = 1`, `c_tail(2) = 7/4`, `c_tail(3) = 29/12`, `c_tail(L) = 1 + (3/4) c_tail(L-1)` (`L ≥ 4`). -/
def hkz3TailConst : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 7 / 4
  | 3 => 29 / 12
  | L + 4 => 1 + (3 / 4) * hkz3TailConst (L + 3)

/-- Exact rational HKZ-3 adjacent-pair lower-bound constant `c_adj(L)`:
`c_adj(2) = 1`, `c_adj(3) = 4/3`, `c_adj(L) = 1 + (3/7) * (c_tail(L-1) - 1)` (`L ≥ 4`). -/
def hkz3AdjConst : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4 / 3
  | L + 4 => 1 + (3 / 7) * (hkz3TailConst (L + 3) - 1)

theorem hkz3TailConst_ge_one : ∀ L : ℕ, 1 ≤ L → (1 : ℚ) ≤ hkz3TailConst L
  | 0, h => by omega
  | 1, _ => by norm_num [hkz3TailConst]
  | 2, _ => by norm_num [hkz3TailConst]
  | 3, _ => by norm_num [hkz3TailConst]
  | L + 4, _ => by
    have ih := hkz3TailConst_ge_one (L + 3) (by omega)
    unfold hkz3TailConst
    linarith

theorem hkz3TailConst_pos {L : ℕ} (hL : 1 ≤ L) : (0 : ℚ) < hkz3TailConst L :=
  lt_of_lt_of_le (by norm_num) (hkz3TailConst_ge_one L hL)

theorem hkz3AdjConst_ge_one : ∀ L : ℕ, 2 ≤ L → (1 : ℚ) ≤ hkz3AdjConst L
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num [hkz3AdjConst]
  | 3, _ => by norm_num [hkz3AdjConst]
  | L + 4, _ => by
    have ht := hkz3TailConst_ge_one (L + 3) (by omega)
    unfold hkz3AdjConst
    linarith

theorem hkz3AdjConst_pos {L : ℕ} (hL : 2 ≤ L) : (0 : ℚ) < hkz3AdjConst L :=
  lt_of_lt_of_le (by norm_num) (hkz3AdjConst_ge_one L hL)

/-- **Inductive HKZ-3 Tail-Sum Inequality (`hkz3_tail_sum_ge`):**
For any HKZ-3 sequence `t : Fin L → ℝ` (`0 < t`, `3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`),
`(hkz3TailConst L : ℝ) * t 0 ≤ ∑ i : Fin L, t i` (for all `1 ≤ L`). -/
theorem hkz3_tail_sum_ge : ∀ {L : ℕ} (hL : 1 ≤ L) (t : Fin L → ℝ),
    (∀ i, 0 < t i) →
    (∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) →
    (∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) →
    (hkz3TailConst L : ℝ) * t ⟨0, hL⟩ ≤ ∑ i : Fin L, t i
  | 0, hL, _, _, _, _ => by omega
  | 1, _, t, _, _, _ => by
    simp [hkz3TailConst]
  | 2, _, t, _, hkz, _ => by
    have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
    rw [Fin.sum_univ_two]
    norm_num [hkz3TailConst]
    linarith
  | 3, _, t, hpos, hkz, h3 => by
    have ht0 : 0 < t 0 := hpos 0
    have ht1 : 0 < t 1 := hpos 1
    have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
    have h12 : 3 * t 1 ≤ 4 * t 2 := hkz ⟨1, by decide⟩ (by decide)
    have h012 : (t 0) ^ 2 ≤ 2 * t 1 * t 2 := h3 ⟨0, by decide⟩ (by decide)
    rw [Fin.sum_univ_three]
    norm_num [hkz3TailConst]
    have hfact : 0 ≤ (4 * t 1 - 3 * t 0) * (3 * t 1 - 2 * t 0) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  | L + 4, _, t, hpos, hkz, h3 => by
    let t' : Fin (L + 3) → ℝ := fun i => t i.succ
    have ih := hkz3_tail_sum_ge (L := L + 3) (by omega) t'
      (fun i => hpos i.succ)
      (fun i h => hkz i.succ (by simpa using h))
      (fun i h => h3 i.succ (by simpa using h))
    have h01 : 3 * t ⟨0, by omega⟩ ≤ 4 * t ⟨1, by omega⟩ := hkz ⟨0, by omega⟩ (by dsimp; omega)
    have h01' : 3 * t 0 ≤ 4 * t 1 := h01
    have hsum : ∑ i : Fin (L + 4), t i = t 0 + ∑ i : Fin (L + 3), t' i :=
      Fin.sum_univ_succ t
    have hc_nn : (0 : ℝ) ≤ (hkz3TailConst (L + 3) : ℝ) := by
      exact_mod_cast (hkz3TailConst_pos (L := L + 3) (by omega)).le
    have h1_eq : t' ⟨0, by omega⟩ = t 1 := rfl
    rw [h1_eq] at ih
    rw [hsum]
    change ((1 + (3 / 4 : ℚ) * hkz3TailConst (L + 3) : ℚ) : ℝ) * t 0 ≤ _
    push_cast
    have hmul : (3 / 4 : ℝ) * (hkz3TailConst (L + 3) : ℝ) * t 0 ≤
        (hkz3TailConst (L + 3) : ℝ) * t 1 := by nlinarith
    linarith

/-- Sub-block slice corollary of `hkz3_tail_sum_ge`: for any `a < b ≤ j`,
`(hkz3TailConst (b - a) : ℝ) * t ⟨a, ...⟩ ≤ ∑ k ∈ Finset.Ico a b, t k`. -/
theorem hkz3_subblock_tail_sum_ge {j a b : ℕ} (hab : a < b) (hbj : b ≤ j)
    (t : Fin j → ℝ) (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3TailConst (b - a) : ℝ) * t ⟨a, by omega⟩ ≤
      ∑ i : Fin (b - a), t ⟨a + i.1, by omega⟩ := by
  let t' : Fin (b - a) → ℝ := fun i => t ⟨a + i.1, by omega⟩
  have h := hkz3_tail_sum_ge (L := b - a) (by omega) t'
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

/-- **Inductive HKZ-3 Adjacent-Pair Inequality (`hkz3_adj_sum_ge`):**
For any HKZ-3 sequence `t : Fin L → ℝ` (`2 ≤ L`),
`(hkz3AdjConst L : ℝ) * (t 0 + t 1) ≤ ∑ i : Fin L, t i`. -/
theorem hkz3_adj_sum_ge {L : ℕ} (hL : 2 ≤ L) (t : Fin L → ℝ)
    (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin L) (h : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin L) (h : i.1 + 2 < L), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) :
    (hkz3AdjConst L : ℝ) * (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) ≤ ∑ i : Fin L, t i := by
  match L with
  | 0 => omega
  | 1 => omega
  | 2 =>
    rw [Fin.sum_univ_two]
    norm_num [hkz3AdjConst]
  | 3 =>
    have ht0 : 0 < t 0 := hpos 0
    have ht1 : 0 < t 1 := hpos 1
    have h01 : 3 * t 0 ≤ 4 * t 1 := hkz ⟨0, by decide⟩ (by decide)
    have h12 : 3 * t 1 ≤ 4 * t 2 := hkz ⟨1, by decide⟩ (by decide)
    have h012 : (t 0) ^ 2 ≤ 2 * t 1 * t 2 := h3 ⟨0, by decide⟩ (by decide)
    rw [Fin.sum_univ_three]
    norm_num [hkz3AdjConst]
    by_cases hcase : 4 * t 0 ≤ 5 * t 1
    · linarith
    · push Not at hcase
      nlinarith
  | L' + 4 =>
    let t' : Fin (L' + 3) → ℝ := fun i => t i.succ
    have htail := hkz3_tail_sum_ge (L := L' + 3) (by omega) t'
      (fun i => hpos i.succ)
      (fun i h => hkz i.succ (by simpa using h))
      (fun i h => h3 i.succ (by simpa using h))
    have h01 : 3 * t ⟨0, by omega⟩ ≤ 4 * t ⟨1, by omega⟩ := hkz ⟨0, by omega⟩ (by dsimp; omega)
    have h01' : 3 * t 0 ≤ 4 * t 1 := h01
    have hsum : ∑ i : Fin (L' + 4), t i = t 0 + ∑ i : Fin (L' + 3), t' i :=
      Fin.sum_univ_succ t
    have hc_ge1 : (1 : ℝ) ≤ (hkz3TailConst (L' + 3) : ℝ) := by
      exact_mod_cast hkz3TailConst_ge_one (L' + 3) (by omega)
    have h1_eq : t' ⟨0, by omega⟩ = t 1 := rfl
    rw [h1_eq] at htail
    rw [hsum]
    change ((1 + (3 / 7 : ℚ) * (hkz3TailConst (L' + 3) - 1) : ℚ) : ℝ) * (t 0 + t 1) ≤ _
    push_cast
    have hrest : ((hkz3TailConst (L' + 3) : ℝ) - 1) * t 1 ≤ ∑ i : Fin (L' + 3), t' i - t 1 := by
      linarith
    have hpair : (3 / 7 : ℝ) * (t 0 + t 1) ≤ t 1 := by linarith
    have hmul : (3 / 7 : ℝ) * ((hkz3TailConst (L' + 3) : ℝ) - 1) * (t 0 + t 1) ≤
        ((hkz3TailConst (L' + 3) : ℝ) - 1) * t 1 := by
      nlinarith
    linarith

/-! ### §2.3  Exact Rational HKZ-3 Lifts (`liftAniso1Hkz3Q`, `liftAniso2Hkz3ExactQ`, `liftJ2Hkz3CoupledQ`) -/

/-- Exact rational lower bound on `S_j = ∑_{i < j} t_i` from `c₁ ≤ α² S_j + (1 - α²) t_a`
(for `d₁ = 1` anisotropic Babai), taking previous prefix floors `prevFs` (`prevFs[a-1] ≤ S_a`). -/
def liftAniso1BranchQ (j a : ℕ) (c1 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  let ct := hkz3TailConst (j - a)
  (c1 + ((1 - alphaSq) / ct) * Fa) / (alphaSq + (1 - alphaSq) / ct)

/-- Minimum over all `a ∈ {0, ..., j - 1}` of `liftAniso1BranchQ`. -/
def liftAniso1Hkz3Q (j : ℕ) (c1 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  match j with
  | 0 => 0
  | j' + 1 =>
    (List.range j').foldl
      (fun acc k => min acc (liftAniso1BranchQ (j' + 1) (k + 1) c1 alphaSq prevFs))
      (liftAniso1BranchQ (j' + 1) 0 c1 alphaSq prevFs)

private theorem foldl_min_le_init {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem {α : Type*} [LinearOrder α] {β : Type*}
    (f : β → α) (l : List β) (init : α) {x : β} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (foldl_min_le_init f ys (min init (f x))).trans (min_le_right _ _)
    · exact ih (min init (f y)) hmem

private theorem liftAniso1Hkz3Q_le_branch {j a : ℕ} (ha : a < j)
    (c1 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso1Hkz3Q j c1 alphaSq prevFs ≤ liftAniso1BranchQ j a c1 alphaSq prevFs := by
  cases j with
  | zero => omega
  | succ j' =>
    unfold liftAniso1Hkz3Q
    by_cases ha0 : a = 0
    · rw [ha0]; exact foldl_min_le_init _ _ _
    · have hmem : a - 1 ∈ List.range j' := List.mem_range.mpr (by omega)
      have h := foldl_min_le_mem (fun k => liftAniso1BranchQ (j' + 1) (k + 1) c1 alphaSq prevFs)
        (List.range j') (liftAniso1BranchQ (j' + 1) 0 c1 alphaSq prevFs) hmem
      have ha_eq : a - 1 + 1 = a := by omega
      rwa [ha_eq] at h

/-- **Soundness of `liftAniso1Hkz3Q` (`lift_aniso1_hkz3_sound`):**
If `t : Fin j → ℝ` is HKZ-3 (`0 < t`, `3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`),
`prevFs` holds valid prefix floors (`∀ k < j - 1, prevFs[k] ≤ ∑_{i ≤ k} t_i`),
`0 < α² ≤ 1`, and for some `a : Fin j`, `c1 ≤ α² S_j + (1 - α²) t_a`, then
`(liftAniso1Hkz3Q j c1 alphaSq prevFs : ℝ) ≤ S_j`! -/
theorem lift_aniso1_hkz3_sound {j : ℕ} (_hj : 1 ≤ j)
    {t : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    {c1 alphaSq : ℚ} (hα0 : (0 : ℚ) < alphaSq) (hα1 : alphaSq ≤ 1)
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    {a : Fin j}
    (hbind : (c1 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (alphaSq : ℝ)) * t a) :
    (liftAniso1Hkz3Q j c1 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_branch := liftAniso1Hkz3Q_le_branch a.isLt c1 alphaSq prevFs
  refine (Rat.cast_le.mpr hle_branch).trans ?_
  have hsplit : ∑ i : Fin j, t i =
      (∑ i : Fin a.1, t ⟨i.1, by omega⟩) + ∑ i : Fin (j - a.1), t ⟨a.1 + i.1, by omega⟩ := by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j => i.1 < a.1) t
    rw [← hsp]; congr 1
    · symm; refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.sum_bij (fun i _ => ⟨a.1 + i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - a.1, by have := (Finset.mem_filter.mp hx).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have htail := hkz3_subblock_tail_sum_ge (a := a.1) (b := j) a.isLt le_rfl t hpos hkz h3
  set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
  have hFa_le : (FaQ : ℝ) ≤ ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
    by_cases ha0 : a.1 = 0
    · simp [FaQ, ha0]
    · simp only [FaQ, ha0, ↓reduceIte]
      have h1 := hprev (a.1 - 1) (by omega)
      have hsum_eq : ∑ i : Fin (a.1 - 1 + 1), t ⟨i.1, by omega⟩ =
          ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      exact h1.trans_eq hsum_eq
  set ct : ℝ := (hkz3TailConst (j - a.1) : ℝ)
  have hct_pos : 0 < ct := Rat.cast_pos.mpr (hkz3TailConst_pos (L := j - a.1) (by omega))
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
  unfold liftAniso1BranchQ
  change (((c1 + ((1 - alphaSq) / hkz3TailConst (j - a.1)) * FaQ) /
      (alphaSq + (1 - alphaSq) / hkz3TailConst (j - a.1)) : ℚ) : ℝ) ≤ _
  push_cast
  exact (div_le_iff₀ hden_pos).mpr hineq

/-- Exact rational lower bound on `S_j` for a fixed pair `(a, b)` (`0 ≤ a < b < j`) in `d₁ = 2`
anisotropic Babai (`c₂ ≤ α² S_j + (1 - α²) (t_a + t_b)`), splitting `b = a + 1` (adjacent)
versus `b ≥ a + 2` (non-adjacent, sharp `F_a, F_b` bound). -/
def liftAniso2PairQ (j a b : ℕ) (c2 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  let Fa := if a = 0 then 0 else prevFs.getD (a - 1) 0
  if b = a + 1 then
    let ca := hkz3AdjConst (j - a)
    (c2 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)
  else
    let Fb := prevFs.getD (b - 1) 0
    let ca := hkz3TailConst (b - a)
    let cb := hkz3TailConst (j - b)
    if cb ≤ ca then
      (c2 + (1 - alphaSq) * (Fa / ca + Fb * (1 / cb - 1 / ca))) / (alphaSq + (1 - alphaSq) / cb)
    else
      (c2 + ((1 - alphaSq) / ca) * Fa) / (alphaSq + (1 - alphaSq) / ca)

/-- Exact `(a, b)` (`0 ≤ a < b < j`) minimum over all pairs for `d₁ = 2` HKZ-3 anisotropic lift. -/
def liftAniso2Hkz3ExactQ (j : ℕ) (c2 alphaSq : ℚ) (prevFs : List ℚ) : ℚ :=
  if j < 2 then 0
  else
    let pairs := (List.range j).flatMap fun a =>
      (List.range (j - (a + 1))).map fun off => (a, a + 1 + off)
    match pairs with
    | [] => 0
    | p0 :: rest =>
      rest.foldl (fun acc p => min acc (liftAniso2PairQ j p.1 p.2 c2 alphaSq prevFs))
        (liftAniso2PairQ j p0.1 p0.2 c2 alphaSq prevFs)

private theorem liftAniso2Hkz3ExactQ_le_pair {j a b : ℕ} (hj : 2 ≤ j) (hab : a < b) (hbj : b < j)
    (c2 alphaSq : ℚ) (prevFs : List ℚ) :
    liftAniso2Hkz3ExactQ j c2 alphaSq prevFs ≤ liftAniso2PairQ j a b c2 alphaSq prevFs := by
  have hlist_le : ∀ (f : ℕ × ℕ → ℚ) (l : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ l →
      (match l with | [] => 0 | p0 :: rest => rest.foldl (fun acc q => min acc (f q)) (f p0)) ≤ f p := by
    intro f l p hp
    cases l with
    | nil => cases hp
    | cons p0 rest =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact foldl_min_le_init f rest (f p)
      · exact foldl_min_le_mem f rest (f p0) hrest
  unfold liftAniso2Hkz3ExactQ
  have hnotlt : ¬ j < 2 := by omega
  simp only [hnotlt, ↓reduceIte]
  refine hlist_le (fun p => liftAniso2PairQ j p.1 p.2 c2 alphaSq prevFs) _ (a, b) ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨b - (a + 1), List.mem_range.mpr (by omega), ?_⟩
  refine Prod.ext rfl (by dsimp; omega)

/-- **Soundness of `liftAniso2Hkz3ExactQ` (`lift_aniso2_hkz3_exact_sound`):**
For any HKZ-3 sequence `t : Fin j → ℝ` (`2 ≤ j`), valid prefix floors `prevFs`, `0 < α² ≤ 1`,
and any pair `a < b` with `c2 ≤ α² S_j + (1 - α²) (t a + t b)`, we have
`(liftAniso2Hkz3ExactQ j c2 alphaSq prevFs : ℝ) ≤ S_j`! -/
theorem lift_aniso2_hkz3_exact_sound {j : ℕ} (hj : 2 ≤ j)
    {t : Fin j → ℝ} (hpos : ∀ i, 0 < t i)
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    {c2 alphaSq : ℚ} (hα0 : (0 : ℚ) < alphaSq) (hα1 : alphaSq ≤ 1)
    {prevFs : List ℚ}
    (hprev : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), t ⟨i.1, by omega⟩)
    {a b : Fin j} (hab : a < b)
    (hbind : (c2 : ℝ) ≤ (alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (alphaSq : ℝ)) * (t a + t b)) :
    (liftAniso2Hkz3ExactQ j c2 alphaSq prevFs : ℝ) ≤ ∑ i : Fin j, t i := by
  have hle_pair := liftAniso2Hkz3ExactQ_le_pair hj hab b.isLt c2 alphaSq prevFs
  refine (Rat.cast_le.mpr hle_pair).trans ?_
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set FaQ : ℚ := if a.1 = 0 then 0 else prevFs.getD (a.1 - 1) 0
  have hFa_le : (FaQ : ℝ) ≤ ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
    by_cases ha0 : a.1 = 0
    · simp [FaQ, ha0]
    · simp only [FaQ, ha0, ↓reduceIte]
      have h1 := hprev (a.1 - 1) (by omega)
      have hsum_eq : ∑ i : Fin (a.1 - 1 + 1), t ⟨i.1, by omega⟩ =
          ∑ i : Fin a.1, t ⟨i.1, by omega⟩ := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      exact h1.trans_eq hsum_eq
  have hsplit_a : ∑ i : Fin j, t i =
      (∑ i : Fin a.1, t ⟨i.1, by omega⟩) + ∑ i : Fin (j - a.1), t ⟨a.1 + i.1, by omega⟩ := by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j => i.1 < a.1) t
    rw [← hsp]; congr 1
    · symm; refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.sum_bij (fun i _ => ⟨a.1 + i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - a.1, by have := (Finset.mem_filter.mp hx).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  unfold liftAniso2PairQ
  by_cases hadj : b.1 = a.1 + 1
  · simp only [hadj, ↓reduceIte]
    set ca : ℝ := (hkz3AdjConst (j - a.1) : ℝ)
    have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3AdjConst_pos (L := j - a.1) (by omega))
    have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
      have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le; linarith
    let t' : Fin (j - a.1) → ℝ := fun i => t ⟨a.1 + i.1, by omega⟩
    have hpair := hkz3_adj_sum_ge (L := j - a.1) (by omega) t'
      (fun i => hpos ⟨a.1 + i.1, by omega⟩)
      (fun i hi => by
        have hi' := i.isLt
        have h1 := hkz ⟨a.1 + i.1, by omega⟩ (by dsimp; omega)
        have hidx : (⟨a.1 + i.1 + 1, by omega⟩ : Fin j) = ⟨a.1 + (i.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [t', hidx] using h1)
      (fun i hi => by
        have hi' := i.isLt
        have h1 := h3 ⟨a.1 + i.1, by omega⟩ (by dsimp; omega)
        have hidx1 : (⟨a.1 + i.1 + 1, by omega⟩ : Fin j) = ⟨a.1 + (i.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨a.1 + i.1 + 2, by omega⟩ : Fin j) = ⟨a.1 + (i.1 + 2), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [t', hidx1, hidx2] using h1)
    have ht01 : t' ⟨0, by omega⟩ + t' ⟨1, by omega⟩ = t a + t b :=
      congrArg₂ (· + ·) (congrArg t (Fin.ext (Nat.add_zero a.1)))
        (congrArg t (Fin.ext hadj.symm))
    rw [ht01] at hpair
    have hsum_le : t a + t b ≤ ((∑ i : Fin j, t i) - (FaQ : ℝ)) / ca := by
      rw [le_div_iff₀ hca_pos]; linarith
    have hineq : (c2 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
        (∑ i : Fin j, t i) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      linarith [show (1 - (alphaSq : ℝ)) * (((∑ i : Fin j, t i) - (FaQ : ℝ)) / ca) =
        ((1 - (alphaSq : ℝ)) / ca) * ((∑ i : Fin j, t i) - (FaQ : ℝ)) by ring]
    change (((c2 + ((1 - alphaSq) / hkz3AdjConst (j - a.1)) * FaQ) /
      (alphaSq + (1 - alphaSq) / hkz3AdjConst (j - a.1)) : ℚ) : ℝ) ≤ _
    push_cast
    exact (div_le_iff₀ hden_pos).mpr hineq
  · simp only [hadj, ↓reduceIte]
    have hsplit_b : ∑ i : Fin j, t i =
        (∑ i : Fin b.1, t ⟨i.1, by omega⟩) + ∑ i : Fin (j - b.1), t ⟨b.1 + i.1, by omega⟩ := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j => i.1 < b.1) t
      rw [← hsp]; congr 1
      · symm; refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      · symm; refine Finset.sum_bij (fun i _ => ⟨b.1 + i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun x hx => ⟨⟨x.1 - b.1, by have := (Finset.mem_filter.mp hx).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
          (fun _ _ => rfl)
    have hsplit_ab : ∑ i : Fin b.1, t ⟨i.1, by omega⟩ =
        (∑ i : Fin a.1, t ⟨i.1, by omega⟩) + ∑ i : Fin (b.1 - a.1), t ⟨a.1 + i.1, by omega⟩ := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin b.1 => i.1 < a.1)
        (fun i => t ⟨i.1, by omega⟩)
      rw [← hsp]; congr 1
      · symm; refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      · symm; refine Finset.sum_bij (fun i _ => ⟨a.1 + i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun x hx => ⟨⟨x.1 - a.1, by have := (Finset.mem_filter.mp hx).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
          (fun _ _ => rfl)
    have hmid := hkz3_subblock_tail_sum_ge (a := a.1) (b := b.1) hab b.isLt.le t hpos hkz h3
    have htail_b := hkz3_subblock_tail_sum_ge (a := b.1) (b := j) b.isLt le_rfl t hpos hkz h3
    set Sb : ℝ := ∑ i : Fin b.1, t ⟨i.1, by omega⟩
    set Sj : ℝ := ∑ i : Fin j, t i
    set FbQ : ℚ := prevFs.getD (b.1 - 1) 0
    have hFb_le : (FbQ : ℝ) ≤ Sb := by
      have h1 := hprev (b.1 - 1) (by omega)
      have hsum_eq : ∑ i : Fin (b.1 - 1 + 1), t ⟨i.1, by omega⟩ = Sb := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      exact h1.trans_eq hsum_eq
    set ca : ℝ := (hkz3TailConst (b.1 - a.1) : ℝ)
    set cb : ℝ := (hkz3TailConst (j - b.1) : ℝ)
    have hca_pos : 0 < ca := Rat.cast_pos.mpr (hkz3TailConst_pos (L := b.1 - a.1) (by omega))
    have hcb_pos : 0 < cb := Rat.cast_pos.mpr (hkz3TailConst_pos (L := j - b.1) (by omega))
    have hta_le : t a ≤ (Sb - (FaQ : ℝ)) / ca := by
      rw [le_div_iff₀ hca_pos]; linarith [show t ⟨a.1, by omega⟩ = t a from rfl]
    have htb_le : t b ≤ (Sj - Sb) / cb := by
      rw [le_div_iff₀ hcb_pos]; linarith [show t ⟨b.1, by omega⟩ = t b from rfl]
    have hSb_le_Sj : Sb ≤ Sj := by
      have hnn : 0 ≤ ∑ i : Fin (j - b.1), t ⟨b.1 + i.1, by omega⟩ :=
        Finset.sum_nonneg fun i _ => (hpos _).le
      linarith
    by_cases hcbca : hkz3TailConst (j - b.1) ≤ hkz3TailConst (b.1 - a.1)
    · simp only [hcbca, ↓reduceIte]
      have hcb_le_ca : cb ≤ ca := Rat.cast_le.mpr hcbca
      have hinv_le : 1 / ca - 1 / cb ≤ 0 := by
        have : 1 / ca ≤ 1 / cb := one_div_le_one_div_of_le hcb_pos hcb_le_ca
        linarith
      have htab : t a + t b ≤ Sj / cb - (FaQ : ℝ) / ca - (FbQ : ℝ) * (1 / cb - 1 / ca) := by
        have h1 : t a + t b ≤ Sj / cb - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb := by
          have hlin : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cb =
              Sj / cb - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb := by ring
          linarith
        have h2 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * (FbQ : ℝ) :=
          mul_le_mul_of_nonpos_left hFb_le hinv_le
        linarith
      have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb := by
        have : 0 ≤ (1 - (alphaSq : ℝ)) / cb := div_nonneg (by linarith) hcb_pos.le; linarith
      have hineq : (c2 : ℝ) + (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) ≤
          Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by
        have h1 := mul_le_mul_of_nonneg_left htab (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        have hring : (alphaSq : ℝ) * Sj + (1 - (alphaSq : ℝ)) * (Sj / cb - (FaQ : ℝ) / ca -
            (FbQ : ℝ) * (1 / cb - 1 / ca)) +
            (1 - (alphaSq : ℝ)) * ((FaQ : ℝ) / ca + (FbQ : ℝ) * (1 / cb - 1 / ca)) =
            Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / cb) := by ring
        linarith
      change (((c2 + (1 - alphaSq) * (FaQ / hkz3TailConst (b.1 - a.1) +
        FbQ * (1 / hkz3TailConst (j - b.1) - 1 / hkz3TailConst (b.1 - a.1)))) /
        (alphaSq + (1 - alphaSq) / hkz3TailConst (j - b.1)) : ℚ) : ℝ) ≤ Sj
      push_cast
      exact (div_le_iff₀ hden_pos).mpr hineq
    · simp only [hcbca, ↓reduceIte]
      have hca_lt_cb : ca < cb :=
        Rat.cast_lt.mpr (lt_of_not_ge hcbca)
      have hinv_nn : 0 ≤ 1 / ca - 1 / cb := by
        have : 1 / cb ≤ 1 / ca := one_div_le_one_div_of_le hca_pos hca_lt_cb.le
        linarith
      have htab : t a + t b ≤ (Sj - (FaQ : ℝ)) / ca := by
        have h1 : t a + t b ≤ Sj / cb - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb := by
          have hlin : (Sb - (FaQ : ℝ)) / ca + (Sj - Sb) / cb =
              Sj / cb - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sb := by ring
          linarith
        have h2 : (1 / ca - 1 / cb) * Sb ≤ (1 / ca - 1 / cb) * Sj :=
          mul_le_mul_of_nonneg_left hSb_le_Sj hinv_nn
        have h3 : Sj / cb - (FaQ : ℝ) / ca + (1 / ca - 1 / cb) * Sj = (Sj - (FaQ : ℝ)) / ca := by ring
        linarith
      have hden_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca := by
        have : 0 ≤ (1 - (alphaSq : ℝ)) / ca := div_nonneg (by linarith) hca_pos.le; linarith
      have hineq : (c2 : ℝ) + ((1 - (alphaSq : ℝ)) / ca) * (FaQ : ℝ) ≤
          Sj * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) / ca) := by
        have h1 := mul_le_mul_of_nonneg_left htab (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
        linarith [show (1 - (alphaSq : ℝ)) * ((Sj - (FaQ : ℝ)) / ca) =
          ((1 - (alphaSq : ℝ)) / ca) * (Sj - (FaQ : ℝ)) by ring]
      change (((c2 + ((1 - alphaSq) / hkz3TailConst (b.1 - a.1)) * FaQ) /
        (alphaSq + (1 - alphaSq) / hkz3TailConst (b.1 - a.1)) : ℚ) : ℝ) ≤ Sj
      push_cast
      exact (div_le_iff₀ hden_pos).mpr hineq

/-- Rational cell for coupled `j = 1 / j = 2` (`p₀ ∈ [pLo, pHi]`) verification (Theorem B). -/
structure CoupledJ2CellQ where
  pLo : ℚ
  pHi : ℚ
  mHi : ℚ   -- rational upper bound on `A₁ √pHi + B₁ √(1 - pLo)` (when `pHi ≤ 1 / 2`)
  uHi : ℚ   -- rational upper bound on `√(pHi * (1 - pLo))`
  deriving DecidableEq, Repr

/-- Pure-rational check that one `CoupledJ2CellQ` certifies `S2_lb ≤ S₂ = t₀ + t₁` for all
`p₀ ∈ [c.pLo, c.pHi]` under `3 t₀ ≤ 4 t₁`, `F₁ ≤ t₀`, and
`R₀ ≤ (A₁ √p₀ + B₁ √(1 - p₀)) √t₀`. -/
def checkCoupledJ2CellQ (F1 c2 alphaSq A1 B1 R0 S2_lb : ℚ) (c : CoupledJ2CellQ) : Bool :=
  decide (0 ≤ c.pLo ∧ c.pLo ≤ c.pHi ∧ c.pHi ≤ 1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1) &&
  if c.pHi ≤ 1 / 2 then
    let t0_lb :=
      if 0 < c.mHi ∧ 0 ≤ c.uHi ∧ c.pHi * (1 - c.pLo) ≤ c.uHi ^ 2 ∧
         A1 ^ 2 * c.pHi + B1 ^ 2 * (1 - c.pLo) + 2 * A1 * B1 * c.uHi ≤ c.mHi ^ 2
      then max F1 (R0 ^ 2 / c.mHi ^ 2)
      else F1
    decide (S2_lb * (alphaSq + (1 - alphaSq) * (1 - c.pLo)) ≤
      c2 + (1 - alphaSq) * (1 - 2 * c.pHi) * t0_lb)
  else
    decide (1 / 2 ≤ c.pLo ∧
      S2_lb * (alphaSq + (1 - alphaSq) * (3 + c.pHi) / 7) ≤ c2)

/-- Pure-rational check that `cells : List CoupledJ2CellQ` covers `[0, 1]` and certifies `S2_lb ≤ S₂`. -/
def checkCoupledJ2CoverAux (cur : ℚ) : List CoupledJ2CellQ → Bool
  | [] => decide (1 ≤ cur)
  | c :: rest => decide (c.pLo ≤ cur ∧ c.pLo ≤ c.pHi) && checkCoupledJ2CoverAux (max cur c.pHi) rest

def checkLiftJ2Hkz3CoupledQ (F1 c2 alphaSq A1 B1 R0 S2_lb : ℚ) (cells : List CoupledJ2CellQ) : Bool :=
  decide (0 ≤ A1 ∧ 0 ≤ B1 ∧ 0 ≤ R0 ∧ 0 ≤ F1 ∧ 0 < alphaSq ∧ alphaSq ≤ 1) &&
  checkCoupledJ2CoverAux 0 cells &&
  cells.all (checkCoupledJ2CellQ F1 c2 alphaSq A1 B1 R0 S2_lb)

private theorem exists_coupledJ2Cell_of_cover :
    ∀ {cells : List CoupledJ2CellQ} {cur : ℚ},
      checkCoupledJ2CoverAux cur cells = true →
      ∀ {p : ℝ}, (cur : ℝ) ≤ p → p ≤ 1 →
        p ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.pLo : ℝ) ≤ p ∧ p ≤ (c.pHi : ℝ)
  | [], cur, hchk, p, _, hp1 => by
    unfold checkCoupledJ2CoverAux at hchk
    have hle : (1 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hchk
    exact Or.inl (hp1.trans hle)
  | c :: rest, cur, hchk, p, hcur, hp1 => by
    unfold checkCoupledJ2CoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hpc : p ≤ (c.pHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hcur, hpc⟩
    · push Not at hpc
      have hmax : ((max cur c.pHi : ℚ) : ℝ) ≤ p := by rw [Rat.cast_max]; exact max_le hcur hpc.le
      rcases exists_coupledJ2Cell_of_cover hrest hmax hp1 with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.pHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- **Theorem B (`lift_j2_hkz3_coupled_sound`):**
Exact 100%-sound coupled `j = 1 / j = 2` HKZ-3 anisotropic lift on `p₀ ∈ [0, 1]`.
Given `0 < t₀, t₁`, `3 t₀ ≤ 4 t₁`, `p₀ ∈ [0, 1]`, `F₁ ≤ t₀`, the coupled `j = 1` bound
`R₀ ≤ (A₁ √p₀ + B₁ √(1 - p₀)) √t₀`, and the `j = 2` anisotropic Babai bound
`c₂ ≤ α² (t₀ + t₁) + (1 - α²) (p₀ t₀ + (1 - p₀) t₁)`, proves `(S2_lb : ℝ) ≤ t₀ + t₁`! -/
theorem lift_j2_hkz3_coupled_sound {F1 c2 alphaSq A1 B1 R0 S2_lb : ℚ}
    {cells : List CoupledJ2CellQ}
    (hchk : checkLiftJ2Hkz3CoupledQ F1 c2 alphaSq A1 B1 R0 S2_lb cells = true)
    {t0 t1 p0 : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (hkz : 3 * t0 ≤ 4 * t1)
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hF1 : (F1 : ℝ) ≤ t0)
    (hcouple : (R0 : ℝ) ≤ ((A1 : ℝ) * Real.sqrt p0 + (B1 : ℝ) * Real.sqrt (1 - p0)) * Real.sqrt t0)
    (hbind : (c2 : ℝ) ≤ (alphaSq : ℝ) * (t0 + t1) + (1 - (alphaSq : ℝ)) * (p0 * t0 + (1 - p0) * t1)) :
    (S2_lb : ℝ) ≤ t0 + t1 := by
  unfold checkLiftJ2Hkz3CoupledQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hA1, hB1, hR0, hF10, hα0, hα1⟩, hcov⟩, hall⟩
  have hcell : ∃ c ∈ cells, (c.pLo : ℝ) ≤ p0 ∧ p0 ≤ (c.pHi : ℝ) := by
    rcases exists_coupledJ2Cell_of_cover hcov (by exact_mod_cast hp0) hp1 with hle | hex
    · -- `p0 ≤ 0` ⇒ `p0 = 0`; since `cells` covers `[0, 1]`, head has `pLo ≤ 0 ≤ pHi` or another cell does
      cases cells with
      | nil =>
        unfold checkCoupledJ2CoverAux at hcov
        norm_num at hcov
      | cons c0 rest =>
        unfold checkCoupledJ2CoverAux at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        have hc0_lo : (c0.pLo : ℝ) ≤ 0 := by exact_mod_cast hcov.1.1
        have hc0_hi : (0 : ℝ) ≤ (c0.pHi : ℝ) := by
          have := hall c0 List.mem_cons_self
          unfold checkCoupledJ2CellQ at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact_mod_cast this.1.1.trans this.1.2.1
        have hp0_eq : p0 = 0 := le_antisymm (by simpa using hle) hp0
        exact ⟨c0, List.mem_cons_self, by linarith, by linarith⟩
    · exact hex
  rcases hcell with ⟨c, hc_mem, hc_lo, hc_hi⟩
  have hc_ok := hall c hc_mem
  unfold checkCoupledJ2CellQ at hc_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
  rcases hc_ok with ⟨⟨hpLo0, hpLoHi, hpHi1, _, _⟩, hbranch⟩
  set S2 : ℝ := t0 + t1
  have hS2_pos : 0 < S2 := by linarith
  have hα0R : (0 : ℝ) < (alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hlin : (alphaSq : ℝ) * S2 + (1 - (alphaSq : ℝ)) * (p0 * t0 + (1 - p0) * t1) =
      ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - p0)) * S2 +
        (1 - (alphaSq : ℝ)) * (2 * p0 - 1) * t0 := by
    dsimp only [S2]; ring
  rw [hlin] at hbind
  by_cases hhalf : c.pHi ≤ 1 / 2
  · simp only [hhalf, ↓reduceIte, decide_eq_true_eq] at hbranch
    have hpHi_half : (c.pHi : ℝ) ≤ 1 / 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hhalf; push_cast at h; exact h
    have hp0_half : p0 ≤ 1 / 2 := hc_hi.trans hpHi_half
    set t0_lbQ : ℚ :=
      if 0 < c.mHi ∧ 0 ≤ c.uHi ∧ c.pHi * (1 - c.pLo) ≤ c.uHi ^ 2 ∧
         A1 ^ 2 * c.pHi + B1 ^ 2 * (1 - c.pLo) + 2 * A1 * B1 * c.uHi ≤ c.mHi ^ 2
      then max F1 (R0 ^ 2 / c.mHi ^ 2)
      else F1
    have ht0_lb_le : (t0_lbQ : ℝ) ≤ t0 := by
      dsimp only [t0_lbQ]
      split_ifs with hcond
      · rcases hcond with ⟨hmPos, hu0, huSq, hmSq⟩
        rw [Rat.cast_max]
        refine max_le hF1 ?_
        have hA1R : (0 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast hA1
        have hB1R : (0 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hB1
        have hR0R : (0 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0
        have hmPosR : (0 : ℝ) < (c.mHi : ℝ) := by exact_mod_cast hmPos
        have hu0R : (0 : ℝ) ≤ (c.uHi : ℝ) := by exact_mod_cast hu0
        set M : ℝ := (A1 : ℝ) * Real.sqrt p0 + (B1 : ℝ) * Real.sqrt (1 - p0)
        have hM_nn : 0 ≤ M := by positivity
        have hM_le : M ≤ (c.mHi : ℝ) := by
          have hsq1 : Real.sqrt (p0 * (1 - p0)) ≤ (c.uHi : ℝ) := by
            have h1 : p0 * (1 - p0) ≤ (c.pHi : ℝ) * (1 - (c.pLo : ℝ)) :=
              mul_le_mul hc_hi (by linarith) (by linarith) (by linarith [Rat.cast_le (K := ℝ).mpr hpLo0, hc_lo])
            have h2 : (c.pHi : ℝ) * (1 - (c.pLo : ℝ)) ≤ (c.uHi : ℝ) ^ 2 := by
              have h := Rat.cast_le (K := ℝ).mpr huSq; push_cast at h; exact h
            rw [← Real.sqrt_sq hu0R]
            exact Real.sqrt_le_sqrt (h1.trans h2)
          have hMsq : M ^ 2 ≤ (c.mHi : ℝ) ^ 2 := by
            have hprod : Real.sqrt p0 * Real.sqrt (1 - p0) = Real.sqrt (p0 * (1 - p0)) :=
              (Real.sqrt_mul hp0 (1 - p0)).symm
            have hsqM : M ^ 2 = (A1 : ℝ) ^ 2 * p0 + (B1 : ℝ) ^ 2 * (1 - p0) +
                2 * (A1 : ℝ) * (B1 : ℝ) * Real.sqrt (p0 * (1 - p0)) := by
              dsimp only [M]
              rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith)]
              have hmid : 2 * ((A1 : ℝ) * Real.sqrt p0) * ((B1 : ℝ) * Real.sqrt (1 - p0)) =
                  2 * (A1 : ℝ) * (B1 : ℝ) * (Real.sqrt p0 * Real.sqrt (1 - p0)) := by ring
              rw [hmid, hprod]; ring
            have h1 : (A1 : ℝ) ^ 2 * p0 ≤ (A1 : ℝ) ^ 2 * (c.pHi : ℝ) :=
              mul_le_mul_of_nonneg_left hc_hi (sq_nonneg _)
            have h2 : (B1 : ℝ) ^ 2 * (1 - p0) ≤ (B1 : ℝ) ^ 2 * (1 - (c.pLo : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have h3 : 2 * (A1 : ℝ) * (B1 : ℝ) * Real.sqrt (p0 * (1 - p0)) ≤
                2 * (A1 : ℝ) * (B1 : ℝ) * (c.uHi : ℝ) :=
              mul_le_mul_of_nonneg_left hsq1 (by positivity)
            have h4 : (A1 : ℝ) ^ 2 * (c.pHi : ℝ) + (B1 : ℝ) ^ 2 * (1 - (c.pLo : ℝ)) +
                2 * (A1 : ℝ) * (B1 : ℝ) * (c.uHi : ℝ) ≤ (c.mHi : ℝ) ^ 2 := by
              have h := Rat.cast_le (K := ℝ).mpr hmSq; push_cast at h; exact h
            linarith
          nlinarith [sq_nonneg (M - (c.mHi : ℝ))]
        have hR_le : (R0 : ℝ) ≤ (c.mHi : ℝ) * Real.sqrt t0 :=
          hcouple.trans (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg t0))
        have hRsq : (R0 : ℝ) ^ 2 ≤ (c.mHi : ℝ) ^ 2 * t0 := by
          have hsq := pow_le_pow_left₀ hR0R hR_le 2
          rw [mul_pow, Real.sq_sqrt ht0.le] at hsq; exact hsq
        push_cast
        exact (div_le_iff₀ (sq_pos_of_pos hmPosR)).mpr (by linarith)
      · exact hF1
    have hpLo_le1 : (c.pLo : ℝ) ≤ 1 := by
      have h := Rat.cast_le (K := ℝ).mpr (hpLoHi.trans hpHi1); push_cast at h; exact h
    have hcoeff_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pLo : ℝ)) := by
      nlinarith
    have hstep1 : ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - p0)) * S2 ≤
        ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pLo : ℝ))) * S2 := by
      have hdiff : (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - p0) ≤
          (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pLo : ℝ)) := by nlinarith
      exact mul_le_mul_of_nonneg_right hdiff hS2_pos.le
    have hstep2 : (1 - (alphaSq : ℝ)) * (1 - 2 * (c.pHi : ℝ)) * (t0_lbQ : ℝ) ≤
        (1 - (alphaSq : ℝ)) * (1 - 2 * p0) * t0 := by
      have ht0_lb_nn : (0 : ℝ) ≤ (t0_lbQ : ℝ) := by
        dsimp only [t0_lbQ]; split_ifs
        · rw [Rat.cast_max]; exact le_trans (by exact_mod_cast hF10) (le_max_left _ _)
        · exact_mod_cast hF10
      have h1 : 1 - 2 * (c.pHi : ℝ) ≤ 1 - 2 * p0 := by linarith
      have h2 : 0 ≤ 1 - 2 * (c.pHi : ℝ) := by linarith
      have h3 : (1 - 2 * (c.pHi : ℝ)) * (t0_lbQ : ℝ) ≤ (1 - 2 * p0) * t0 :=
        mul_le_mul h1 ht0_lb_le ht0_lb_nn (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - (alphaSq : ℝ))
      linarith
    have hbranchR : (S2_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - (c.pLo : ℝ))) ≤
        (c2 : ℝ) + (1 - (alphaSq : ℝ)) * (1 - 2 * (c.pHi : ℝ)) * (t0_lbQ : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hbranch; push_cast at h; exact h
    nlinarith
  · simp only [hhalf, ↓reduceIte, decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨hlo_half, hineqQ⟩
    have hlo_halfR : (1 / 2 : ℝ) ≤ (c.pLo : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hlo_half; push_cast at h; exact h
    have hp0_ge_half : (1 / 2 : ℝ) ≤ p0 := hlo_halfR.trans hc_lo
    have ht0_le : t0 ≤ (4 / 7 : ℝ) * S2 := by dsimp only [S2]; linarith
    have hcoeff_pos : 0 < (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.pHi : ℝ)) / 7 := by
      have : (0 : ℝ) ≤ (c.pHi : ℝ) := by exact_mod_cast hpLo0.trans hpLoHi
      nlinarith
    have hstep : (c2 : ℝ) ≤ ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.pHi : ℝ)) / 7) * S2 := by
      have h1 : (1 - (alphaSq : ℝ)) * (2 * p0 - 1) * t0 ≤
          (1 - (alphaSq : ℝ)) * (2 * p0 - 1) * ((4 / 7 : ℝ) * S2) :=
        mul_le_mul_of_nonneg_left ht0_le (mul_nonneg (by linarith) (by linarith))
      have h2 : ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (1 - p0)) * S2 +
          (1 - (alphaSq : ℝ)) * (2 * p0 - 1) * ((4 / 7 : ℝ) * S2) =
          ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + p0) / 7) * S2 := by ring
      have h3 : ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + p0) / 7) * S2 ≤
          ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.pHi : ℝ)) / 7) * S2 := by
        have hdiff : (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + p0) / 7 ≤
            (alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.pHi : ℝ)) / 7 := by nlinarith
        exact mul_le_mul_of_nonneg_right hdiff hS2_pos.le
      linarith
    have hineqR : (S2_lb : ℝ) * ((alphaSq : ℝ) + (1 - (alphaSq : ℝ)) * (3 + (c.pHi : ℝ)) / 7) ≤
        (c2 : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hineqQ; push_cast at h; exact h
    nlinarith

end Hkz3AnisoLift

/-! ## §3  Rank-2 Flat Shift & Anisotropic `R++` (`ideas/RESEARCH_n1b_analytic_push.md §2.1–2.2`) -/

section Rank2FlatShift

variable {n : ℕ}

/-! ### §3.1  General Shifted-Leverage Bounds on Arbitrary Subsets/Flats `G` -/

private theorem starProjection_congr_n2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) (x : E) : K₁.starProjection x = K₂.starProjection x := by
  subst h; rfl

private theorem starProjection_eq_zero_of_mem_orth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x : E} (hx : x ∈ Kᗮ) :
    K.starProjection x = 0 := by
  have h1 : inner ℝ (K.starProjection x) x = 0 :=
    (Submodule.mem_orthogonal K x).mp hx (K.starProjection x) (Submodule.starProjection_apply_mem K x)
  have h2 : inner ℝ (K.starProjection x) (x - K.starProjection x) = 0 :=
    (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      (K.starProjection x) (Submodule.starProjection_apply_mem K x)
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
  exact inner_self_eq_zero.mp h2

private theorem norm_euclideanSingle_one (k : Fin n) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have h1 : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) = 1 := by
    simp
  rw [real_inner_self_eq_norm_sq] at h1
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

private theorem finrank_comap_subtype_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K S : Submodule ℝ E} (h : S ≤ K) :
    Module.finrank ℝ (S.comap K.subtype) = Module.finrank ℝ S := by
  have hm : (S.comap K.subtype).map K.subtype = S := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun ⟨_, hyS, hyx⟩ => hyx ▸ hyS, fun hxS => ⟨⟨x, h hxS⟩, hxS, rfl⟩⟩
  conv_rhs => rw [← hm]
  exact (Submodule.finrank_map_subtype_eq K (S.comap K.subtype)).symm

private theorem proj_sub_unit_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Kv : Submodule ℝ E) {u_hat : E}
    (huV : u_hat ∈ Kv) (hu_norm : ‖u_hat‖ = 1) (x : E) :
    let K := Kv ⊓ (Submodule.span ℝ {u_hat})ᗮ
    ‖K.starProjection x‖ ^ 2 = ‖Kv.starProjection x‖ ^ 2 - (inner ℝ x u_hat) ^ 2 := by
  intro K
  set y := Kv.starProjection x
  have hy_mem : y ∈ Kv := Submodule.starProjection_apply_mem Kv x
  have hinner_eq : inner ℝ y u_hat = inner ℝ x u_hat := by
    have h0 : inner ℝ (x - y) u_hat = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal Kv _).mp (Submodule.sub_starProjection_mem_orthogonal x) u_hat huV
    rw [inner_sub_left] at h0; linarith
  set y₀ := y - (inner ℝ x u_hat) • u_hat
  have hy₀_K : y₀ ∈ K := by
    refine ⟨Kv.sub_mem hy_mem (Kv.smul_mem _ huV), (Submodule.mem_orthogonal _ _).mpr ?_⟩
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one]
    have hcomm : inner ℝ u_hat y = inner ℝ x u_hat := by rw [real_inner_comm]; exact hinner_eq
    rw [hcomm, sub_self, mul_zero]
  have hx_sub_orth : x - y₀ ∈ Kᗮ := by
    refine (Submodule.mem_orthogonal K _).mpr fun w hw => ?_
    have hwV : w ∈ Kv := hw.1
    have hwu : inner ℝ w u_hat = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hw.2 u_hat (Submodule.subset_span (Set.mem_singleton u_hat))
    have hxy : inner ℝ w (x - y) = 0 :=
      (Submodule.mem_orthogonal Kv _).mp (Submodule.sub_starProjection_mem_orthogonal x) w hwV
    have heq : x - y₀ = (x - y) + (inner ℝ x u_hat) • u_hat := by dsimp [y₀]; abel
    rw [heq, inner_add_right, hxy, zero_add, real_inner_smul_right, hwu, mul_zero]
  have hproj_eq : K.starProjection x = y₀ := by
    have h1 : K.starProjection y₀ = y₀ := Submodule.starProjection_eq_self_iff.mpr hy₀_K
    have h2 : K.starProjection (x - y₀) = 0 := starProjection_eq_zero_of_mem_orth K hx_sub_orth
    have h3 : K.starProjection x - K.starProjection y₀ = 0 := by rw [← map_sub, h2]
    rw [h1] at h3; exact sub_eq_zero.mp h3
  rw [hproj_eq]
  have horth : inner ℝ y₀ ((inner ℝ x u_hat) • u_hat) = 0 := by
    rw [real_inner_smul_right]
    have h1 : inner ℝ y₀ u_hat = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hy₀_K.2 u_hat (Submodule.subset_span (Set.mem_singleton u_hat))
    rw [h1, mul_zero]
  have hpyth : ‖y‖ ^ 2 = ‖y₀‖ ^ 2 + (inner ℝ x u_hat) ^ 2 := by
    have heq : y = y₀ + (inner ℝ x u_hat) • u_hat := by dsimp [y₀]; abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu_norm,
      mul_one, sq_abs]
  linarith

private theorem weightedSubspace_inf_eq_orth {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv_ne : v ≠ 0) :
    let Φ := weightEquiv q hq
    let u_hat := (‖Φ v‖)⁻¹ • Φ v
    weightedSubspace q hq (V ⊓ wOrthogonal q v) =
      weightedSubspace q hq V ⊓ (Submodule.span ℝ {u_hat})ᗮ := by
  intro Φ u_hat
  have hv_norm_pos : 0 < ‖Φ v‖ := by
    rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
  ext x
  constructor
  · rintro ⟨y, ⟨hyV, hyO⟩, rfl⟩
    refine ⟨⟨y, hyV, rfl⟩, (Submodule.mem_orthogonal _ _).mpr ?_⟩
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    simp only [u_hat, smul_smul, real_inner_smul_left, Φ]
    have h0 : inner ℝ (weightEquiv q hq v) (weightEquiv q hq y) = 0 := by
      rw [← wInner_eq_inner q hq]; exact hyO
    change (c * ‖weightEquiv q hq v‖⁻¹) * inner ℝ (weightEquiv q hq v) (weightEquiv q hq y) = 0
    rw [h0, mul_zero]
  · rintro ⟨⟨y, hyV, rfl⟩, hxO⟩
    refine ⟨y, ⟨hyV, ?_⟩, rfl⟩
    have h1 := (Submodule.mem_orthogonal _ _).mp hxO u_hat
      (Submodule.subset_span (Set.mem_singleton u_hat))
    simp only [u_hat, real_inner_smul_left, Φ] at h1
    rcases mul_eq_zero.mp h1 with hinv | hw0
    · exact ((inv_ne_zero hv_norm_pos.ne') hinv).elim
    · change wInner q v y = 0
      rw [wInner_eq_inner q hq]; exact hw0

private theorem inner_shiftedDualVec_v {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {G : Finset (Fin n)} {lam : ℝ}
    (hG : lam = 0 ∨ G.Nonempty) (k : Fin n) :
    inner ℝ (shiftedDualVec q hq v G lam k) (weightEquiv q hq v) =
      (1 - lam) * (v k / Real.sqrt (q k)) := by
  unfold shiftedDualVec
  rw [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    ← wInner_eq_inner q hq, wInner_comm, wInner_restrictVec_self]
  simp only [weightEquiv_apply, one_mul, starRingEnd_apply, star_trivial]
  rcases hG with rfl | hGne
  · simp
  · have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
    field_simp [hWG_pos.ne']

/-- **Pointwise Shifted Leverage on `G` (`shiftedLeverage_le_on_subset`):**
For EVERY subspace `V` (`v ∈ V, v > 0`), subset `G`, `k ∈ G`, and `lam ∈ ℝ`:
`h̃_k ≤ 1 - lam * (2 - lam) * w_k / W_G - (1 - lam)² * w_k / W`!
In particular, for `0 ≤ lam ≤ 1`, `h̃_k ≤ 1 - w_k / W ≤ 1` (`L3+` contraction!). -/
theorem shiftedLeverage_le_on_subset {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G : Finset (Fin n)} {lam : ℝ} {k : Fin n} (hkG : k ∈ G) :
    shiftedLeverage q hq V v G lam k ≤
      1 - lam * (2 - lam) * coordWeight q v k / subsetWeight q v G -
        (1 - lam) ^ 2 * coordWeight q v k / wNormSq q v := by
  have hGne : G.Nonempty := ⟨k, hkG⟩
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
  have hv_ne : v ≠ 0 := fun h => (hv k).ne' (congrFun h k)
  let Φ := weightEquiv q hq
  have hv_norm_pos : 0 < ‖Φ v‖ := by
    rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
  let u_hat := (‖Φ v‖)⁻¹ • Φ v
  have huV : u_hat ∈ weightedSubspace q hq V :=
    (weightedSubspace q hq V).smul_mem _ ⟨v, hvV, rfl⟩
  have hu_norm : ‖u_hat‖ = 1 := by
    simp only [u_hat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
    exact inv_mul_cancel₀ hv_norm_pos.ne'
  set e := shiftedDualVec q hq v G lam k
  have hsub := weightedSubspace_inf_eq_orth hq V hv_ne
  unfold shiftedLeverage
  change ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection e‖ ^ 2 ≤ _
  have hproj_sub :
      ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection e‖ ^ 2 =
        ‖(weightedSubspace q hq V).starProjection e‖ ^ 2 - (inner ℝ e u_hat) ^ 2 := by
    rw [starProjection_congr_n2 hsub e]
    exact proj_sub_unit_sq (weightedSubspace q hq V) huV hu_norm e
  rw [hproj_sub]
  have hcontr : ‖(weightedSubspace q hq V).starProjection e‖ ^ 2 ≤ ‖e‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((weightedSubspace q hq V).norm_starProjection_apply_le e) 2
  have he_norm : ‖e‖ ^ 2 = 1 - lam * (2 - lam) * coordWeight q v k / subsetWeight q v G := by
    dsimp only [e, shiftedDualVec]
    rw [norm_sub_sq_real, norm_euclideanSingle_one k, one_pow,
      real_inner_smul_right, EuclideanSpace.inner_single_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
    simp only [weightEquiv_apply, restrictVec, hkG, ↓reduceIte, coordWeight, starRingEnd_apply, star_trivial]
    have hsq : (Real.sqrt (q k)) ^ 2 = q k := Real.sq_sqrt (hq k).le
    have hsq_ne : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    field_simp [hWG_pos.ne', hsq_ne, (hq k).ne']
    rw [hsq]; ring
  have hinner_sq : (inner ℝ e u_hat) ^ 2 = (1 - lam) ^ 2 * coordWeight q v k / wNormSq q v := by
    have h1 : inner ℝ e (Φ v) = (1 - lam) * (v k / Real.sqrt (q k)) :=
      inner_shiftedDualVec_v hq hv (Or.inr hGne) k
    have h2 : ‖Φ v‖ ^ 2 = wNormSq q v := (wNormSq_eq_norm_sq q hq v).symm
    simp only [u_hat, real_inner_smul_right, mul_pow, inv_pow, h1, h2, coordWeight]
    have hsq : (Real.sqrt (q k)) ^ 2 = q k := Real.sq_sqrt (hq k).le
    have hsq_ne : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    have hW_pos : 0 < wNormSq q v := by rw [← h2]; exact sq_pos_of_pos hv_norm_pos
    field_simp [hW_pos.ne', hsq_ne, (hq k).ne']
    rw [hsq]
  linarith

/-- Pointwise `L3+` contraction on `G` (`shiftedLeverage_le_one_on_flat`):
for `k ∈ G` and `0 ≤ lam ≤ 1`, `h̃_k ≤ 1 - w_k / W ≤ 1`. -/
theorem shiftedLeverage_le_one_on_flat {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G : Finset (Fin n)} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {k : Fin n} (hkG : k ∈ G) :
    shiftedLeverage q hq V v G lam k ≤ 1 - coordWeight q v k / wNormSq q v := by
  have h1 := shiftedLeverage_le_on_subset hq V hv hvV (lam := lam) hkG
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv ⟨k, hkG⟩
  have hWG_le_W : subsetWeight q v G ≤ wNormSq q v := by
    rw [wNormSq_eq_subsetWeight_univ]; exact subsetWeight_mono hq v (Finset.subset_univ G)
  have hW_pos : 0 < wNormSq q v := lt_of_lt_of_le hWG_pos hWG_le_W
  have hwk_nn : 0 ≤ coordWeight q v k := coordWeight_nonneg hq v k
  have hdiv_ge : coordWeight q v k / wNormSq q v ≤ coordWeight q v k / subsetWeight q v G :=
    div_le_div_of_nonneg_left hwk_nn hWG_pos hWG_le_W
  have hcoeff_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam0 (by linarith)
  have hmul : lam * (2 - lam) * (coordWeight q v k / wNormSq q v) ≤
      lam * (2 - lam) * (coordWeight q v k / subsetWeight q v G) :=
    mul_le_mul_of_nonneg_left hdiv_ge hcoeff_nn
  have hid : lam * (2 - lam) * (coordWeight q v k / wNormSq q v) +
      (1 - lam) ^ 2 * coordWeight q v k / wNormSq q v = coordWeight q v k / wNormSq q v := by ring
  have hmul' : lam * (2 - lam) * (coordWeight q v k / subsetWeight q v G) =
      lam * (2 - lam) * coordWeight q v k / subsetWeight q v G := by ring
  linarith

/-- **Pointwise Shifted Leverage off `G` (`shiftedLeverage_le_off_subset`):**
For EVERY subspace `V` (`v ∈ V, v > 0`), subset `G`, `k ∉ G`, and `lam ∈ ℝ` (`lam = 0 ∨ G.Nonempty`):
`h̃_k ≤ 1 + w_k * (lam² / W_G - (1 - lam)² / W)`. -/
theorem shiftedLeverage_le_off_subset {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G : Finset (Fin n)} {lam : ℝ} (hG : lam = 0 ∨ G.Nonempty) {k : Fin n} (hkG : k ∉ G) :
    shiftedLeverage q hq V v G lam k ≤
      1 + coordWeight q v k * (lam ^ 2 / subsetWeight q v G - (1 - lam) ^ 2 / wNormSq q v) := by
  have hv_ne : v ≠ 0 := fun h => (hv k).ne' (congrFun h k)
  let Φ := weightEquiv q hq
  have hv_norm_pos : 0 < ‖Φ v‖ := by
    rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
  let u_hat := (‖Φ v‖)⁻¹ • Φ v
  have huV : u_hat ∈ weightedSubspace q hq V :=
    (weightedSubspace q hq V).smul_mem _ ⟨v, hvV, rfl⟩
  have hu_norm : ‖u_hat‖ = 1 := by
    simp only [u_hat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
    exact inv_mul_cancel₀ hv_norm_pos.ne'
  set e := shiftedDualVec q hq v G lam k
  have hsub := weightedSubspace_inf_eq_orth hq V hv_ne
  unfold shiftedLeverage
  change ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection e‖ ^ 2 ≤ _
  have hproj_sub :
      ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection e‖ ^ 2 =
        ‖(weightedSubspace q hq V).starProjection e‖ ^ 2 - (inner ℝ e u_hat) ^ 2 := by
    rw [starProjection_congr_n2 hsub e]
    exact proj_sub_unit_sq (weightedSubspace q hq V) huV hu_norm e
  rw [hproj_sub]
  have hcontr : ‖(weightedSubspace q hq V).starProjection e‖ ^ 2 ≤ ‖e‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((weightedSubspace q hq V).norm_starProjection_apply_le e) 2
  have he_norm : ‖e‖ ^ 2 = 1 + lam ^ 2 * coordWeight q v k / subsetWeight q v G := by
    dsimp only [e, shiftedDualVec]
    rw [norm_sub_sq_real, norm_euclideanSingle_one k, one_pow,
      real_inner_smul_right, EuclideanSpace.inner_single_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
    simp only [weightEquiv_apply, restrictVec, hkG, ↓reduceIte, zero_div, mul_zero, sub_zero, coordWeight]
    rcases hG with rfl | hGne
    · simp
    · have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
      have hsq : (Real.sqrt (q k)) ^ 2 = q k := Real.sq_sqrt (hq k).le
      have hsq_ne : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
      field_simp [hWG_pos.ne', hsq_ne, (hq k).ne']
      rw [hsq]; ring
  have hinner_sq : (inner ℝ e u_hat) ^ 2 = (1 - lam) ^ 2 * coordWeight q v k / wNormSq q v := by
    have h1 : inner ℝ e (Φ v) = (1 - lam) * (v k / Real.sqrt (q k)) :=
      inner_shiftedDualVec_v hq hv hG k
    have h2 : ‖Φ v‖ ^ 2 = wNormSq q v := (wNormSq_eq_norm_sq q hq v).symm
    simp only [u_hat, real_inner_smul_right, mul_pow, inv_pow, h1, h2, coordWeight]
    have hsq : (Real.sqrt (q k)) ^ 2 = q k := Real.sq_sqrt (hq k).le
    have hsq_ne : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    have hW_pos : 0 < wNormSq q v := by rw [← h2]; exact sq_pos_of_pos hv_norm_pos
    field_simp [hW_pos.ne', hsq_ne, (hq k).ne']
    rw [hsq]
  have hrhs : 1 + coordWeight q v k * (lam ^ 2 / subsetWeight q v G - (1 - lam) ^ 2 / wNormSq q v) =
      (1 + lam ^ 2 * coordWeight q v k / subsetWeight q v G) -
        (1 - lam) ^ 2 * coordWeight q v k / wNormSq q v := by ring
  linarith

/-- Helper: coordinate-restriction linear operator `R_H` on `EuclideanSpace ℝ (Fin n)` and
weighted-space shift adjoint `Aᵀ(f) = f - (lam / W_G) * ⟪f, Φ v⟫ • Φ(v_G)`. -/
private noncomputable def shiftAdjOp (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun f := f - (lam * inner ℝ f (weightEquiv q hq v) / subsetWeight q v G) •
    weightEquiv q hq (restrictVec G v)
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

private theorem shiftAdjOp_single (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) (k : Fin n) :
    shiftAdjOp q hq v G lam (EuclideanSpace.single k (1 : ℝ)) =
      shiftedDualVec q hq v G lam k := by
  unfold shiftAdjOp shiftedDualVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_single_left,
    weightEquiv_apply, one_mul, starRingEnd_apply, star_trivial]

private theorem inner_shiftAdjOp_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) (y : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (weightEquiv q hq y) (shiftAdjOp q hq v G lam f) =
      inner ℝ (weightEquiv q hq (coloopShiftMap q v G lam y)) f := by
  unfold shiftAdjOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
    coloopShiftMap_apply, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
    coloopShiftTime, ← wInner_eq_inner q hq]
  rw [real_inner_comm f (weightEquiv q hq v)]
  ring

private noncomputable def coordProjEucl (H : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k => if k ∈ H then x k else 0)
  map_add' x y := by ext k; change (if k ∈ H then x k + y k else 0) = (if k ∈ H then x k else 0) + (if k ∈ H then y k else 0); split_ifs <;> ring
  map_smul' c x := by ext k; change (if k ∈ H then c * x k else 0) = c * (if k ∈ H then x k else 0); split_ifs <;> ring

@[simp]
private theorem coordProjEucl_apply (H : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    coordProjEucl H x k = if k ∈ H then x k else 0 := rfl

private theorem finrank_map_coordProjEucl (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (H : Finset (Fin n)) :
    Module.finrank ℝ ((weightedSubspace q hq V).map (coordProjEucl H)) = matroidRank V H := by
  let M_H := (weightedSubspace q hq V).map (coordProjEucl H)
  let e : M_H →ₗ[ℝ] V.map (restrictToF H) :=
    { toFun := fun x =>
        ⟨fun i => Real.sqrt (q i.1) * (x : EuclideanSpace ℝ (Fin n)) i.1, by
          rcases x.2 with ⟨w, ⟨y, hyV, rfl⟩, hwx⟩
          refine ⟨y, hyV, ?_⟩
          ext ⟨i, hi⟩
          have hxi : (x : EuclideanSpace ℝ (Fin n)) i = y i / Real.sqrt (q i) := by
            rw [← hwx]; simp [hi, weightEquiv_apply]
          rw [hxi, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq i)).ne']; rfl⟩
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  have he_inj : Function.Injective e := by
    intro x₁ x₂ h
    apply Subtype.ext; ext i
    by_cases hi : i ∈ H
    · have hi_eq := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
      dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk] at hi_eq
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne' hi_eq
    · rcases x₁.2 with ⟨w₁, _, hw₁⟩; rcases x₂.2 with ⟨w₂, _, hw₂⟩
      rw [← hw₁, ← hw₂]; simp [hi]
  have he_surj : Function.Surjective e := by
    rintro ⟨g, y, hyV, rfl⟩
    refine ⟨⟨coordProjEucl H (weightEquiv q hq y), ⟨_, ⟨y, hyV, rfl⟩, rfl⟩⟩, ?_⟩
    apply Subtype.ext; ext ⟨i, hi⟩
    change Real.sqrt (q i) * (if i ∈ H then y i / Real.sqrt (q i) else 0) = y i
    simp [hi, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq i)).ne']
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩)

private theorem sum_shiftedLeverage_eq_sum_onb {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (hvV : v ∈ V)
    (G H : Finset (Fin n)) (lam : ℝ) :
    let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
    let M_H := (weightedSubspace q hq V).map (coordProjEucl H)
    let bM := stdOrthonormalBasis ℝ M_H
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k =
      ∑ a : Fin (Module.finrank ℝ M_H),
        ‖K.starProjection (shiftAdjOp q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
  intro K M_H bM
  let bK := stdOrthonormalBasis ℝ K
  let A := shiftAdjOp q hq v G lam
  have hlhs : ∀ k ∈ H, shiftedLeverage q hq V v G lam k =
      ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1))) ^ 2 := by
    intro k _
    unfold shiftedLeverage
    rw [← shiftAdjOp_single]
    let w : K := K.orthogonalProjectionOnto (A (EuclideanSpace.single k 1))
    change ‖w‖ ^ 2 = _
    rw [← bK.sum_sq_inner_right w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : inner ℝ (bK j) w = inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1)) := by
      change inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (EuclideanSpace.single k 1))) = _
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (EuclideanSpace.single k 1) - K.starProjection (A (EuclideanSpace.single k 1))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0; linarith
    rw [h1]
  have hrhs : ∀ a : Fin (Module.finrank ℝ M_H),
      ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 := by
    intro a
    let w : K := K.orthogonalProjectionOnto (A (bM a : EuclideanSpace ℝ (Fin n)))
    change ‖w‖ ^ 2 = _
    rw [← bK.sum_sq_inner_right w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : inner ℝ (bK j) w = inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n))) := by
      change inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) = _
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (bM a : EuclideanSpace ℝ (Fin n)) - K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0; linarith
    rw [h1]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
  change _ = ∑ a : Fin (Module.finrank ℝ M_H), ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2
  simp_rw [hrhs]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (bK j).2 with ⟨y, ⟨hyV, _⟩, hy_eq⟩
  let z_full := weightEquiv q hq (coloopShiftMap q v G lam y)
  have hz_memV : coloopShiftMap q v G lam y ∈ V :=
    V.sub_mem hyV (V.smul_mem _ hvV)
  let zH : M_H := ⟨coordProjEucl H z_full, ⟨z_full, ⟨_, hz_memV, rfl⟩, rfl⟩⟩
  have h1 : ∑ k ∈ H, (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1))) ^ 2 =
      ‖(zH : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hzero : ∀ k ∉ H, ‖(zH : EuclideanSpace ℝ (Fin n)) k‖ ^ 2 = 0 := fun k hk => by
      change ‖if k ∈ H then z_full k else 0‖ ^ 2 = 0; simp [hk]
    rw [← Finset.sum_subset (Finset.subset_univ H) (fun k _ hk => hzero k hk)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h_inner : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1)) =
        inner ℝ (weightEquiv q hq (coloopShiftMap q v G lam y)) (EuclideanSpace.single k 1) := by
      rw [← hy_eq]; exact inner_shiftAdjOp_eq q hq v G lam y (EuclideanSpace.single k 1)
    rw [h_inner, EuclideanSpace.inner_single_right]
    change (1 * z_full k) ^ 2 = ‖if k ∈ H then z_full k else 0‖ ^ 2
    simp [hk, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ a : Fin (Module.finrank ℝ M_H),
      (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 =
      ‖(zH : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    have hparse := bM.sum_sq_inner_right zH
    change _ = ‖zH‖ ^ 2
    rw [← hparse]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h_inner : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n))) =
        inner ℝ (weightEquiv q hq (coloopShiftMap q v G lam y)) (bM a : EuclideanSpace ℝ (Fin n)) := by
      rw [← hy_eq]; exact inner_shiftAdjOp_eq q hq v G lam y (bM a : EuclideanSpace ℝ (Fin n))
    rw [h_inner, real_inner_comm]
    congr 1
    rcases (bM a).2 with ⟨w, _, hw⟩
    change inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) z_full =
      inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (coordProjEucl H z_full)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ H
    · simp [coordProjEucl, hk]
    · have ha0 : (bM a : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw]; simp [coordProjEucl, hk]
      simp [ha0]
  rw [h1, h2]

/-- **Exact Shifted-Leverage Sum on `H = G` (`sum_shiftedLeverage_eq_subset_le`):**
For ANY subspace `V` (`v ∈ V, v > 0`), nonempty `G : Finset (Fin n)`, and `lam ∈ ℝ`:
`∑ k ∈ G, shiftedLeverage q hq V v G lam k ≤ (matroidRank V G - 1) + (1 - lam)² * (1 - W_G / W)`! -/
theorem sum_shiftedLeverage_eq_subset_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G : Finset (Fin n)} (hG : G.Nonempty) (lam : ℝ) :
    ∑ k ∈ G, shiftedLeverage q hq V v G lam k ≤
      ((matroidRank V G : ℝ) - 1) + (1 - lam) ^ 2 * (1 - subsetWeight q v G / wNormSq q v) := by
  let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  let M_G := (weightedSubspace q hq V).map (coordProjEucl G)
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hG
  have hWG_norm : ‖weightEquiv q hq (restrictVec G v)‖ = Real.sqrt (subsetWeight q v G) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
  have hWG_norm_pos : 0 < ‖weightEquiv q hq (restrictVec G v)‖ := by
    rw [hWG_norm]; exact Real.sqrt_pos.mpr hWG_pos
  have hvG_mem_MG : weightEquiv q hq (restrictVec G v) ∈ M_G := by
    refine ⟨weightEquiv q hq v, ⟨v, hvV, rfl⟩, ?_⟩
    ext k
    change (if k ∈ G then v k / Real.sqrt (q k) else 0) = (if k ∈ G then v k else 0) / Real.sqrt (q k)
    split_ifs <;> simp [zero_div]
  let uG : EuclideanSpace ℝ (Fin n) := (‖weightEquiv q hq (restrictVec G v)‖)⁻¹ • weightEquiv q hq (restrictVec G v)
  have huG_mem : uG ∈ M_G := M_G.smul_mem _ hvG_mem_MG
  have huG_norm : ‖uG‖ = 1 := by
    simp only [uG, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hWG_norm_pos]
    exact inv_mul_cancel₀ hWG_norm_pos.ne'
  -- Decompose `M_G = span(uG) ⊕_⊥ M₀` where `M₀ := M_G ⊓ (span {uG})ᗮ`
  let M₀ := M_G ⊓ (Submodule.span ℝ {uG})ᗮ
  have hdim_MG : Module.finrank ℝ M_G = matroidRank V G := finrank_map_coordProjEucl q hq V G
  have hdim_M₀ : Module.finrank ℝ M₀ + 1 = matroidRank V G := by
    let f : M_G →ₗ[ℝ] ℝ :=
      { toFun := fun x => inner ℝ (x : EuclideanSpace ℝ (Fin n)) uG
        map_add' := fun x y => inner_add_left _ _ _
        map_smul' := fun c x => real_inner_smul_left _ _ _ }
    have hker : LinearMap.ker f = M₀.comap M_G.subtype := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
        Submodule.coe_subtype, M₀, Submodule.mem_inf, hx, true_and, Submodule.mem_orthogonal]
      constructor
      · intro h0 w hw
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
      · intro h0
        rw [real_inner_comm]
        exact h0 uG (Submodule.subset_span (Set.mem_singleton uG))
    have hsurj : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]; intro r _
      refine ⟨r • ⟨uG, huG_mem⟩, ?_⟩
      change inner ℝ (r • uG) uG = r
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, huG_norm, one_pow, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, hker] at hrn
    have hker_dim : Module.finrank ℝ (M₀.comap M_G.subtype) = Module.finrank ℝ M₀ :=
      finrank_comap_subtype_eq inf_le_left
    rw [hker_dim, hdim_MG] at hrn; omega
  -- Evaluate LHS using ONB `{uG} ∪ bM₀` of `M_G` via `sum_shiftedLeverage_eq_sum_onb`!
  -- Actually even simpler: for ANY `x ∈ M_G`, `x = ⟪x, uG⟫ • uG + x₀` (`x₀ ∈ M₀`),
  -- and for `x₀ ∈ M₀`, `⟪x₀, Φ v⟫ = ⟪x₀, Φ(v_G)⟫ = 0`, so `shiftAdjOp x₀ = x₀`!
  -- And for `uG`, `shiftAdjOp uG = (1 - lam) • uG`!
  let bM := stdOrthonormalBasis ℝ M_G
  rw [sum_shiftedLeverage_eq_sum_onb hq V v hvV G G lam]
  have hA_eq : ∀ x : M_G,
      shiftAdjOp q hq v G lam (x : EuclideanSpace ℝ (Fin n)) =
        (x : EuclideanSpace ℝ (Fin n)) - (lam * inner ℝ (x : EuclideanSpace ℝ (Fin n)) uG) • uG := by
    intro x
    rcases x.2 with ⟨w, _, hw⟩
    have hinner_v : inner ℝ (x : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq v) =
        inner ℝ (x : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq (restrictVec G v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ G
      · simp [weightEquiv_apply, restrictVec, hk]
      · have hx0 : (x : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw]; simp [coordProjEucl, hk]
        simp [hx0]
    unfold shiftAdjOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hinner_v]
    have hsm : (lam * inner ℝ (x : EuclideanSpace ℝ (Fin n)) uG) • uG =
        (lam * inner ℝ (x : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq (restrictVec G v)) /
          subsetWeight q v G) • weightEquiv q hq (restrictVec G v) := by
      simp only [uG, real_inner_smul_right, smul_smul]
      congr 1
      have hsq : ‖weightEquiv q hq (restrictVec G v)‖ ^ 2 = subsetWeight q v G := by
        rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
      field_simp [hWG_norm_pos.ne', hWG_pos.ne']
      rw [← hsq]; ring
    rw [hsm]
  -- Compute `‖K.starProjection (A (bM a))‖²` by expanding `A (bM a) = bM a - (lam c_a) • uG`!
  -- Better: `K.starProjection (bM a - lam c_a • uG) = P_K(bM a) - lam c_a • P_K(uG)`!
  -- Summing over `a`: `∑_a ‖P_K(bM a)‖² - 2 lam ∑_a c_a ⟪P_K(bM a), P_K(uG)⟫ + lam² (∑_a c_a²) ‖P_K(uG)‖²`!
  -- Since `∑_a c_a • bM a = uG` (`bM` is ONB of `M_G` and `uG ∈ M_G`),
  -- `∑_a c_a² = ‖uG‖² = 1` AND `∑_a c_a ⟪P_K(bM a), P_K(uG)⟫ = ⟪P_K(uG), P_K(uG)⟫ = ‖P_K(uG)‖²`!!
  set PK := K.starProjection
  have hsum_expand :
      ∑ a : Fin (Module.finrank ℝ M_G), ‖PK (shiftAdjOp q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        (∑ a : Fin (Module.finrank ℝ M_G), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2) -
          lam * (2 - lam) * ‖PK uG‖ ^ 2 := by
    have hterm : ∀ a : Fin (Module.finrank ℝ M_G),
        ‖PK (shiftAdjOp q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
          ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
            2 * lam * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG *
              inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK uG) +
            lam ^ 2 * (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) ^ 2 * ‖PK uG‖ ^ 2 := by
      intro a
      rw [hA_eq (bM a), map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrepr : (⟨uG, huG_mem⟩ : M_G) = ∑ a, (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) • bM a := by
      have h := (bM.sum_repr ⟨uG, huG_mem⟩).symm
      rw [h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [bM.repr_apply_apply]; rfl
    have hrepr_val : uG = ∑ a, (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) • (bM a : EuclideanSpace ℝ (Fin n)) := by
      have := congrArg Subtype.val hrepr
      simpa using this
    have hsum_c2 : ∑ a : Fin (Module.finrank ℝ M_G), (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) ^ 2 = 1 := by
      have hp := bM.sum_sq_inner_right ⟨uG, huG_mem⟩
      have h1 : ‖(⟨uG, huG_mem⟩ : M_G)‖ ^ 2 = 1 := by change ‖uG‖ ^ 2 = 1; rw [huG_norm]; norm_num
      rw [h1] at hp; exact hp
    have hsum_cross :
        ∑ a : Fin (Module.finrank ℝ M_G),
          2 * lam * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG *
            inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK uG) =
          2 * lam * ‖PK uG‖ ^ 2 := by
      have h1 : ∀ a, 2 * lam * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG *
            inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK uG) =
          2 * lam * inner ℝ ((inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) • PK (bM a : EuclideanSpace ℝ (Fin n))) (PK uG) := by
        intro a; rw [real_inner_smul_left]; ring
      have h2 : ∑ a : Fin (Module.finrank ℝ M_G),
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) • PK (bM a : EuclideanSpace ℝ (Fin n)) = PK uG := by
        simp_rw [← map_smul]; rw [← map_sum, ← hrepr_val]
      simp_rw [h1]; rw [← Finset.mul_sum, ← sum_inner, h2, real_inner_self_eq_norm_sq]
    have hsum_sq :
        ∑ a : Fin (Module.finrank ℝ M_G),
          lam ^ 2 * (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) ^ 2 * ‖PK uG‖ ^ 2 =
          lam ^ 2 * ‖PK uG‖ ^ 2 := by
      have h1 : ∀ a, lam ^ 2 * (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) ^ 2 * ‖PK uG‖ ^ 2 =
          (lam ^ 2 * ‖PK uG‖ ^ 2) * (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uG) ^ 2 := fun a => by ring
      simp_rw [h1, ← Finset.mul_sum, hsum_c2, mul_one]
    rw [hsum_cross, hsum_sq]; ring
  rw [hsum_expand]
  -- Now bound `∑_a ‖PK(bM a)‖² ≤ (matroidRank V G - 1) + ‖PK uG‖²` using ONB of `M₀` + `uG`!
  -- Wait: `∑_a ‖PK(bM a)‖²` is basis-independent on `M_G`, so comparing with ONB `{uG} ∪ bM₀`:
  have htrace_le : ∑ a : Fin (Module.finrank ℝ M_G), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      ((matroidRank V G : ℝ) - 1) + ‖PK uG‖ ^ 2 := by
    -- Expand `‖PK(bM a)‖² = ∑_j ⟪bK j, bM a⟫²`, swap sum: `= ∑_j ‖M_G.starProjection (bK j)‖²`!
    -- Split `M_G.starProjection (bK j) = ⟪bK j, uG⟫ • uG + M₀.starProjection (bK j)` (orthogonal!).
    -- Summing over `j`: `∑_j ⟪bK j, uG⟫² = ‖PK uG‖²`, and `∑_j ‖M₀.starProjection (bK j)‖² = ∑_{c ∈ ONB(M₀)} ‖PK(bM₀ c)‖² ≤ dim M₀`!
    let bK := stdOrthonormalBasis ℝ K
    let bM₀ := stdOrthonormalBasis ℝ M₀
    have hstep1 : ∑ a : Fin (Module.finrank ℝ M_G), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K), ‖M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have hL : ∀ a, ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro a
        let w : K := K.orthogonalProjectionOnto (bM a : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bK.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
            ((bM a : EuclideanSpace ℝ (Fin n)) - PK (bM a : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
        rw [inner_sub_right] at h0
        change (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM a : EuclideanSpace ℝ (Fin n))) =
          inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n)) by linarith]
      have hR : ∀ j, ‖M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ a : Fin (Module.finrank ℝ M_G), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro j
        let w : M_G := M_G.orthogonalProjectionOnto (bK j : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bM.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h0 : inner ℝ (bM a : EuclideanSpace ℝ (Fin n))
            ((bK j : EuclideanSpace ℝ (Fin n)) - M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal M_G _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bM a).2
        rw [inner_sub_right] at h0
        have hinner_eq : inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n))) =
            inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n)) := by
          have hcomm := real_inner_comm (bM a : EuclideanSpace ℝ (Fin n)) (bK j : EuclideanSpace ℝ (Fin n))
          linarith
        change (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [hinner_eq]
      simp_rw [hL, hR]; exact Finset.sum_comm
    rw [hstep1]
    have hsplit_j : ∀ j : Fin (Module.finrank ℝ K),
        ‖M_G.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
            (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uG) ^ 2 := fun j => by
      have h := proj_sub_unit_sq M_G huG_mem huG_norm (bK j : EuclideanSpace ℝ (Fin n))
      dsimp only at h; linarith
    simp_rw [hsplit_j, Finset.sum_add_distrib]
    have hPK_uG : ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uG) ^ 2 =
        ‖PK uG‖ ^ 2 := by
      let w : K := K.orthogonalProjectionOnto uG
      change _ = ‖w‖ ^ 2; rw [← bK.sum_sq_inner_right w]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (uG - PK uG) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0
      change _ = (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK uG)) ^ 2
      rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK uG) =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uG by linarith]
    have hM₀_le : ∑ j : Fin (Module.finrank ℝ K), ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (Module.finrank ℝ M₀ : ℝ) := by
      have hR : ∀ j, ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ c : Fin (Module.finrank ℝ M₀), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro j
        let w : M₀ := M₀.orthogonalProjectionOnto (bK j : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bM₀.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h0 : inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n))
            ((bK j : EuclideanSpace ℝ (Fin n)) - M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal M₀ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bM₀ c).2
        rw [inner_sub_right] at h0
        have hinner_eq : inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))) =
            inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n)) := by
          have hcomm := real_inner_comm (bM₀ c : EuclideanSpace ℝ (Fin n)) (bK j : EuclideanSpace ℝ (Fin n))
          linarith
        change (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [hinner_eq]
      simp_rw [hR]; rw [Finset.sum_comm]
      calc ∑ c : Fin (Module.finrank ℝ M₀), ∑ j : Fin (Module.finrank ℝ K),
              (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n))) ^ 2
          = ∑ c : Fin (Module.finrank ℝ M₀), ‖PK (bM₀ c : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            let w : K := K.orthogonalProjectionOnto (bM₀ c : EuclideanSpace ℝ (Fin n))
            change _ = ‖w‖ ^ 2; rw [← bK.sum_sq_inner_right w]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
                ((bM₀ c : EuclideanSpace ℝ (Fin n)) - PK (bM₀ c : EuclideanSpace ℝ (Fin n))) = 0 :=
              (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
            rw [inner_sub_right] at h0
            change _ = (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM₀ c : EuclideanSpace ℝ (Fin n)))) ^ 2
            rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM₀ c : EuclideanSpace ℝ (Fin n))) =
              inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n)) by linarith]
        _ ≤ ∑ _c : Fin (Module.finrank ℝ M₀), (1 : ℝ) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hle := K.norm_starProjection_apply_le (bM₀ c : EuclideanSpace ℝ (Fin n))
            have hn1 : ‖(bM₀ c : EuclideanSpace ℝ (Fin n))‖ = 1 := by
              change ‖bM₀ c‖ = 1; exact bM₀.orthonormal.1 c
            rw [hn1] at hle
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2; simpa using hsq
        _ = (Module.finrank ℝ M₀ : ℝ) := by simp
    have hdim_cast : (Module.finrank ℝ M₀ : ℝ) = (matroidRank V G : ℝ) - 1 := by
      have : ((Module.finrank ℝ M₀ : ℕ) : ℝ) + 1 = (matroidRank V G : ℝ) := by exact_mod_cast hdim_M₀
      linarith
    linarith
  have hPK_uG_le : ‖PK uG‖ ^ 2 ≤ 1 - subsetWeight q v G / wNormSq q v := by
    have hv_ne : v ≠ 0 := fun h => (hv hG.choose).ne' (congrFun h hG.choose)
    let Φ := weightEquiv q hq
    have hv_norm_pos : 0 < ‖Φ v‖ := by
      rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
    let u_hat := (‖Φ v‖)⁻¹ • Φ v
    have huV : u_hat ∈ weightedSubspace q hq V := (weightedSubspace q hq V).smul_mem _ ⟨v, hvV, rfl⟩
    have hu_norm : ‖u_hat‖ = 1 := by
      simp only [u_hat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
      exact inv_mul_cancel₀ hv_norm_pos.ne'
    have hsub := weightedSubspace_inf_eq_orth hq V hv_ne
    have hp : ‖K.starProjection uG‖ ^ 2 =
        ‖(weightedSubspace q hq V).starProjection uG‖ ^ 2 - (inner ℝ uG u_hat) ^ 2 := by
      change ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection uG‖ ^ 2 = _
      rw [starProjection_congr_n2 hsub uG]
      exact proj_sub_unit_sq (weightedSubspace q hq V) huV hu_norm uG
    have hcontr : ‖(weightedSubspace q hq V).starProjection uG‖ ^ 2 ≤ 1 := by
      have h1 := (weightedSubspace q hq V).norm_starProjection_apply_le uG
      rw [huG_norm] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2; simpa using h2
    have hinner : (inner ℝ uG u_hat) ^ 2 = subsetWeight q v G / wNormSq q v := by
      have h1 : inner ℝ (weightEquiv q hq (restrictVec G v)) (Φ v) = subsetWeight q v G := by
        dsimp [Φ]; rw [← wInner_eq_inner q hq, wInner_comm, wInner_restrictVec_self]
      have h2 : ‖weightEquiv q hq (restrictVec G v)‖ ^ 2 = subsetWeight q v G := by
        rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
      have h3 : ‖Φ v‖ ^ 2 = wNormSq q v := (wNormSq_eq_norm_sq q hq v).symm
      have hW_pos : 0 < wNormSq q v := by rw [← h3]; exact sq_pos_of_pos hv_norm_pos
      simp only [uG, u_hat, real_inner_smul_left, real_inner_smul_right, h1, mul_pow, inv_pow, h2, h3]
      field_simp [hWG_pos.ne', hW_pos.ne']
    change ‖K.starProjection uG‖ ^ 2 ≤ _
    linarith
  have h1ml_nn : 0 ≤ (1 - lam) ^ 2 := sq_nonneg _
  have hid : (1 : ℝ) - lam * (2 - lam) = (1 - lam) ^ 2 := by ring
  nlinarith

/-- **Exact Shifted-Leverage Sum on Superset `H ⊇ G` at `λ = 1` (`sum_shiftedLeverage_superset_lam1_le`):**
For ANY subspace `V` (`v ∈ V, v > 0`), nonempty `G ⊆ H`:
`∑ k ∈ H, shiftedLeverage q hq V v G 1 k ≤ (matroidRank V H - 1) + subsetWeight q v (H \ G) / subsetWeight q v G`! -/
theorem sum_shiftedLeverage_superset_lam1_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G H : Finset (Fin n)} (hG : G.Nonempty) (hGH : G ⊆ H) :
    ∑ k ∈ H, shiftedLeverage q hq V v G 1 k ≤
      ((matroidRank V H : ℝ) - 1) + subsetWeight q v (H \ G) / subsetWeight q v G := by
  let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  let M_H := (weightedSubspace q hq V).map (coordProjEucl H)
  let A := shiftAdjOp q hq v G 1
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hG
  -- `w0 := M_H.starProjection (Φ(v_G))` is nonzero because `⟪Φ(v_H), w0⟫ = ⟪Φ(v_H), Φ(v_G)⟫ = W_G > 0`!
  let vH_e : EuclideanSpace ℝ (Fin n) := weightEquiv q hq (restrictVec H v)
  let vG_e : EuclideanSpace ℝ (Fin n) := weightEquiv q hq (restrictVec G v)
  have hvH_mem : vH_e ∈ M_H := by
    refine ⟨weightEquiv q hq v, ⟨v, hvV, rfl⟩, ?_⟩
    ext k
    change (if k ∈ H then v k / Real.sqrt (q k) else 0) = (if k ∈ H then v k else 0) / Real.sqrt (q k)
    split_ifs <;> simp [zero_div]
  let w0 : EuclideanSpace ℝ (Fin n) := M_H.starProjection vG_e
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have h1 : inner ℝ vH_e vG_e = inner ℝ vH_e w0 := by
      have ho : inner ℝ vH_e (vG_e - w0) = 0 :=
        (Submodule.mem_orthogonal M_H _).mp (Submodule.sub_starProjection_mem_orthogonal vG_e) vH_e hvH_mem
      rw [inner_sub_right] at ho; linarith
    rw [h0, inner_zero_right] at h1
    have h2 : inner ℝ vH_e vG_e = subsetWeight q v G := by
      rw [← wInner_eq_inner q hq, wInner_restrictVec_right]
      unfold subsetWeight coordWeight
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [restrictVec, hGH hk]; ring
    linarith
  have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_ne
  let u0 : EuclideanSpace ℝ (Fin n) := (‖w0‖)⁻¹ • w0
  have hu0_mem : u0 ∈ M_H := M_H.smul_mem _ (Submodule.starProjection_apply_mem M_H vG_e)
  have hu0_norm : ‖u0‖ = 1 := by
    simp only [u0, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw0_pos]
    exact inv_mul_cancel₀ hw0_pos.ne'
  -- Every `y ∈ K` satisfies `T_1(y) ⊥ v_G`, hence `R_H(Φ(T_1 y)) ∈ M₀ := M_H ⊓ (span {u0})ᗮ`!
  let M₀ := M_H ⊓ (Submodule.span ℝ {u0})ᗮ
  have hdim_MH : Module.finrank ℝ M_H = matroidRank V H := finrank_map_coordProjEucl q hq V H
  have hdim_M₀ : Module.finrank ℝ M₀ + 1 = matroidRank V H := by
    let f : M_H →ₗ[ℝ] ℝ :=
      { toFun := fun x => inner ℝ (x : EuclideanSpace ℝ (Fin n)) u0
        map_add' := fun x y => inner_add_left _ _ _
        map_smul' := fun c x => real_inner_smul_left _ _ _ }
    have hker : LinearMap.ker f = M₀.comap M_H.subtype := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
        Submodule.coe_subtype, M₀, Submodule.mem_inf, hx, true_and, Submodule.mem_orthogonal]
      constructor
      · intro h0 w hw
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
      · intro h0; rw [real_inner_comm]; exact h0 u0 (Submodule.subset_span (Set.mem_singleton u0))
    have hsurj : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]; intro r _
      refine ⟨r • ⟨u0, hu0_mem⟩, ?_⟩
      change inner ℝ (r • u0) u0 = r
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu0_norm, one_pow, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, hker] at hrn
    have hker_dim : Module.finrank ℝ (M₀.comap M_H.subtype) = Module.finrank ℝ M₀ :=
      finrank_comap_subtype_eq inf_le_left
    rw [hker_dim, hdim_MH] at hrn; omega
  have hKA_u0 : K.starProjection (A u0) = 0 := by
    refine starProjection_eq_zero_of_mem_orth K ((Submodule.mem_orthogonal K _).mpr ?_)
    rintro _ ⟨y, ⟨hyV, _⟩, rfl⟩
    change inner ℝ (weightEquiv q hq y) (shiftAdjOp q hq v G 1 u0) = 0
    rw [inner_shiftAdjOp_eq]
    -- `⟪Φ(T_1 y), u0⟫ = ‖w0‖⁻¹ * ⟪Φ(T_1 y), w0⟫ = ‖w0‖⁻¹ * ⟪coordProjEucl H (Φ(T_1 y)), vG_e⟫ = ‖w0‖⁻¹ * ⟪Φ(T_1 y), vG_e⟫ = 0`!
    have hzH_mem : coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y)) ∈ M_H :=
      ⟨_, ⟨_, V.sub_mem hyV (V.smul_mem _ hvV), rfl⟩, rfl⟩
    have h1 : inner ℝ (weightEquiv q hq (coloopShiftMap q v G 1 y)) w0 =
        inner ℝ (coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))) w0 := by
      rcases (Submodule.starProjection_apply_mem M_H vG_e) with ⟨w', _, hw'⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [coordProjEucl, hk]
      · have hw0k : w0 k = 0 := by dsimp only [w0]; rw [← hw']; simp [coordProjEucl, hk]
        simp [hw0k]
    have h2 : inner ℝ (coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))) w0 =
        inner ℝ (coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))) vG_e := by
      have ho : inner ℝ (coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))) (vG_e - w0) = 0 :=
        (Submodule.mem_orthogonal M_H _).mp (Submodule.sub_starProjection_mem_orthogonal vG_e) _ hzH_mem
      rw [inner_sub_right] at ho; linarith
    have h3 : inner ℝ (coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))) vG_e =
        inner ℝ (weightEquiv q hq (coloopShiftMap q v G 1 y)) vG_e := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [coordProjEucl, hk]
      · have hnotG : k ∉ G := fun h => hk (hGH h)
        simp [vG_e, weightEquiv_apply, restrictVec, hnotG]
    have h4 : inner ℝ (weightEquiv q hq (coloopShiftMap q v G 1 y)) vG_e = 0 := by
      have hsum_eq : inner ℝ (weightEquiv q hq (coloopShiftMap q v G 1 y)) vG_e = 0 := by
        rw [← wInner_eq_inner q hq, coloopShiftMap_apply, wInner_sub_left, wInner_smul_left,
          coloopShiftTime, one_mul, wInner_restrictVec_self]
        field_simp [hWG_pos.ne']; ring
      exact hsum_eq
    simp only [u0, real_inner_smul_right, h1, h2, h3, h4, mul_zero]
  -- Swap `bM` to `{u0} ∪ bM₀` via Frobenius norm invariance!
  let bM := stdOrthonormalBasis ℝ M_H
  let bM₀ := stdOrthonormalBasis ℝ M₀
  let bK := stdOrthonormalBasis ℝ K
  rw [sum_shiftedLeverage_eq_sum_onb hq V v hvV G H 1]
  have hswap :
      ∑ a : Fin (Module.finrank ℝ M_H), ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ∑ c : Fin (Module.finrank ℝ M₀), ‖K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
    -- Both sides equal `∑ j, ‖M₀.starProjection (coordProjEucl H (Φ(T_1 y_j)))‖²` because `⟪..., u0⟫ = 0`!
    have hL : ∀ a, ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 := by
      intro a
      let w : K := K.orthogonalProjectionOnto (A (bM a : EuclideanSpace ℝ (Fin n)))
      change ‖w‖ ^ 2 = _; rw [← bK.sum_sq_inner_right w]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (bM a : EuclideanSpace ℝ (Fin n)) - K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0
      change (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n))))) ^ 2 = _
      rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n))) by linarith]
    have hR : ∀ c, ‖K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM₀ c : EuclideanSpace ℝ (Fin n)))) ^ 2 := by
      intro c
      let w : K := K.orthogonalProjectionOnto (A (bM₀ c : EuclideanSpace ℝ (Fin n)))
      change ‖w‖ ^ 2 = _; rw [← bK.sum_sq_inner_right w]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (bM₀ c : EuclideanSpace ℝ (Fin n)) - K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0
      change (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n))))) ^ 2 = _
      rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))) =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM₀ c : EuclideanSpace ℝ (Fin n))) by linarith]
    simp_rw [hL, hR]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    symm
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (bK j).2 with ⟨y, ⟨hyV, _⟩, hy_eq⟩
    have hy_val : (bK j : EuclideanSpace ℝ (Fin n)) = weightEquiv q hq y := hy_eq.symm
    let zH_vec := coordProjEucl H (weightEquiv q hq (coloopShiftMap q v G 1 y))
    have hzH_M : zH_vec ∈ M_H := ⟨_, ⟨_, V.sub_mem hyV (V.smul_mem _ hvV), rfl⟩, rfl⟩
    have hzH_u0 : inner ℝ zH_vec u0 = 0 := by
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A u0) = 0 := by
        have ho : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A u0 - K.starProjection (A u0)) = 0 :=
          (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
        rw [hKA_u0, sub_zero] at ho; exact ho
      rw [hy_val, inner_shiftAdjOp_eq] at h0
      have h1 : inner ℝ (weightEquiv q hq (coloopShiftMap q v G 1 y)) u0 = inner ℝ zH_vec u0 := by
        rcases hu0_mem with ⟨w', _, hw'⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ H
        · simp [zH_vec, coordProjEucl, hk]
        · have hu0k : u0 k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
          simp [hu0k]
      linarith
    have hzH_M₀ : zH_vec ∈ M₀ := by
      refine ⟨hzH_M, (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_⟩
      rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, hzH_u0, mul_zero]
    have hL' : ∑ a : Fin (Module.finrank ℝ M_H),
        (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 = ‖zH_vec‖ ^ 2 := by
      have hp := bM.sum_sq_inner_right ⟨zH_vec, hzH_M⟩
      change _ = ‖(⟨zH_vec, hzH_M⟩ : M_H)‖ ^ 2; rw [← hp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hy_val, inner_shiftAdjOp_eq, real_inner_comm]
      congr 1
      rcases (bM a).2 with ⟨w', _, hw'⟩
      change inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq (coloopShiftMap q v G 1 y)) =
        inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) zH_vec
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [zH_vec, coordProjEucl, hk]
      · have hak : (bM a : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
        simp [hak]
    have hR' : ∑ c : Fin (Module.finrank ℝ M₀),
        (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM₀ c : EuclideanSpace ℝ (Fin n)))) ^ 2 = ‖zH_vec‖ ^ 2 := by
      have hp := bM₀.sum_sq_inner_right ⟨zH_vec, hzH_M₀⟩
      change _ = ‖(⟨zH_vec, hzH_M₀⟩ : M₀)‖ ^ 2; rw [← hp]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hy_val, inner_shiftAdjOp_eq, real_inner_comm]
      congr 1
      rcases (bM₀ c).2.1 with ⟨w', _, hw'⟩
      change inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq (coloopShiftMap q v G 1 y)) =
        inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) zH_vec
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [zH_vec, coordProjEucl, hk]
      · have hck : (bM₀ c : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
        simp [hck]
    rw [hL', hR']
  rw [hswap]
  -- Now for each `f = bM₀ c ∈ M₀`: `f ⊥ vG_e`, so `‖A f‖² = 1 + ⟪f, Φ(v_{H \ G})⟫² / W_G`!
  let vHG_e := weightEquiv q hq (restrictVec (H \ G) v)
  have hterm_le : ∀ c : Fin (Module.finrank ℝ M₀),
      ‖K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))‖ ^ 2 ≤
        1 + (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e) ^ 2 / subsetWeight q v G := by
    intro c
    set f : EuclideanSpace ℝ (Fin n) := (bM₀ c : EuclideanSpace ℝ (Fin n))
    have hf_norm : ‖f‖ = 1 := by change ‖bM₀ c‖ = 1; exact bM₀.orthonormal.1 c
    have hf_M : f ∈ M_H := (bM₀ c).2.1
    have hf_u0 : inner ℝ f u0 = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (bM₀ c).2.2 u0 (Submodule.subset_span (Set.mem_singleton u0))
    have hf_vG : inner ℝ f vG_e = 0 := by
      have hw0 : inner ℝ f w0 = 0 := by
        simp only [u0, real_inner_smul_right] at hf_u0
        exact (mul_eq_zero.mp hf_u0).resolve_left (inv_ne_zero hw0_pos.ne')
      have ho : inner ℝ f (vG_e - w0) = 0 :=
        (Submodule.mem_orthogonal M_H _).mp (Submodule.sub_starProjection_mem_orthogonal vG_e) f hf_M
      rw [inner_sub_right] at ho; linarith
    have hf_v : inner ℝ f (weightEquiv q hq v) = inner ℝ f vHG_e := by
      have h1 : inner ℝ f (weightEquiv q hq v) = inner ℝ f vH_e := by
        rcases hf_M with ⟨w', _, hw'⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ H
        · simp [vH_e, weightEquiv_apply, restrictVec, hk]
        · have hfk : f k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
          simp [hfk]
      have hsplit : vH_e = vG_e + vHG_e := by
        ext k
        simp only [vH_e, vG_e, vHG_e, PiLp.add_apply, weightEquiv_apply, restrictVec, Finset.mem_sdiff]
        by_cases hkG : k ∈ G
        · simp [hkG, hGH hkG]
        · by_cases hkH : k ∈ H <;> simp [hkG, hkH]
      rw [h1, hsplit, inner_add_right, hf_vG, zero_add]
    have hcontr : ‖K.starProjection (A f)‖ ^ 2 ≤ ‖A f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (A f)) 2
    have hAf_norm : ‖A f‖ ^ 2 = 1 + (inner ℝ f vHG_e) ^ 2 / subsetWeight q v G := by
      dsimp only [A, shiftAdjOp]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, hf_v]
      rw [norm_sub_sq_real, hf_norm, one_pow, real_inner_smul_right, hf_vG, mul_zero, mul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← wNormSq_eq_norm_sq q hq,
        wNormSq_restrictVec]
      field_simp [hWG_pos.ne']
    exact hcontr.trans_eq hAf_norm
  calc ∑ c : Fin (Module.finrank ℝ M₀), ‖K.starProjection (A (bM₀ c : EuclideanSpace ℝ (Fin n)))‖ ^ 2
      ≤ ∑ c : Fin (Module.finrank ℝ M₀),
          (1 + (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e) ^ 2 / subsetWeight q v G) :=
        Finset.sum_le_sum fun c _ => hterm_le c
    _ = (Module.finrank ℝ M₀ : ℝ) +
          (∑ c : Fin (Module.finrank ℝ M₀), (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e) ^ 2) /
            subsetWeight q v G := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div]
    _ ≤ ((matroidRank V H : ℝ) - 1) + subsetWeight q v (H \ G) / subsetWeight q v G := by
        have hdim_cast : (Module.finrank ℝ M₀ : ℝ) = (matroidRank V H : ℝ) - 1 := by
          have : ((Module.finrank ℝ M₀ : ℕ) : ℝ) + 1 = (matroidRank V H : ℝ) := by exact_mod_cast hdim_M₀
          linarith
        have hbessel : ∑ c : Fin (Module.finrank ℝ M₀),
            (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e) ^ 2 ≤ subsetWeight q v (H \ G) := by
          let p := M₀.orthogonalProjectionOnto vHG_e
          have h1 : ∑ c : Fin (Module.finrank ℝ M₀),
              (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e) ^ 2 = ‖p‖ ^ 2 := by
            rw [← bM₀.sum_sq_inner_right p]
            refine Finset.sum_congr rfl fun c _ => ?_
            have ho : inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (vHG_e - M₀.starProjection vHG_e) = 0 :=
              (Submodule.mem_orthogonal M₀ _).mp (Submodule.sub_starProjection_mem_orthogonal vHG_e) _ (bM₀ c).2
            rw [inner_sub_right] at ho
            change _ = (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection vHG_e)) ^ 2
            rw [show inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection vHG_e) =
              inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) vHG_e by linarith]
          rw [h1]
          have h2 : ‖M₀.starProjection vHG_e‖ ^ 2 ≤ ‖vHG_e‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (M₀.norm_starProjection_apply_le vHG_e) 2
          have h3 : ‖vHG_e‖ ^ 2 = subsetWeight q v (H \ G) := by
            rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
          exact h2.trans_eq h3
        rw [hdim_cast]
        linarith [div_le_div_of_nonneg_right hbessel hWG_pos.le]

/-- **Exact Shifted-Leverage Sum on Superset `H ⊇ G` for ANY `lam ∈ ℝ` (`sum_shiftedLeverage_superset_le`):**
`∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ (matroidRank V H - 1) + (1 - lam)² * (1 - W_H / W) + lam² * (W_{H \ G} / W_G)`! -/
theorem sum_shiftedLeverage_superset_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G H : Finset (Fin n)} (hG : G.Nonempty) (hGH : G ⊆ H) (lam : ℝ) :
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤
      ((matroidRank V H : ℝ) - 1) + (1 - lam) ^ 2 * (1 - subsetWeight q v H / wNormSq q v) +
        lam ^ 2 * (subsetWeight q v (H \ G) / subsetWeight q v G) := by
  let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  let M_H := (weightedSubspace q hq V).map (coordProjEucl H)
  have hH : H.Nonempty := hG.mono hGH
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hG
  have hWH_pos : 0 < subsetWeight q v H := subsetWeight_pos hq hv hH
  let vH_e : EuclideanSpace ℝ (Fin n) := weightEquiv q hq (restrictVec H v)
  let vG_e : EuclideanSpace ℝ (Fin n) := weightEquiv q hq (restrictVec G v)
  have hWH_norm : ‖vH_e‖ = Real.sqrt (subsetWeight q v H) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
  have hWH_norm_pos : 0 < ‖vH_e‖ := by rw [hWH_norm]; exact Real.sqrt_pos.mpr hWH_pos
  have hvH_mem : vH_e ∈ M_H := by
    refine ⟨weightEquiv q hq v, ⟨v, hvV, rfl⟩, ?_⟩
    ext k
    change (if k ∈ H then v k / Real.sqrt (q k) else 0) = (if k ∈ H then v k else 0) / Real.sqrt (q k)
    split_ifs <;> simp [zero_div]
  let uH : EuclideanSpace ℝ (Fin n) := (‖vH_e‖)⁻¹ • vH_e
  have huH_mem : uH ∈ M_H := M_H.smul_mem _ hvH_mem
  have huH_norm : ‖uH‖ = 1 := by
    simp only [uH, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hWH_norm_pos]
    exact inv_mul_cancel₀ hWH_norm_pos.ne'
  let M₀ := M_H ⊓ (Submodule.span ℝ {uH})ᗮ
  have hdim_MH : Module.finrank ℝ M_H = matroidRank V H := finrank_map_coordProjEucl q hq V H
  have hdim_M₀ : Module.finrank ℝ M₀ + 1 = matroidRank V H := by
    let f : M_H →ₗ[ℝ] ℝ :=
      { toFun := fun x => inner ℝ (x : EuclideanSpace ℝ (Fin n)) uH
        map_add' := fun x y => inner_add_left _ _ _
        map_smul' := fun c x => real_inner_smul_left _ _ _ }
    have hker : LinearMap.ker f = M₀.comap M_H.subtype := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
        Submodule.coe_subtype, M₀, Submodule.mem_inf, hx, true_and, Submodule.mem_orthogonal]
      constructor
      · intro h0 w hw
        rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
        rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
      · intro h0; rw [real_inner_comm]; exact h0 uH (Submodule.subset_span (Set.mem_singleton uH))
    have hsurj : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]; intro r _
      refine ⟨r • ⟨uH, huH_mem⟩, ?_⟩
      change inner ℝ (r • uH) uH = r
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, huH_norm, one_pow, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, hker] at hrn
    have hker_dim : Module.finrank ℝ (M₀.comap M_H.subtype) = Module.finrank ℝ M₀ :=
      finrank_comap_subtype_eq inf_le_left
    rw [hker_dim, hdim_MH] at hrn; omega
  let bM := stdOrthonormalBasis ℝ M_H
  rw [sum_shiftedLeverage_eq_sum_onb hq V v hvV G H lam]
  let d : EuclideanSpace ℝ (Fin n) := (lam * ‖vH_e‖ / subsetWeight q v G) • vG_e
  have hA_eq : ∀ x : M_H,
      shiftAdjOp q hq v G lam (x : EuclideanSpace ℝ (Fin n)) =
        (x : EuclideanSpace ℝ (Fin n)) - (inner ℝ (x : EuclideanSpace ℝ (Fin n)) uH) • d := by
    intro x
    rcases x.2 with ⟨w, _, hw⟩
    have hinner_v : inner ℝ (x : EuclideanSpace ℝ (Fin n)) (weightEquiv q hq v) =
        inner ℝ (x : EuclideanSpace ℝ (Fin n)) vH_e := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [vH_e, weightEquiv_apply, restrictVec, hk]
      · have hx0 : (x : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw]; simp [coordProjEucl, hk]
        simp [hx0]
    unfold shiftAdjOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hinner_v, d, uH, real_inner_smul_right, smul_smul]
    congr 1
    change (lam * inner ℝ (x : EuclideanSpace ℝ (Fin n)) vH_e / subsetWeight q v G) • vG_e = _
    congr 1
    field_simp [hWH_norm_pos.ne', hWG_pos.ne']
  set PK := K.starProjection
  have hsum_expand :
      ∑ a : Fin (Module.finrank ℝ M_H), ‖PK (shiftAdjOp q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ((∑ a : Fin (Module.finrank ℝ M_H), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2) - ‖PK uH‖ ^ 2) +
          ‖PK (uH - d)‖ ^ 2 := by
    have hterm : ∀ a : Fin (Module.finrank ℝ M_H),
        ‖PK (shiftAdjOp q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
          ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
            2 * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH *
              inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK d) +
            (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) ^ 2 * ‖PK d‖ ^ 2 := by
      intro a
      rw [hA_eq (bM a), map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrepr : (⟨uH, huH_mem⟩ : M_H) = ∑ a, (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) • bM a := by
      have h := (bM.sum_repr ⟨uH, huH_mem⟩).symm
      rw [h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [bM.repr_apply_apply]; rfl
    have hrepr_val : uH = ∑ a, (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) • (bM a : EuclideanSpace ℝ (Fin n)) := by
      have := congrArg Subtype.val hrepr
      simpa using this
    have hsum_c2 : ∑ a : Fin (Module.finrank ℝ M_H), (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) ^ 2 = 1 := by
      have hp := bM.sum_sq_inner_right ⟨uH, huH_mem⟩
      have h1 : ‖(⟨uH, huH_mem⟩ : M_H)‖ ^ 2 = 1 := by change ‖uH‖ ^ 2 = 1; rw [huH_norm]; norm_num
      rw [h1] at hp; exact hp
    have hsum_cross :
        ∑ a : Fin (Module.finrank ℝ M_H),
          2 * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH *
            inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK d) =
          2 * inner ℝ (PK uH) (PK d) := by
      have h1 : ∀ a, 2 * inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH *
            inner ℝ (PK (bM a : EuclideanSpace ℝ (Fin n))) (PK d) =
          2 * inner ℝ ((inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) • PK (bM a : EuclideanSpace ℝ (Fin n))) (PK d) := by
        intro a; rw [real_inner_smul_left]; ring
      have h2 : ∑ a : Fin (Module.finrank ℝ M_H),
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) • PK (bM a : EuclideanSpace ℝ (Fin n)) = PK uH := by
        simp_rw [← map_smul]; rw [← map_sum, ← hrepr_val]
      simp_rw [h1]; rw [← Finset.mul_sum, ← sum_inner, h2]
    have hsum_sq :
        ∑ a : Fin (Module.finrank ℝ M_H),
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) uH) ^ 2 * ‖PK d‖ ^ 2 =
          ‖PK d‖ ^ 2 := by
      rw [← Finset.sum_mul, hsum_c2, one_mul]
    rw [hsum_cross, hsum_sq, map_sub, norm_sub_sq_real]; ring
  rw [hsum_expand]
  have htrace_le : ∑ a : Fin (Module.finrank ℝ M_H), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      ((matroidRank V H : ℝ) - 1) + ‖PK uH‖ ^ 2 := by
    let bK := stdOrthonormalBasis ℝ K
    let bM₀ := stdOrthonormalBasis ℝ M₀
    have hstep1 : ∑ a : Fin (Module.finrank ℝ M_H), ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K), ‖M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have hL : ∀ a, ‖PK (bM a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro a
        let w : K := K.orthogonalProjectionOnto (bM a : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bK.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
            ((bM a : EuclideanSpace ℝ (Fin n)) - PK (bM a : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
        rw [inner_sub_right] at h0
        change (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM a : EuclideanSpace ℝ (Fin n))) =
          inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n)) by linarith]
      have hR : ∀ j, ‖M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ a : Fin (Module.finrank ℝ M_H), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro j
        let w : M_H := M_H.orthogonalProjectionOnto (bK j : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bM.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h0 : inner ℝ (bM a : EuclideanSpace ℝ (Fin n))
            ((bK j : EuclideanSpace ℝ (Fin n)) - M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal M_H _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bM a).2
        rw [inner_sub_right] at h0
        have hinner_eq : inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n))) =
            inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n)) := by
          have hcomm := real_inner_comm (bM a : EuclideanSpace ℝ (Fin n)) (bK j : EuclideanSpace ℝ (Fin n))
          linarith
        change (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [hinner_eq]
      simp_rw [hL, hR]; exact Finset.sum_comm
    rw [hstep1]
    have hsplit_j : ∀ j : Fin (Module.finrank ℝ K),
        ‖M_H.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
            (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uH) ^ 2 := fun j => by
      have h := proj_sub_unit_sq M_H huH_mem huH_norm (bK j : EuclideanSpace ℝ (Fin n))
      dsimp only at h; linarith
    simp_rw [hsplit_j, Finset.sum_add_distrib]
    have hPK_uH : ∑ j : Fin (Module.finrank ℝ K), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uH) ^ 2 =
        ‖PK uH‖ ^ 2 := by
      let w : K := K.orthogonalProjectionOnto uH
      change _ = ‖w‖ ^ 2; rw [← bK.sum_sq_inner_right w]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (uH - PK uH) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0
      change _ = (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK uH)) ^ 2
      rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK uH) =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) uH by linarith]
    have hM₀_le : ∑ j : Fin (Module.finrank ℝ K), ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (Module.finrank ℝ M₀ : ℝ) := by
      have hR : ∀ j, ‖M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ c : Fin (Module.finrank ℝ M₀), (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        intro j
        let w : M₀ := M₀.orthogonalProjectionOnto (bK j : EuclideanSpace ℝ (Fin n))
        change ‖w‖ ^ 2 = _; rw [← bM₀.sum_sq_inner_right w]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h0 : inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n))
            ((bK j : EuclideanSpace ℝ (Fin n)) - M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))) = 0 :=
          (Submodule.mem_orthogonal M₀ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bM₀ c).2
        rw [inner_sub_right] at h0
        have hinner_eq : inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n))) =
            inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n)) := by
          have hcomm := real_inner_comm (bM₀ c : EuclideanSpace ℝ (Fin n)) (bK j : EuclideanSpace ℝ (Fin n))
          linarith
        change (inner ℝ (bM₀ c : EuclideanSpace ℝ (Fin n)) (M₀.starProjection (bK j : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
        rw [hinner_eq]
      simp_rw [hR]; rw [Finset.sum_comm]
      calc ∑ c : Fin (Module.finrank ℝ M₀), ∑ j : Fin (Module.finrank ℝ K),
              (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n))) ^ 2
          = ∑ c : Fin (Module.finrank ℝ M₀), ‖PK (bM₀ c : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            let w : K := K.orthogonalProjectionOnto (bM₀ c : EuclideanSpace ℝ (Fin n))
            change _ = ‖w‖ ^ 2; rw [← bK.sum_sq_inner_right w]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
                ((bM₀ c : EuclideanSpace ℝ (Fin n)) - PK (bM₀ c : EuclideanSpace ℝ (Fin n))) = 0 :=
              (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
            rw [inner_sub_right] at h0
            change _ = (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM₀ c : EuclideanSpace ℝ (Fin n)))) ^ 2
            rw [show inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (PK (bM₀ c : EuclideanSpace ℝ (Fin n))) =
              inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (bM₀ c : EuclideanSpace ℝ (Fin n)) by linarith]
        _ ≤ ∑ _c : Fin (Module.finrank ℝ M₀), (1 : ℝ) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hle := K.norm_starProjection_apply_le (bM₀ c : EuclideanSpace ℝ (Fin n))
            have hn1 : ‖(bM₀ c : EuclideanSpace ℝ (Fin n))‖ = 1 := by
              change ‖bM₀ c‖ = 1; exact bM₀.orthonormal.1 c
            rw [hn1] at hle
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2; simpa using hsq
        _ = (Module.finrank ℝ M₀ : ℝ) := by simp
    have hdim_cast : (Module.finrank ℝ M₀ : ℝ) = (matroidRank V H : ℝ) - 1 := by
      have : ((Module.finrank ℝ M₀ : ℕ) : ℝ) + 1 = (matroidRank V H : ℝ) := by exact_mod_cast hdim_M₀
      linarith
    linarith
  have hPK_w_le : ‖PK (uH - d)‖ ^ 2 ≤
      (1 - lam) ^ 2 * (1 - subsetWeight q v H / wNormSq q v) +
        lam ^ 2 * (subsetWeight q v (H \ G) / subsetWeight q v G) := by
    have hv_ne : v ≠ 0 := fun h => (hv hG.choose).ne' (congrFun h hG.choose)
    let Φ := weightEquiv q hq
    have hv_norm_pos : 0 < ‖Φ v‖ := by
      rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
    let u_hat := (‖Φ v‖)⁻¹ • Φ v
    have huV : u_hat ∈ weightedSubspace q hq V := (weightedSubspace q hq V).smul_mem _ ⟨v, hvV, rfl⟩
    have hu_norm : ‖u_hat‖ = 1 := by
      simp only [u_hat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
      exact inv_mul_cancel₀ hv_norm_pos.ne'
    have hsub := weightedSubspace_inf_eq_orth hq V hv_ne
    have hp : ‖K.starProjection (uH - d)‖ ^ 2 =
        ‖(weightedSubspace q hq V).starProjection (uH - d)‖ ^ 2 - (inner ℝ (uH - d) u_hat) ^ 2 := by
      change ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection (uH - d)‖ ^ 2 = _
      rw [starProjection_congr_n2 hsub (uH - d)]
      exact proj_sub_unit_sq (weightedSubspace q hq V) huV hu_norm (uH - d)
    have hcontr : ‖(weightedSubspace q hq V).starProjection (uH - d)‖ ^ 2 ≤ ‖uH - d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((weightedSubspace q hq V).norm_starProjection_apply_le (uH - d)) 2
    have hWH_sq : ‖vH_e‖ ^ 2 = subsetWeight q v H := by
      rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
    have hWG_sq : ‖vG_e‖ ^ 2 = subsetWeight q v G := by
      rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
    have hW_sq : ‖Φ v‖ ^ 2 = wNormSq q v := (wNormSq_eq_norm_sq q hq v).symm
    have hW_pos : 0 < wNormSq q v := by rw [← hW_sq]; exact sq_pos_of_pos hv_norm_pos
    have hinner_vHvG : inner ℝ vH_e vG_e = subsetWeight q v G := by
      rw [← wInner_eq_inner q hq, wInner_restrictVec_right]
      unfold subsetWeight coordWeight
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [restrictVec, hGH hk]; ring
    have hinner_uHd : inner ℝ uH d = lam := by
      simp only [uH, d, real_inner_smul_left, real_inner_smul_right, hinner_vHvG]
      field_simp [hWH_norm_pos.ne', hWG_pos.ne']
    have hd_sq : ‖d‖ ^ 2 = lam ^ 2 * (subsetWeight q v H / subsetWeight q v G) := by
      simp only [d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hWG_sq]
      rw [div_pow, mul_pow, hWH_sq]
      field_simp [hWG_pos.ne']
    have hWH_split : subsetWeight q v H = subsetWeight q v G + subsetWeight q v (H \ G) := by
      unfold subsetWeight
      have := Finset.sum_sdiff hGH (f := fun k => coordWeight q v k)
      linarith
    have hw_sq : ‖uH - d‖ ^ 2 = (1 - lam) ^ 2 + lam ^ 2 * (subsetWeight q v (H \ G) / subsetWeight q v G) := by
      rw [norm_sub_sq_real, huH_norm, one_pow, hinner_uHd, hd_sq, hWH_split]
      field_simp [hWG_pos.ne']; ring
    have hinner_vHv : inner ℝ vH_e (Φ v) = subsetWeight q v H := by
      dsimp [Φ, vH_e]; rw [← wInner_eq_inner q hq, wInner_comm, wInner_restrictVec_self]
    have hinner_vGv : inner ℝ vG_e (Φ v) = subsetWeight q v G := by
      dsimp [Φ, vG_e]; rw [← wInner_eq_inner q hq, wInner_comm, wInner_restrictVec_self]
    have hinner_wu : (inner ℝ (uH - d) u_hat) ^ 2 = (1 - lam) ^ 2 * (subsetWeight q v H / wNormSq q v) := by
      rw [inner_sub_left]
      simp only [uH, d, u_hat, real_inner_smul_left, real_inner_smul_right, hinner_vHv, hinner_vGv]
      have h1 : (‖Φ v‖)⁻¹ * ((‖vH_e‖)⁻¹ * subsetWeight q v H) -
          (‖Φ v‖)⁻¹ * (lam * ‖vH_e‖ / subsetWeight q v G * subsetWeight q v G) =
          (1 - lam) * ‖vH_e‖ / ‖Φ v‖ := by
        rw [← hWH_sq]
        field_simp [hWH_norm_pos.ne', hv_norm_pos.ne', hWG_pos.ne']
      rw [h1, div_pow, mul_pow, hWH_sq, hW_sq]; ring
    change ‖K.starProjection (uH - d)‖ ^ 2 ≤ _
    rw [hp, hinner_wu]
    have h1 : ‖(weightedSubspace q hq V).starProjection (uH - d)‖ ^ 2 ≤
        (1 - lam) ^ 2 + lam ^ 2 * (subsetWeight q v (H \ G) / subsetWeight q v G) := by
      rw [← hw_sq]; exact hcontr
    linarith
  linarith

/-- **Exact Shifted-Leverage Sum on Disjoint `H` (`Disjoint H G`, ANY `lam ∈ ℝ`):**
`∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H + lam² * W_H / W_G - (1 - lam)² * W_H / W`! -/
theorem sum_shiftedLeverage_disjoint_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G H : Finset (Fin n)} {lam : ℝ} (hG : lam = 0 ∨ G.Nonempty) (hdisj : Disjoint H G) :
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤
      (matroidRank V H : ℝ) + lam ^ 2 * subsetWeight q v H / subsetWeight q v G -
        (1 - lam) ^ 2 * subsetWeight q v H / wNormSq q v := by
  by_cases hH_emp : H = ∅
  · subst hH_emp; simp [subsetWeight, matroidRank_empty]
  have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
  have hv_ne : v ≠ 0 := fun h => (hv hH_ne.choose).ne' (congrFun h hH_ne.choose)
  let Φ := weightEquiv q hq
  have hv_norm_pos : 0 < ‖Φ v‖ := by
    rw [norm_pos_iff]; intro h0; exact hv_ne (Φ.injective (by simpa [Φ] using h0))
  let u_hat := (‖Φ v‖)⁻¹ • Φ v
  have huV : u_hat ∈ weightedSubspace q hq V := (weightedSubspace q hq V).smul_mem _ ⟨v, hvV, rfl⟩
  have hu_norm : ‖u_hat‖ = 1 := by
    simp only [u_hat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
    exact inv_mul_cancel₀ hv_norm_pos.ne'
  let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  let M_H := (weightedSubspace q hq V).map (coordProjEucl H)
  let A := shiftAdjOp q hq v G lam
  let bM := stdOrthonormalBasis ℝ M_H
  let vH_e := weightEquiv q hq (restrictVec H v)
  have hvH_mem : vH_e ∈ M_H := by
    refine ⟨weightEquiv q hq v, ⟨v, hvV, rfl⟩, ?_⟩
    ext k
    change (if k ∈ H then v k / Real.sqrt (q k) else 0) = (if k ∈ H then v k else 0) / Real.sqrt (q k)
    split_ifs <;> simp [zero_div]
  rw [sum_shiftedLeverage_eq_sum_onb hq V v hvV G H lam]
  have hsub := weightedSubspace_inf_eq_orth hq V hv_ne
  have hterm : ∀ a : Fin (Module.finrank ℝ M_H),
      ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 ≤
        1 + (lam ^ 2 / subsetWeight q v G - (1 - lam) ^ 2 / wNormSq q v) *
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) vH_e) ^ 2 := by
    intro a
    set f : EuclideanSpace ℝ (Fin n) := (bM a : EuclideanSpace ℝ (Fin n))
    have hf_norm : ‖f‖ = 1 := by change ‖bM a‖ = 1; exact bM.orthonormal.1 a
    have hf_M : f ∈ M_H := (bM a).2
    have hf_vG : inner ℝ f (weightEquiv q hq (restrictVec G v)) = 0 := by
      rcases hf_M with ⟨w', _, hw'⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ H
      · have hnotG : k ∉ G := Finset.disjoint_left.mp hdisj hk
        simp [weightEquiv_apply, restrictVec, hnotG]
      · have hfk : f k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
        simp [hfk]
    have hf_v : inner ℝ f (weightEquiv q hq v) = inner ℝ f vH_e := by
      rcases hf_M with ⟨w', _, hw'⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [vH_e, weightEquiv_apply, restrictVec, hk]
      · have hfk : f k = 0 := by rw [← hw']; simp [coordProjEucl, hk]
        simp [hfk]
    have hp : ‖K.starProjection (A f)‖ ^ 2 =
        ‖(weightedSubspace q hq V).starProjection (A f)‖ ^ 2 - (inner ℝ (A f) u_hat) ^ 2 := by
      change ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection (A f)‖ ^ 2 = _
      rw [starProjection_congr_n2 hsub (A f)]
      exact proj_sub_unit_sq (weightedSubspace q hq V) huV hu_norm (A f)
    rw [hp]
    have hcontr : ‖(weightedSubspace q hq V).starProjection (A f)‖ ^ 2 ≤ ‖A f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((weightedSubspace q hq V).norm_starProjection_apply_le (A f)) 2
    have hAf_norm : ‖A f‖ ^ 2 = 1 + (lam ^ 2 / subsetWeight q v G) * (inner ℝ f vH_e) ^ 2 := by
      dsimp only [A, shiftAdjOp]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hf_v]
      rw [norm_sub_sq_real, hf_norm, one_pow, real_inner_smul_right, hf_vG, mul_zero, mul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← wNormSq_eq_norm_sq q hq,
        wNormSq_restrictVec]
      rcases hG with rfl | hGne
      · simp
      · have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
        field_simp [hWG_pos.ne']
    have hAf_u : (inner ℝ (A f) u_hat) ^ 2 = ((1 - lam) ^ 2 / wNormSq q v) * (inner ℝ f vH_e) ^ 2 := by
      have hW_pos : 0 < wNormSq q v := by rw [wNormSq_eq_norm_sq q hq]; exact sq_pos_of_pos hv_norm_pos
      have hinner_v : inner ℝ (A f) (Φ v) = (1 - lam) * inner ℝ f vH_e := by
        dsimp only [A, shiftAdjOp, Φ]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left, hf_v]
        have hv_self : inner ℝ (weightEquiv q hq (restrictVec G v)) (weightEquiv q hq v) = subsetWeight q v G := by
          rw [← wInner_eq_inner q hq, wInner_comm, wInner_restrictVec_self]
        rw [hv_self]
        rcases hG with rfl | hGne
        · simp
        · have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
          field_simp [hWG_pos.ne']
      have hΦ_sq : ‖Φ v‖ ^ 2 = wNormSq q v := (wNormSq_eq_norm_sq q hq v).symm
      simp only [u_hat, real_inner_smul_right, hinner_v, mul_pow, inv_pow, hΦ_sq]
      field_simp [hW_pos.ne']
    linarith
  have hsum_vH : ∑ a : Fin (Module.finrank ℝ M_H),
      (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) vH_e) ^ 2 = subsetWeight q v H := by
    have hp := bM.sum_sq_inner_right ⟨vH_e, hvH_mem⟩
    have hnorm : ‖(⟨vH_e, hvH_mem⟩ : M_H)‖ ^ 2 = subsetWeight q v H := by
      change ‖vH_e‖ ^ 2 = _; rw [← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
    rw [hnorm] at hp; exact hp
  calc ∑ a : Fin (Module.finrank ℝ M_H), ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2
      ≤ ∑ a : Fin (Module.finrank ℝ M_H),
          (1 + (lam ^ 2 / subsetWeight q v G - (1 - lam) ^ 2 / wNormSq q v) *
            (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) vH_e) ^ 2) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = (Module.finrank ℝ M_H : ℝ) +
          (lam ^ 2 / subsetWeight q v G - (1 - lam) ^ 2 / wNormSq q v) * subsetWeight q v H := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_vH]
    _ = (matroidRank V H : ℝ) + lam ^ 2 * subsetWeight q v H / subsetWeight q v G -
          (1 - lam) ^ 2 * subsetWeight q v H / wNormSq q v := by
        rw [finrank_map_coordProjEucl q hq V H]; ring

/-! ### §3.2  Anisotropic Subspace `E₁(G, λ)` (`dim ≤ rk(G)` at `λ = 0`, `dim ≤ rk(G) - 1` at `λ = 1`) -/

/-- Exact kernel `E₂(G, λ) := { y ∈ L_j | ∀ k ∈ G, T_λ(y)_k = 0 }` in `weightedSubspace q hq L_j`
and its orthogonal complement `E₁(G, λ) := K ⊓ E₂(G, λ)ᗮ`. -/
noncomputable def flatShiftKernel (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (G : Finset (Fin n)) (lam : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  weightedSubspace q hq
    ((V ⊓ wOrthogonal q v) ⊓ LinearMap.ker ((restrictToF G).comp (coloopShiftMap q v G lam)))

noncomputable def flatShiftActiveSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (G : Finset (Fin n)) (lam : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  weightedSubspace q hq (V ⊓ wOrthogonal q v) ⊓ (flatShiftKernel q hq V v G lam)ᗮ

theorem flatShiftActiveSubspace_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (G : Finset (Fin n)) (lam : ℝ) :
    flatShiftActiveSubspace q hq V v G lam ≤ weightedSubspace q hq (V ⊓ wOrthogonal q v) :=
  inf_le_left

/-- **Active Subspace Dimension Bound (`flatShiftActiveSubspace_finrank_le`):**
1. For ANY `lam ∈ ℝ`: `finrank ℝ (flatShiftActiveSubspace q hq V v G lam) ≤ matroidRank V G`.
2. At `lam = 1` (for nonempty `G`, `v > 0`, `v ∈ V`):
   `finrank ℝ (flatShiftActiveSubspace q hq V v G 1) ≤ matroidRank V G - 1`! -/
theorem flatShiftActiveSubspace_finrank_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    (G : Finset (Fin n)) (lam : ℝ) :
    Module.finrank ℝ (flatShiftActiveSubspace q hq V v G lam) ≤ matroidRank V G ∧
    (G.Nonempty → lam = 1 →
      Module.finrank ℝ (flatShiftActiveSubspace q hq V v G lam) ≤ matroidRank V G - 1) := by
  set L := V ⊓ wOrthogonal q v
  set K := weightedSubspace q hq L
  set E₂ := flatShiftKernel q hq V v G lam
  set E₁ := flatShiftActiveSubspace q hq V v G lam
  let T : L →ₗ[ℝ] (G → ℝ) := ((restrictToF G).comp (coloopShiftMap q v G lam)).domRestrict L
  have hE₂_le_K : E₂ ≤ K := Submodule.map_mono inf_le_left
  have hdim_sum : Module.finrank ℝ E₁ + Module.finrank ℝ E₂ = Module.finrank ℝ K := by
    have hE₁_eq : E₁.comap K.subtype = (E₂.comap K.subtype)ᗮ := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_orthogonal, E₁,
        flatShiftActiveSubspace, Submodule.mem_inf]
      constructor
      · rintro ⟨_, h⟩ ⟨y, _⟩ hy₂; exact h y hy₂
      · intro h; refine ⟨hx, fun y hy₂ => h ⟨y, hE₂_le_K hy₂⟩ hy₂⟩
    have hadd := Submodule.finrank_add_finrank_orthogonal (E₂.comap K.subtype)
    rw [← hE₁_eq] at hadd
    have h1 : Module.finrank ℝ (E₁.comap K.subtype) = Module.finrank ℝ E₁ :=
      finrank_comap_subtype_eq inf_le_left
    have h2 : Module.finrank ℝ (E₂.comap K.subtype) = Module.finrank ℝ E₂ :=
      finrank_comap_subtype_eq hE₂_le_K
    rw [h1, h2] at hadd; omega
  have hdim_K : Module.finrank ℝ K = Module.finrank ℝ L :=
    LinearEquiv.finrank_map_eq (weightEquiv q hq) L
  have hdim_E₂ : Module.finrank ℝ E₂ = Module.finrank ℝ (LinearMap.ker T) := by
    change Module.finrank ℝ ((L ⊓ LinearMap.ker ((restrictToF G).comp (coloopShiftMap q v G lam))).map (weightEquiv q hq).toLinearMap) = _
    rw [LinearEquiv.finrank_map_eq (weightEquiv q hq)]
    have hker : (LinearMap.ker T).map L.subtype =
        L ⊓ LinearMap.ker ((restrictToF G).comp (coloopShiftMap q v G lam)) := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨⟨y, hyL⟩, hyk, hyx⟩ => hyx ▸ ⟨hyL, hyk⟩,
        fun ⟨hxL, hxk⟩ => ⟨⟨x, hxL⟩, hxk, rfl⟩⟩
    rw [← hker, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdim_E₁ : Module.finrank ℝ E₁ = Module.finrank ℝ (LinearMap.range T) := by omega
  have hrange_le : LinearMap.range T ≤ V.map (restrictToF G) := by
    rintro _ ⟨⟨y, ⟨hyV, _⟩⟩, rfl⟩
    exact ⟨coloopShiftMap q v G lam y, V.sub_mem hyV (V.smul_mem _ hvV), rfl⟩
  constructor
  · rw [hdim_E₁]; exact Submodule.finrank_mono hrange_le
  · rintro hGne rfl
    rw [hdim_E₁]
    have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hGne
    let f : (V.map (restrictToF G)) →ₗ[ℝ] ℝ :=
      { toFun := fun g => ∑ i : G, g.1 i * v i.1 / q i.1
        map_add' := fun g₁ g₂ => by
          change ∑ i : G, (g₁.1 i + g₂.1 i) * v i.1 / q i.1 =
            (∑ i : G, g₁.1 i * v i.1 / q i.1) + ∑ i : G, g₂.1 i * v i.1 / q i.1
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        map_smul' := fun c g => by
          change ∑ i : G, (c * g.1 i) * v i.1 / q i.1 = c * ∑ i : G, g.1 i * v i.1 / q i.1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    have hrange_ker : (LinearMap.range T).comap (V.map (restrictToF G)).subtype ≤ LinearMap.ker f := by
      rintro ⟨g, hgV⟩ ⟨⟨y, _⟩, hy⟩
      rw [LinearMap.mem_ker]; dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∑ i : G, g i * v i.1 / q i.1 = wInner q (coloopShiftMap q v G 1 y) (restrictVec G v) := by
        rw [wInner_restrictVec_right, ← Finset.sum_attach G]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : g i = coloopShiftMap q v G 1 y i.1 := by
          have := congrFun hy.symm i; exact this
        rw [hi]
      rw [hsum, coloopShiftMap_apply, wInner_sub_left, wInner_smul_left, coloopShiftTime,
        one_mul, wInner_restrictVec_self]
      field_simp [hWG_pos.ne']; ring
    have hsurj : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]; intro r _
      let vG : V.map (restrictToF G) := ⟨restrictToF G v, ⟨v, hvV, rfl⟩⟩
      have hfvG : f vG = subsetWeight q v G := by
        dsimp only [f, vG, LinearMap.coe_mk, AddHom.coe_mk, restrictToF, subsetWeight, coordWeight]
        rw [← Finset.sum_attach G]
        refine Finset.sum_congr rfl fun i _ => by ring
      refine ⟨(r / subsetWeight q v G) • vG, ?_⟩
      rw [map_smul, hfvG, smul_eq_mul, div_mul_cancel₀ _ hWG_pos.ne']
    have hrn_f := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self] at hrn_f
    have hdim_comap : Module.finrank ℝ ((LinearMap.range T).comap (V.map (restrictToF G)).subtype) =
        Module.finrank ℝ (LinearMap.range T) := finrank_comap_subtype_eq hrange_le
    have hle_ker := Submodule.finrank_mono hrange_ker
    rw [hdim_comap] at hle_ker
    change Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (V.map (restrictToF G)) - 1
    omega

/-- **Anisotropic Shifted Coordinate Rounding on `G` (`aniso_shiftedRounding_on_flat`):**
For EVERY `y ∈ V ⊓ wOrthogonal q v` and EVERY `k ∈ G`:
`|T_λ(y)_k| ≤ ‖(flatShiftActiveSubspace q hq V v G lam).starProjection (weightEquiv q hq y)‖ * √(q_k * h̃_k)`! -/
theorem aniso_shiftedRounding_on_flat {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (G : Finset (Fin n)) (lam : ℝ)
    {y : Fin n → ℝ} (hy : y ∈ V ⊓ wOrthogonal q v) {k : Fin n} (hkG : k ∈ G) :
    |coloopShiftMap q v G lam y k| ≤
      ‖(flatShiftActiveSubspace q hq V v G lam).starProjection (weightEquiv q hq y)‖ *
        Real.sqrt (q k * shiftedLeverage q hq V v G lam k) := by
  set L := V ⊓ wOrthogonal q v
  set K := weightedSubspace q hq L
  set E₂ := flatShiftKernel q hq V v G lam
  set E₁ := flatShiftActiveSubspace q hq V v G lam
  set z := weightEquiv q hq y
  have hzK : z ∈ K := Submodule.mem_map_of_mem hy
  set z₁ := E₁.starProjection z
  set z₂ := z - z₁
  -- Show `z₂ ∈ E₂` (so `y₂ := Φ⁻¹ z₂` has `T_λ(y₂)_k = 0` for `k ∈ G`!)
  have hz₂_E₂ : z₂ ∈ E₂ := by
    have hz₁K : z₁ ∈ K := (Submodule.starProjection_apply_mem E₁ z).1
    have hz₂K : z₂ ∈ K := K.sub_mem hzK hz₁K
    set u₂ := E₂.starProjection z₂
    set u₁ := z₂ - u₂
    have hu₁_E₁ : u₁ ∈ E₁ := ⟨K.sub_mem hz₂K (Submodule.map_mono inf_le_left (Submodule.starProjection_apply_mem E₂ z₂)),
      Submodule.sub_starProjection_mem_orthogonal z₂⟩
    have hu₁_orth : inner ℝ u₁ z₂ = 0 :=
      (Submodule.mem_orthogonal E₁ z₂).mp (Submodule.sub_starProjection_mem_orthogonal z) u₁ hu₁_E₁
    have hu₁_orth2 : inner ℝ u₁ u₂ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal E₂ u₁).mp hu₁_E₁.2 u₂ (Submodule.starProjection_apply_mem E₂ z₂)
    have hu₁_sq : ‖u₁‖ ^ 2 = 0 := by
      have h1 : inner ℝ u₁ u₁ = inner ℝ u₁ z₂ - inner ℝ u₁ u₂ := by
        dsimp [u₁]; rw [inner_sub_right]
      rw [real_inner_self_eq_norm_sq, hu₁_orth, hu₁_orth2, sub_zero] at h1; exact h1
    have hu₁_zero : u₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu₁_sq)
    have : z₂ = u₂ := sub_eq_zero.mp hu₁_zero
    rw [this]; exact Submodule.starProjection_apply_mem E₂ z₂
  rcases hz₂_E₂ with ⟨y₂, ⟨hy₂L, hy₂_ker⟩, hy₂_eq⟩
  have hy₂_zero : coloopShiftMap q v G lam y₂ k = 0 :=
    congrFun hy₂_ker ⟨k, hkG⟩
  let y₁ : Fin n → ℝ := y - y₂
  have hy₁_eq : weightEquiv q hq y₁ = z₁ := by
    have h2 : weightEquiv q hq y₂ = z₂ := hy₂_eq
    rw [show y₁ = y - y₂ from rfl, map_sub, h2]; dsimp [z, z₂]; abel
  have hy₁L : y₁ ∈ L := L.sub_mem hy hy₂L
  have hshift_eq : coloopShiftMap q v G lam y k = coloopShiftMap q v G lam y₁ k := by
    have : y = y₁ + y₂ := by dsimp [y₁]; abel
    rw [this, map_add, Pi.add_apply, hy₂_zero, add_zero]
  rw [hshift_eq]
  have h := shiftedRounding_of_coloopSplit q hq V v G lam hy₁L k
  have hnorm : Real.sqrt (wNormSq q y₁) = ‖z₁‖ := by
    rw [wNormSq_eq_norm_sq q hq y₁, hy₁_eq, Real.sqrt_sq (norm_nonneg z₁)]
  rwa [hnorm] at h

/-! ### §3.3  Unconditional Anisotropic `R++` Closure (`rpp_closure_of_aniso_shift_qC`) -/

/-- **Unconditional Anisotropic `R++` Closure on a Flat `G_*` (`rpp_closure_of_aniso_shift_qC`):**
Given `V` (`finrank = j + 1`, `v ∈ V`, `v > 0`), `S := coloopSet V`, `F := Sᶜ`, a flat/subset
`Gstar ⊆ F` with shift `lam ∈ [0, 1]`, and anisotropic Babai rounding radii `R₁, R₂ ≥ 0`
(`‖P_{E₁}(Φ y)‖ ≤ R₁` on `Gstar` and `√(wNormSq q y) ≤ R₂` globally):
if:
1. On `S`: `R₂ * √(q_i * h̃_i) ≤ 1/2 - g` (`∀ i ∈ S`),
2. On `Gstar`: `R₁ * √(q_k * h̃_k) ≤ 1/2 - g` (`∀ k ∈ Gstar`),
3. On `F \ Gstar`: `R₂ * √(q_k * h̃_k) ≤ 1/2 - g` (`∀ k ∈ F \ Gstar`), and
4. For every `H ⊆ F` with `matroidRank V H ≥ 2`, `∑_{k ∈ H} ℓ_aniso k ≤ matroidRank V H`,
   where `ℓ_aniso k = 2g + 2 R₁ √(q_k h̃_k)` on `Gstar` and `2g + 2 R₂ √(q_k h̃_k)` on `F \ Gstar`,
then there exists a rank-1 class `C ⊆ F` (`2 ≤ |C| ≤ n - j`) violating `qC`-aware `T3w`
at radius `R_C := if C ⊆ Gstar then R₁ else R₂` (hence also at `max R₁ R₂`)! -/
private theorem matroidRank_flat_eq_one_ext_n2 (V : Submodule ℝ (Fin n → ℝ))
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

private theorem rpp_closure_of_aniso_shift_core {j : ℕ} (hj1 : 1 ≤ j) (_hjn : j ≤ n - 2)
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
    have hFC_and_rk := matroidRank_flat_eq_one_ext_n2 V F0 F hF0_rk1 hF0_sub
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
theorem rpp_closure_of_aniso_shift_qC {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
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
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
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
    (hRpp_ge2 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → 2 ≤ matroidRank V H →
      ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ Gstar then R₁ else R₂) *
          Real.sqrt (q k * shiftedLeverage q hq V (fun s => (v s : ℝ)) Gstar lam k)) ≤
        (matroidRank V H : ℝ)) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      (∀ qC : ℝ, (∀ k ∈ C, q k ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) := by
  refine rpp_closure_of_aniso_shift_core hj1 hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hGF hlam0 hlam1 hG_ne hR₁ hR₂ hRt3w hround hS_bud hG_le1 hOff_le1
    (fun _ => hRpp_ge2) (fun C hCF hCrk hCflat hCgt _ G' hG' hG'_ne => ?_)
  have hG'_subF : G' ⊆ (coloopSet V)ᶜ := hG'.trans Finset.sdiff_subset
  have hdisj : Disjoint G' C := Finset.disjoint_left.mpr fun i hi hiC => (Finset.mem_sdiff.mp (hG' hi)).2 hiC
  have hG'C_rk2 : 2 ≤ matroidRank V (G' ∪ C) := by
    rcases hG'_ne with ⟨i₀, hi₀⟩
    have hi₀_notC : i₀ ∉ C := (Finset.mem_sdiff.mp (hG' hi₀)).2
    have hne1 : matroidRank V (insert i₀ C) ≠ 1 := fun h => hi₀_notC (hCflat i₀ (hG'_subF hi₀) h)
    have hge1 : 1 ≤ matroidRank V (insert i₀ C) := hCrk ▸ matroidRank_mono V (Finset.subset_insert i₀ C)
    have hle := matroidRank_mono V (Finset.insert_subset (Finset.mem_union_left C hi₀) Finset.subset_union_right)
    omega
  have htot := hRpp_ge2 (G' ∪ C) (Finset.union_subset hG'_subF hCF) hG'C_rk2
  rw [Finset.sum_union hdisj] at htot
  linarith

/-! ### §3.4  Decidable Rational Anisotropic `R++` Cell Checker (`checkRppN2CellQ`) & `QuarticRppN2Entry` -/

/-- Pure-rational 30-tangent quartic Cauchy–Schwarz edge bound soundness (public wrapper for
`QuarticIgnitionBridge.checkTangEdgeQ`). -/
theorem checkTangEdgeQ_sound_n2 {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} (hA : A.Nonempty) {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r wHi hUp rhsSq : ℚ} (hhUp : 0 ≤ hUp)
    (hwHi : ∑ i ∈ A, rppWQuartic (u i) ≤ (wHi : ℝ))
    (hchk : checkTangEdgeQ hasK0 A.card r wHi hUp rhsSq = true) :
    4 * (r : ℝ) ^ 2 * (∑ i ∈ A, speedWeightQuartic (u i)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
  have hh_nn : 0 ≤ (hUp : ℝ) := by exact_mod_cast hhUp
  have hk0c : A.card ≠ 0 := hA.card_pos.ne'
  unfold checkTangEdgeQ at hchk
  simp only [hk0c, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set Q_F : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_F ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_F ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => speedWeightQuartic_le_qMax (hu i).2
    simpa [mul_comm] using h1
  by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * hUp ≤ rhsSq) = true
  · simp only [decide_eq_true_eq] at h2k
    have h2kR : 4 * (r : ℝ) ^ 2 * (2 * (A.card : ℝ)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
      have h1 : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast h2k
      push_cast at h1; linarith [sq (r : ℝ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_2k (by positivity)) hh_nn).trans h2kR
  · have h2kf := Bool.eq_false_iff.mpr h2k
    rw [h2kf] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hk1 : hasK0 = true ∧ A.card = 1
    · rcases hk1 with ⟨rfl, hcard1⟩
      simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
      have h1 : 4 * (r : ℝ) ^ 2 * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have h1' : 4 * (r : ℝ) * (r : ℝ) * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hchk
        linarith [sq (r : ℝ)]
      have hQ_eq : Q_F = 2 := by
        have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
        have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
        dsimp [Q_F]; rw [← heq]; simp [hk₀, speedWeightQuartic_one]
      rw [hQ_eq]; exact h1
    · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
      rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hle⟩
      simp only [decide_eq_true_eq] at hle
      have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
      have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
      set wRem : ℚ := if wHi ≤ 1 / 2 then 0 else wHi - 1 / 2
      set qUp : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem
                     else (A.card : ℚ) * ab.1 + ab.2 * wHi
      have hleR : 4 * (r : ℝ) ^ 2 * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have h1 : 4 * (r : ℝ) * (r : ℝ) * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hle
        linarith [sq (r : ℝ)]
      have hQ_le : Q_F ≤ (qUp : ℝ) := by
        cases hasK0 with
        | false =>
          have h1 : Q_F ≤ (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A, rppWQuartic (u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ A) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
            exact this
          have hq_eq : (qUp : ℝ) = (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wHi : ℝ) := by dsimp [qUp]; push_cast; ring
          rw [hq_eq]; nlinarith
        | true =>
          have hk0F := hK0 rfl
          have hFe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0F
          have hq0 : speedWeightQuartic (u k₀) = 2 := by rw [hk₀]; exact speedWeightQuartic_one
          have hw0 : rppWQuartic (u k₀) = 1 / 2 := by rw [hk₀]; exact rppWQuartic_one
          have hsumQ : Q_F = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0F; linarith
          have hsumW : ∑ i ∈ A, rppWQuartic (u i) = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0F; linarith
          have hrem_nn : 0 ≤ ∑ i ∈ A.erase k₀, rppWQuartic (u i) :=
            Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
          have hrem_le : ∑ i ∈ A.erase k₀, rppWQuartic (u i) ≤ (wRem : ℝ) := by
            dsimp only [wRem]; split_ifs with hw
            · have hwR : (wHi : ℝ) ≤ 1 / 2 := by
                have h := Rat.cast_le (K := ℝ).mpr hw; push_cast at h; exact h
              push_cast; linarith
            · push_cast; linarith
          have hsum_er : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
              ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wRem : ℝ) := by
            have h1 := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, hFe, nsmul_eq_mul, ← Finset.mul_sum] at h1
            nlinarith
          have hq_eq : (qUp : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wRem : ℝ) := by
            dsimp [qUp]; push_cast; ring
          linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by positivity)) hh_nn).trans hleR

/-- Cauchy–Schwarz wrapper: `∑_{k ∈ A} (2 g + 2 r √(q_k h_k)) ≤ rhs` from `checkTangEdgeQ`. -/
theorem sum_margin_le_of_checkTangEdgeQ {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {g r wHi hUp rhs : ℚ} (hr0 : 0 ≤ r) (hhUp : 0 ≤ hUp)
    (hrhs_ge : (2 * (A.card : ℚ) * g) ≤ rhs)
    (hwHi : ∑ i ∈ A, rppWQuartic (u i) ≤ (wHi : ℝ))
    {h : Fin n → ℝ} (hh_nn : ∀ i ∈ A, 0 ≤ h i) (hh_sum : ∑ i ∈ A, h i ≤ (hUp : ℝ))
    (hchk : checkTangEdgeQ hasK0 A.card r wHi hUp ((rhs - 2 * (A.card : ℚ) * g) ^ 2) = true) :
    ∑ i ∈ A, (2 * (g : ℝ) + 2 * (r : ℝ) * Real.sqrt (speedWeightQuartic (u i) * h i)) ≤ (rhs : ℝ) := by
  by_cases hA_emp : A = ∅
  · subst hA_emp
    have h0 : (0 : ℝ) ≤ (rhs : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hrhs_ge; simpa using h
    simpa using h0
  have hA : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
  have hcs : (∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i)) ^ 2 ≤
      (∑ i ∈ A, speedWeightQuartic (u i)) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun i => Real.sqrt (speedWeightQuartic (u i))) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i)) * Real.sqrt (h i) =
        ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i) :=
      Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (speedWeightQuartic_pos (u i)).le (h i)).symm
    have hR1 : ∑ i ∈ A, (Real.sqrt (speedWeightQuartic (u i))) ^ 2 = ∑ i ∈ A, speedWeightQuartic (u i) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (speedWeightQuartic_pos (u i)).le
    have hR2 : ∑ i ∈ A, (Real.sqrt (h i)) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh_nn i hi)
    rw [hL, hR1, hR2] at h1; exact h1
  have htang := checkTangEdgeQ_sound_n2 hu hk₀ hA hK0 hhUp hwHi hchk
  have hQ_nn : 0 ≤ ∑ i ∈ A, speedWeightQuartic (u i) :=
    Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
  have hsq_le : (2 * (r : ℝ) * ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i)) ^ 2 ≤
      ((rhs : ℝ) - 2 * (A.card : ℝ) * (g : ℝ)) ^ 2 := by
    calc (2 * (r : ℝ) * ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i)) ^ 2
        = 4 * (r : ℝ) ^ 2 * (∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i)) ^ 2 := by ring
      _ ≤ 4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) * (∑ i ∈ A, h i)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ 4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) * (hUp : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_sum hQ_nn) (by positivity)
      _ = 4 * (r : ℝ) ^ 2 * (∑ i ∈ A, speedWeightQuartic (u i)) * (hUp : ℝ) := by ring
      _ ≤ (((rhs - 2 * (A.card : ℚ) * g) ^ 2 : ℚ) : ℝ) := htang
      _ = ((rhs : ℝ) - 2 * (A.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; ring
  have hdiff_nn : 0 ≤ (rhs : ℝ) - 2 * (A.card : ℝ) * (g : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hrhs_ge; push_cast at h; linarith
  have hr0R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hrad_nn : 0 ≤ 2 * (r : ℝ) * ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hlin : 2 * (r : ℝ) * ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i) ≤
      (rhs : ℝ) - 2 * (A.card : ℝ) * (g : ℝ) := by
    nlinarith [sq_nonneg (2 * (r : ℝ) * ∑ i ∈ A, Real.sqrt (speedWeightQuartic (u i) * h i) -
      ((rhs : ℝ) - 2 * (A.card : ℝ) * (g : ℝ)))]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

/-- Single rational cell for Wave N2 anisotropic shift on `W_F` or `W_{G_*}`. -/
structure RppN2CellQ where
  wLo : ℚ
  wHi : ℚ
  lam : ℚ       -- `0` or `1`
  alphaSq : ℚ   -- `0 < alphaSq ≤ 1`
  r1 : ℚ        -- on-flat radius (`4 * r1^2 = c_1`, lifted via `liftAniso{1,2}Hkz3`)
  r2 : ℚ        -- off-flat radius (`alphaSq * r2^2 ≥ r1^2`, i.e., `r2 ≥ r1 / α`)
  deriving DecidableEq, Repr

/-- Pure-rational check of one `RppN2CellQ` for **`s = j - 1`** (`λ = 0`, `d₁ = 2`, `G = F`,
`rk(F) = 2`, works at ALL `W_F ≥ 0` with zero `W_F` grid!), verifying `r1, r2, alphaSq` against
`W ∈ [W_lo, W_hi]` and `g = 1 / (n + 1)`. -/
def checkRppN2Sjm1Q (n j : ℕ) (W_lo W_hi : ℚ) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 1
  let kMax : ℕ := n - s
  let wFMin : ℚ := max 0 (W_lo - (s : ℚ) / 2)
  let wHiA : ℚ := min ((kMax : ℚ) / 2) W_hi
  let wHiB : ℚ := min ((kMax : ℚ) / 2) (W_hi - 1 / 2)
  decide (2 ≤ j ∧ j ≤ n - 2 ∧ 0 < W_hi ∧ 0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧
    0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 0 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ 2 - max (1 / 2) wFMin / W_hi ∧ 0 ≤ 2 - wFMin / W_hi ∧
    0 ≤ 2 - (1 / 2) / W_hi ∧
    2 * (kMax : ℚ) * g ≤ 2) &&
  (List.range (kMax - 1)).all (fun off =>
    let k := off + 2
    let hUpA : ℚ := if k = kMax then 2 - max (1 / 2) wFMin / W_hi else 2 - (1 / 2) / W_hi
    let hUpB : ℚ := if k = kMax then 2 - wFMin / W_hi else 2
    checkTangEdgeQ true k c.r1 (min ((k : ℚ) / 2) wHiA) hUpA ((2 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiB) hUpB ((2 - 2 * (k : ℚ) * g) ^ 2))

/-- Pure-rational check of one `RppN2CellQ` for **`s = j - 2`** (`λ = 1`, `d₁ = 2`, `G = F`,
`rk(F) = 3`) on `W_F ∈ [c.wLo, c.wHi]` for either `caseA` (`k₀ ∈ F`) or `caseB` (`k₀ ∉ F`). -/
def checkRppN2Sjm2CellQ (n j : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 2
  let kMax2 : ℕ := n - j
  let kMax3 : ℕ := n - s
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  decide (3 ≤ j ∧ j ≤ n - 2 ∧ 0 < c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * (1 + (1 / 2) / c.wLo) ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    2 * (kMax2 : ℚ) * g ≤ 2 ∧ 2 * (kMax3 : ℚ) * g ≤ 3) &&
  (List.range (kMax2 - 1)).all (fun off =>
    let k := off + 2
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2)) &&
  (List.range (kMax3 - 1)).all (fun off =>
    let k := off + 2
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((3 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((3 - 2 * (k : ℚ) * g) ^ 2))

/-- **Unified Wave N2 Per-Cell Rational Checker (`checkRppN2CellQ`):**
Checks a single anisotropic `RppN2CellQ` (`lam = 0` with `d₁ = 2` OR `lam = 1` with `d₁ = 1`)
on a rank-2 flat `G_* ⊆ F` (`|G_*| = kG ≥ 2`, `W_{G_*} ∈ [c.wLo, c.wHi]`, `caseA := k₀ ∈ G_*`)
for `j - s ≥ 4` (coloop-free core `F` of rank `j - s + 1 ≥ 5`):
- Coloop budget on `S` and `ℓ ≤ 1` on `G_*` and `F \ G_*`,
- `H = G_*` (`rk = 2`) at radius `r1`,
- Superset `H ⊇ G_*` (`rk = ρ ∈ [3, j - s]`) splitting `H = G_* ∪ (H \ G_*)`,
- Non-superset `H` (`¬ (G_* ⊆ H)`, BOTH `H ∩ G_* = ∅` via `non_superset_flat_card_submodular` Part 1
  AND `(H ∩ G_*).Nonempty` via unconditional Part 3 `|H \ G_*| ≤ maxNonSupSdiffCardSubmod`!). -/
def checkRppN2CellQ (n j s kG : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let wGHi : ℚ := if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi)
                  else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2))
  let wOffHi : ℚ := if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)
  let hOffSingle : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  let hGUp : ℚ := 1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi)
  decide (2 ≤ j - s ∧ j ≤ n - 2 ∧ 2 ≤ kG ∧ kG ≤ n - j ∧ 0 < W_hi ∧
    0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ (c.lam = 0 ∨ 0 < c.wLo) ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * hOffSingle ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hGUp ∧ 2 * (kG : ℚ) * g ≤ 2) &&
  -- 1. `H = G_*` (`rk = 2`)
  checkTangEdgeQ caseA kG c.r1 wGHi hGUp ((2 - 2 * (kG : ℚ) * g) ^ 2) &&
  -- 2. Superset `H ⊇ G_*` (`rk = ρ ∈ [3, j - s + 1]`): either direct `H` bound (using `r1 ≤ r2`)
  --    OR split `H = G_* ∪ A` (`A = H \ G_*`, `|A| ≤ maxA`)
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 3
    let maxA := if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG
    (List.range maxA).all fun aOff =>
      let kA := aOff + 1
      let kH := kG + kA
      let wA := min ((kA : ℚ) / 2) wOffHi
      let tl := if c.lam = 0 then (0 : ℚ) else c.lam ^ 2 * wA / c.wLo
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      let wHTrue := min ((kH : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) W_hi)
      let wHFalse := min ((kH : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) (W_hi - 1 / 2))
      let hHTrue := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
      let hHFalse := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
      let directOk :=
        decide (2 * (kH : ℚ) * g ≤ (rho : ℚ)) &&
        checkTangEdgeQ true kH c.r2 wHTrue hHTrue (((rho : ℚ) - 2 * (kH : ℚ) * g) ^ 2) &&
        (caseA || checkTangEdgeQ false kH c.r2 wHFalse hHFalse (((rho : ℚ) - 2 * (kH : ℚ) * g) ^ 2))
      let splitOk :=
        decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 2) &&
        checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2) &&
        checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2)
      directOk || splitOk) &&
  -- 3. Non-superset `H` (`¬ (G_* ⊆ H)`, `rk = ρ ∈ [2, j - s]`):
  --    (a) `H ∩ G_* = ∅`: `|H| ≤ maxNonSupCardSubmod n j s kG rho`, `hUp ≤ ρ + lam² * wH / wLo`
  --    (b) `(H ∩ G_*).Nonempty`: `|H \ G_*| ≤ maxNonSupSdiffCardSubmod n j s kG rho`,
  --        since `H ∩ G_*` has `rk = 1`, `∑_{H ∩ G_*} ℓ ≤ 1` (or `H ∩ G_*` is a violating rank-1 class!),
  --        so it suffices to bound `A = H \ G_*` by `ρ - 1`!
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 2
    let maxDisj := maxNonSupCardSubmod n j s kG rho
    let maxSd := maxNonSupSdiffCardSubmod n j s kG rho
    ((List.range maxDisj).all fun dOff =>
      let kD := dOff + 1
      let wD := min ((kD : ℚ) / 2) wOffHi
      let hD := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wD / c.wLo
      decide (2 * (kD : ℚ) * g ≤ (rho : ℚ)) &&
      checkTangEdgeQ (!caseA) kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2)) &&
    ((List.range maxSd).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 1) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 1 - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 1 - 2 * (kA : ℚ) * g) ^ 2)))

/-- Helper: check that a list of `RppN2CellQ` covers `[lo, hi]`. -/
def checkRppN2CoverAux (hi cur : ℚ) : List RppN2CellQ → Bool
  | [] => decide (hi ≤ cur)
  | c :: rest => decide (c.wLo ≤ cur ∧ c.wLo ≤ c.wHi) && checkRppN2CoverAux hi (max cur c.wHi) rest

def checkRppN2CoverQ (lo hi : ℚ) (cells : List RppN2CellQ) : Bool :=
  if hi < lo then true
  else match cells with
    | [] => false
    | c0 :: rest => decide (c0.wLo ≤ lo ∧ c0.wLo ≤ c0.wHi) && checkRppN2CoverAux hi c0.wHi rest

private theorem exists_rppN2Cell_of_coverAux {hi : ℚ} :
    ∀ {cells : List RppN2CellQ} {cur : ℚ},
      checkRppN2CoverAux hi cur cells = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ)
  | [], cur, hchk, x, _, hx_hi => by
    unfold checkRppN2CoverAux at hchk
    exact Or.inl (hx_hi.trans (Rat.cast_le.mpr (decide_eq_true_eq.mp hchk)))
  | c :: rest, cur, hchk, x, hx_lo, hx_hi => by
    unfold checkRppN2CoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hxc : x ≤ (c.wHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hx_lo, hxc⟩
    · push Not at hxc
      have hmax : ((max cur c.wHi : ℚ) : ℝ) ≤ x := by rw [Rat.cast_max]; exact max_le hx_lo hxc.le
      rcases exists_rppN2Cell_of_coverAux hrest hmax hx_hi with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.wHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

theorem exists_rppN2Cell_of_cover {lo hi : ℚ} {cells : List RppN2CellQ}
    (hchk : checkRppN2CoverQ lo hi cells = true)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ) := by
  unfold checkRppN2CoverQ at hchk
  split_ifs at hchk with hlt
  · have : (hi : ℝ) < (lo : ℝ) := Rat.cast_lt.mpr hlt; linarith
  · cases cells with
    | nil => simp at hchk
    | cons c0 rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlo0, _⟩, hrest⟩
      by_cases hx0 : x ≤ (c0.wHi : ℝ)
      · exact ⟨c0, List.mem_cons_self, (Rat.cast_le.mpr hlo0).trans hx_lo, hx0⟩
      · push Not at hx0
        rcases exists_rppN2Cell_of_coverAux hrest hx0.le hx_hi with hle | hex
        · linarith
        · rcases hex with ⟨c', hc', h1, h2⟩
          exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Unified `W_F`-partition cell for `s = j - 1` and `s = j - 2`:
  - `.iso wLo wHi lam`: isotropic `ColoopWfCell` at radius `r_rad`
  - `.aniso1 c`: anisotropic `lam = 1`, `dim E₁ ≤ 1` (`liftAniso1Hkz3Q`), for `s = j - 1`
  - `.aniso2 c`: anisotropic `dim E₁ ≤ 2` (`liftAniso2Hkz3ExactQ`), `lam = 0` (`s = j - 1`) or `lam = 1` (`s = j - 2`) -/
inductive RppN2WfCell where
  | iso (wLo wHi lam : ℚ)
  | aniso1 (c : RppN2CellQ)
  | aniso2 (c : RppN2CellQ)
  deriving DecidableEq, Repr

def RppN2WfCell.wLo : RppN2WfCell → ℚ
  | .iso lo _ _ => lo
  | .aniso1 c => c.wLo
  | .aniso2 c => c.wLo

def RppN2WfCell.wHi : RppN2WfCell → ℚ
  | .iso _ hi _ => hi
  | .aniso1 c => c.wHi
  | .aniso2 c => c.wHi

def checkRppN2WfCoverAux (hi cur : ℚ) : List RppN2WfCell → Bool
  | [] => decide (hi ≤ cur)
  | c :: rest => decide (c.wLo ≤ cur ∧ c.wLo ≤ c.wHi) && checkRppN2WfCoverAux hi (max cur c.wHi) rest

def checkRppN2WfCoverQ (lo hi : ℚ) (cells : List RppN2WfCell) : Bool :=
  if hi < lo then true
  else match cells with
    | [] => false
    | c0 :: rest => decide (c0.wLo ≤ lo ∧ c0.wLo ≤ c0.wHi) && checkRppN2WfCoverAux hi c0.wHi rest

private theorem exists_rppN2WfCell_of_coverAux {hi : ℚ} :
    ∀ {cells : List RppN2WfCell} {cur : ℚ},
      checkRppN2WfCoverAux hi cur cells = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ)
  | [], cur, hchk, x, _, hx_hi => by
    unfold checkRppN2WfCoverAux at hchk
    exact Or.inl (hx_hi.trans (Rat.cast_le.mpr (decide_eq_true_eq.mp hchk)))
  | c :: rest, cur, hchk, x, hx_lo, hx_hi => by
    unfold checkRppN2WfCoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hxc : x ≤ (c.wHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hx_lo, hxc⟩
    · push Not at hxc
      have hmax : ((max cur c.wHi : ℚ) : ℝ) ≤ x := by rw [Rat.cast_max]; exact max_le hx_lo hxc.le
      rcases exists_rppN2WfCell_of_coverAux hrest hmax hx_hi with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.wHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

theorem exists_rppN2WfCell_of_cover {lo hi : ℚ} {cells : List RppN2WfCell}
    (hchk : checkRppN2WfCoverQ lo hi cells = true)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ) := by
  unfold checkRppN2WfCoverQ at hchk
  split_ifs at hchk with hlt
  · have : (hi : ℝ) < (lo : ℝ) := Rat.cast_lt.mpr hlt; linarith
  · cases cells with
    | nil => simp at hchk
    | cons c0 rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlo0, _⟩, hrest⟩
      by_cases hx0 : x ≤ (c0.wHi : ℝ)
      · exact ⟨c0, List.mem_cons_self, (Rat.cast_le.mpr hlo0).trans hx_lo, hx0⟩
      · push Not at hx0
        rcases exists_rppN2WfCell_of_coverAux hrest hx0.le hx_hi with hle | hex
        · linarith
        · rcases hex with ⟨c', hc', h1, h2⟩
          exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Pure-rational check for **`s = j - 1`** anisotropic cell (`lam = 1`, `dim E₁ ≤ 1`, `h_F = 1`). -/
def checkRppN2Sjm1Aniso1Q (n j : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 1
  let kF : ℕ := n - s
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  decide (2 ≤ j ∧ j ≤ n - 2 ∧ 0 < c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * (1 + (1 / 2) / c.wLo) ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    2 * (kF : ℚ) * g ≤ 2) &&
  checkTangEdgeQ caseA kF c.r1 (min ((kF : ℚ) / 2) wHiCell) 1 ((2 - 2 * (kF : ℚ) * g) ^ 2)

/-- Pure-rational check for **`s = j - 1`** anisotropic cell (`lam = 0`, `dim E₁ ≤ 2`, `h_F = 2 - c.wLo / W_hi`). -/
def checkRppN2Sjm1Aniso2Q (n j : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 1
  let kF : ℕ := n - s
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  let hF : ℚ := 2 - c.wLo / W_hi
  decide (2 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 0 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hF ∧ 2 * (kF : ℚ) * g ≤ 2) &&
  checkTangEdgeQ caseA kF c.r1 (min ((kF : ℚ) / 2) wHiCell) hF ((2 - 2 * (kF : ℚ) * g) ^ 2)

/-- Pure-rational check for **`s = j - 2`** anisotropic cell (`lam = 1`, `dim E₁ ≤ 2`) skipping
rank-2 flats of size `≥ s2Skip` (which are discharged by `checkRppN2Rank2CoverQ`). -/
def checkRppN2Sjm2Aniso2SkipQ (n j s2Skip : ℕ) (W_hi : ℚ) (caseA : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let s : ℕ := j - 2
  let kF : ℕ := n - s
  let kLim2 : ℕ := min (s2Skip - 1) (n - j)
  let wHiCell : ℚ := if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)
  decide (3 ≤ j ∧ j ≤ n - 2 ∧ 0 < c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 < W_hi ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧ c.lam = 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * (1 + (1 / 2) / c.wLo) ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    2 * (kLim2 : ℚ) * g ≤ 2 ∧ 2 * (kF : ℚ) * g ≤ 3) &&
  checkTangEdgeQ caseA kF c.r1 (min ((kF : ℚ) / 2) wHiCell) 2 ((3 - 2 * (kF : ℚ) * g) ^ 2) &&
  (List.range (kLim2 - 1)).all (fun off =>
    let k := off + 2
    checkTangEdgeQ caseA k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k c.r1 (min ((k : ℚ) / 2) wHiCell) 2 ((2 - 2 * (k : ℚ) * g) ^ 2))

/-- **Soundness of `checkRppN2Sjm1Q` (`rpp_n2_sjm1_closure_qC`):**
For `s = j - 1` (`2 ≤ j ≤ n - 2`), closes `V` using `d₁ = 2, λ = 0` anisotropic Babai on `F`
whenever `S_j < liftAniso2Hkz3ExactQ j (4 * c.r1²) c.alphaSq prevFs`, returning a rank-1 class
`C ⊆ F` violating `qC`-aware `T3w` at radius `c.r1`! -/
theorem rpp_n2_sjm1_closure_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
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
    {W_lo W_hi : ℚ} {prevFs : List ℚ} {c : RppN2CellQ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      (liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm1Q n j W_lo W_hi c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm1Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨_, _, hWhi_pos, hr1_nn, hr2_nn, hα0, hα1, hlam0, hr12_sq, hr2_bud, hr1_bud,
    hhUpA_nn, hhUpB_nn, hhUpA_prop_nn, h2kg_le⟩, hall_k⟩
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
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 2 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - (j - 1) := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  -- Anisotropic Babai with `E₁ = flatShiftActiveSubspace q hq V vR F 0` (`dim E₁ ≤ 2`) and `α = √alphaSq`
  set E₁ := flatShiftActiveSubspace q hq V vR F 0
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 0
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := hrk_F ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 0).1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  -- Show `α² S_j + (1 - α²) (t a + t b) < 4 * r1²` for ALL `a < b` (by contrapositive of `lift_aniso2_hkz3_exact_sound`!)
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hall_pair : ∀ a b : Fin j, a < b →
      (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
    intro a b hab
    by_contra hgt
    push Not at hgt
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤
        (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
      push_cast; exact hgt.le
    have hlb := lift_aniso2_hkz3_exact_sound hj2 hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
    linarith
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
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith [hall_pair a b hab]
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
          (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity))
        linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  -- Helper: `g` bound from `8 * r^2 ≤ (1 - 2 g)^2`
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
  -- Invoke `rpp_closure_of_aniso_shift_qC` with `Gstar = F`, `lam = 0`, `R₁ = c.r1`, `R₂ = c.r2`, `R_t3w = c.r1`!
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 0) le_rfl le_rfl zero_le_one (Or.inl rfl)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ))
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ↓reduceIte, shiftedLeverage_zero]
      have h1 : Real.sqrt (leverageScore q hq (V ⊓ wOrthogonal q vR) k) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (leverageScore_le_one q hq _ k)
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      exact mul_le_of_le_one_right hr1R h1)
    hround
    (fun i _ => hrad_bud hr2_nn hr2_bud i)
    (fun k _ => hrad_bud hr1_nn hr1_bud k)
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    ?_
  -- Verify `hRpp_ge2` for any `H ⊆ F` with `2 ≤ matroidRank V H` (so `matroidRank V H = 2`!)
  intro H hHF hH_rk2
  have hH_rk_le : matroidRank V H ≤ 2 := hrk_F ▸ matroidRank_mono V hHF
  have hH_rk_eq : matroidRank V H = 2 := by omega
  have hH_card_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
  have hH_card_le : H.card ≤ n - (j - 1) := hF_card ▸ Finset.card_le_card hHF
  have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) *
        Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) =
      ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u H 0 k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkF' : k ∈ F := hHF hk
    have hscale : shiftedLeverage q hq V vR F 0 k = shiftedLeverage q hq V u H 0 k := by
      have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
      rw [shiftedLeverage_zero, shiftedLeverage_zero]
      have horth_eq : wOrthogonal q vR = wOrthogonal q u := by
        rw [hv_eq]; ext x; change wInner q (M_v • u) x = 0 ↔ wInner q u x = 0
        rw [wInner_smul_left, mul_eq_zero]; exact ⟨fun h => h.resolve_left hMv_pos.ne', Or.inr⟩
      rw [horth_eq]
    simp only [hkF', ite_true, hscale]; push_cast; rfl
  rw [hsum_eq, hH_rk_eq]
  change ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
      2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u H 0 k)) ≤ ((2 : ℚ) : ℝ)
  have hpair := hall_k (H.card - 2) (by omega)
  have hadd2 : H.card - 2 + 2 = H.card := by omega
  rw [hadd2] at hpair
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hH_ne 0
  rw [hH_rk_eq] at hsum_lev
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hWH_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hW_tot, hWH_eq] at hsum_lev
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hWhiR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
  have hWF_ge_min : ((max 0 (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤ ∑ i ∈ F, rppWQuartic (u i) := by
    have hWS_le : ∑ i ∈ S, rppWQuartic (u i) ≤ ((j - 1 : ℕ) : ℝ) / 2 := by
      calc ∑ i ∈ S, rppWQuartic (u i)
          ≤ ∑ _i ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((j - 1 : ℕ) : ℝ) / 2 := by simp [hS_eq, div_eq_mul_inv]
    have hsp : ∑ i ∈ F, rppWQuartic (u i) + ∑ i ∈ S, rppWQuartic (u i) = totalWQuartic u := by
      unfold totalWQuartic; exact Finset.sum_compl_add_sum S _
    rw [Rat.cast_max]; refine max_le (by push_cast; exact Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) ?_
    push_cast; linarith
  have hWH_le_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
    calc ∑ i ∈ H, rppWQuartic (u i)
        ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hWH_le_kMax : ∑ i ∈ H, rppWQuartic (u i) ≤ ((n - (j - 1) : ℕ) : ℝ) / 2 :=
    hWH_le_half.trans (div_le_div_of_nonneg_right (by exact_mod_cast hH_card_le) (by norm_num))
  have hWH_le_W : ∑ i ∈ H, rppWQuartic (u i) ≤ (W_hi : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
  have h2g_le : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
    have hk_le : (H.card : ℚ) ≤ ((n - (j - 1) : ℕ) : ℚ) := by exact_mod_cast hH_card_le
    have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
    nlinarith
  have hsum_lev_bound : ∀ {wLoQ : ℚ}, (0 : ℚ) ≤ wLoQ → (wLoQ : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) →
      ∑ k ∈ H, shiftedLeverage q hq V u H 0 k ≤ ((2 - wLoQ / W_hi : ℚ) : ℝ) := by
    intro wLoQ hw0 hw_le
    have hdiv : (wLoQ : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
      (div_le_div_of_nonneg_left (by exact_mod_cast hw0) hW_pos hW_hi).trans
        (div_le_div_of_nonneg_right hw_le hW_pos.le)
    push_cast; linarith
  by_cases hk0H : k₀ ∈ H
  · have hw_half : (1 / 2 : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
      have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
      simpa [hk₀, rppWQuartic_one] using this
    have hwHi_H : ∑ i ∈ H, rppWQuartic (u i) ≤
        ((min ((H.card : ℚ) / 2) (min (((n - (j - 1) : ℕ) : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_half) (le_min (by push_cast; exact hWH_le_kMax) hWH_le_W)
    by_cases hEqF : H.card = n - (j - 1)
    · have hHF_eq : H = F := Finset.eq_of_subset_of_card_le hHF (by omega)
      have hw_lo : ((max (1 / 2) (max 0 (W_lo - ((j - 1 : ℕ) : ℚ) / 2)) : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
        rw [Rat.cast_max, hHF_eq]; exact max_le (by push_cast; exact hHF_eq ▸ hw_half) hWF_ge_min
      have hlev := hsum_lev_bound (le_trans (by norm_num) (le_max_left _ _)) hw_lo
      have hchkA := hpair.1; rw [ite_eq_left_of_eq_true _ _ (eq_true hEqF)] at hchkA
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_nn hhUpA_nn h2g_le hwHi_H
        (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i) hlev hchkA
    · have hlev := hsum_lev_bound (by norm_num : (0 : ℚ) ≤ 1 / 2) (by push_cast; exact hw_half)
      have hchkA := hpair.1; rw [ite_eq_right_of_eq_false _ _ (eq_false hEqF)] at hchkA
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_nn hhUpA_prop_nn h2g_le hwHi_H
        (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i) hlev hchkA
  · have hw_sub : ∑ i ∈ H, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      unfold totalWQuartic at hW_hi
      linarith
    have hwHi_H : ∑ i ∈ H, rppWQuartic (u i) ≤
        ((min ((H.card : ℚ) / 2) (min (((n - (j - 1) : ℕ) : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_half) (le_min (by push_cast; exact hWH_le_kMax) (by push_cast; exact hw_sub))
    by_cases hEqF : H.card = n - (j - 1)
    · have hHF_eq : H = F := Finset.eq_of_subset_of_card_le hHF (by omega)
      have hlev := hsum_lev_bound (le_max_left 0 _) (hHF_eq ▸ hWF_ge_min)
      have hchkB := hpair.2; rw [ite_eq_left_of_eq_true _ _ (eq_true hEqF)] at hchkB
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr1_nn hhUpB_nn h2g_le hwHi_H
        (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i) hlev hchkB
    · have hlev : ∑ k ∈ H, shiftedLeverage q hq V u H 0 k ≤ ((2 : ℚ) : ℝ) := by
        have h1 : 0 ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
          div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le
        push_cast; linarith
      have hchkB := hpair.2; rw [ite_eq_right_of_eq_false _ _ (eq_false hEqF)] at hchkB
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr1_nn (by norm_num) h2g_le hwHi_H
        (fun i _ => shiftedLeverage_nonneg q hq V u H 0 i) hlev hchkB

/-- **Soundness of `checkRppN2Sjm2CellQ` (`rpp_n2_sjm2_closure_qC`):**
For `s = j - 2` (`3 ≤ j ≤ n - 2`, `rk(F) = 3`), closes `V` using `d₁ = 2, λ = 1` anisotropic Babai on
`G = F` whenever `S_j < liftAniso2Hkz3ExactQ j (4 * c.r1²) c.alphaSq prevFs`, returning a rank-1 class
`C ⊆ F` violating `qC`-aware `T3w` at radius `c.r1`! -/
theorem rpp_n2_sjm2_closure_qC {j : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n - 2)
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
      (liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm2CellQ n j W_hi caseA c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm2CellQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨_, _, hwLo_pos, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud,
    h2g2, h2g3⟩, hall_k2⟩, hall_k3⟩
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
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hall_pair : ∀ a b : Fin j, a < b →
      (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
    intro a b hab; by_contra hgt; push Not at hgt
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
      push_cast; exact hgt.le
    have hlb := lift_aniso2_hkz3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
    linarith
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
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith [hall_pair a b hab]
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
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hlev_F_le1 : ∀ k ∈ F, shiftedLeverage q hq V vR F 1 k ≤ 1 := fun k hkF => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hkF
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  have hlev_S_le : ∀ i ∈ S, shiftedLeverage q hq V vR F 1 i ≤ 1 + (1 / 2) / (c.wLo : ℝ) := fun i hiS => by
    rw [hlev_scale]
    have hiF : i ∉ F := fun h => (Finset.mem_compl.mp h) hiS
    have h1 := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
    have hwi : coordWeight q u i ≤ 1 / 2 := by
      simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
    have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
    have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
      rw [hWF_eq]
      exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
        (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
    have hsub0 : 0 ≤ (1 - (1 : ℝ)) ^ 2 * (coordWeight q u i / wNormSq q u) := by norm_num
    have h1' : shiftedLeverage q hq V u F 1 i ≤ 1 + coordWeight q u i / subsetWeight q u F := by
      have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
          coordWeight q u i / subsetWeight q u F := by ring
      linarith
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
      have h1 := mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ)); linarith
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
      have h1 := mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ)); linarith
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
      have h1 : Real.sqrt (shiftedLeverage q hq V vR F 1 k) ≤ 1 :=
        (Real.sqrt_le_sqrt (hlev_F_le1 k hkF')).trans_eq Real.sqrt_one
      exact mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1)
    hround hbud_S hbud_F
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    ?_
  intro H hHF hH_rk2
  have hH_rk_le : matroidRank V H ≤ 3 := hrk_F ▸ matroidRank_mono V hHF
  have hH_card_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
  have hsum_lev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ 2 := by
    have h := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
    rw [hrk_F] at h; norm_num at h; exact h
  have hsum_lev_H : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by
    have h1 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ∑ k ∈ F, shiftedLeverage q hq V u F 1 k :=
      Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => shiftedLeverage_nonneg q hq V u F 1 k
    push_cast; linarith
  have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) *
        Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
      ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkF' : k ∈ F := hHF hk
    simp only [hkF', ite_true, hlev_scale k]; push_cast; rfl
  rw [hsum_eq]
  have hWH_le_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
    calc ∑ i ∈ H, rppWQuartic (u i)
        ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hWH_le_WF : ∑ i ∈ H, rppWQuartic (u i) ≤ ∑ i ∈ F, rppWQuartic (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)
  have hWH_le_cell : ∑ i ∈ H, rppWQuartic (u i) ≤
      ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
    rw [Rat.cast_min]; refine le_min (by push_cast; exact hWH_le_half) ?_
    cases hca : caseA with
    | true =>
      simp only [ite_true, Rat.cast_min]
      exact le_min (hWH_le_WF.trans hWF_hi)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
    | false =>
      simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
      refine le_min (hWH_le_WF.trans hWF_hi) ?_
      have hk0_notH : k₀ ∉ H := fun h => (hcaseB hca) (hHF h)
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notH (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      unfold totalWQuartic at hW_hi; push_cast; linarith
  by_cases hrk2 : matroidRank V H = 2
  · have hH_card_le : H.card ≤ n - j := by
      have h1 := card_le_of_subset_core_rank_lt V hV_dim hHF (by change matroidRank V H < matroidRank V F; omega)
      omega
    have hpair := hall_k2 (H.card - 2) (by omega)
    have hadd2 : H.card - 2 + 2 = H.card := by omega
    rw [hadd2] at hpair
    have h2g_le : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
      have hk_le : (H.card : ℚ) ≤ ((n - j : ℕ) : ℚ) := by exact_mod_cast hH_card_le
      have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
      nlinarith
    rw [hrk2]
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
    have hH_card_le : H.card ≤ n - (j - 2) := hF_card ▸ Finset.card_le_card hHF
    have hpair := hall_k3 (H.card - 2) (by omega)
    have hadd2 : H.card - 2 + 2 = H.card := by omega
    rw [hadd2] at hpair
    have h2g_le : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by
      have hk_le : (H.card : ℚ) ≤ ((n - (j - 2) : ℕ) : ℚ) := by exact_mod_cast hH_card_le
      have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
      nlinarith
    rw [hrk3]
    change _ ≤ ((3 : ℚ) : ℝ)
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

/-- Soundness of `checkRppN2Sjm1Aniso1Q` (`s = j - 1`, `lam = 1`, `dim E₁ ≤ 1`, `liftAniso1Hkz3Q`). -/
theorem rpp_n2_sjm1_aniso1_closure_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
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
      (liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true) :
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
    have hp_sum1 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 1 := by
      rw [hp_sum]; exact_mod_cast hE₁_dim
    obtain ⟨a, htop1⟩ := sum_mul_le_exists_max_dim1 (by omega : 1 ≤ j)
      (fun i => (hp_b i).1) hp_sum1 (fun i => (hb_pos i).le)
    have hsingle : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a ≤ 4 * (c.r1 : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a := by
        push_cast; exact hgt.le
      have hlb := lift_aniso1_hkz3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF (a := a) hbind
      linarith
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h1 := mul_le_mul_of_nonneg_left htop1 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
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
  have hH_rk_eq : matroidRank V H = 2 := by have := hrk_F ▸ matroidRank_mono V hHF; omega
  rw [hH_rk_eq]
  have hsum_mono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) ≤
      ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => ?_).trans_eq
      (Finset.sum_congr rfl fun k hk => by simp only [hk, ite_true, hlev_scale k]; push_cast; rfl)
    have : (0 : ℝ) ≤ if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ) := by
      split_ifs <;> exact_mod_cast (by assumption)
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) this) (Real.sqrt_nonneg _))
  have hsum_lev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((1 : ℚ) : ℝ) := by
    have h := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
    rw [hrk_F] at h; norm_num at h ⊢; exact h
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
      1 ((2 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hF_card]; exact hchkF
  have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn (by norm_num) h2g' hWF_le_cell
    (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hsum_lev_F hchkF'
  exact hsum_mono.trans (by simpa using hres)

/-- Soundness of `checkRppN2Sjm1Aniso2Q` (`s = j - 1`, `lam = 0`, `dim E₁ ≤ 2`, `liftAniso2Hkz3ExactQ`). -/
theorem rpp_n2_sjm1_aniso2_closure_qC {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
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
      (liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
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
      have hlb := lift_aniso2_hkz3_exact_sound hj2 hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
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
theorem rpp_n2_sjm2_skip_closure_qC {j s2Skip : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n - 2)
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
      (liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ))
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
      have hlb := lift_aniso2_hkz3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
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

private theorem insert_inter_union_eq {α : Type*} [DecidableEq α] (x : α) (A B : Finset α) :
    insert x (A ∩ B) ∪ A = insert x A := by
  ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto

private theorem insert_inter_union_right_eq {α : Type*} [DecidableEq α] (x : α) (A B : Finset α) :
    insert x (A ∩ B) ∪ B = insert x B := by
  ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto

private theorem inter_union_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

set_option maxHeartbeats 800000 in
/-- **Soundness of `checkRppN2CellQ` (`rpp_n2_rank2_closure_qC`):**
For `j - s ≥ 4` and any rank-2 flat `G_* ⊆ F` (`|G_*| = kG`, `W_{G_*} ∈ [c.wLo, c.wHi]`), closes `V`
using anisotropic Babai (`λ = 0, d₁ = 2` via `liftAniso2Hkz3ExactQ` OR `λ = 1, d₁ = 1` via
`liftAniso1Hkz3Q`) and submodular flat bounds (`non_superset_flat_card_submodular` Parts 1 & 3)! -/
theorem rpp_n2_rank2_closure_qC {j s kG : ℕ} (hjs3 : 2 ≤ j - s) (hjn : j ≤ n - 2)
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
      ((if c.lam = 1 then liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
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
          have hlb := lift_aniso1_hkz3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF (a := a) hbind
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
          have hlb := lift_aniso2_hkz3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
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
  -- Now invoke `rpp_closure_of_aniso_shift_core`!
  refine rpp_closure_of_aniso_shift_core (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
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
          have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := insert_inter_union_eq x Hcl Gstar
          have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
            Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
          have hge_int := heq2 ▸ matroidRank_mono V hinter
          have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
          rw [hunion, h1] at hsm
          exact hHcl_flat x (hGF hxG) (by omega)
        have hmeet_le1 : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ 1 := hnoG (Hcl ∩ Gstar) Finset.inter_subset_right hmeet_rk
        have hunion : (Hcl ∩ Gstar) ∪ (Hcl \ Gstar) = Hcl := inter_union_sdiff_eq Hcl Gstar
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
          have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := insert_inter_union_eq x Hcl Gstar
          have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
            Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
          have hge_int := heq2 ▸ matroidRank_mono V hinter
          have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
          rw [hunion, h1] at hsm
          exact hHcl_flat x (hGF hxG) (by omega)
        rcases hCase with hnoG | ⟨F0, hF0_G, hF0_ne, hF0_C⟩
        · have hmeet_le1 : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ 1 := hnoG (Hcl ∩ Gstar) Finset.inter_subset_right hmeet_rk
          have hunion : (Hcl ∩ Gstar) ∪ (Hcl \ Gstar) = Hcl := inter_union_sdiff_eq Hcl Gstar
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
            have hunion : insert x (C ∩ Gstar) ∪ Gstar = insert x Gstar := insert_inter_union_right_eq x C Gstar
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

/-- Rank-2 flat-shift certificate for a single `(s, kG)` pair (`Case A` = `k₀ ∈ G_*`, `Case B` = `k₀ ∉ G_*`). -/
structure RppN2Rank2Entry where
  kG : ℕ
  cellsA : List RppN2CellQ
  cellsB : List RppN2CellQ
  deriving DecidableEq, Repr

private theorem quad_le_of_checkQuadLeQ_n2 {r2_4 α B ρ c lo hi rhsSq : ℚ}
    (hchk : checkQuadLeQ r2_4 α B ρ c lo hi rhsSq = true)
    (hr2 : 0 ≤ (r2_4 : ℝ)) (hB : 0 < (B : ℝ)) (hc : 0 ≤ (c : ℝ))
    {w : ℝ} (hlo : (lo : ℝ) ≤ w) (hhi : w ≤ (hi : ℝ)) :
    (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w)) ≤ (rhsSq : ℝ) := by
  unfold checkQuadLeQ at hchk
  dsimp only at hchk
  have h1t : (decide (r2_4 * ((α + B * lo) * (ρ - c * lo)) ≤ rhsSq) &&
      decide (r2_4 * ((α + B * hi) * (ρ - c * hi)) ≤ rhsSq)) = true := by
    by_contra h1
    have h1f := Bool.eq_false_iff.mpr h1
    rw [h1f] at hchk; simp at hchk
  have hvLo_hi : (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) ∧
      (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) ≤ (rhsSq : ℝ) := by
    have h1 := h1t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  rw [h1t] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hc0 : (c : ℝ) = 0
  · have hlin : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
        max (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)))
            (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) := by
      rw [hc0]; simp only [zero_mul, sub_zero]
      rcases le_total (ρ : ℝ) 0 with hρ | hρ
      · exact (mul_le_mul_of_nonpos_right (by nlinarith) hρ).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_right (by nlinarith) hρ).trans (le_max_right _ _)
    rcases le_max_iff.mp hlin with h | h
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.1
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.2
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne hc (Ne.symm hc0)
    have hcond : (decide (c ≤ 0) || decide (B ≤ 0)) = false := by
      have hc_not : ¬(c ≤ 0) := fun h => not_lt_of_ge (show (c : ℝ) ≤ 0 by exact_mod_cast h) hc_pos
      have hB_not : ¬(B ≤ 0) := fun h => not_lt_of_ge (show (B : ℝ) ≤ 0 by exact_mod_cast h) hB
      simp [hc_not, hB_not]
    rw [hcond] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    set xStar : ℝ := ((B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ)) / (2 * (B : ℝ) * (c : ℝ))
    have hquad_id : ∀ x : ℝ, ((α : ℝ) + (B : ℝ) * x) * ((ρ : ℝ) - (c : ℝ) * x) =
        ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) -
          (B : ℝ) * (c : ℝ) * (x - xStar) ^ 2 := by
      intro x; dsimp [xStar]; field_simp [hB.ne', hc_pos.ne']; ring
    by_cases hmid : (lo : ℝ) < xStar ∧ xStar < (hi : ℝ)
    · have hmidQ : (decide (lo * (2 * B * c) < B * ρ - α * c) &&
          decide (B * ρ - α * c < hi * (2 * B * c))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h2Bc : (0 : ℝ) < 2 * (B : ℝ) * (c : ℝ) := by positivity
        have h1 : (lo : ℝ) * (2 * (B : ℝ) * (c : ℝ)) < (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) :=
          (lt_div_iff₀ h2Bc).mp hmid.1
        have h2 : (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) < (hi : ℝ) * (2 * (B : ℝ) * (c : ℝ)) :=
          (div_lt_iff₀ h2Bc).mp hmid.2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [hmidQ] at hchk
      simp only [↓reduceIte, decide_eq_true_eq] at hchk
      have hpeak : (r2_4 : ℝ) * (((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ))) ≤ (rhsSq : ℝ) := by
        have h1 : (r2_4 : ℝ) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ≤
            4 * (B : ℝ) * (c : ℝ) * (rhsSq : ℝ) := by exact_mod_cast hchk
        have h4Bc : 0 < 4 * (B : ℝ) * (c : ℝ) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ h4Bc]
        nlinarith [sq ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ))]
      have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
          ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) := by
        rw [hquad_id w]; nlinarith [sq_nonneg (w - xStar), mul_pos hB hc_pos]
      exact (mul_le_mul_of_nonneg_left hvw hr2).trans hpeak
    · push Not at hmid
      rcases le_or_gt xStar (lo : ℝ) with hxlo | hxlo
      · have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) := by
          rw [hquad_id w, hquad_id (lo : ℝ)]
          have : ((lo : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.1
      · have hxhi : (hi : ℝ) ≤ xStar := hmid hxlo
        have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ)) := by
          rw [hquad_id w, hquad_id (hi : ℝ)]
          have : ((hi : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.2

private theorem checkTangQuadPairQ_sound_n2 {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r ρ c lo hi rhsSq : ℚ} (hc : 0 ≤ c) (hrhs : 0 ≤ rhsSq)
    (hlo : (lo : ℝ) ≤ ∑ i ∈ A, rppWQuartic (u i))
    (hhi : ∑ i ∈ A, rppWQuartic (u i) ≤ (hi : ℝ))
    (hchk : checkTangQuadPairQ hasK0 A.card r ρ c lo hi rhsSq = true) :
    4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) *
      ((ρ : ℝ) - (c : ℝ) * ∑ i ∈ A, rppWQuartic (u i))) ≤ (rhsSq : ℝ) := by
  have hc_nn : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hrhs_nn : 0 ≤ (rhsSq : ℝ) := by exact_mod_cast hrhs
  have hlo_le_hi : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have hnot_lt : ¬(hi < lo) := not_lt.mpr hlo_le_hi
  unfold checkTangQuadPairQ at hchk
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set W_G : ℝ := ∑ i ∈ A, rppWQuartic (u i)
  set Q_G : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_G ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_G ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => speedWeightQuartic_le_qMax (hu i).2
    simpa [mul_comm] using h1
  by_cases hHneg : (ρ : ℝ) - (c : ℝ) * W_G ≤ 0
  · have hQ_nn : 0 ≤ Q_G := Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hQ_nn hHneg)).trans hrhs_nn
  · push Not at hHneg
    have hH_le_lo : (ρ : ℝ) - (c : ℝ) * W_G ≤ (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := by nlinarith
    have hHlo_pos : 0 < (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := lt_of_lt_of_le hHneg hH_le_lo
    have hHlo_not_le : ¬(ρ - c * lo ≤ 0) := fun h =>
      not_lt_of_ge (show (ρ : ℝ) - (c : ℝ) * (lo : ℝ) ≤ 0 by exact_mod_cast h) hHlo_pos
    simp only [hHlo_not_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * (ρ - c * lo) ≤ rhsSq) = true
    · simp only [decide_eq_true_eq] at h2k
      have h2kR : 4 * (r : ℝ) ^ 2 * ((2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
        have h2k' : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) ≤ (rhsSq : ℝ) := by
          exact_mod_cast h2k
        push_cast at h2k'; linarith [sq (r : ℝ)]
      have h1 : Q_G * ((ρ : ℝ) - (c : ℝ) * W_G) ≤ (2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) :=
        mul_le_mul hQ_le_2k hH_le_lo hHneg.le (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2kR
    · have h2kf := Bool.eq_false_iff.mpr h2k
      rw [h2kf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : hasK0 = true ∧ A.card = 1
      · rcases hk1 with ⟨rfl, hcard1⟩
        simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
        have h1 : 4 * (r : ℝ) ^ 2 * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
          have h1' : 4 * (r : ℝ) * (r : ℝ) * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
            exact_mod_cast hchk
          linarith [sq (r : ℝ)]
        have hQ_eq : Q_G = 2 := by
          have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
          have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          dsimp [Q_G]; rw [← heq]; simp [hk₀, speedWeightQuartic_one]
        rw [hQ_eq]; nlinarith [sq_nonneg (r : ℝ)]
      · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
        rw [hcond] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hquad⟩
        have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
        set αQ : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (A.card : ℚ) * ab.1
        have hQ_le : Q_G ≤ (αQ : ℝ) + (ab.2 : ℝ) * W_G := by
          cases hasK0 with
          | false =>
            have hsum : Q_G ≤ ∑ i ∈ A, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
              Finset.sum_le_sum fun i _ => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
            simpa [αQ, W_G] using hsum
          | true =>
            have hk0G := hK0 rfl
            have hGe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0G
            have hq0 : speedWeightQuartic (u k₀) = 2 := by rw [hk₀]; exact speedWeightQuartic_one
            have hw0 : rppWQuartic (u k₀) = 1 / 2 := by rw [hk₀]; exact rppWQuartic_one
            have hsumQ : Q_G = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0G; linarith
            have hsumW : W_G = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0G; linarith
            have hsum_er : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
                ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have h1 := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hGe] at h1
              exact h1
            have hα : (αQ : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ) / 2 := by
              dsimp [αQ]; push_cast; ring
            rw [hα]; nlinarith
        have hr_eq : ((4 * r * r : ℚ) : ℝ) = 4 * (r : ℝ) ^ 2 := by push_cast; ring
        have hstep1 : 4 * (r : ℝ) ^ 2 * (Q_G * ((ρ : ℝ) - (c : ℝ) * W_G)) ≤
            ((4 * r * r : ℚ) : ℝ) * (((αQ : ℝ) + (ab.2 : ℝ) * W_G) * ((ρ : ℝ) - (c : ℝ) * W_G)) := by
          rw [hr_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hHneg.le) (by positivity)
        have hr2_nn : 0 ≤ ((4 * r * r : ℚ) : ℝ) := by rw [hr_eq]; positivity
        exact hstep1.trans (quad_le_of_checkQuadLeQ_n2 hquad hr2_nn hB_pos hc_nn hlo hhi)

private theorem margin_sum_le_of_prod_sq_n2 {n : ℕ} {A : Finset (Fin n)}
    {q h : Fin n → ℝ} (hq : ∀ i ∈ A, 0 ≤ q i) (hh : ∀ i ∈ A, 0 ≤ h i)
    {g r ρ : ℝ} (hr : 0 ≤ r) (hdiff : 0 ≤ ρ - 2 * (A.card : ℝ) * g)
    (hsq : 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2) :
    ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) ≤ ρ := by
  have hCS : (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ A, q i) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (q i) * Real.sqrt (h i) = ∑ i ∈ A, Real.sqrt (q i * h i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hq i hi) (h i)).symm
    have hR1 : ∑ i ∈ A, Real.sqrt (q i) ^ 2 = ∑ i ∈ A, q i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
    have hR2 : ∑ i ∈ A, Real.sqrt (h i) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
    rw [hL, hR1, hR2] at h1; exact h1
  have h2r_sq : (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := by
    calc (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2
        = 4 * r ^ 2 * (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := hsq
  have h2r_nn : 0 ≤ 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2r_le : 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) ≤ ρ - 2 * (A.card : ℝ) * g := by nlinarith
  have hsum_eq : ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) =
      2 * (A.card : ℝ) * g + 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

/-- Rank-2-skipping `s = 0` tangent checker: skips `(ρ = 2 ∧ skipMinK ≤ k)` (discharged by `rpp_n2_rank2_closure_qC`). -/
def checkRppS0TangSkipQ (n j : ℕ) (g r W_lo W_hi : ℚ) (skipMinK : ℕ) : Bool :=
  let okBasic := decide (0 ≤ g ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi)
  let okFull :=
    decide (2 * (n : ℚ) * g ≤ ((j + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ true n r W_hi (j : ℚ) ((((j + 1 : ℕ) : ℚ) - 2 * (n : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (n - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if (ρ == 2 && skipMinK ≤ k) then true
        else if k + j + 2 ≤ n + ρ then
          let wgMin := max 0 (W_lo - ((n - k : ℕ) : ℚ) / 2)
          let wgMax := min ((k : ℚ) / 2) W_hi
          if wgMax < wgMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            let c := 1 / W_hi
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            checkTangQuadPairQ false k r (ρ : ℚ) c wgMin (min wgMax (W_hi - 1 / 2)) rhsSq &&
            checkTangQuadPairQ true k r (ρ : ℚ) c (max wgMin (1 / 2)) wgMax rhsSq
        else true
  okBasic && okFull && okInter

theorem checkRppS0TangSkipQ_sound {n j skipMinK : ℕ} {g r W_lo W_hi : ℚ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_emp : coloopSet V = ∅)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hchk : checkRppS0TangSkipQ n j g r W_lo W_hi skipMinK = true) :
    ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
      ¬ (matroidRank V G = 2 ∧ skipMinK ≤ G.card) →
      ∑ k ∈ G, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
          leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
            (fun _ => speedWeightQuartic_pos _)
            (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
  unfold checkRppS0TangSkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hg0, hr0, hWlo_pos, hWlo_hi⟩, ⟨hfull_g, hfull_edge⟩⟩, hinter⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq_pos : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
  have hv_ne0 : (fun i : Fin n => (v i : ℝ)) ≠ 0 := fun h =>
    (Nat.cast_pos.mpr (hv k₀)).ne' (congrFun h k₀)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hsum_all_lev : ∑ k : Fin n, leverageScore q hq_pos L k = (j : ℝ) := by
    have h := sum_leverageScore_projOff_eq q hq_pos V hvV hv_ne0
    rw [hV_dim] at h; push_cast at h; linarith
  intro G hG2 hnot_skip
  have hG_rk_le : matroidRank V G ≤ j + 1 := by
    rw [← hV_dim]; exact Submodule.finrank_map_le (restrictToF G) V
  by_cases hfull : matroidRank V G = j + 1
  · have hq_le_all : ∑ k ∈ G, q k ≤ ∑ k : Fin n, q k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun k _ _ => (hq_pos k).le
    have hh_le_j : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (j : ℝ) := by
      rw [← hsum_all_lev]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun k _ _ => leverageScore_nonneg q hq_pos L k
    have hcard_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hfull_gR : 2 * (n : ℝ) * (g : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull_g
    have hG_eq : (matroidRank V G : ℝ) = ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull
    have h2g : 2 * (G.card : ℝ) * (g : ℝ) ≤ 2 * (n : ℝ) * (g : ℝ) := by nlinarith
    have hdiff : 0 ≤ (matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    have hedge := checkTangEdgeQ_sound_n2 hu hk₀ huniv_ne (fun _ => Finset.mem_univ k₀)
      (Nat.cast_nonneg j) (by simpa [totalWQuartic] using hW_hi)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hfull_edge)
    have hsq_mono : (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by nlinarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k : Fin n, q k) * (j : ℝ) :=
        mul_le_mul hq_le_all hh_le_j (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq_pos L k)
          (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k : Fin n, q k) * (j : ℝ)) ≤
          (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge ⊢; linarith
      exact h2.trans (h3.trans hsq_mono)
    exact margin_sum_le_of_prod_sq_n2 (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le
  · set ρ : ℕ := matroidRank V G
    have hρ_lt : ρ < j + 1 := lt_of_le_of_ne hG_rk_le hfull
    have hG_ne : G.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ρ = 0 := by dsimp [ρ]; rw [hempty, matroidRank_empty]
      omega
    have hS_card0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
    have hG_sub_compl : G ⊆ (coloopSet V)ᶜ := by rw [hS_emp, Finset.compl_empty]; exact Finset.subset_univ G
    have ht7 := subspace_proper_flat_card_le V hV_dim hS_card0.symm (Nat.zero_le j) hG_sub_compl rfl (by omega)
    have hdr_lt : ρ - 2 < j + 1 - 2 := by omega
    have hdk_lt : G.card - 1 < min (n - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
      have hpos := hG_ne.card_pos; omega
    have hpair := hinter (ρ - 2) hdr_lt (G.card - 1) hdk_lt
    have hρ_eq : 2 + (ρ - 2) = ρ := by omega
    have hk_eq : G.card - 1 + 1 = G.card := Nat.sub_add_cancel hG_ne.card_pos
    have hcond : G.card + j + 2 ≤ n + ρ := by omega
    have hskip_false : ¬ ((ρ == 2) = true ∧ skipMinK ≤ G.card) := fun h => hnot_skip ⟨beq_iff_eq.mp h.1, h.2⟩
    rw [hρ_eq, hk_eq] at hpair
    simp only [hskip_false, ↓reduceIte, hcond] at hpair
    set WG : ℝ := ∑ i ∈ G, rppWQuartic (u i)
    set wgMin : ℚ := max 0 (W_lo - ((n - G.card : ℕ) : ℚ) / 2)
    set wgMax : ℚ := min ((G.card : ℚ) / 2) W_hi
    have hWG_nn : 0 ≤ WG := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWG_ge_min : (wgMin : ℝ) ≤ WG := by
      dsimp [wgMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
      refine max_le hWG_nn ?_
      have hcompl_card : Gᶜ.card = n - G.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gᶜ, rppWQuartic (u i) ≤ ((n - G.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - G.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : WG + ∑ i ∈ Gᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl G (fun i => rppWQuartic (u i))
      push_cast; linarith
    have hWG_le_max : WG ≤ (wgMax : ℝ) := by
      dsimp [wgMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      calc WG ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ = (G.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
    have hmin_le_max : wgMin ≤ wgMax := by exact_mod_cast (hWG_ge_min.trans hWG_le_max)
    have hnot_lt : ¬ wgMax < wgMin := not_lt.mpr hmin_le_max
    change (if wgMax < wgMin then true else _) = true at hpair
    simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with ⟨⟨hg_q, hchk_noK0⟩, hchk_hasK0⟩
    have hh_sub : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG := by
      have h1 := sum_leverageScore_projOff_subset_le q hq_pos V hvV hv_ne0 G
      have hscale : (∑ k ∈ G, (v k : ℝ) ^ 2 / q k) / (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
          WG / totalWQuartic u := by
        have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
          ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
        have hws := weightShare_smul q hMv_pos.ne' u G
        rw [← hv_eq] at hws
        simpa [WG, totalWQuartic, rppWQuartic] using hws
      rw [hscale] at h1
      have hdiv_le : ((1 / W_hi : ℚ) : ℝ) * WG ≤ WG / totalWQuartic u := by
        push_cast; rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hWG_nn hW_pos hW_hi
      exact h1.trans (by dsimp only [ρ, matroidRank]; linarith)
    have hdiff : 0 ≤ (ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by
      have h : 2 * (G.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
      linarith
    have hc_nn : (0 : ℚ) ≤ 1 / W_hi := div_nonneg zero_le_one hWhi_pos.le
    have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 := sq_nonneg _
    have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ G, q i) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have hcast_rhs : ((((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
          ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
      rw [← hcast_rhs]
      by_cases hk0G : k₀ ∈ G
      · have hWG_ge_half : ((max wgMin (1 / 2) : ℚ) : ℝ) ≤ WG := by
          rw [Rat.cast_max]; refine max_le hWG_ge_min ?_
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
          rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
        simpa [q, WG] using checkTangQuadPairQ_sound_n2 hu hk₀ (fun _ => hk0G) hc_nn hrhs_nn
          hWG_ge_half hWG_le_max hchk_hasK0
      · have hWG_le_sub : WG ≤ ((min wgMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min hWG_le_max ?_
          have hsub : insert k₀ G ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          rw [Finset.sum_insert hk0G, hk₀, rppWQuartic_one] at hle
          have hW_hi' : ∑ i : Fin n, rppWQuartic (u i) ≤ (W_hi : ℝ) := hW_hi
          push_cast; linarith
        simpa [q, WG] using checkTangQuadPairQ_sound_n2 hu hk₀ (fun h => by cases h) hc_nn hrhs_nn
          hWG_ge_min hWG_le_sub hchk_noK0
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k ∈ G, q k) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG) :=
        mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
    exact margin_sum_le_of_prod_sq_n2 (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le

/-- Rank-2-skipping coloop-lambda cell checker (`1 ≤ s < j`). -/
def checkColoopLambdaTangCellSkipQ (n j s : ℕ) (g r W_hi : ℚ) (skipMinK : ℕ) (caseA : Bool) (cell : ColoopWfCell) : Bool :=
  let kF := n - s
  let wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
  let alpha : ℚ := coloopAlphaQ cell.lam cell.wfLo W_hi
  let okColoop : Bool :=
    if !caseA then
      decide (r ^ 2 * 2 ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * 2 * (1 + (1 / 2) * alpha) ≤ (1 / 2 - g) ^ 2)
    else
      quarticTangents.any fun ab =>
        let qC := min 2 (ab.1 + ab.2 * wCap)
        decide (r ^ 2 * qC ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * qC * (1 + wCap * alpha) ≤ (1 / 2 - g) ^ 2)
  let hF : ℚ := ((j - s : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
  let okEdge : Bool :=
    decide (2 * (kF : ℚ) * g ≤ ((j - s + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ caseA kF r cell.wfHi hF ((((j - s + 1 : ℕ) : ℚ) - 2 * (kF : ℚ) * g) ^ 2)
  let cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
  let okInter : Bool :=
    (List.range (j - s + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (kF - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if (ρ == 2 && skipMinK ≤ k) then true
        else if k + j + 2 ≤ n + ρ then
          let whMin := max 0 (cell.wfLo - ((kF - k : ℕ) : ℚ) / 2)
          let whMax := min ((k : ℚ) / 2) cell.wfHi
          if whMax < whMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            if !caseA then
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin whMax rhsSq
            else
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin (min whMax (cell.wfHi - 1 / 2)) rhsSq &&
              checkTangQuadPairQ true k r (ρ : ℚ) cSlope (max whMin (1 / 2)) whMax rhsSq
        else true
  decide (0 ≤ cell.wfLo ∧ cell.wfLo ≤ cell.wfHi ∧ 0 < cell.wfHi ∧
    0 ≤ cell.lam ∧ cell.lam ≤ 1 ∧ (cell.lam = 0 ∨ 0 < cell.wfLo)) &&
  okColoop && okEdge && okInter

def checkColoopLambdaTangRowSkipQ (n j s : ℕ) (g r W_lo W_hi wfFloor : ℚ) (skipMinK : ℕ)
    (cellsA cellsB : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMinA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxA := min ((kF : ℚ) / 2) W_hi
  let wfMinB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxB := min ((kF : ℚ) / 2) (W_hi - 1 / 2)
  decide (1 ≤ s ∧ s < j ∧ j ≤ n - 2 ∧ 0 ≤ g ∧ 2 * g ≤ 1 ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi) &&
  checkCellsCoverQ wfMinA wfMaxA cellsA &&
  cellsA.all (checkColoopLambdaTangCellSkipQ n j s g r W_hi skipMinK true) &&
  checkCellsCoverQ wfMinB wfMaxB cellsB &&
  cellsB.all (checkColoopLambdaTangCellSkipQ n j s g r W_hi skipMinK false)

theorem checkColoopLambdaTangCellSkipQ_sound {n j skipMinK : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS1 : 1 ≤ (coloopSet V).card) (hSj : (coloopSet V).card < j) (hjn : j ≤ n - 2)
    {caseA : Bool} (hcaseA : (k₀ ∈ (coloopSet V)ᶜ) ↔ caseA = true)
    {g r W_hi : ℚ} (hg0 : 0 ≤ g) (hg2 : 2 * g ≤ 1) (hr0 : 0 ≤ r) (hWhi_pos : 0 < W_hi)
    {cell : ColoopWfCell}
    (hWF_lo : (cell.wfLo : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ)
    (hWF_hi : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (cell.wfHi : ℝ))
    (hW_hi : wNormSq (fun i => speedWeightQuartic (u i)) u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaTangCellSkipQ n j (coloopSet V).card g r W_hi skipMinK caseA cell = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    ((0 : ℝ) ≤ (cell.lam : ℝ) ∧ (cell.lam : ℝ) ≤ 1) ∧
    (∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ)) ∧
    (∀ H : Finset (Fin n), H ⊆ Sᶜ → 2 ≤ matroidRank V H →
      ¬ (matroidRank V H = 2 ∧ skipMinK ≤ H.card) →
      ∑ k ∈ H, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          (matroidRank V H : ℝ)) := by
  intro S q hq
  change 1 ≤ S.card at hS1
  change S.card < j at hSj
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF_ne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hW_pos : 0 < wNormSq q u := by linarith
  have hcoord_eq : ∀ i, coordWeight q u i = rppWQuartic (u i) := fun i => by
    unfold coordWeight rppWQuartic; ring
  have hsubW_eq : ∀ A : Finset (Fin n), subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := fun A => by
    unfold subsetWeight; exact Finset.sum_congr rfl fun i _ => hcoord_eq i
  unfold checkColoopLambdaTangCellSkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hwfLo0, hwf_le, hwfHi_pos, hlam0, hlam1, hlam_wf⟩, hcol_ok⟩, ⟨hedge_g, hedge_ok⟩⟩, hinter⟩
  have hlam0R : (0 : ℝ) ≤ (cell.lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (cell.lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have hcoloop : ∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ) := by
    intro i hi
    have hlev_i := shiftedLeverage_mem_coloop q hq V huV S hS_col hWF_pos hWS_pos (cell.lam : ℝ) hi
    set wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
    have hwi_le_wCap : coordWeight q u i ≤ (wCap : ℝ) := by
      have hwi_max : coordWeight q u i ≤ (1 / 2 : ℝ) := by
        rw [hcoord_eq i]; exact (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      cases caseA with
      | false => simpa [wCap] using hwi_max
      | true =>
        simp only [wCap, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub]
        refine le_max_of_le_right (le_min (by simpa using hwi_max) ?_)
        have hwi_le_WS : coordWeight q u i ≤ subsetWeight q u S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq u j) hi
        linarith
    have hlam_wfR : (cell.lam : ℝ) = 0 ∨ 0 < (cell.wfLo : ℝ) := by
      rcases hlam_wf with h0 | hpos
      · left; exact_mod_cast h0
      · right; exact_mod_cast hpos
    have halpha_cast :
        ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ) =
          if (cell.lam : ℝ) = 0 then -(1 / (W_hi : ℝ))
          else (cell.lam : ℝ) ^ 2 / (cell.wfLo : ℝ) - (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) := by
      unfold coloopAlphaQ
      by_cases h0 : cell.lam = 0
      · simp [h0]
      · have h0R : (cell.lam : ℝ) ≠ 0 := by exact_mod_cast h0
        simp [h0, h0R]
    have hex_qCap : ∃ qCap : ℚ, q i ≤ (qCap : ℝ) ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) * (1 + (wCap : ℝ) * ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ)) ≤
          (1 / 2 - (g : ℝ)) ^ 2 := by
      cases caseA with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hcol_ok
        refine ⟨2, by simpa [q] using speedWeightQuartic_le_qMax (hu i).2, ?_, ?_⟩
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.1; push_cast at h; exact h
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.2; push_cast at h; simpa [wCap] using h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hcol_ok
        rcases hcol_ok with ⟨⟨A0, B0⟩, hab_mem, hbase, hcap⟩
        have htan := speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        set qC : ℚ := min 2 (A0 + B0 * wCap)
        refine ⟨qC, ?_, ?_, ?_⟩
        · dsimp [qC]; rw [Rat.cast_min]; refine le_min (by simpa [q] using speedWeightQuartic_le_qMax (hu i).2) ?_
          push_cast
          have h1 : rppWQuartic (u i) ≤ (wCap : ℝ) := hcoord_eq i ▸ hwi_le_wCap
          have h2 : (B0 : ℝ) * rppWQuartic (u i) ≤ (B0 : ℝ) * (wCap : ℝ) :=
            mul_le_mul_of_nonneg_left h1 htan.2.1.le
          linarith [htan.2.2]
        · have h : ((r ^ 2 * qC : ℚ) : ℝ) ≤ (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hbase
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
        · have h : ((r ^ 2 * qC * (1 + wCap * coloopAlphaQ cell.lam cell.wfLo W_hi) : ℚ) : ℝ) ≤
              (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hcap
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    rcases hex_qCap with ⟨qCap, hqi_le, hbaseR, hcapR⟩
    rw [halpha_cast] at hcapR
    have hmono := coloop_leverage_mono_bound (hq i) hqi_le (coordWeight_nonneg hq u i)
      hwi_le_wCap hW_pos hW_hi hWF_pos hWF_lo hlam_wfR hbaseR hcapR
    rw [← hlev_i] at hmono
    have hsq_le : ((r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u Sᶜ _ i))]; linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
    nlinarith
  have hedge : ∑ k ∈ Sᶜ, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        ((j - S.card + 1 : ℕ) : ℝ) := by
    have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hhF_eq := sum_shiftedLeverage_compl_eq q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ)
    set hFQ : ℚ := ((j - S.card : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
    have hhFQ_nn : (0 : ℚ) ≤ hFQ := by dsimp [hFQ]; positivity
    have hhF_le : ∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (hFQ : ℝ) := by
      rw [hhF_eq]; dsimp [hFQ]; push_cast
      have hwfLoR : (0 : ℝ) ≤ (cell.wfLo : ℝ) := by exact_mod_cast hwfLo0
      have homw_le : 1 - subsetWeight q u Sᶜ / wNormSq q u ≤ ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
        refine le_max_of_le_right ?_
        have hdiv : (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u Sᶜ / wNormSq q u :=
          (div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi).trans (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
        linarith
      have hmul := mul_le_mul_of_nonneg_left homw_le (sq_nonneg (1 - (cell.lam : ℝ)))
      push_cast at hmul; linarith
    have hedge_sq := checkTangEdgeQ_sound_n2 hu hk₀ hF_ne (fun h => hcaseA.mpr h) hhFQ_nn
      (hsubW_eq Sᶜ ▸ hWF_hi) (by simpa [hF_card] using hedge_ok)
    have hdiff : 0 ≤ ((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ) := by
      rw [hF_card]
      have h : 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ) ≤ ((j - S.card + 1 : ℕ) : ℝ) := by exact_mod_cast hedge_g
      linarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        (((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
          (∑ k ∈ Sᶜ, q k) * (hFQ : ℝ) :=
        mul_le_mul_of_nonneg_left hhF_le (Finset.sum_nonneg fun k _ => (hq k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      rw [hF_card]
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (hFQ : ℝ)) ≤
          (((j - S.card + 1 : ℕ) : ℝ) - 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge_sq ⊢; linarith
      exact h2.trans h3
    exact margin_sum_le_of_prod_sq_n2 (fun k _ => (hq k).le)
      (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le
  refine ⟨⟨hlam0R, hlam1R⟩, hcoloop, ?_⟩
  intro H hHF hH_rk_ge hnot_skip
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by dsimp only [S] at *; rw [hV_dim] at hcr; omega
  have hH_rk_le : matroidRank V H ≤ j - S.card + 1 := hcompl_rk ▸ matroidRank_mono V hHF
  rcases eq_or_lt_of_le hH_rk_le with hH_eq | hH_lt
  · rw [hH_eq]
    have hterm_nn : ∀ k ∈ Sᶜ, 0 ≤ 2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) := by
      intro k _
      have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k hk _ => hterm_nn k hk).trans hedge
  · by_cases hH_emp : H = ∅
    · simp [hH_emp]
    · have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
      have ht7 := subspace_proper_flat_card_le V hV_dim rfl hSj.le hHF rfl hH_lt
      have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      set ρ := matroidRank V H
      have hdr_lt : ρ - 2 < j - S.card + 1 - 2 := by omega
      have hdk_lt : H.card - 1 < min (n - S.card - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
        have := hH_ne.card_pos; omega
      have hpair := hinter (ρ - 2) hdr_lt (H.card - 1) hdk_lt
      have hρ_eq : 2 + (ρ - 2) = ρ := by omega
      have hk_eq : H.card - 1 + 1 = H.card := Nat.sub_add_cancel hH_ne.card_pos
      have hcond : H.card + j + 2 ≤ n + ρ := by omega
      have hskip_false : ¬ ((ρ == 2) = true ∧ skipMinK ≤ H.card) := fun h => hnot_skip ⟨beq_iff_eq.mp h.1, h.2⟩
      rw [hρ_eq, hk_eq] at hpair
      simp only [hskip_false, ↓reduceIte, hcond] at hpair
      set WH : ℝ := ∑ i ∈ H, rppWQuartic (u i)
      set whMin : ℚ := max 0 (cell.wfLo - ((n - S.card - H.card : ℕ) : ℚ) / 2)
      set whMax : ℚ := min ((H.card : ℚ) / 2) cell.wfHi
      have hWH_eq : subsetWeight q u H = WH := hsubW_eq H
      have hWH_nn : 0 ≤ WH := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
      have hWH_ge_min : (whMin : ℝ) ≤ WH := by
        dsimp [whMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
        refine max_le hWH_nn ?_
        have hcompl_card : (Sᶜ \ H).card = n - S.card - H.card := by rw [Finset.card_sdiff_of_subset hHF, hF_card]
        have hdiff_le : subsetWeight q u (Sᶜ \ H) ≤ ((n - S.card - H.card : ℕ) : ℝ) / 2 := by
          rw [hsubW_eq]
          calc ∑ i ∈ Sᶜ \ H, rppWQuartic (u i)
              ≤ ∑ _i ∈ Sᶜ \ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = ((n - S.card - H.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
        have hsplit : subsetWeight q u H + subsetWeight q u (Sᶜ \ H) = subsetWeight q u Sᶜ := by
          unfold subsetWeight; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHF]
        push_cast; linarith [hWF_lo, hWH_eq]
      have hWH_le_max : WH ≤ (whMax : ℝ) := by
        dsimp [whMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
        refine le_min ?_ (hWH_eq ▸ (subsetWeight_mono hq u hHF).trans hWF_hi)
        calc WH ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = (H.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
      have hmin_le_max : whMin ≤ whMax := by exact_mod_cast (hWH_ge_min.trans hWH_le_max)
      have hnot_lt : ¬ whMax < whMin := not_lt.mpr hmin_le_max
      change (if whMax < whMin then true else _) = true at hpair
      simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
      rcases hpair with ⟨hg_q, hquad_pair⟩
      set cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
      have h1ml2_le1 : (1 - cell.lam) ^ 2 ≤ 1 := by nlinarith
      have hcSlope_nn : (0 : ℚ) ≤ cSlope :=
        add_nonneg (div_nonneg (sub_nonneg.mpr h1ml2_le1) hwfHi_pos.le) (div_nonneg (sq_nonneg _) hWhi_pos.le)
      have hh_sub : ∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (ρ : ℝ) - (cSlope : ℝ) * WH := by
        have h32 := (sum_shiftedLeverage_subset_le q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ) hHF).2
        have hmin_le : min ((ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ) ((j - S.card : ℕ) : ℝ) ≤
            (ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ := min_le_left _ _
        have hrew : ((ρ : ℝ) - WH / subsetWeight q u Sᶜ) +
            (1 - (cell.lam : ℝ)) ^ 2 * (WH / subsetWeight q u Sᶜ) * (1 - subsetWeight q u Sᶜ / wNormSq q u) =
            (ρ : ℝ) - ((1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
              (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u) * WH := by
          field_simp [hWF_pos.ne', hW_pos.ne']; ring
        have hc_le : (cSlope : ℝ) ≤ (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
            (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u := by
          dsimp [cSlope]; push_cast
          have h1 : (1 - (1 - (cell.lam : ℝ)) ^ 2) / (cell.wfHi : ℝ) ≤
              (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ :=
            div_le_div_of_nonneg_left (by nlinarith) hWF_pos hWF_hi
          have h2 : (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) ≤ (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u :=
            div_le_div_of_nonneg_left (sq_nonneg _) hW_pos hW_hi
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc_le hWH_nn
        rw [hWH_eq] at hmin_le h32
        linarith
      have hdiff : 0 ≤ (ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ) := by
        have h : 2 * (H.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
        linarith
      have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 := sq_nonneg _
      have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ H, q i) * ((ρ : ℝ) - (cSlope : ℝ) * WH)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have hcast_rhs : ((((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
            ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
        rw [← hcast_rhs]
        cases caseA with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hquad_pair
          simpa [q, WH] using checkTangQuadPairQ_sound_n2 hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
            hWH_ge_min hWH_le_max hquad_pair
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hquad_pair
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_half : ((max whMin (1 / 2) : ℚ) : ℝ) ≤ WH := by
              rw [Rat.cast_max]; refine max_le hWH_ge_min ?_
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            simpa [q, WH] using checkTangQuadPairQ_sound_n2 hu hk₀ (fun _ => hk0H) hcSlope_nn hrhs_nn
              hWH_ge_half hWH_le_max hquad_pair.2
          · have hWH_le_sub : WH ≤ ((min whMax (cell.wfHi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min hWH_le_max ?_
              have hk0F : k₀ ∈ Sᶜ := hcaseA.mpr rfl
              have hsub : insert k₀ H ⊆ Sᶜ := Finset.insert_subset_iff.mpr ⟨hk0F, hHF⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              rw [Finset.sum_insert hk0H, hk₀, rppWQuartic_one] at hle
              have hWF_hi' : ∑ i ∈ Sᶜ, rppWQuartic (u i) ≤ (cell.wfHi : ℝ) := hsubW_eq Sᶜ ▸ hWF_hi
              push_cast; linarith
            simpa [q, WH] using checkTangQuadPairQ_sound_n2 hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
              hWH_ge_min hWH_le_sub hquad_pair.1
      have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have h1 : (∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
            (∑ k ∈ H, q k) * ((ρ : ℝ) - (cSlope : ℝ) * WH) :=
          mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq k).le)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
      exact margin_sum_le_of_prod_sq_n2 (fun k _ => (hq k).le)
        (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le

/-- Helper: rank-2 flat closure of any rank-2 subset `G ⊆ F` inside `F`. -/
private theorem exists_rank2_flat_superset {V : Submodule ℝ (Fin n → ℝ)} {F G : Finset (Fin n)}
    (hGF : G ⊆ F) (hGrk : matroidRank V G = 2) :
    ∃ Gstar : Finset (Fin n), G ⊆ Gstar ∧ Gstar ⊆ F ∧ matroidRank V Gstar = 2 ∧
      ∀ x ∈ F, matroidRank V (insert x Gstar) = 2 → x ∈ Gstar := by
  let Gstar := F.filter (fun x => matroidRank V (insert x G) = 2)
  have hG_sub : G ⊆ Gstar := fun x hx => Finset.mem_filter.mpr ⟨hGF hx, by rw [Finset.insert_eq_of_mem hx]; exact hGrk⟩
  have hGstar_sub : Gstar ⊆ F := Finset.filter_subset _ _
  have hrk_le : ∀ S : Finset (Fin n), S ⊆ Gstar → matroidRank V (G ∪ S) = 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hGrk
    | insert a S ha ih =>
      intro hsub
      have ha_mem : a ∈ Gstar := hsub (Finset.mem_insert_self a S)
      have ha_rk : matroidRank V (insert a G) = 2 := (Finset.mem_filter.mp ha_mem).2
      have hS_rk : matroidRank V (G ∪ S) = 2 := ih (Finset.Subset.trans (Finset.subset_insert a S) hsub)
      have hsm := submodular_subspace_rank V (insert a G) (G ∪ S)
      have hunion : insert a G ∪ (G ∪ S) = G ∪ insert a S := by ext x; simp
      have hinter : G ⊆ insert a G ∩ (G ∪ S) :=
        Finset.subset_inter (Finset.subset_insert a G) Finset.subset_union_left
      have hge1 : 2 ≤ matroidRank V (insert a G ∩ (G ∪ S)) := hGrk ▸ matroidRank_mono V hinter
      have hge2 : 2 ≤ matroidRank V (G ∪ insert a S) :=
        hGrk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hS_rk] at hsm; omega
  have hGstar_rk : matroidRank V Gstar = 2 := by
    have h := hrk_le Gstar Finset.Subset.rfl
    rwa [Finset.union_eq_right.mpr hG_sub] at h
  refine ⟨Gstar, hG_sub, hGstar_sub, hGstar_rk, fun x hxF hx_rk => Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
  have h1 : 2 ≤ matroidRank V (insert x G) := hGrk ▸ matroidRank_mono V (Finset.subset_insert x G)
  have h2 : matroidRank V (insert x G) ≤ 2 := hx_rk ▸ matroidRank_mono V (Finset.insert_subset_insert x hG_sub)
  omega

/-- Highest `wfFloor` available at coloop count `s` from a list of `tailGe` cuts `(s_cut, w_cut)`. -/
def tailGeListWfFloor (geList : List (ℕ × ℚ)) (s : ℕ) : ℚ :=
  geList.foldl (fun acc p => if s ≤ p.1 then max acc p.2 else acc) 0

/-- Pure-rational check that `entries` covers every skipped rank-2 flat size `kG ∈ [max 2 skipMinK, n - j]`
for `(j, s)` via `checkRppN2CellQ`, with shifted-leverage off-radius squared `≤ rT3wSq`. -/
def checkRppN2Rank2CoverQ (n j s : ℕ) (W_lo W_hi rT3wSq : ℚ) (geList : List (ℕ × ℚ))
    (skipMinK : ℕ) (entries : List RppN2Rank2Entry) : Bool :=
  if skipMinK > n then true
  else if !(2 ≤ j - s) then false
  else if skipMinK > n - j then true
  else
    let kLo := max 2 skipMinK
    let kHi := n - j
    (List.range (kHi + 1 - kLo)).all fun off =>
      let kG := kLo + off
      match entries.find? (fun e => e.kG == kG) with
      | none => false
      | some ent =>
        let loA := max (1 / 2) (W_lo - ((n - kG : ℕ) : ℚ) / 2)
        let hiA := min ((kG : ℚ) / 2) W_hi
        let loB := max (tailGeListWfFloor geList (n - kG)) (W_lo - ((n - kG : ℕ) : ℚ) / 2)
        let hiB := min ((kG : ℚ) / 2) (W_hi - 1 / 2)
        checkRppN2CoverQ loA hiA ent.cellsA &&
        ent.cellsA.all (fun c =>
          checkRppN2CellQ n j s kG W_hi true c &&
          decide (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)) &&
        checkRppN2CoverQ loB hiB ent.cellsB &&
        ent.cellsB.all (fun c =>
          checkRppN2CellQ n j s kG W_hi false c &&
          decide (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq))

def checkRppN2Rank2FjQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) (entries : List RppN2Rank2Entry) : Bool :=
  entries.all fun ent =>
    (ent.cellsA ++ ent.cellsB).all fun c =>
      decide (Fj ≤ (if c.lam = 1 then liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs))

def checkRppN2Sjm1WfCellQ (n j : ℕ) (g r_rad W_hi : ℚ) (caseA : Bool) : RppN2WfCell → Bool
  | .iso wLo wHi lam => checkColoopLambdaTangCellSkipQ n j (j - 1) g r_rad W_hi (n + 1) caseA ⟨wLo, wHi, lam⟩
  | .aniso1 c => checkRppN2Sjm1Aniso1Q n j W_hi caseA c
  | .aniso2 c => checkRppN2Sjm1Aniso2Q n j W_hi caseA c

def checkRppN2Sjm2WfCellQ (n j s2Skip : ℕ) (g r_rad W_hi : ℚ) (caseA : Bool) : RppN2WfCell → Bool
  | .iso wLo wHi lam => checkColoopLambdaTangCellSkipQ n j (j - 2) g r_rad W_hi s2Skip caseA ⟨wLo, wHi, lam⟩
  | .aniso1 _ => false
  | .aniso2 c => checkRppN2Sjm2Aniso2SkipQ n j s2Skip W_hi caseA c

def checkRppN2WfCellFjQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) : RppN2WfCell → Bool
  | .iso _ _ _ => true
  | .aniso1 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso2 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)

/-- **Unified Wave N2 `R++` Table Entry (`QuarticRppN2Entry`):**
Supports `.ign` (existing `QuarticRppEntryIgnition`), `.aniso` (`s = j-1, j-2`), AND `.anisoFull`
(full Wave N2 general-`(s, kG)` rank-2 flat shift + submodular anisotropic `R++` for `2 ≤ j - s`,
plus `W_F`-partitioned `s = j-1, j-2`!). -/
inductive QuarticRppN2Entry where
  | ign (e : QuarticRppEntryIgnition)
  | aniso (j sMax : ℕ) (r_rad : ℚ)
      (coloopRows : List (List ColoopWfCell × List ColoopWfCell))
      (sjm2Cells : Option (List RppN2CellQ × List RppN2CellQ))
      (sjm1Cell : Option RppN2CellQ)
  | anisoFull (j sMax : ℕ) (r_rad r_t3w_sq : ℚ)
      (s0Skip : ℕ) (s0Rank2 : List RppN2Rank2Entry)
      (coloopRows : List ((List ColoopWfCell × List ColoopWfCell) × ℕ × List RppN2Rank2Entry))
      (sjm2Row : Option ((List RppN2WfCell × List RppN2WfCell) × ℕ × List RppN2Rank2Entry))
      (sjm1Row : Option (List RppN2WfCell × List RppN2WfCell))
  deriving DecidableEq, Repr

def QuarticRppN2Entry.j : QuarticRppN2Entry → ℕ
  | .ign e => e.j
  | .aniso j _ _ _ _ _ => j
  | .anisoFull j _ _ _ _ _ _ _ _ => j

def QuarticRppN2Entry.sMax : QuarticRppN2Entry → ℕ
  | .ign e => e.sMax
  | .aniso _ sMax _ _ _ _ => sMax
  | .anisoFull _ sMax _ _ _ _ _ _ _ => sMax

def QuarticRppN2Entry.r_rad : QuarticRppN2Entry → ℚ
  | .ign e => e.r_rad
  | .aniso _ _ r_rad _ _ _ => r_rad
  | .anisoFull _ _ r_rad _ _ _ _ _ _ => r_rad

def QuarticRppN2Entry.effT3wFj (Fj : ℚ) : QuarticRppN2Entry → ℚ
  | .ign _ => Fj
  | .aniso _ _ _ _ _ _ => Fj
  | .anisoFull _ _ _ r_t3w_sq _ _ _ _ _ => max Fj (4 * r_t3w_sq)

/-- Extract a single best `Option (ℕ × ℚ)` tail-Ge cut (highest `w_cut` with `s_cut ≥ sMax`, or head)
for `.ign` passthrough. -/
def tailGeListHead (geList : List (ℕ × ℚ)) : Option (ℕ × ℚ) :=
  geList.head?

/-- Helper: number of direct coloop-tangent rows `sDirectMax` for `.aniso`. -/
def sDirectMaxAniso (j sMax : ℕ) (sjm1Cell : Option RppN2CellQ)
    (sjm2Cells : Option (List RppN2CellQ × List RppN2CellQ)) : ℕ :=
  min sMax (match sjm1Cell, sjm2Cells with
    | some _, some _ => j - 3
    | some _, none => j - 2
    | none, _ => j - 1)

/-- Helper: number of direct coloop-tangent rows `sDirectMaxFull` for `.anisoFull` (decoupled `sjm2Row` / `sjm1Row`). -/
def sDirectMaxAnisoFull (j sMax : ℕ)
    (sjm2Row : Option ((List RppN2WfCell × List RppN2WfCell) × ℕ × List RppN2Rank2Entry))
    (sjm1Row : Option (List RppN2WfCell × List RppN2WfCell)) : ℕ :=
  min sMax (if sjm1Row.isSome && sjm2Row.isSome then j - 3
    else if sjm1Row.isSome then j - 2
    else if sjm2Row.isSome && sMax < j - 1 then j - 3
    else j - 1)

/-- Pure-rational validity check of `QuarticRppN2Entry` against `W ∈ [W_lo, W_hi]` and `tailGeList`. -/
def QuarticRppN2Entry.check (n : ℕ) (W_lo W_hi : ℚ) (geList : List (ℕ × ℚ)) :
    QuarticRppN2Entry → Bool
  | .ign e => e.check n W_lo W_hi (tailGeListHead geList)
  | .aniso j sMax r_rad coloopRows sjm2Cells sjm1Cell =>
    let g : ℚ := 1 / ((n : ℚ) + 1)
    let sDirectMax := sDirectMaxAniso j sMax sjm1Cell sjm2Cells
    decide (1 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ r_rad ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
      2 * r_rad ^ 2 ≤ (1 / 2 - g) ^ 2) &&
    checkRppS0TangQ n j g r_rad W_lo W_hi &&
    (List.range sDirectMax).all (fun idx =>
      let s := idx + 1
      let row := coloopRows.getD idx ([], [])
      let wfFloor := tailGeListWfFloor geList s
      checkColoopLambdaTangRowQ n j s g r_rad W_lo W_hi wfFloor row.1 row.2) &&
    (match sjm2Cells with
      | none => true
      | some (cellsA, cellsB) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          let s := j - 2
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN2CoverQ loA hiA cellsA &&
          cellsA.all (checkRppN2Sjm2CellQ n j W_hi true) &&
          checkRppN2CoverQ loB hiB cellsB &&
          cellsB.all (checkRppN2Sjm2CellQ n j W_hi false)
        else true) &&
    (match sjm1Cell with
      | none => true
      | some c1 =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then checkRppN2Sjm1Q n j W_lo W_hi c1 else true)
  | .anisoFull j sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row =>
    let g : ℚ := 1 / ((n : ℚ) + 1)
    let sDirectMax := sDirectMaxAnisoFull j sMax sjm2Row sjm1Row
    decide (1 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ r_rad ∧ 0 ≤ r_t3w_sq ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
      2 * r_rad ^ 2 ≤ (1 / 2 - g) ^ 2) &&
    checkRppS0TangSkipQ n j g r_rad W_lo W_hi s0Skip &&
    checkRppN2Rank2CoverQ n j 0 W_lo W_hi r_t3w_sq geList s0Skip s0Rank2 &&
    (List.range sDirectMax).all (fun idx =>
      let s := idx + 1
      let row := coloopRows.getD idx (([], []), n, [])
      let wfFloor := tailGeListWfFloor geList s
      checkColoopLambdaTangRowSkipQ n j s g r_rad W_lo W_hi wfFloor row.2.1 row.1.1 row.1.2 &&
      checkRppN2Rank2CoverQ n j s W_lo W_hi r_t3w_sq geList row.2.1 row.2.2) &&
    (match sjm2Row with
      | none => true
      | some ((cellsA, cellsB), s2Skip, s2Rank2) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          let s := j - 2
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN2WfCoverQ loA hiA cellsA &&
          cellsA.all (checkRppN2Sjm2WfCellQ n j s2Skip g r_rad W_hi true) &&
          checkRppN2WfCoverQ loB hiB cellsB &&
          cellsB.all (checkRppN2Sjm2WfCellQ n j s2Skip g r_rad W_hi false) &&
          checkRppN2Rank2CoverQ n j s W_lo W_hi r_t3w_sq geList s2Skip s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cellsA, cellsB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          let s := j - 1
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN2WfCoverQ loA hiA cellsA &&
          cellsA.all (checkRppN2Sjm1WfCellQ n j g r_rad W_hi true) &&
          checkRppN2WfCoverQ loB hiB cellsB &&
          cellsB.all (checkRppN2Sjm1WfCellQ n j g r_rad W_hi false)
        else true)

/-- Pure-rational check that `Fj` is strictly below the HKZ-3 lifted ceiling of `QuarticRppN2Entry`
using prior-stage prefix lower bounds `prevFs` (so `rpp_closure_qC` fires at `S_j < Fj`!). -/
def QuarticRppN2Entry.checkFjBound (Fj : ℚ) (prevFs : List ℚ) : QuarticRppN2Entry → Bool
  | .ign e => decide (0 ≤ Fj ∧ Fj ≤ 4 * e.r_rad ^ 2)
  | .aniso j sMax r_rad _ sjm2Cells sjm1Cell =>
    decide (0 ≤ Fj ∧ Fj ≤ 4 * r_rad ^ 2) &&
    (match sjm2Cells with
      | none => true
      | some (cA, cB) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          (cA ++ cB).all fun c =>
            decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)
        else true) &&
    (match sjm1Cell with
      | none => true
      | some c1 =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          decide (4 * c1.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso2Hkz3ExactQ j (4 * c1.r1 ^ 2) c1.alphaSq prevFs)
        else true)
  | .anisoFull j sMax r_rad _ _ s0Rank2 coloopRows sjm2Row sjm1Row =>
    decide (0 ≤ Fj ∧ Fj ≤ 4 * r_rad ^ 2) &&
    checkRppN2Rank2FjQ j Fj prevFs s0Rank2 &&
    coloopRows.all (fun row => checkRppN2Rank2FjQ j Fj prevFs row.2.2) &&
    (match sjm2Row with
      | none => true
      | some ((cA, cB), _, s2Rank2) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          (cA ++ cB).all (checkRppN2WfCellFjQ j Fj prevFs) &&
          checkRppN2Rank2FjQ j Fj prevFs s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cA, cB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          (cA ++ cB).all (checkRppN2WfCellFjQ j Fj prevFs)
        else true)

theorem QuarticRppN2Entry.r_rad_nonneg {n : ℕ} {W_lo W_hi : ℚ} {geList : List (ℕ × ℚ)}
    {e : QuarticRppN2Entry} (hchk : e.check n W_lo W_hi geList = true) :
    (0 : ℚ) ≤ e.r_rad := by
  cases e with
  | ign e0 => exact e0.r_rad_nonneg hchk
  | aniso j sMax r_rad coloopRows sjm2Cells sjm1Cell =>
    unfold QuarticRppN2Entry.check at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.2.2.1
  | anisoFull j sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Cells sjm1Cell =>
    unfold QuarticRppN2Entry.check at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.1.2.2.1

/-- `TailGeListValid`: every `(s_t, W_cut) ∈ geList` satisfies `tailGe n s_t u k₀ W_cut`. -/
def TailGeListValid {n : ℕ} (u : Fin n → ℝ) (k₀ : Fin n) (geList : List (ℕ × ℚ)) : Prop :=
  ∀ p ∈ geList, p.1 ≤ n ∧ (0 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2 ∧ tailGe n p.1 u k₀ (p.2 : ℝ)

theorem tailGeListHead_valid {n : ℕ} {u : Fin n → ℝ} {k₀ : Fin n} {geList : List (ℕ × ℚ)}
    (h : TailGeListValid u k₀ geList) : TailGeValid u k₀ (tailGeListHead geList) := by
  cases geList with
  | nil => trivial
  | cons p rest => exact h p List.mem_cons_self

theorem tailGeListWfFloor_le {n : ℕ} {u : Fin n → ℝ} {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) {geList : List (ℕ × ℚ)} (hge : TailGeListValid u k₀ geList) :
    ((tailGeListWfFloor geList (coloopSet V).card : ℚ) : ℝ) ≤
      ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
  unfold tailGeListWfFloor
  have hfold : ∀ (l : List (ℕ × ℚ)) (acc : ℚ),
      TailGeListValid u k₀ l →
      (acc : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
      ((l.foldl (fun a p => if (coloopSet V).card ≤ p.1 then max a p.2 else a) acc : ℚ) : ℝ) ≤
        ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hval hacc
      refine ih _ (fun q hq => hval q (List.mem_cons_of_mem p hq)) ?_
      dsimp only; split_ifs with hle
      · rw [Rat.cast_max]; refine max_le hacc ?_
        rcases hval p List.mem_cons_self with ⟨_, _, hw_half, ht⟩
        have hcard : n - p.1 ≤ (coloopSet V)ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
        exact tail_ge_of_tailGe hk₀ hw_half ht hcard
      · exact hacc
  exact hfold geList 0 hge (by simpa using Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))

/-- Helper: given a verified `checkRppN2Rank2CoverQ` + `checkRppN2Rank2FjQ` and a rank-2 subset
`G ⊆ (coloopSet V)ᶜ` with `skipMinK ≤ G.card`, closes `V` via `exists_rank2_flat_superset` and
`rpp_n2_rank2_closure_qC` with off-radius `≤ √(rT3wSq)`. -/
private theorem rpp_n2_rank2_cover_closure_qC {j s skipMinK : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hs_lt : s < j)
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
    (G : Finset (Fin n)) (hGF : G ⊆ (coloopSet V)ᶜ) (hG_rk : matroidRank V G = 2) (hG_skip : skipMinK ≤ G.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)} {entries : List RppN2Rank2Entry}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN2Rank2CoverQ n j s W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN2Rank2FjQ j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Gstar, hG_sub, hGstarF, hGstar_rk, hGstar_flat⟩ := exists_rank2_flat_superset hGF hG_rk
  have hGstar_ge2 : 2 ≤ Gstar.card := by
    have h1 := matroidRank_le_card V Gstar; omega
  have hGstar_ge_skip : skipMinK ≤ Gstar.card := hG_skip.trans (Finset.card_le_card hG_sub)
  have hGstar_le_n : Gstar.card ≤ n := (Finset.card_le_univ Gstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN2Rank2CoverQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs3 : 2 ≤ j - s := by
    by_contra h
    simp [h] at hcov
  have ht7 := subspace_proper_flat_card_le V hV_dim hS_eq.symm hs_lt.le hGstarF hGstar_rk (by omega : 2 < j - s + 1)
  have hGstar_le : Gstar.card ≤ n - j := by omega
  have hnot_gt : ¬ (skipMinK > n - j) := by omega
  simp only [hjs3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 2 skipMinK
  have hoff : Gstar.card - kLo < (n - j) + 1 - kLo := by omega
  have hent_chk := hcov (Gstar.card - kLo) hoff
  have hkG_eq : kLo + (Gstar.card - kLo) = Gstar.card := by omega
  rw [hkG_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kG == Gstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN2Rank2FjQ at hFj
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
    have hlift_cell : ∀ {C : Finset (Fin n)} {c : RppN2CellQ},
        (0 : ℚ) ≤ c.r2 →
        (c.lam = 0 ∨ 0 < c.wLo) →
        c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq →
        (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
          ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
            1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) →
        ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
          ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro C c hr2_nn hlam_c hle hnot qC hqC hqle
      have hh_nn : (0 : ℝ) ≤ if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by
        by_cases h0 : c.lam = 0
        · simp [h0]
        · simp only [h0, ite_false]
          have hwpos : 0 < c.wLo := hlam_c.resolve_left h0
          have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
          positivity
      have hr_le : (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) ≤
          Real.sqrt (rT3wSq : ℝ) := by
        have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) :=
          mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt hh_nn]
        have hR : ((c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) : ℚ) : ℝ) ≤ (rT3wSq : ℝ) :=
          Rat.cast_le.mpr hle
        split_ifs at hR ⊢ <;> (push_cast at hR; exact hR)
      exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg _)).trans hqle)
    by_cases hk0G : k₀ ∈ Gstar
    · have hWG_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWG_ge_half) (by push_cast; exact hWG_ge_W)
      have hhiA : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) hWG_le_W
      rcases exists_rppN2Cell_of_cover hcovA hloA hhiA with ⟨c, hc_mem, hc_lo, hc_hi⟩
      have ⟨hc_ok, hc_t3w⟩ := hallA c hc_mem
      have hc_Fj := hFj_ent c (List.mem_append_left ent.cellsB hc_mem)
      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_qC hjs3 hjn hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq
        Gstar hGstarF hGstar_rk hGstar_flat rfl (caseA := true) (fun _ => hk0G) (fun h => by cases h)
        hW_hi hc_lo hc_hi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hc_Fj)) hc_ok
      have hc_meta : (0 : ℚ) ≤ c.r2 ∧ (c.lam = 0 ∨ 0 < c.wLo) := by
        unfold checkRppN2CellQ at hc_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
        exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
      exact ⟨C, h1, h2, h3, h4, hlift_cell hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    · have hWG_ge_fl : ((tailGeListWfFloor geList (n - Gstar.card) : ℚ) : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        unfold tailGeListWfFloor
        have hfold : ∀ (l : List (ℕ × ℚ)) (acc : ℚ),
            TailGeListValid u k₀ l →
            (acc : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) →
            ((l.foldl (fun a p => if n - Gstar.card ≤ p.1 then max a p.2 else a) acc : ℚ) : ℝ) ≤
              ∑ i ∈ Gstar, rppWQuartic (u i) := by
          intro l
          induction l with
          | nil => intro acc _ hacc; exact hacc
          | cons p rest ih =>
            intro acc hval hacc
            refine ih _ (fun q hq => hval q (List.mem_cons_of_mem p hq)) ?_
            dsimp only; split_ifs with hle
            · rw [Rat.cast_max]; refine max_le hacc ?_
              have hp := hval p List.mem_cons_self
              have hcard_le : n - p.1 ≤ Gstar.card := by omega
              obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_le
              have hk0_notT : k₀ ∉ T := fun hk => hk0G (hT_sub hk)
              exact (hp.2.2.2 T hT_card hk0_notT).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ => rppWQuartic_nonneg (u i))
            · exact hacc
        exact hfold geList 0 hge (by simpa using Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))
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
      rcases exists_rppN2Cell_of_cover hcovB hloB hhiB with ⟨c, hc_mem, hc_lo, hc_hi⟩
      have ⟨hc_ok, hc_t3w⟩ := hallB c hc_mem
      have hc_Fj := hFj_ent c (List.mem_append_right ent.cellsA hc_mem)
      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_qC hjs3 hjn hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq
        Gstar hGstarF hGstar_rk hGstar_flat rfl (caseA := false) (fun h => by cases h) (fun _ => hk0G)
        hW_hi hc_lo hc_hi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hc_Fj)) hc_ok
      have hc_meta : (0 : ℚ) ≤ c.r2 ∧ (c.lam = 0 ∨ 0 < c.wLo) := by
        unfold checkRppN2CellQ at hc_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
        exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
      exact ⟨C, h1, h2, h3, h4, hlift_cell hc_meta.1 hc_meta.2 hc_t3w hnot⟩

set_option maxHeartbeats 800000 in
/-- **Unified `qC`-aware Soundness of `QuarticRppN2Entry` (`QuarticRppN2Entry.rpp_closure_qC`):**
Dispatches `.ign` directly to `QuarticRppEntryIgnition.rpp_closure_qC`, `.aniso` to exact
coloop-tangent + `s = j - 2, j - 1`, and `.anisoFull` to general-`(s, kG)` rank-2 flat shift +
submodular anisotropic `R++` (`3 ≤ j - s`)! -/
theorem QuarticRppN2Entry.rpp_closure_qC {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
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
    {e : QuarticRppN2Entry} (hj_eq : e.j = j)
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ e.sMax)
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
    (hchk : e.check n W_lo W_hi geList = true)
    (hFj_ok : e.checkFjBound Fj prevFs = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((e.effT3wFj Fj : ℝ) / 4) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  have hFj_le_eff : (Fj : ℝ) ≤ (e.effT3wFj Fj : ℝ) := by
    cases e <;> simp [QuarticRppN2Entry.effT3wFj]
  have hR_le_sqrtFj : R ≤ Real.sqrt ((e.effT3wFj Fj : ℝ) / 4) := by
    rw [← Real.sqrt_sq hR0]; exact Real.sqrt_le_sqrt (hR_sq.trans (by linarith))
  have hlift_t3w : ∀ {C : Finset (Fin n)} {r0 : ℝ}, r0 ≤ Real.sqrt ((e.effT3wFj Fj : ℝ) / 4) →
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * r0 ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) →
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((e.effT3wFj Fj : ℝ) / 4) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
    intro C r0 hr0 hnot qC hqC hle
    exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr0 (Real.sqrt_nonneg _)).trans hle)
  cases e with
  | ign e0 =>
    simp only [QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
    have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hchk
    have hRR : R ≤ (e0.r_rad : ℝ) := by
      have h4r : (Fj : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
      have hsq : R ^ 2 ≤ (e0.r_rad : ℝ) ^ 2 := hR_sq.trans h4r
      nlinarith [sq_nonneg (R - (e0.r_rad : ℝ))]
    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn hprev hv k₀ hmax B_int V hV_intSpan hV_dim hvV
      hj_eq hS_le hR0 hRR hW_lo hW_hi (tailGeListHead_valid hge) hround hchk
    exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_sqrtFj hnot⟩
  | aniso j0 sMax r_rad coloopRows sjm2Cells sjm1Cell =>
    simp only [QuarticRppN2Entry.j, QuarticRppN2Entry.sMax] at hj_eq hS_le
    subst hj_eq
    unfold QuarticRppN2Entry.check at hchk
    unfold QuarticRppN2Entry.checkFjBound at hFj_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hFj_ok
    rcases hchk with ⟨⟨⟨⟨⟨_, _, hr_rad_nn, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, hrows_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
    rcases hFj_ok with ⟨⟨⟨hFj_nn, hFj_4r⟩, hsjm2_Fj⟩, hsjm1_Fj⟩
    -- First check anisotropic `s = j - 1` branch if active!
    by_cases hbr1 : (coloopSet V).card = j0 - 1 ∧ 2 ≤ j0 ∧ j0 - 1 ≤ sMax ∧ sjm1Cell.isSome
    · rcases hbr1 with ⟨hSeq, hj2, hsle1, hsome1⟩
      cases sjm1Cell with
      | none => simp at hsome1
      | some c1 =>
        simp only [hj2, hsle1, and_self, ite_true, decide_eq_true_eq] at hsjm1_chk hsjm1_Fj
        have hS_lt1 : ∑ i : Fin j0, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            (liftAniso2Hkz3ExactQ j0 (4 * c1.r1 ^ 2) c1.alphaSq prevFs : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hsjm1_Fj.2)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm1_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hW_lo hW_hi
          hprevF hS_lt1 hsjm1_chk
        have hc1_le : (c1.r1 : ℝ) ≤ Real.sqrt ((Fj : ℝ) / 4) := by
          have hc1_nn : (0 : ℝ) ≤ (c1.r1 : ℝ) := by
            unfold checkRppN2Sjm1Q at hsjm1_chk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsjm1_chk
            exact_mod_cast hsjm1_chk.1.2.2.2.1
          rw [← Real.sqrt_sq hc1_nn]; refine Real.sqrt_le_sqrt ?_
          have h := Rat.cast_le (K := ℝ).mpr hsjm1_Fj.1; push_cast at h; linarith
        exact ⟨C, h1, h2, h3, h4, hlift_t3w hc1_le hnot⟩
    -- Next check anisotropic `s = j - 2` branch if active!
    · by_cases hbr2 : (coloopSet V).card = j0 - 2 ∧ 3 ≤ j0 ∧ j0 - 2 ≤ sMax ∧ sjm2Cells.isSome ∧ sjm1Cell.isSome
      · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2, _⟩
        cases sjm2Cells with
        | none => simp at hsome2
        | some p2 =>
          rcases p2 with ⟨cellsA, cellsB⟩
          simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsjm2_chk hsjm2_Fj
          rcases hsjm2_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
          set M_v : ℝ := (v k₀ : ℝ)
          let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
          have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
            ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) (Nat.cast_pos.mpr (hv.1 k₀)),
             (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax k)⟩
          have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv.1 k₀)).ne'
          have hwf_fl := tailGeListWfFloor_le hk₀ V hge
          rw [hSeq] at hwf_fl
          have hF_card : (coloopSet V)ᶜ.card = n - (j0 - 2) := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
          have hWF_ge_W : (W_lo : ℝ) - ((j0 - 2 : ℕ) : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            have hWS : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ ((j0 - 2 : ℕ) : ℝ) / 2 := by
              calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
                  ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = ((j0 - 2 : ℕ) : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
            have hsp : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) + ∑ i ∈ coloopSet V, rppWQuartic (u i) = totalWQuartic u :=
              Finset.sum_compl_add_sum (coloopSet V) _
            linarith
          have hWF_le_kF : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - (j0 - 2) : ℕ) : ℝ) / 2 := by
            calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
                ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = ((n - (j0 - 2) : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
          by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
          · have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j0 - 2))) (W_lo - ((j0 - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max]
              refine max_le (max_le ?_ hwf_fl) (by push_cast; exact hWF_ge_W)
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 2) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
              rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
            rcases exists_rppN2Cell_of_cover hcovA hloA hhiA with ⟨c2, hc2_mem, hc2_lo, hc2_hi⟩
            have hc2_Fj := hsjm2_Fj c2 (List.mem_append_left cellsB hc2_mem)
            have hc2_ok := hallA c2 hc2_mem
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm2_closure_qC hj3 hjn hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
              (caseA := true) (fun _ => hk0F) (fun h => by cases h) hW_hi hc2_lo hc2_hi hprevF
              (hS_lt.trans_le (Rat.cast_le.mpr hc2_Fj.2)) hc2_ok
            have hc2_le : (c2.r1 : ℝ) ≤ Real.sqrt ((Fj : ℝ) / 4) := by
              have hc2_nn : (0 : ℝ) ≤ (c2.r1 : ℝ) := by
                unfold checkRppN2Sjm2CellQ at hc2_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2_ok
                exact_mod_cast hc2_ok.1.1.2.2.2.2.2.1
              rw [← Real.sqrt_sq hc2_nn]; refine Real.sqrt_le_sqrt ?_
              have h := Rat.cast_le (K := ℝ).mpr hc2_Fj.1; push_cast at h; linarith
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hc2_le hnot⟩
          · have hloB : ((max (max 0 (tailGeListWfFloor geList (j0 - 2))) (W_lo - ((j0 - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
              exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 2) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            rcases exists_rppN2Cell_of_cover hcovB hloB hhiB with ⟨c2, hc2_mem, hc2_lo, hc2_hi⟩
            have hc2_Fj := hsjm2_Fj c2 (List.mem_append_right cellsA hc2_mem)
            have hc2_ok := hallB c2 hc2_mem
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm2_closure_qC hj3 hjn hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
              (caseA := false) (fun h => by cases h) (fun _ => hk0F) hW_hi hc2_lo hc2_hi hprevF
              (hS_lt.trans_le (Rat.cast_le.mpr hc2_Fj.2)) hc2_ok
            have hc2_le : (c2.r1 : ℝ) ≤ Real.sqrt ((Fj : ℝ) / 4) := by
              have hc2_nn : (0 : ℝ) ≤ (c2.r1 : ℝ) := by
                unfold checkRppN2Sjm2CellQ at hc2_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2_ok
                exact_mod_cast hc2_ok.1.1.2.2.2.2.2.1
              rw [← Real.sqrt_sq hc2_nn]; refine Real.sqrt_le_sqrt ?_
              have h := Rat.cast_le (K := ℝ).mpr hc2_Fj.1; push_cast at h; linarith
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hc2_le hnot⟩
      -- Otherwise: exact coloop-tangent branch (`s = 0` or `1 ≤ s ≤ sDirectMax`), identical to `QuarticRppEntryIgnition.rpp_closure_qC`!
      · set M_v : ℝ := (v k₀ : ℝ)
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
        have hRR : R ≤ (r_rad : ℝ) := by
          have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
          have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
          nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
        have hQ_col : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
          have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
          have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
          have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
            have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
            have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
        have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
        have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
          B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col hround (by
            intro hS_lt_j
            by_cases hS_emp : coloopSet V = ∅
            · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
              intro G _ hG2
              simp_rw [shiftedLeverage_zero]
              simpa [hg_cast, q, u, M_v] using
                checkRppS0TangQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
            · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
              have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j
              have hidx : (coloopSet V).card - 1 < sDirectMaxAniso j0 sMax sjm1Cell sjm2Cells := by
                unfold sDirectMaxAniso
                cases sjm1Cell <;> cases sjm2Cells <;> simp only [Option.isSome_some, Option.isSome_none, and_true] at hbr1 hbr2 ⊢ <;> omega
              have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
              have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
              rw [hs_eq] at hrow_chk
              set s := (coloopSet V).card
              set wfFloor : ℚ := tailGeListWfFloor geList s
              unfold checkColoopLambdaTangRowQ at hrow_chk
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_chk
              rcases hrow_chk with ⟨⟨⟨⟨⟨_, _, _, hg0, hg2, _, _, _⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
              have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
              have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin]
              have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
              have hW_eq_tot : wNormSq q u = totalWQuartic u := by
                unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
              have hWF_ge_floor : (wfFloor : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ :=
                hWF_eq ▸ tailGeListWfFloor_le hk₀ V hge
              have hWS_le : subsetWeight q u (coloopSet V) ≤ (s : ℝ) / 2 := by
                unfold subsetWeight coordWeight
                calc ∑ i ∈ coloopSet V, (u i) ^ 2 / q i
                    ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
                      simpa [rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                  _ = (s : ℝ) / 2 := by simp [s, div_eq_mul_inv]
              have hWF_ge_W : (W_lo : ℝ) - (s : ℝ) / 2 ≤ subsetWeight q u (coloopSet V)ᶜ := by
                have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
                rw [hW_eq_tot] at hsp; linarith [hW_lo]
              have hWF_le_kF : subsetWeight q u (coloopSet V)ᶜ ≤ ((n - s : ℕ) : ℝ) / 2 := by
                rw [hWF_eq]
                calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
                    ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                  _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
              have hWF_le_W : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) := by
                rw [hWF_eq]
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
              by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
              · have hWF_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                  rw [hWF_eq]; have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                  rw [hk₀, rppWQuartic_one] at h1; exact h1
                have hloA : ((max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                  rw [Rat.cast_max, Rat.cast_max]
                  refine max_le (max_le (by push_cast; exact hWF_ge_half) hWF_ge_floor) (by push_cast; exact hWF_ge_W)
                have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                  rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF) hWF_le_W
                rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                  (caseA := true) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                  (hallA cell hcell_mem)
                refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                · intro G hGF hG2; simp_rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2
              · have hk0S : k₀ ∈ coloopSet V := Finset.notMem_compl.mp hk0F
                have hWS_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V) := by
                  unfold subsetWeight coordWeight
                  have h1 := Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg (u i)) (hq i).le) hk0S
                  simpa [q, hk₀, speedWeightQuartic_one] using h1
                have hWF_le_WhiSub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
                  have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
                  rw [hW_eq_tot] at hsp; linarith [hW_hi]
                have hloB : ((max (max 0 wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                  rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                  exact max_le (max_le (subsetWeight_nonneg hq u _) hWF_ge_floor) (by push_cast; exact hWF_ge_W)
                have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                  rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_WhiSub)
                rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                  (caseA := false) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                  (hallB cell hcell_mem)
                refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                · intro G hGF hG2; simp_rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2)
        rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
        exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_sqrtFj hnot⟩
  | anisoFull j0 sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row =>
    simp only [QuarticRppN2Entry.j, QuarticRppN2Entry.sMax] at hj_eq hS_le
    subst hj_eq
    unfold QuarticRppN2Entry.check at hchk
    unfold QuarticRppN2Entry.checkFjBound at hFj_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hFj_ok
    rcases hchk with ⟨⟨⟨⟨⟨⟨_, _, hr_rad_nn, hrt3w_nn, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, hs0_r2⟩, hrows_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
    rcases hFj_ok with ⟨⟨⟨⟨⟨hFj_nn, hFj_4r⟩, hs0_Fj⟩, hrows_Fj⟩, hsjm2_Fj⟩, hsjm1_Fj⟩
    have hrt3w_le_eff : Real.sqrt (r_t3w_sq : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (4 * r_t3w_sq : ℚ) ≤ max Fj (4 * r_t3w_sq) := le_max_right _ _
      have h2 : (4 * (r_t3w_sq : ℝ)) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := by
        simp [Rat.cast_mul, Rat.cast_ofNat]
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
    -- 1. `s = j - 1` W_F-partitioned branch (`iso` | `aniso1` | `aniso2`)
    by_cases hbr1 : (coloopSet V).card = j0 - 1 ∧ 2 ≤ j0 ∧ j0 - 1 ≤ sMax ∧ sjm1Row.isSome
    · rcases hbr1 with ⟨hSeq, hj2, hsle1, hsome1⟩
      cases sjm1Row with
      | none => simp at hsome1
      | some p1 =>
        rcases p1 with ⟨cellsA, cellsB⟩
        simp only [hj2, hsle1, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm1_chk hsjm1_Fj
        rcases hsjm1_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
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
        have hF_card : (coloopSet V)ᶜ.card = n - (j0 - 1) := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
        have hWF_le_kF : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - (j0 - 1) : ℕ) : ℝ) / 2 := by
          calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
              ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = ((n - (j0 - 1) : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
        have hWF_ge_W : (W_lo : ℝ) - ((j0 - 1 : ℕ) : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          have hS_le_w : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ ((j0 - 1 : ℕ) : ℝ) / 2 := by
            calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
                ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = ((j0 - 1 : ℕ) : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
          have hsplit : ∑ i ∈ coloopSet V, rppWQuartic (u i) + ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) = totalWQuartic u :=
            Finset.sum_add_sum_compl (coloopSet V) (fun i => rppWQuartic (u i))
          linarith [hW_lo]
        have hwf_fl : ((tailGeListWfFloor geList (j0 - 1) : ℚ) : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [← hSeq]; exact tailGeListWfFloor_le hk₀ V hge
        have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
        have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
        have hS1 : 1 ≤ (coloopSet V).card := by omega
        have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
        have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
        have hW_eq_tot : wNormSq q u = totalWQuartic u := by
          unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
        have hdispatch1 : ∀ (caseA : Bool) (cell : RppN2WfCell),
            (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
            (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
            checkRppN2Sjm1WfCellQ n j0 (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
            checkRppN2WfCellFjQ j0 Fj prevFs cell = true →
            ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j0 ∧
              matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                  1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
          intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
          cases cell with
          | iso wLo wHi lam =>
            unfold checkRppN2Sjm1WfCellQ at hcell_ok
            have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
            have hg2 : 2 * (1 / ((n : ℚ) + 1)) ≤ 1 := by
              have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
              rw [mul_div_assoc', mul_one, div_le_one (by linarith)]; linarith
            have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j0) hjn
              (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
              (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN2WfCell.wLo] using hclo))
              (hWF_eq.symm ▸ (by simpa [RppN2WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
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
            unfold checkRppN2Sjm1WfCellQ at hcell_ok
            unfold checkRppN2WfCellFjQ at hcell_Fj
            simp only [decide_eq_true_eq] at hcell_Fj
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm1_aniso1_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
              hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
            have hc1_le : (c1.r1 : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
              have hc1_nn : (0 : ℝ) ≤ (c1.r1 : ℝ) := by
                unfold checkRppN2Sjm1Aniso1Q at hcell_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact_mod_cast hcell_ok.1.2.2.2.2.2.1
              rw [← Real.sqrt_sq hc1_nn]; refine Real.sqrt_le_sqrt ?_
              have h := Rat.cast_le (K := ℝ).mpr hcell_Fj.1; push_cast at h
              have h2' : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
              linarith
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hc1_le hnot⟩
          | aniso2 c1 =>
            unfold checkRppN2Sjm1WfCellQ at hcell_ok
            unfold checkRppN2WfCellFjQ at hcell_Fj
            simp only [decide_eq_true_eq] at hcell_Fj
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm1_aniso2_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
              hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
            have hc1_le : (c1.r1 : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
              have hc1_nn : (0 : ℝ) ≤ (c1.r1 : ℝ) := by
                unfold checkRppN2Sjm1Aniso2Q at hcell_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact_mod_cast hcell_ok.1.2.2.2.2.2.1
              rw [← Real.sqrt_sq hc1_nn]; refine Real.sqrt_le_sqrt ?_
              have h := Rat.cast_le (K := ℝ).mpr hcell_Fj.1; push_cast at h
              have h2' : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
              linarith
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hc1_le hnot⟩
        by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
        · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
            rw [hk₀, rppWQuartic_one] at h1; exact h1
          have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j0 - 1))) (W_lo - ((j0 - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            rw [Rat.cast_max, Rat.cast_max]
            refine max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
          have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 1) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
            rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
          rcases exists_rppN2WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
          exact hdispatch1 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
            (hallA cell hcell_mem) (hsjm1_Fj cell (List.mem_append_left cellsB hcell_mem))
        · have hloB : ((max (max 0 (tailGeListWfFloor geList (j0 - 1))) (W_lo - ((j0 - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
            rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
            exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
          have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 1) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
            rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
            have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
            rw [hk₀, rppWQuartic_one] at h1
            have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
              Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
            unfold totalWQuartic at hW_hi; push_cast; linarith
          rcases exists_rppN2WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
          exact hdispatch1 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
            (hallB cell hcell_mem) (hsjm1_Fj cell (List.mem_append_right cellsA hcell_mem))
    -- 2. `s = j - 2` W_F-partitioned branch + rank-2 cover (DECOUPLED from `sjm1Row`!)
    · by_cases hbr2 : (coloopSet V).card = j0 - 2 ∧ 3 ≤ j0 ∧ j0 - 2 ≤ sMax ∧ sjm2Row.isSome
      · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2⟩
        cases sjm2Row with
        | none => simp at hsome2
        | some p2 =>
          rcases p2 with ⟨⟨cellsA, cellsB⟩, s2Skip, s2Rank2⟩
          simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm2_chk hsjm2_Fj
          rcases hsjm2_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs2_r2⟩
          rcases hsjm2_Fj with ⟨hs2_wfFj, hs2_r2Fj⟩
          by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
          · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_cover_closure_qC hj1 hjn (by omega) hprev hv k₀ hmax
              z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              hSeq G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs2_r2 hs2_r2Fj
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
          · set M_v : ℝ := (v k₀ : ℝ)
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
            have hF_card : (coloopSet V)ᶜ.card = n - (j0 - 2) := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
            have hWF_le_kF : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - (j0 - 2) : ℕ) : ℝ) / 2 := by
              calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
                  ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = ((n - (j0 - 2) : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
            have hWF_ge_W : (W_lo : ℝ) - ((j0 - 2 : ℕ) : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              have hS_le_w : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ ((j0 - 2 : ℕ) : ℝ) / 2 := by
                calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
                    ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                  _ = ((j0 - 2 : ℕ) : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
              have hsplit : ∑ i ∈ coloopSet V, rppWQuartic (u i) + ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) = totalWQuartic u :=
                Finset.sum_add_sum_compl (coloopSet V) (fun i => rppWQuartic (u i))
              linarith [hW_lo]
            have hwf_fl : ((tailGeListWfFloor geList (j0 - 2) : ℚ) : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [← hSeq]; exact tailGeListWfFloor_le hk₀ V hge
            have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
            have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
            have hS1 : 1 ≤ (coloopSet V).card := by omega
            have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
            have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
            have hW_eq_tot : wNormSq q u = totalWQuartic u := by
              unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
            have hdispatch2 : ∀ (caseA : Bool) (cell : RppN2WfCell),
                (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
                (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
                checkRppN2Sjm2WfCellQ n j0 s2Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
                checkRppN2WfCellFjQ j0 Fj prevFs cell = true →
                ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j0 ∧
                  matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                    ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                      1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
              intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
              cases cell with
              | iso wLo wHi lam =>
                unfold checkRppN2Sjm2WfCellQ at hcell_ok
                have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
                have hg2 : 2 * (1 / ((n : ℚ) + 1)) ≤ 1 := by
                  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
                  rw [mul_div_assoc', mul_one, div_le_one (by linarith)]; linarith
                have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j0) hjn
                  (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                  (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN2WfCell.wLo] using hclo))
                  (hWF_eq.symm ▸ (by simpa [RppN2WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
                have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                  B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                    intro _
                    refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
                rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
                exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
              | aniso1 _ =>
                unfold checkRppN2Sjm2WfCellQ at hcell_ok; simp at hcell_ok
              | aniso2 c2 =>
                unfold checkRppN2Sjm2WfCellQ at hcell_ok
                unfold checkRppN2WfCellFjQ at hcell_Fj
                simp only [decide_eq_true_eq] at hcell_Fj
                obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm2_skip_closure_qC hj3 hjn hprev hv k₀ hmax z B_int V
                  hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hG_big
                  hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
                have hc2_le : (c2.r1 : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
                  have hc2_nn : (0 : ℝ) ≤ (c2.r1 : ℝ) := by
                    unfold checkRppN2Sjm2Aniso2SkipQ at hcell_ok
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                    exact_mod_cast hcell_ok.1.1.2.2.2.2.2.1
                  rw [← Real.sqrt_sq hc2_nn]; refine Real.sqrt_le_sqrt ?_
                  have h := Rat.cast_le (K := ℝ).mpr hcell_Fj.1; push_cast at h
                  have h2' : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
                  linarith
                exact ⟨C, h1, h2, h3, h4, hlift_t3w hc2_le hnot⟩
            by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
            · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                rw [hk₀, rppWQuartic_one] at h1; exact h1
              have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j0 - 2))) (W_lo - ((j0 - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max]
                refine max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 2) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
              rcases exists_rppN2WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch2 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
                (hallA cell hcell_mem) (hs2_wfFj cell (List.mem_append_left cellsB hcell_mem))
            · have hloB : ((max (max 0 (tailGeListWfFloor geList (j0 - 2))) (W_lo - ((j0 - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j0 - 2) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
                have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                rw [hk₀, rppWQuartic_one] at h1
                have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                  Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                unfold totalWQuartic at hW_hi; push_cast; linarith
              rcases exists_rppN2WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch2 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
                (hallB cell hcell_mem) (hs2_wfFj cell (List.mem_append_right cellsA hcell_mem))
      -- 3. `s = 0` or `1 ≤ s ≤ sDirectMax`: split on existence of large rank-2 flat `G ⊆ F`!
      · by_cases hS_lt_j_top : (coloopSet V).card < j0
        · by_cases hS_emp : coloopSet V = ∅
          · by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s0Skip ≤ G.card
            · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
              have hS_eq0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_cover_closure_qC hj1 hjn (by omega) hprev hv k₀ hmax
                z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
                hS_eq0 G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs0_r2 hs0_Fj
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
            · set M_v : ℝ := (v k₀ : ℝ)
              have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
              let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
              have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
                ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
                 (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
              let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
              have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
              have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
              have hRR : R ≤ (r_rad : ℝ) := by
                have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
                  have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
                have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
                nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
              have hQ_col : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
                have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                  have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
                have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
                have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
                  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
                  have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
                  linarith
                nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
              have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
              have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col hround (by
                  intro _
                  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                    fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
                  intro G hGF hG2
                  simp_rw [shiftedLeverage_zero]
                  have hns : ¬ (matroidRank V G = 2 ∧ s0Skip ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                  simpa [hg_cast, q, u, M_v] using
                    checkRppS0TangSkipQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_sqrtFj hnot⟩
          · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
            have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j_top
            have hidx : (coloopSet V).card - 1 < sDirectMaxAnisoFull j0 sMax sjm2Row sjm1Row := by
              unfold sDirectMaxAnisoFull
              cases sjm1Row <;> cases sjm2Row <;> simp only [Option.isSome_some, Option.isSome_none,
                Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
                Bool.false_eq_true, and_true, ite_true, ite_false] at hbr1 hbr2 ⊢
              · omega
              · by_cases hlt : sMax < j0 - 1
                · simp only [hlt, decide_true, ite_true]; omega
                · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; omega
              · omega
              · omega
            have ⟨hrow_chk, hrow_r2⟩ := hrows_chk ((coloopSet V).card - 1) hidx
            have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
            rw [hs_eq] at hrow_chk hrow_r2
            set s := (coloopSet V).card
            set row := coloopRows.getD (s - 1) (([], []), n, [])
            by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ row.2.1 ≤ G.card
            · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
              have hrow_Fj : checkRppN2Rank2FjQ j0 Fj prevFs row.2.2 = true := by
                by_cases hlt_len : s - 1 < coloopRows.length
                · have hmem : row ∈ coloopRows := by
                    dsimp [row]; rw [List.getD_eq_getElem _ _ hlt_len]; exact List.getElem_mem hlt_len
                  exact hrows_Fj row hmem
                · have hemp : row = (([], []), n, []) := by dsimp [row]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hlt_len)
                  rw [hemp]; rfl
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_cover_closure_qC hj1 hjn hS_lt_j_top hprev hv k₀ hmax
                z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
                rfl G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hrow_r2 hrow_Fj
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
            · set M_v : ℝ := (v k₀ : ℝ)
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
              have hRR : R ≤ (r_rad : ℝ) := by
                have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
                  have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
                have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
                nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
              have hQ_col : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
                have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                  have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
                have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
                have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
                  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
                  have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
                  linarith
                nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
              have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
              have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col hround (by
                  intro _
                  set wfFloor : ℚ := tailGeListWfFloor geList s
                  unfold checkColoopLambdaTangRowSkipQ at hrow_chk
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_chk
                  rcases hrow_chk with ⟨⟨⟨⟨⟨_, _, _, hg0, hg2, _, _, _⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
                  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
                  have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin]
                  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
                  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
                    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
                  have hWF_ge_floor : (wfFloor : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ :=
                    hWF_eq ▸ tailGeListWfFloor_le hk₀ V hge
                  have hWS_le : subsetWeight q u (coloopSet V) ≤ (s : ℝ) / 2 := by
                    unfold subsetWeight coordWeight
                    calc ∑ i ∈ coloopSet V, (u i) ^ 2 / q i
                        ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
                          simpa [rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                      _ = (s : ℝ) / 2 := by simp [s, div_eq_mul_inv]
                  have hWF_ge_W : (W_lo : ℝ) - (s : ℝ) / 2 ≤ subsetWeight q u (coloopSet V)ᶜ := by
                    have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
                    rw [hW_eq_tot] at hsp; linarith [hW_lo]
                  have hWF_le_kF : subsetWeight q u (coloopSet V)ᶜ ≤ ((n - s : ℕ) : ℝ) / 2 := by
                    rw [hWF_eq]
                    calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
                        ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                      _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
                  have hWF_le_W : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) := by
                    rw [hWF_eq]
                    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
                  by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
                  · have hWF_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                      rw [hWF_eq]; have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                      rw [hk₀, rppWQuartic_one] at h1; exact h1
                    have hloA : ((max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                      rw [Rat.cast_max, Rat.cast_max]
                      refine max_le (max_le (by push_cast; exact hWF_ge_half) hWF_ge_floor) (by push_cast; exact hWF_ge_W)
                    have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                      rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF) hWF_le_W
                    rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                    have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j_top hjn
                      (caseA := true) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                      (hallA cell hcell_mem)
                    refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ row.2.1 ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns
                  · have hk0S : k₀ ∈ coloopSet V := Finset.notMem_compl.mp hk0F
                    have hWS_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V) := by
                      unfold subsetWeight coordWeight
                      have h1 := Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg (u i)) (hq i).le) hk0S
                      simpa [q, hk₀, speedWeightQuartic_one] using h1
                    have hWF_le_WhiSub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
                      have hsp := wNormSq_eq_subsetWeight_add_compl q u (coloopSet V)
                      rw [hW_eq_tot] at hsp; linarith [hW_hi]
                    have hloB : ((max (max 0 wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
                      rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                      exact max_le (max_le (subsetWeight_nonneg hq u _) hWF_ge_floor) (by push_cast; exact hWF_ge_W)
                    have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                      rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_WhiSub)
                    rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                    have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j_top hjn
                      (caseA := false) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                      (hallB cell hcell_mem)
                    refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                    · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                    · intro G hGF hG2; simp_rw [hlev_scale]
                      have hns : ¬ (matroidRank V G = 2 ∧ row.2.1 ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_sqrtFj hnot⟩
        · set M_v : ℝ := (v k₀ : ℝ)
          have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
          let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
          have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
            ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
             (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
          let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
          have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
          have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
          have hRR : R ≤ (r_rad : ℝ) := by
            have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
              have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
            have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
            nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
          have hQ_col : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
            have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
            have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
            have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
              have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
              have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
          have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col hround (fun hlt => (hS_lt_j_top hlt).elim)
          rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_sqrtFj hnot⟩

end Rank2FlatShift

/-! ## §4  Wave N1c Stage-2 Tail Closure (`ideas/RESEARCH_n1c_k20_21_close.md §3.2`) -/

section Stage2Tail

variable {n : ℕ}

/-! ### §4.1  Theorem S2-A: `TailGe` Heavy-Class Cut (`stage2_tailGe_classWeight_closed`) -/

/-- Pure-rational checker for Theorem S2-A (`rho_hi * W_hi < W_cut` with `n - s_t ≤ k`). -/
def checkStage2TailGeClassCutQ (n k s_t : ℕ) (W_hi W_cut rho_hi : ℚ) : Bool :=
  decide (1 ≤ s_t ∧ s_t ≤ n ∧ n - s_t ≤ k ∧ 0 < W_hi ∧ 0 ≤ W_cut ∧ W_cut ≤ 1 / 2 ∧
    rho_hi * W_hi < W_cut)

/-- **Theorem S2-A (`stage2_tailGe_classWeight_closed`):**
Reusing `QuarticIgnitionBridge.tail_ge_of_tailGe`: if `tailGe n s_t u k₀ W_cut`, `n - s_t ≤ C.card`,
`totalWQuartic u ≤ W_hi`, `classWeightShareQuartic u C ≤ rho_hi`, and `rho_hi * W_hi < W_cut`,
then `False`! -/
theorem stage2_tailGe_classWeight_closed {k s_t : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {W_hi W_cut rho_hi : ℚ}
    (htail : tailGe n s_t u k₀ (W_cut : ℝ))
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ))
    (hchk : checkStage2TailGeClassCutQ n k s_t W_hi W_cut rho_hi = true) :
    False := by
  unfold checkStage2TailGeClassCutQ at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, hsn, hnk, hWhi_pos, _, hWcut_half, hltQ⟩
  have hWcut_halfR : (W_cut : ℝ) ≤ 1 / 2 := by
    have h := Rat.cast_le (K := ℝ).mpr hWcut_half; push_cast at h; exact h
  have hge := tail_ge_of_tailGe hk₀ hWcut_halfR htail (F := C) (by omega)
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hsum_eq : ∑ i ∈ C, rppWQuartic (u i) = classWeightShareQuartic u C * totalWQuartic u := by
    unfold classWeightShareQuartic; exact (div_mul_cancel₀ _ hW_pos.ne').symm
  have hρ_nn : 0 ≤ classWeightShareQuartic u C :=
    div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le
  have hprod_le : ∑ i ∈ C, rppWQuartic (u i) ≤ (rho_hi : ℝ) * (W_hi : ℝ) := by
    rw [hsum_eq]
    exact mul_le_mul hρ_le hW_hi hW_pos.le (hρ_nn.trans hρ_le)
  have hltR : (rho_hi : ℝ) * (W_hi : ℝ) < (W_cut : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hltQ; push_cast at h; exact h
  linarith

/-- Theorem S2-A `Dmax` checker at arbitrary `etaSq`. -/
def checkStage2TailGeDmaxEtaQ (n k j M dMax s_t : ℕ) (W_hi W_cut Fj etaSq : ℚ) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := (dMax : ℚ) ^ 2 * th2
  decide (0 < M ∧ 0 ≤ th2) &&
  checkStage2TailGeClassCutQ n k s_t W_hi W_cut rho_hi

/-- Theorem S2-A `PDD` checker at arbitrary `etaSq` (reuses `Stage2RhoT3wPddRow` & `checkPddLogCertQ`!). -/
def checkStage2TailGePddRowEtaQ (n k j M N_Q : ℕ) (facs : List (ℕ × ℕ)) (s_t : ℕ)
    (W_hi W_cut Fj etaSq B0 : ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2TailGeDmaxEtaQ n k j M (row.Gp - 1) s_t W_hi W_cut Fj etaSq

theorem stage2_tailGe_dmax_eta_closed {k j M dMax s_t : ℕ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi W_cut Fj etaSq : ℚ}
    (htail : tailGe n s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dMax)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hchk : checkStage2TailGeDmaxEtaQ n k j M dMax s_t W_hi W_cut Fj etaSq = true) :
    False := by
  unfold checkStage2TailGeDmaxEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hth_nn⟩, hcut⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  have hρ_le : classWeightShareQuartic u C ≤ (((dMax : ℚ) ^ 2 * th2QuarticW M j W_hi Fj etaSq : ℚ) : ℝ) := by
    push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2) (by exact_mod_cast hth_nn))
  exact stage2_tailGe_classWeight_closed hu hk₀ htail hW_hi C hk_eq hρ_le hcut

theorem stage2_tailGe_pdd_eta_closed {k j M D N_Q s_t : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdiv : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi W_cut Fj etaSq B0 : ℚ} {row : Stage2RhoT3wPddRow}
    (htail : tailGe n s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2TailGePddRowEtaQ n k j M N_Q facs s_t W_hi W_cut Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2TailGePddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdiv C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_tailGe_dmax_eta_closed hv k₀ hmax C hk_eq htail hW_hi (by omega) hshare hdmax_ok

/-! ### §4.2  Theorem S2-B: `TailLe` 4-Block Lagrange Stage-2 Closure (`stage2_lagrange_tailLe_closed`) -/

/-- Pure-rational 4-block (`A, B_blk, D, E` with `μ_A = max(μ_C, μ_T)`) Stage-2 `TailLe` Lagrange
certificate, reusing existing 1-parameter `LagrangeMinCert`, `LagrangeMoutCert`, `ExpEndpointCert`! -/
structure Stage2LagrangeTailLeCert where
  s_t : ℕ
  W_cut : ℚ
  minC : LagrangeMinCert
  moutC : LagrangeMoutCert
  minT : LagrangeMinCert
  moutT : LagrangeMoutCert
  minE : LagrangeMinCert
  moutE : LagrangeMoutCert
  endCert : ExpEndpointCert
  isSharp : Bool
  deriving DecidableEq, Repr

/-- Pure-rational checker for `Stage2LagrangeTailLeCert` across ALL feasible 4-block sizes
`nA = |C ∩ T|` and subset-intersections `(r₁, r₂, r₃)` with `r₁ + r₂ + r₃ = r`! -/
def checkStage2LagrangeTailLeCertQ (n k r : ℕ) (W_lo W_hi rho_hi bound : ℚ)
    (cert : Stage2LagrangeTailLeCert) : Bool :=
  let tSize := n - cert.s_t
  let muC := cert.minC.mu
  let muT := cert.minT.mu
  let muE := cert.minE.mu
  let alphaW := muC * rho_hi + muE
  let betaC := (if cert.isSharp then muE * (1 / 2) else 0) - muT * cert.W_cut
  let nALo := if k + tSize ≤ n then 0 else k + tSize - n
  let nAHi := min k tSize
  decide (1 ≤ cert.s_t ∧ cert.s_t ≤ n ∧ k ≤ n ∧ r ≤ n ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
    0 ≤ cert.W_cut ∧
    cert.minC.mu = cert.moutC.mu ∧ cert.minT.mu = cert.moutT.mu ∧ cert.minE.mu = cert.moutE.mu ∧
    (!cert.isSharp ∨ rho_hi < 1 / (2 * W_hi))) &&
  checkLagrangeMinCert cert.minC && checkLagrangeMoutCert n cert.moutC &&
  checkLagrangeMinCert cert.minT && checkLagrangeMoutCert n cert.moutT &&
  checkLagrangeMinCert cert.minE && checkLagrangeMoutCert n cert.moutE &&
  checkExpDivPowQ cert.endCert.kLo n (alphaW * W_lo - betaC) W_lo cert.endCert.bound &&
  checkExpDivPowQ cert.endCert.kHi n (alphaW * W_hi - betaC) W_hi cert.endCert.bound &&
  (List.range (nAHi - nALo + 1)).all (fun offA =>
    let nA := nALo + offA
    let n1 := if muT ≤ muC then k else k - nA
    let n2 := if muT ≤ muC then tSize - nA else tSize
    let n3 := n - n1 - n2
    (List.range (min r n1 + 1)).all fun r1 =>
      (List.range (min (r - r1) n2 + 1)).all fun r2 =>
        let r3 := r - r1 - r2
        if n3 < r3 then true
        else
          let p12 := cert.endCert.bound *
            cert.minC.bound ^ r1 * cert.moutC.bound ^ (n1 - r1) *
            cert.minT.bound ^ r2 * cert.moutT.bound ^ (n2 - r2)
          if cert.isSharp then
            let bIn := if 1 ≤ r3 then p12 * cert.minE.bound ^ (r3 - 1) * cert.moutE.bound ^ (n3 - r3) else 0
            let bOut := if r3 + 1 ≤ n3 then (1 / 2 : ℚ) ^ n * p12 * cert.minE.bound ^ r3 * cert.moutE.bound ^ (n3 - 1 - r3) else 0
            decide (max bIn bOut ≤ bound)
          else
            decide (p12 * cert.minE.bound ^ r3 * cert.moutE.bound ^ (n3 - r3) ≤ bound))

set_option maxHeartbeats 400000 in
/-- **Theorem S2-B (`stage2_lagrange_tailLe_closed`):**
Exact 4-block (`A = C ∩ T, B_blk = C \ T, D = T \ C, E = (C ∪ T)ᶜ` with `μ_A = max(μ_C, μ_T)`)
Stage-2 Lagrange product bound under `tailLe n s_t u k₀ W_cut`:
`(∏ j ∈ J, q j)^n * (∏ i, u_i^2) / ((∏ i, q i)^n * W^n) ≤ bound`! -/
theorem stage2_lagrange_tailLe_closed {k r : ℕ}
    {W_lo W_hi rho_hi bound : ℚ} {cert : Stage2LagrangeTailLeCert}
    (hchk : checkStage2LagrangeTailLeCertQ n k r W_lo W_hi rho_hi bound cert = true)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (htail : tailLe n cert.s_t u k₀ (cert.W_cut : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  intro q W
  unfold checkStage2LagrangeTailLeCertQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hsn, hkn, hrn, hWlo_pos, hWlo_hi, hWcut_nn,
    hmuC_eq, hmuT_eq, hmuE_eq, hsharpCond⟩, hMinC_ok⟩, hMoutC_ok⟩, hMinT_ok⟩, hMoutT_ok⟩,
    hMinE_ok⟩, hMoutE_ok⟩, hEndLo⟩, hEndHi⟩, hall_tuples⟩
  rcases htail with ⟨T, hT_card, hk0_notT, hT_sum⟩
  -- Unpack `LagrangeMinCert` / `LagrangeMoutCert` bounds and nonnegativity
  have hμC0 : (0 : ℝ) ≤ (cert.minC.mu : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; exact_mod_cast (decide_eq_true_eq.mp hMinC_ok).1
  have hμT0 : (0 : ℝ) ≤ (cert.minT.mu : ℝ) := by
    unfold checkLagrangeMinCert at hMinT_ok; exact_mod_cast (decide_eq_true_eq.mp hMinT_ok).1
  have hμE0 : (0 : ℝ) ≤ (cert.minE.mu : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; exact_mod_cast (decide_eq_true_eq.mp hMinE_ok).1
  have hMinC_nn : (0 : ℝ) ≤ (cert.minC.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; exact_mod_cast (decide_eq_true_eq.mp hMinC_ok).2.2.1.le
  have hMoutC_nn : (0 : ℝ) ≤ (cert.moutC.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutC_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutC_ok).2.2.2.1.le
  have hMinT_nn : (0 : ℝ) ≤ (cert.minT.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinT_ok; exact_mod_cast (decide_eq_true_eq.mp hMinT_ok).2.2.1.le
  have hMoutT_nn : (0 : ℝ) ≤ (cert.moutT.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutT_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutT_ok).2.2.2.1.le
  have hMinE_nn : (0 : ℝ) ≤ (cert.minE.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; exact_mod_cast (decide_eq_true_eq.mp hMinE_ok).2.2.1.le
  have hMoutE_nn : (0 : ℝ) ≤ (cert.moutE.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutE_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutE_ok).2.2.2.1.le
  have hMinC : ∀ i : Fin n, (u i) ^ 2 * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minC.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinC_ok (hu i).1 (hu i).2
  have hMoutC : ∀ i : Fin n, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutC.bound : ℝ) :=
    fun i => by rw [hmuC_eq]; exact lagrangeMout_le_of_cert hMoutC_ok (hu i).1 (hu i).2
  have hMinT : ∀ i : Fin n, (u i) ^ 2 * Real.exp (-(cert.minT.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minT.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinT_ok (hu i).1 (hu i).2
  have hMoutT : ∀ i : Fin n, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minT.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutT.bound : ℝ) :=
    fun i => by rw [hmuT_eq]; exact lagrangeMout_le_of_cert hMoutT_ok (hu i).1 (hu i).2
  have hMinE : ∀ i : Fin n, (u i) ^ 2 * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minE.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinE_ok (hu i).1 (hu i).2
  have hMoutE : ∀ i : Fin n, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutE.bound : ℝ) :=
    fun i => by rw [hmuE_eq]; exact lagrangeMout_le_of_cert hMoutE_ok (hu i).1 (hu i).2
  -- Define the 3 pairwise disjoint effective blocks `(X₁, X₂, X₃)` covering `Finset.univ`:
  -- If `muT ≤ muC`: `X₁ = C`, `X₂ = T \ C`, `X₃ = (C ∪ T)ᶜ`
  -- Else: `X₁ = C \ T`, `X₂ = T`, `X₃ = (C ∪ T)ᶜ`
  let X₁ : Finset (Fin n) := if cert.minT.mu ≤ cert.minC.mu then C else C \ T
  let X₂ : Finset (Fin n) := if cert.minT.mu ≤ cert.minC.mu then T \ C else T
  let X₃ : Finset (Fin n) := (C ∪ T)ᶜ
  have hdisj12 : Disjoint X₁ X₂ := by
    dsimp only [X₁, X₂]; split_ifs
    · exact Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    · exact Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
  have hdisj13 : Disjoint X₁ X₃ := Finset.disjoint_left.mpr fun i h1 h3 => by
    have h1C : i ∈ C := by
      dsimp only [X₁] at h1; split_ifs at h1
      · exact h1
      · exact (Finset.mem_sdiff.mp h1).1
    exact (Finset.mem_compl.mp h3) (Finset.mem_union_left T h1C)
  have hdisj23 : Disjoint X₂ X₃ := Finset.disjoint_left.mpr fun i h2 h3 => by
    have h2T : i ∈ T := by
      dsimp only [X₂] at h2; split_ifs at h2
      · exact (Finset.mem_sdiff.mp h2).1
      · exact h2
    exact (Finset.mem_compl.mp h3) (Finset.mem_union_right C h2T)
  have hunion12 : X₁ ∪ X₂ = C ∪ T := by
    dsimp only [X₁, X₂]; split_ifs
    · exact Finset.union_sdiff_self_eq_union
    · exact Finset.sdiff_union_self_eq_union
  have hunion_all : (X₁ ∪ X₂) ∪ X₃ = Finset.univ := by rw [hunion12, Finset.union_compl]
  -- Cardinalities match `(n1, n2, n3)` at `nA = (C ∩ T).card`
  set nA := (C ∩ T).card
  have hnA_lo : (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n) ≤ nA := by
    have hie := Finset.card_union_add_card_inter C T
    have hu_le : (C ∪ T).card ≤ n := by have := Finset.card_le_univ (C ∪ T); simpa using this
    split_ifs <;> omega
  have hnA_hi : nA ≤ min k (n - cert.s_t) := by
    have h1 : nA ≤ C.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : nA ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hX₁_card : X₁.card = if cert.minT.mu ≤ cert.minC.mu then k else k - nA := by
    dsimp only [X₁]; split_ifs
    · exact hk_eq
    · have h1 := Finset.card_sdiff_add_card_inter C T; omega
  have hX₂_card : X₂.card = if cert.minT.mu ≤ cert.minC.mu then (n - cert.s_t) - nA else n - cert.s_t := by
    dsimp only [X₂]; split_ifs
    · have h1 := Finset.card_sdiff_add_card_inter T C
      rw [Finset.inter_comm] at h1; omega
    · exact hT_card
  have hX₃_card : X₃.card = n - X₁.card - X₂.card := by
    have h1 : (X₁ ∪ X₂).card + X₃.card = n := by
      have := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)
      rw [hunion_all, Finset.card_univ, Fintype.card_fin] at this; linarith
    have h2 : (X₁ ∪ X₂).card = X₁.card + X₂.card := Finset.card_union_of_disjoint hdisj12
    omega
  -- Subset intersections `(r1, r2, r3)`
  set r1 := (J ∩ X₁).card
  set r2 := (J ∩ X₂).card
  set r3 := (J ∩ X₃).card
  have hr_sum : r1 + r2 + r3 = r := by
    have hJ_split : (J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃) = J := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter]
      have hmem : i ∈ (X₁ ∪ X₂) ∪ X₃ := hunion_all ▸ Finset.mem_univ i
      simp only [Finset.mem_union] at hmem; tauto
    have hd1 : Disjoint (J ∩ X₁) (J ∩ X₂) := Finset.disjoint_left.mpr fun i h1 h2 =>
      Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd2 : Disjoint ((J ∩ X₁) ∪ (J ∩ X₂)) (J ∩ X₃) := Finset.disjoint_left.mpr fun i h12 h3 => by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.disjoint_left.mp hdisj13 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h3).2
      · exact Finset.disjoint_left.mp hdisj23 (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h3).2
    have hc := Finset.card_union_of_disjoint hd2
    rw [hJ_split, Finset.card_union_of_disjoint hd1, hr_eq] at hc; omega
  have hr1_le : r1 ≤ min r X₁.card := le_min (by omega) (Finset.card_le_card Finset.inter_subset_right)
  have hr2_le : r2 ≤ min (r - r1) X₂.card := le_min (by omega) (Finset.card_le_card Finset.inter_subset_right)
  have hr3_le : r3 ≤ X₃.card := Finset.card_le_card Finset.inter_subset_right
  -- Per-block product helper: for ANY block `B` with multiplier `μ` and bounds `(bMin, bMout)`
  have hblock_prod : ∀ (B : Finset (Fin n)) (μ bMin bMout : ℝ), 0 ≤ bMin → 0 ≤ bMout →
      (∀ i ∈ B, (u i) ^ 2 * Real.exp (-μ * rppWQuartic (u i)) ≤ bMin) →
      (∀ i ∈ B, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-μ * rppWQuartic (u i)) ≤ bMout) →
      (∏ i ∈ B, (if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) *
          Real.exp (-μ * rppWQuartic (u i))) ≤
        bMin ^ (J ∩ B).card * bMout ^ (B.card - (J ∩ B).card) := by
    intro B μ bMin bMout hMin_nn hMout_nn hMin hMout
    have hsplit : (J ∩ B) ∪ (B \ J) = B := by ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (J ∩ B) (B \ J) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hsdiff_card : (B \ J).card = B.card - (J ∩ B).card := by
      have h1 := Finset.card_sdiff_add_card_inter B J
      rw [Finset.inter_comm] at h1; omega
    have hterm_nn : ∀ i : Fin n, 0 ≤ (if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) *
        Real.exp (-μ * rppWQuartic (u i)) := fun i =>
      mul_nonneg (by split_ifs; exact sq_nonneg _; exact div_nonneg (sq_nonneg _) (pow_nonneg (speedWeightQuartic_pos (u i)).le _))
        (Real.exp_pos _).le
    conv_lhs => rw [← hsplit]
    rw [Finset.prod_union hdisj]
    have h1 : ∏ i ∈ J ∩ B, (if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) * Real.exp (-μ * rppWQuartic (u i)) ≤
        bMin ^ (J ∩ B).card := by
      calc _ ≤ ∏ _i ∈ J ∩ B, bMin := prod_le_prod_nonneg (J ∩ B) (fun i _ => hterm_nn i)
            (fun i hi => by simp only [(Finset.mem_inter.mp hi).1, ↓reduceIte]; exact hMin i (Finset.mem_inter.mp hi).2)
        _ = bMin ^ (J ∩ B).card := by simp
    have h2 : ∏ i ∈ B \ J, (if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) * Real.exp (-μ * rppWQuartic (u i)) ≤
        bMout ^ (B.card - (J ∩ B).card) := by
      calc _ ≤ ∏ _i ∈ B \ J, bMout := prod_le_prod_nonneg (B \ J) (fun i _ => hterm_nn i)
            (fun i hi => by simp only [(Finset.mem_sdiff.mp hi).2, ↓reduceIte]; exact hMout i (Finset.mem_sdiff.mp hi).1)
        _ = bMout ^ (B \ J).card := by simp
        _ = bMout ^ (B.card - (J ∩ B).card) := by rw [hsdiff_card]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hterm_nn i) (pow_nonneg hMin_nn _)
  -- Rewrite LHS as `∏_{i : Fin n} (if i ∈ J then u_i^2 else u_i^2 / q_i^n) / W^n`
  have hW_pos : 0 < W := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hlhs_eq : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      (∏ i : Fin n, if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) / W ^ n := by
    have hsplit_q : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    have h1 : (∏ i ∈ J, if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) = ∏ i ∈ J, (u i) ^ 2 :=
      Finset.prod_congr rfl fun i hi => by simp [hi]
    have h2 : (∏ i ∈ Jᶜ, if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) =
        (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, q i) ^ n := by
      have h2a : (∏ i ∈ Jᶜ, if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) =
          ∏ i ∈ Jᶜ, ((u i) ^ 2 / (q i) ^ n) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
      rw [h2a, Finset.prod_div_distrib, ← Finset.prod_pow]
    have hsplit_u2 : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    have hprod_fin : (∏ i : Fin n, if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n) =
        (∏ i ∈ J, (u i) ^ 2) * ((∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, q i) ^ n) := by
      rw [← Finset.union_compl J, Finset.prod_union disjoint_compl_right, h1, h2]
    rw [hprod_fin, hsplit_q, mul_pow, hsplit_u2]
    have hqJ_ne : (∏ i ∈ J, q i) ^ n ≠ 0 := (pow_pos (Finset.prod_pos fun i _ => hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, q i) ^ n ≠ 0 := (pow_pos (Finset.prod_pos fun i _ => hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  rw [hlhs_eq]
  -- Bound the exponential multiplier `exp(alphaW * W - betaC) / W^n ≤ endCert.bound` via log-convexity!
  set alphaW : ℚ := cert.minC.mu * rho_hi + cert.minE.mu
  set betaC : ℚ := (if cert.isSharp then cert.minE.mu * (1 / 2) else 0) - cert.minT.mu * cert.W_cut
  have hExp_le : Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
    have hWloR : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_pos
    have hconv := exp_div_pow_le_max_endpoints (m := n) (μ := (alphaW : ℝ)) hWloR hW_lo hW_hi
    have hmul := mul_le_mul_of_nonneg_right hconv (Real.exp_pos ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ))).le
    have hlhs_e : Real.exp ((alphaW : ℝ) * (W - 1 / 2)) / W ^ n *
        Real.exp ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ)) =
        Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    have hlo_e : Real.exp ((alphaW : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ n *
        Real.exp ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ)) ≤ (cert.endCert.bound : ℝ) := by
      have h1 := exp_div_pow_le_of_checkExpDivPowQ hEndLo
      have heq : Real.exp (((alphaW * W_lo - betaC : ℚ) : ℝ)) / (W_lo : ℝ) ^ n =
          Real.exp ((alphaW : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ n *
            Real.exp ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ)) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; push_cast; congr 2; ring
      linarith
    have hhi_e : Real.exp ((alphaW : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ n *
        Real.exp ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ)) ≤ (cert.endCert.bound : ℝ) := by
      have h1 := exp_div_pow_le_of_checkExpDivPowQ hEndHi
      have heq : Real.exp (((alphaW * W_hi - betaC : ℚ) : ℝ)) / (W_hi : ℝ) ^ n =
          Real.exp ((alphaW : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ n *
            Real.exp ((alphaW : ℝ) * (1 / 2) - (betaC : ℝ)) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; push_cast; congr 2; ring
      linarith
    rw [hlhs_e] at hmul
    exact hmul.trans (by
      rcases le_total (Real.exp ((alphaW : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ n)
        (Real.exp ((alphaW : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ n) with h | h
      · rw [max_eq_right h]; exact hhi_e
      · rw [max_eq_left h]; exact hlo_e)
  have hEnd_nn : (0 : ℝ) ≤ (cert.endCert.bound : ℝ) :=
    (div_nonneg (Real.exp_pos _).le (pow_pos hW_pos n).le).trans hExp_le
  -- Bound the exponent sum `μ_C W_{X₁} + μ_T W_{X₂} + μ_E W_{X₃'}`!
  have hWC_le : ∑ i ∈ C, rppWQuartic (u i) ≤ (rho_hi : ℝ) * W := by
    have h1 : ∑ i ∈ C, rppWQuartic (u i) = classWeightShareQuartic u C * W := by
      unfold classWeightShareQuartic; exact (div_mul_cancel₀ _ hW_pos.ne').symm
    rw [h1]; exact mul_le_mul_of_nonneg_right hρ_le hW_pos.le
  have hWX1_le : ∑ i ∈ X₁, rppWQuartic (u i) ≤ (rho_hi : ℝ) * W := by
    have hsub : X₁ ⊆ C := by dsimp only [X₁]; split_ifs; exact le_rfl; exact Finset.sdiff_subset
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)).trans hWC_le
  have hWX2_le : ∑ i ∈ X₂, rppWQuartic (u i) ≤ (cert.W_cut : ℝ) := by
    have hsub : X₂ ⊆ T := by dsimp only [X₂]; split_ifs; exact Finset.sdiff_subset; exact le_rfl
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)).trans hT_sum
  have htuple0 := hall_tuples (nA - (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n)) (by omega)
  have hnA_eq : (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n) +
      (nA - (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n)) = nA := by omega
  simp only [hnA_eq] at htuple0
  have htuple := htuple0 r1 (by rw [← hX₁_card]; omega) r2 (by rw [← hX₂_card]; omega)
  have hr3_eq : r - r1 - r2 = r3 := by omega
  have hnot_lt : ¬ (n - (if cert.minT.mu ≤ cert.minC.mu then k else k - nA) -
      (if cert.minT.mu ≤ cert.minC.mu then n - cert.s_t - nA else n - cert.s_t) < r3) := by
    rw [← hX₁_card, ← hX₂_card, ← hX₃_card]; omega
  rw [hr3_eq, ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), ← hX₁_card, ← hX₂_card, ← hX₃_card] at htuple
  -- Product split over `X₁, X₂, X₃`
  let f : Fin n → ℝ := fun i => if i ∈ J then (u i) ^ 2 else (u i) ^ 2 / (q i) ^ n
  have hf_nn : ∀ i, 0 ≤ f i := fun i => by
    dsimp [f]; split_ifs
    · exact sq_nonneg _
    · exact div_nonneg (sq_nonneg _) (pow_nonneg (hq_pos i).le _)
  have hprod_3 : ∏ i : Fin n, f i = (∏ i ∈ X₁, f i) * (∏ i ∈ X₂, f i) * (∏ i ∈ X₃, f i) := by
    conv_lhs => rw [← hunion_all]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.prod_union hdisj12]
  have hp1 := hblock_prod X₁ (cert.minC.mu : ℝ) (cert.minC.bound : ℝ) (cert.moutC.bound : ℝ)
    hMinC_nn hMoutC_nn (fun i _ => hMinC i) (fun i _ => hMoutC i)
  have hp2 := hblock_prod X₂ (cert.minT.mu : ℝ) (cert.minT.bound : ℝ) (cert.moutT.bound : ℝ)
    hMinT_nn hMoutT_nn (fun i _ => hMinT i) (fun i _ => hMoutT i)
  have hp1' : (∏ i ∈ X₁, f i) * Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) ≤
      (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib] at *
    simpa [f, r1, neg_mul] using hp1
  have hp2' : (∏ i ∈ X₂, f i) * Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) ≤
      (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib] at *
    simpa [f, r2, neg_mul] using hp2
  cases hsh : cert.isSharp with
  | false =>
    rw [hsh] at htuple
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at htuple
    have hp3 := hblock_prod X₃ (cert.minE.mu : ℝ) (cert.minE.bound : ℝ) (cert.moutE.bound : ℝ)
      hMinE_nn hMoutE_nn (fun i _ => hMinE i) (fun i _ => hMoutE i)
    have hp3' : (∏ i ∈ X₃, f i) * Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i)) ≤
        (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3) := by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib] at *
      simpa [f, r3, neg_mul] using hp3
    have hWX3_le : ∑ i ∈ X₃, rppWQuartic (u i) ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X₃) fun i _ _ => rppWQuartic_nonneg (u i)
    have hexp_sum : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
        (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ X₃, rppWQuartic (u i)) ≤
        (alphaW : ℝ) * W - (betaC : ℝ) := by
      dsimp only [alphaW, betaC]; rw [hsh]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hWX1_le hμC0
      have h2 := mul_le_mul_of_nonneg_left hWX2_le hμT0
      have h3 := mul_le_mul_of_nonneg_left hWX3_le hμE0
      linarith
    have hprod_tot : (∏ i : Fin n, f i) / W ^ n ≤
        (Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n) *
          ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
          ((cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3)) := by
      have hp12_nn : 0 ≤ ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hMinC_nn _) (pow_nonneg hMoutC_nn _))
          (mul_nonneg (pow_nonneg hMinT_nn _) (pow_nonneg hMoutT_nn _))
      have hcomb := mul_le_mul
        (mul_le_mul hp1' hp2'
          (mul_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg hMinC_nn _) (pow_nonneg hMoutC_nn _)))
        hp3'
        (mul_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (Real.exp_pos _).le)
        hp12_nn
      have hmul_exp := mul_le_mul_of_nonneg_left hcomb (div_nonneg (Real.exp_pos ((alphaW : ℝ) * W - (betaC : ℝ))).le (pow_pos hW_pos n).le)
      have hge1 : (1 : ℝ) ≤ Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) *
          (Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
           Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
           Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]; linarith
      have hlhs_le : (∏ i : Fin n, f i) / W ^ n ≤
          Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n *
            (((∏ i ∈ X₁, f i) * Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i))) *
             ((∏ i ∈ X₂, f i) * Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i))) *
             ((∏ i ∈ X₃, f i) * Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i)))) := by
        have hfp_nn : 0 ≤ (∏ i : Fin n, f i) / W ^ n :=
          div_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (pow_pos hW_pos n).le
        have hstep := le_mul_of_one_le_right hfp_nn hge1
        rw [hprod_3] at hstep ⊢
        linarith [show ((∏ i ∈ X₁, f i) * (∏ i ∈ X₂, f i) * (∏ i ∈ X₃, f i)) / W ^ n *
          (Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) *
            (Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
             Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
             Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i)))) =
          Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n *
            (((∏ i ∈ X₁, f i) * Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i))) *
             ((∏ i ∈ X₂, f i) * Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i))) *
             ((∏ i ∈ X₃, f i) * Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i)))) by ring]
      linarith
    have htupleR : (cert.endCert.bound : ℝ) *
        (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
        (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
        (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3) ≤ (bound : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr htuple
      push_cast at h; linarith
    have hstep_end : Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n *
        ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
        ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
        ((cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3)) ≤
        (cert.endCert.bound : ℝ) *
        (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
        (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
        (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3) := by
      have h1 := mul_le_mul_of_nonneg_right hExp_le
        (show 0 ≤ ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
          ((cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3)) by positivity)
      linarith
    exact hprod_tot.trans (hstep_end.trans htupleR)
  | true =>
    rw [hsh] at htuple hsharpCond
    have htuple' :
        max
          (if 1 ≤ r3 then
            cert.endCert.bound * cert.minC.bound ^ r1 * cert.moutC.bound ^ (X₁.card - r1) *
              cert.minT.bound ^ r2 * cert.moutT.bound ^ (X₂.card - r2) *
              cert.minE.bound ^ (r3 - 1) * cert.moutE.bound ^ (X₃.card - r3)
          else 0)
          (if r3 + 1 ≤ X₃.card then
            (1 / 2) ^ n *
              (cert.endCert.bound * cert.minC.bound ^ r1 * cert.moutC.bound ^ (X₁.card - r1) *
                cert.minT.bound ^ r2 * cert.moutT.bound ^ (X₂.card - r2)) *
              cert.minE.bound ^ r3 * cert.moutE.bound ^ (X₃.card - 1 - r3)
          else 0) ≤ bound := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at htuple
      exact decide_eq_true_eq.mp htuple
    simp only [Bool.not_true, Bool.false_eq_true, false_or] at hsharpCond
    -- `rho_hi < 1 / (2 * W_hi)` implies `k₀ ∉ C`; combined with `k₀ ∉ T`, we get `k₀ ∈ X₃ = (C ∪ T)ᶜ`!
    have hk0_notC : k₀ ∉ C := by
      intro hk0C
      have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
        have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0C
        simpa [hk₀, rppWQuartic_one] using this
      have hWhiR : (0 : ℝ) < (W_hi : ℝ) := lt_of_lt_of_le (Rat.cast_pos.mpr hWlo_pos) (Rat.cast_le.mpr hWlo_hi)
      have hshR : (rho_hi : ℝ) < 1 / (2 * (W_hi : ℝ)) := by
        have h := Rat.cast_lt (K := ℝ).mpr hsharpCond; push_cast at h; exact h
      have hmul : (rho_hi : ℝ) * (W_hi : ℝ) < 1 / 2 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (W_hi : ℝ))).mp hshR; linarith
      have hWC_hi : ∑ i ∈ C, rppWQuartic (u i) ≤ (rho_hi : ℝ) * (W_hi : ℝ) := by
        have hρ_nn : 0 ≤ (rho_hi : ℝ) :=
          (div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le).trans hρ_le
        exact hWC_le.trans (mul_le_mul_of_nonneg_left hW_hi hρ_nn)
      linarith
    have hk0_X₃ : k₀ ∈ X₃ := Finset.mem_compl.mpr fun h => (Finset.mem_union.mp h).elim hk0_notC hk0_notT
    let X₃' := X₃.erase k₀
    have hX₃'_card : X₃'.card = X₃.card - 1 := Finset.card_erase_of_mem hk0_X₃
    have hWX3'_le : ∑ i ∈ X₃', rppWQuartic (u i) ≤ W - 1 / 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : X₃' ⊆ Finset.univ.erase k₀ := Finset.erase_subset_erase k₀ (Finset.subset_univ X₃)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      change ∑ i ∈ X₃', rppWQuartic (u i) ≤ totalWQuartic u - 1 / 2
      unfold totalWQuartic; linarith
    have hexp_sum : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
        (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ X₃', rppWQuartic (u i)) ≤
        (alphaW : ℝ) * W - (betaC : ℝ) := by
      dsimp only [alphaW, betaC]; rw [hsh]; simp only [↓reduceIte]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hWX1_le hμC0
      have h2 := mul_le_mul_of_nonneg_left hWX2_le hμT0
      have h3 := mul_le_mul_of_nonneg_left hWX3'_le hμE0
      linarith
    have hp3' := hblock_prod X₃' (cert.minE.mu : ℝ) (cert.minE.bound : ℝ) (cert.moutE.bound : ℝ)
      hMinE_nn hMoutE_nn (fun i _ => hMinE i) (fun i _ => hMoutE i)
    have hp3'' : (∏ i ∈ X₃', f i) * Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i)) ≤
        (cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃'.card - (J ∩ X₃').card) := by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib] at *
      simpa [f, neg_mul] using hp3'
    have hprod_k0 : ∏ i ∈ X₃, f i = f k₀ * ∏ i ∈ X₃', f i := (Finset.mul_prod_erase X₃ f hk0_X₃).symm
    have hfk0_nn : 0 ≤ f k₀ := hf_nn k₀
    have hprod_tot : (∏ i : Fin n, f i) / W ^ n ≤
        f k₀ * (cert.endCert.bound : ℝ) *
          ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
          ((cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃'.card - (J ∩ X₃').card)) := by
      have hp12_nn : 0 ≤ ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hMinC_nn _) (pow_nonneg hMoutC_nn _))
          (mul_nonneg (pow_nonneg hMinT_nn _) (pow_nonneg hMoutT_nn _))
      have hcomb := mul_le_mul
        (mul_le_mul hp1' hp2'
          (mul_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg hMinC_nn _) (pow_nonneg hMoutC_nn _)))
        hp3''
        (mul_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (Real.exp_pos _).le)
        hp12_nn
      have hge1 : (1 : ℝ) ≤ Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) *
          (Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
           Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
           Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]; linarith
      have hfp_nn : 0 ≤ (∏ i : Fin n, f i) / W ^ n :=
        div_nonneg (Finset.prod_nonneg fun i _ => hf_nn i) (pow_pos hW_pos n).le
      have hstep1 := le_mul_of_one_le_right hfp_nn hge1
      have hstep2 := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg hfk0_nn (div_nonneg (Real.exp_pos ((alphaW : ℝ) * W - (betaC : ℝ))).le (pow_pos hW_pos n).le))
      have hstep3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp_le hfk0_nn)
        (show 0 ≤ ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1)) *
          ((cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
          ((cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃'.card - (J ∩ X₃').card)) by positivity)
      rw [hprod_3, hprod_k0] at hstep1 ⊢
      linarith [show ((∏ i ∈ X₁, f i) * (∏ i ∈ X₂, f i) * (f k₀ * ∏ i ∈ X₃', f i)) / W ^ n *
        (Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) *
          (Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
           Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
           Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i)))) =
        f k₀ * (Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n) *
          (((∏ i ∈ X₁, f i) * Real.exp (-(cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i))) *
           ((∏ i ∈ X₂, f i) * Real.exp (-(cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i))) *
           ((∏ i ∈ X₃', f i) * Real.exp (-(cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i)))) by ring]
    by_cases hk0J : k₀ ∈ J
    · have hfk0_eq : f k₀ = 1 := by simp [f, hk0J, hk₀]
      have hr3_pos : 1 ≤ r3 := Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk0_X₃⟩⟩
      have hJX3'_card : (J ∩ X₃').card = r3 - 1 := by
        have heq : J ∩ X₃' = (J ∩ X₃).erase k₀ := by ext i; simp [X₃', Finset.mem_erase, Finset.mem_inter]; tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hk0J, hk0_X₃⟩)]
      have hsub_eq : X₃'.card - (J ∩ X₃').card = X₃.card - r3 := by omega
      have htupleR : (cert.endCert.bound : ℝ) *
          (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
          (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
          (cert.minE.bound : ℝ) ^ (r3 - 1) * (cert.moutE.bound : ℝ) ^ (X₃.card - r3) ≤ (bound : ℝ) := by
        have h1 := le_trans (le_max_left _ _) htuple'
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr3_pos)] at h1
        have h := Rat.cast_le (K := ℝ).mpr h1
        push_cast at h; linarith
      rw [hsub_eq, hJX3'_card, hfk0_eq, one_mul] at hprod_tot
      linarith
    · have hfk0_eq : f k₀ = (1 / 2 : ℝ) ^ n := by
        simp [f, hk0J, hk₀, q, speedWeightQuartic_one, one_div, inv_pow]
      have hJX3'_eq : J ∩ X₃' = J ∩ X₃ := by
        ext i; simp only [X₃', Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun h => hk0J (h ▸ h1), h3⟩⟩
      have hJX3'_card : (J ∩ X₃').card = r3 := by rw [hJX3'_eq]
      have hr3_lt : r3 + 1 ≤ X₃.card := by
        have hle : (J ∩ X₃').card ≤ X₃'.card := Finset.card_le_card Finset.inter_subset_right
        have hX3_pos : 1 ≤ X₃.card := Finset.card_pos.mpr ⟨k₀, hk0_X₃⟩
        omega
      have hsub_eq : X₃'.card - (J ∩ X₃').card = X₃.card - 1 - r3 := by omega
      have htupleR : (1 / 2 : ℝ) ^ n * ((cert.endCert.bound : ℝ) *
          (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
          (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2)) *
          (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - 1 - r3) ≤ (bound : ℝ) := by
        have h1 := le_trans (le_max_right _ _) htuple'
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr3_lt)] at h1
        have h := Rat.cast_le (K := ℝ).mpr h1
        push_cast at h; linarith
      rw [hsub_eq, hJX3'_card, hfk0_eq] at hprod_tot
      linarith

/-- Stage-2 `TailLe` Lagrange `Dmax` row (Theorem S2-B + `Dmax`). -/
structure Stage2LagrangeTailLeDmaxRow where
  lamHi : ℚ
  lagBound : ℚ
  cert : Stage2LagrangeTailLeCert
  uCert : RatLogCert
  deriving DecidableEq, Repr

/-- Stage-2 `TailLe` Lagrange `PDD` row (Theorem S2-B + `PDD`). -/
structure Stage2LagrangeTailLePddRow where
  Gp : ℕ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  lamHi : ℚ
  lagBound : ℚ
  cert : Stage2LagrangeTailLeCert
  uCert : RatLogCert
  deriving DecidableEq, Repr

def checkStage2LagrangeTailLeDmaxEtaQ (n k r j M dMax : ℕ) (W_lo W_hi Fj etaSq B_tgt : ℚ)
    (row : Stage2LagrangeTailLeDmaxRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := (dMax : ℚ) ^ 2 * th2
  let xU : ℚ := row.lagBound * row.lamHi ^ n
  decide (0 < M ∧ 0 ≤ th2 ∧ 0 < row.lagBound ∧ 0 < row.lamHi) &&
  checkStage2LagrangeTailLeCertQ n k r W_lo W_hi rho_hi row.lagBound row.cert &&
  checkRatLogCert 1 xU B_tgt row.uCert

def checkStage2LagrangeTailLePddEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B0 B_tgt : ℚ) (row : Stage2LagrangeTailLePddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2LagrangeTailLeDmaxEtaQ n k r j M (row.Gp - 1) W_lo W_hi Fj etaSq B_tgt
    { lamHi := row.lamHi, lagBound := row.lagBound, cert := row.cert, uCert := row.uCert }

theorem stage2_lagrange_tailLe_dmax_eta_closed {k r m j M dMax : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeTailLeDmaxRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hd_le : C.gcd v ≤ dMax)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLeDmaxEtaQ n k r j M dMax W_lo W_hi Fj etaSq B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLeDmaxEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hth_nnQ, hlag_pos, _⟩, hcert_ok⟩, hlog_ok⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  obtain ⟨ht_pos, J, hJ_card, hsp_le⟩ :=
    speedProd_sq_le_lagrange_mul_lam_pow hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z hdetH_le
  have hρ_le : classWeightShareQuartic u C ≤ (((dMax : ℚ) ^ 2 * th2QuarticW M j W_hi Fj etaSq : ℚ) : ℝ) := by
    push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2) (by exact_mod_cast hth_nnQ))
  have hlag := stage2_lagrange_tailLe_closed hcert_ok hu k₀ hk₀ hW_lo hW_hi htail C J hk_eq hJ_card hρ_le
  have hlam_nn : 0 ≤ D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩) :=
    div_nonneg hD_nn ht_pos.le
  have hlam_pow := pow_le_pow_left₀ hlam_nn hlam_le n
  have hsp_sq_le : (speedProd v : ℝ) ^ 2 ≤ ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) := by
    push_cast
    exact hsp_le.trans (mul_le_mul hlag hlam_pow (pow_nonneg hlam_nn n) (by exact_mod_cast hlag_pos.le))
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hlog_ok
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv)
  have hlog_le : Real.log ((speedProd v : ℝ) ^ 2) ≤ Real.log ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) :=
    Real.log_le_log (sq_pos_of_pos hsp_pos) hsp_sq_le
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le hlog_cert; linarith

theorem stage2_lagrange_tailLe_pdd_eta_closed {k r m j M D N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdiv : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeTailLePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLePddEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLePddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdiv C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_lagrange_tailLe_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs h
      hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi htail (by omega) hshare hlam_le hlog_lb hdmax_ok

end Stage2Tail

/-! ## §5  Composable Sharded Delta Endpoint (`QuarticN2Kernel`) -/

section ShardedDeltaEndpoint

/-! ### §5.1  Stage-2 Witnesses, Cell Chains, Intervals & Bi-Directional Tail-Cut Regions -/

/-- Extended Subset-GCD `Dmax` table for Wave N2 (`e ≤ 8` for `n = 17..20`, matching
`StagedCellsW17Sound21.subsetDmaxTable20Ext` and unlocking Stage-0 ignition on `k = 18..21`). -/
def subsetDmaxTableN2 (n : ℕ) : List ℕ :=
  match n with
  | 17 => [1, 1, 2, 4, 8, 24, 80, 2380, 161840]
  | 18 => [1, 1, 2, 4, 8, 24, 80, 2016, 96768]
  | 19 => [1, 1, 2, 4, 8, 24, 72, 1596, 60648]
  | 20 => [1, 1, 2, 4, 8, 24, 72, 1440, 46080]
  | _  => subsetDmaxTable n

theorem checkSubsetDmaxTableN2_17_ok : checkSubsetDmaxTable 17 (subsetDmaxTableN2 17) = true := by decide +kernel
theorem checkSubsetDmaxTableN2_18_ok : checkSubsetDmaxTable 18 (subsetDmaxTableN2 18) = true := by decide +kernel
theorem checkSubsetDmaxTableN2_19_ok : checkSubsetDmaxTable 19 (subsetDmaxTableN2 19) = true := by decide +kernel
theorem checkSubsetDmaxTableN2_20_ok : checkSubsetDmaxTable 20 (subsetDmaxTableN2 20) = true := by decide +kernel

private theorem gcd_le_subsetDmaxN2_n {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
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
    unfold subsetDmaxTableN2
    split <;> first | omega | rfl
  rw [htab]
  exact gcd_le_subsetDmax_n hn11 hn20 hprev hv hprim hce

/-- Unified Wave N2 Stage-2 per-`(k)` closure witness:
- `.ign w`: all 8 existing `QuarticStage2WitnessIgnition` mechanisms (`dmax`, `pdd`, `rhoT3wDmax`,
  `rhoT3wPdd`, `pddLadder`, `wComplDmax`, `wComplPdd`, `coloopComplement`), upgraded to
  `subsetDmaxTableN2 n` (`e ≤ 8` for `n = 17..20`)!
- `.tailGeDmax` / `.tailGePdd`: **Theorem S2-A** (`rho_hi * W_hi < W_cut` against any `(s_t, W_cut) ∈ geList`)
- `.tailLeLagrangeDmax` / `.tailLeLagrangePdd`: **Theorem S2-B** (4-block `TailLe` Lagrange against `tailLeCtx`)! -/
inductive QuarticStage2WitnessN2 where
  | ign (w : QuarticStage2WitnessIgnition)
  | tailGeDmax (M_th2 s_t : ℕ) (W_cut : ℚ)
  | tailGePdd (M_th2 s_t : ℕ) (W_cut : ℚ) (row : Stage2RhoT3wPddRow)
  | tailLeLagrangeDmax (M_th2 : ℕ) (row : Stage2LagrangeTailLeDmaxRow)
  | tailLeLagrangePdd (M_th2 : ℕ) (row : Stage2LagrangeTailLePddRow)
  deriving DecidableEq, Repr

/-- Pure-rational checker for `QuarticStage2WitnessN2` at `mode.etaSq j`. -/
def QuarticStage2WitnessN2.check (mode : QuarticPoolMode) (n k r m j dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) : QuarticStage2WitnessN2 → Bool
  | .ign (.dmax M_th2 row) =>
    decide (0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTableN2 n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeDmaxRowEtaQ n k r j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .ign (.rhoT3wDmax M_th2) =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkStage2RhoT3wEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_hi Fj (mode.etaSq j)
  | .ign (.wComplDmax M_th2) =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkStage2WComplEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j)
  | .ign (.pddLadder M_th2 row) =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      let topOk : Bool := match row.topPdd with
        | none => decide (11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
            n - k < (subsetDmaxTableN2 n).length ∧
            row.gTop = (subsetDmaxTableN2 n).getD (n - k) 1 + 1)
        | some (mT, kT, cT, dT) => checkPddLogCertQ k N_Q facs row.gTop B0 mT kT cT dT
      decide (0 < M_th2 ∧ 0 < pPrevNat) &&
      row.buckets.all (fun b => decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ b.lamHi * (pPrevNat : ℚ))) &&
      decide (2 ≤ k ∧ 2 ≤ row.gTop) && topOk &&
      checkPddLadderBucketsEtaQ n k r j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B_lower 1 row.gTop row.buckets
  | .ign w => w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower pddCtx
  | .tailGeDmax M_th2 s_t W_cut =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length ∧ (s_t, W_cut) ∈ geList) &&
    checkStage2TailGeDmaxEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1) s_t
      W_hi W_cut Fj (mode.etaSq j)
  | .tailGePdd M_th2 s_t W_cut row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide ((s_t, W_cut) ∈ geList) &&
      checkStage2TailGePddRowEtaQ n k j M_th2 N_Q facs s_t W_hi W_cut Fj (mode.etaSq j) B0 row
  | .tailLeLagrangeDmax M_th2 row =>
    decide (tailLeCtx = some (row.cert.s_t, row.cert.W_cut) ∧
      0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTableN2 n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeTailLeDmaxEtaQ n k r j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .tailLeLagrangePdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (tailLeCtx = some (row.cert.s_t, row.cert.W_cut) ∧
        0 < M_th2 ∧ 0 < pPrevNat ∧
        (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
      checkStage2LagrangeTailLePddEtaQ n k r j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B0 B_lower row

/-- Single-coordinate (`j = jIdx + 1`) stage advance in Wave N2. -/
structure QuarticLevelAdvanceN2 where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2WitnessN2)
  deriving DecidableEq, Repr

/-- Pure-rational check for `QuarticLevelAdvanceN2` (supports exact `sMax`, HKZ-3 anisotropic lifts
using `prevFs`, Lever `L5b` automatic diagonal skip, and all Wave N2 Stage-2 witnesses!). -/
def checkQuarticLevelAdvanceN2 (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (prevFs : List ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppN2Entry) (adv : QuarticLevelAdvanceN2) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then n - j - 1 else n - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    let modeOk := match rpp with
      | .ign _ => true
      | .aniso _ _ _ _ _ _ => mode == .hkz3
      | .anisoFull _ _ _ _ _ _ _ _ _ => mode == .hkz3
    let effFj := rpp.effT3wFj Fj
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax) && modeOk &&
    rpp.checkFjBound Fj prevFs &&
    (List.range (kMax - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ n k effFj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) =>
        let rhoOk := match w with
          | .ign (.rhoT3wDmax _) | .ign (.rhoT3wPdd _ _) => decide (effFj ≤ Fj)
          | _ => true
        rhoOk && w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList pddCtx

structure QuarticStageStepN2 where
  next : QuarticStageRow
  advances : List QuarticLevelAdvanceN2
  deriving DecidableEq, Repr

structure QuarticLadderRoundN2 where
  B_mid : ℚ
  steps : List QuarticStageStepN2
  deriving DecidableEq, Repr

structure QuarticCellChainN2Cert where
  mode : QuarticPoolMode
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  rounds : List QuarticLadderRoundN2 := []
  steps : List QuarticStageStepN2
  deriving DecidableEq, Repr

def checkQuarticStageStepN2 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN2Entry)
    (curr : QuarticStageRow) (step : QuarticStageStepN2) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  let B0 := min bPrior curr.B_stage
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  mode.checkCellRow n step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkQuarticLevelAdvanceN2 mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        curr.row.Fs tailLeCtx geList pddCtx rppTable adv

def checkQuarticStageStepsN2 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN2Entry)
    (curr : QuarticStageRow) : List QuarticStageStepN2 → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepN2 mode n r m dCell sMax X W_lo W_hi bPrior B_lower tailLeCtx geList pddCtx rppTable curr step &&
    checkQuarticStageStepsN2 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower tailLeCtx geList pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsN2 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN2Entry)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepN2)
    (bPrior : ℚ) : List QuarticLadderRoundN2 → Bool
  | [] =>
    checkQuarticStageStepsN2 mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsN2 mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      tailLeCtx geList pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsN2 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def checkQuarticCellChainN2 (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppN2Entry)
    (c : QuarticCellChainN2Cert) : Bool :=
  let m := n - 1 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    c.mode.checkCellRow n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticLadderRoundsN2 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

/-- Complete sound Wave N2 certificate for one `W`-interval `[lo, hi]`. -/
structure WIntervalChainN2 where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppN2Entry
  cells : List QuarticCellChainN2Cert
  overflowCell : QuarticCellChainN2Cert
  deriving DecidableEq, Repr

def checkCapCoverN2 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainN2) : Bool :=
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

def checkWIntervalChainN2 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainN2) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppN2Entry.check n iv.lo iv.hi geList) &&
  checkCapCoverN2 n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainN2 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainN2 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable iv.overflowCell

theorem checkWIntervalChainN2_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainN2}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppN2Entry.check n iv.lo iv.hi geList) = true)
    (hcov : checkCapCoverN2 n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainN2 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainN2 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true := by
  unfold checkWIntervalChainN2; simp [hhw, hrpp, hcov, hcells, hover]

/-- Single layer in a bi-directional telescoping `TailLe / TailGe` cascade over `[reg.lo, reg.hi]`:
- `s_cut = 0`: terminal layer (no further split; covers `[regLo, effHi]`).
- `s_cut > 0, closeTailLe = false` (top-down): `chains` closes `tailGe(s_cut, w_cut)` (appending to
  `geList`), while `rest` descends with `tailLeCtx = some (s_cut, w_cut)`.
- `s_cut > 0, closeTailLe = true` (**Wave N1c bottom-up cascade**): `chains` closes
  `tailLe(s_cut, w_cut)` (unlocking Theorem S2-B & `effRegHi`), while `rest` descends appending
  `(s_cut, w_cut)` to `geList` (unlocking Theorem S2-A across ALL prior layers)! -/
structure WTailLayerN2 where
  s_cut : ℕ
  w_cut : ℚ
  closeTailLe : Bool := false
  chains : List WIntervalChainN2
  deriving DecidableEq, Repr

structure WRegionN2 where
  lo : ℚ
  hi : ℚ
  layers : List WTailLayerN2
  deriving DecidableEq, Repr

def WRegionN2.uncut (lo hi : ℚ) (chains : List WIntervalChainN2) : WRegionN2 :=
  ⟨lo, hi, [⟨0, 0, false, chains⟩]⟩

def checkWTailLayersN2 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (regLo regHi : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)) :
    List WTailLayerN2 → Bool
  | [] => false
  | layer :: rest =>
    if layer.s_cut = 0 then
      let effHi := effRegHi regHi tailLeCtx
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx)
    else if layer.closeTailLe then
      let leCtx := some (layer.s_cut, layer.w_cut)
      let effHi := effRegHi regHi leCtx
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower leCtx geList pddCtx) &&
      checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
        ((layer.s_cut, layer.w_cut) :: geList) rest
    else
      let effHi := effRegHi regHi tailLeCtx
      let geNext := (layer.s_cut, layer.w_cut) :: geList
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geNext pddCtx) &&
      checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
        (some (layer.s_cut, layer.w_cut)) geList rest

def checkWRegionN2 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (reg : WRegionN2) : Bool :=
  checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx reg.lo reg.hi none [] reg.layers

/-- Independent `W`-interval shard (verified in its own `StagedCellsN2Delta{k}_ShardXX.lean` via
`decide +kernel` with `set_option Elab.async false`!). -/
structure N2Shard where
  regions : List WRegionN2
  deriving DecidableEq, Repr

def N2Shard.check (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (sh : N2Shard) : Bool :=
  sh.regions.all (checkWRegionN2 n r_hi cap bPrior B_scen B_round pddCtx)

/-- Single global descending-`B` round composed from an arbitrary list of independent `N2Shard`s! -/
structure N2ShardedRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  shards : List N2Shard
  deriving DecidableEq, Repr

def N2ShardedRound.allRegions (rd : N2ShardedRound) : List WRegionN2 :=
  rd.shards.flatMap (·.regions)

/-- Composable round validity: each shard `sh ∈ rd.shards` is verified independently in its own
file, while the 40-line aggregator file only checks `checkWCoverQuartic` on `rd.allRegions`! -/
def N2ShardedRoundValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bPrior : Option ℚ) (rd : N2ShardedRound) : Prop :=
  1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
  checkWCoverQuartic n (rd.allRegions.map fun reg => (reg.lo, reg.hi)) = true ∧
  ∀ sh ∈ rd.shards, sh.check n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx = true

/-- Composable multi-round sharded descending-`B` ladder validity. -/
def N2ShardedLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (B_final : ℚ) : Option ℚ → List N2ShardedRound → Prop
  | none, [] => False
  | some bPrior, [] => bPrior ≤ B_final
  | bPrior, rd :: rest =>
    N2ShardedRoundValid n cap pddCtx bPrior rd ∧
    N2ShardedLadderValid n cap pddCtx B_final (some rd.B_round) rest

/-! ### §5.2  PDD Monotonicity Transfer (Shard Floor → Any Stronger Prime Certificate) -/

private theorem checkPddLogCertQ_mono_n2 {k N1 N2 gVal m_c k_c c_c d_c : ℕ}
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

private theorem checkStage2LagrangePddRowEtaQ_mono_n2 {n k r j M N1 N2 : ℕ}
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

private theorem checkPddLadderBucketsEtaQ_mono_n2 {n k r j M N1 N2 : ℕ}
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
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_n2 hle hrest⟩
    split_ifs at hpdd ⊢ with hd1
    · exact hpdd
    · exact checkPddLogCertQ_mono_n2 hle hpdd

private theorem witness_n2_check_mono {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {w : QuarticStage2WitnessN2}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N1, facs1)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N2, facs2)) = true := by
  cases w with
  | ign w0 =>
    cases w0 with
    | dmax M_th2 row => exact h
    | rhoT3wDmax M_th2 => exact h
    | wComplDmax M_th2 => exact h
    | coloopComplement => exact h
    | pdd M_th2 row =>
      simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_n2 hle h.2⟩
    | rhoT3wPdd M_th2 row =>
      simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ,
        Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkPddLogCertQ_mono_n2 hle h.1.2⟩, h.2⟩
    | wComplPdd M_th2 row =>
      simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ,
        Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkPddLogCertQ_mono_n2 hle h.1.2⟩, h.2⟩
    | pddLadder M_th2 row =>
      simp only [QuarticStage2WitnessN2.check, Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_n2 hle h.2⟩
      cases ht : row.topPdd with
      | none => simpa [ht] using h.1.2
      | some p =>
        rcases p with ⟨mT, kT, cT, dT⟩
        rw [ht] at h; exact checkPddLogCertQ_mono_n2 hle h.1.2
  | tailGeDmax M_th2 s_t W_cut => exact h
  | tailGePdd M_th2 s_t W_cut row =>
    simp only [QuarticStage2WitnessN2.check, checkStage2TailGePddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n2 hle h.2.1.2⟩, h.2.2⟩⟩
  | tailLeLagrangeDmax M_th2 row => exact h
  | tailLeLagrangePdd M_th2 row =>
    simp only [QuarticStage2WitnessN2.check, checkStage2LagrangeTailLePddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n2 hle h.2.1.2⟩, h.2.2⟩⟩

private theorem checkStageStepsN2_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN2Entry}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepN2},
      checkQuarticStageStepsN2 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable curr steps = true →
      checkQuarticStageStepsN2 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsN2 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkStageStepsN2_mono hle h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepN2 at hs ⊢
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
        unfold checkQuarticLevelAdvanceN2 at ha ⊢
        cases hrpp : rppTable[adv.rppIdx]? with
        | none => simp [hrpp] at ha
        | some rpp =>
          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht | hw
          · exact Or.inl ht
          · right
            cases hwf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hwf] at hw
            | some pw =>
              simp only [hwf, Bool.and_eq_true] at hw ⊢
              exact ⟨hw.1, witness_n2_check_mono (hle (off + 2)) hw.2⟩

private theorem checkLadderRoundsN2_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN2Entry}
    {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepN2}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundN2},
      checkQuarticLadderRoundsN2 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsN2 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => checkStageStepsN2_mono hle h
  | bPrior, rd :: rest, h => by
    unfold checkQuarticLadderRoundsN2 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkStageStepsN2_mono hle h.1, checkLadderRoundsN2_mono hle h.2⟩

private theorem checkCellChainN2_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN2Entry}
    {c : QuarticCellChainN2Cert}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkQuarticCellChainN2 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList (some (N1, facs1)) hwTable rppTable c = true) :
    checkQuarticCellChainN2 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList (some (N2, facs2)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainN2 at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkLadderRoundsN2_mono hle h.2⟩

private theorem checkWIntervalChainN2_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {iv : WIntervalChainN2}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList (some (N1, facs1)) iv = true) :
    checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList (some (N2, facs2)) iv = true := by
  unfold checkWIntervalChainN2 at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => checkCellChainN2_mono hle (h.1.2 c hc)⟩, checkCellChainN2_mono hle h.2⟩

private theorem checkWTailLayersN2_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {layers : List WTailLayerN2},
      checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx geList layers = true →
      checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx geList layers = true
  | _, _, [], h => h
  | tailLeCtx, geList, layer :: rest, h => by
    unfold checkWTailLayersN2 at h ⊢
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => checkWIntervalChainN2_mono hle (h.2 iv hiv)⟩
    · simp only [hs0, ite_false] at h ⊢
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN2_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN2_mono hle h.2⟩
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN2_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN2_mono hle h.2⟩

/-- **Shard-Level PDD Monotonicity Transfer (`n2Shard_check_mono_pdd`):**
If `N1 ≤ N2` (with identical `facs`), any shard verified at `N1` transfers cleanly to `N2`! -/
theorem n2Shard_check_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_round : ℚ} {sh : N2Shard}
    (hN : N1 ≤ N2)
    (h : sh.check n r_hi cap bPrior B_scen B_round (some (N1, facs)) = true) :
    sh.check n r_hi cap bPrior B_scen B_round (some (N2, facs)) = true := by
  unfold N2Shard.check at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun reg hreg => checkWTailLayersN2_mono (fun k => Nat.mul_le_mul_right _ hN) (h reg hreg)

/-- **Ladder-Level PDD Monotonicity Transfer (`n2ShardedLadderValid_mono_pdd`):** -/
theorem n2ShardedLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {B_final : ℚ} (hN : N1 ≤ N2) :
    ∀ {bPrior : Option ℚ} {rounds : List N2ShardedRound},
      N2ShardedLadderValid n cap (some (N1, facs)) B_final bPrior rounds →
      N2ShardedLadderValid n cap (some (N2, facs)) B_final bPrior rounds
  | none, [], h => h
  | some _, [], h => h
  | bPrior, rd :: rest, h => by
    cases bPrior <;> (
      unfold N2ShardedLadderValid at h ⊢
      rcases h with ⟨⟨h1, h2, h3, h4, h5⟩, hrest⟩
      exact ⟨⟨h1, h2, h3, h4, fun sh hsh => n2Shard_check_mono_pdd hN (h5 sh hsh)⟩,
        n2ShardedLadderValid_mono_pdd hN hrest⟩)

/-! ### §5.3  Soundness Proofs & Exported Flagship Theorems -/

private theorem lamHi_le_of_prod_lb_n2 {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h'; exact h'
  have hD_mul : D_cell * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) :=
    (mul_le_mul_of_nonneg_right hD_le hS_pos.le).trans hlamR
  have hD_div : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ hS_pos]; exact hD_mul
  have hlamHi_nn : 0 ≤ (lamHi : ℝ) := by
    have h0 : 0 ≤ D_cell * (hkz3Scale : ℝ) ^ m := mul_nonneg hD_nn hS_pos.le; nlinarith
  exact (div_le_iff₀ hprod_pos).mpr (hD_div.trans (mul_le_mul_of_nonneg_left hprod_lb hlamHi_nn))

private theorem prod_lb_of_checkCellRowVor2D_n2 {n r m : ℕ}
    {v : Fin n → ℕ} {k₀ : Fin n}
    {bStar : Fin (n - 1) → (Fin n → ℝ)} (hmr : m + r = n - 1)
    (hb_pos : ∀ i : Fin (n - 1),
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (ht_kz : ∀ (i : Fin m) (h : i.1 + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    {B_stage : ℚ} {row : CellRowHkz3} (hm_eq : row.m = m)
    (hrow_ok : checkCellRowVor2D n B_stage row = true)
    (hsat : ∀ i : Fin m, (row.Fs.getD i.1 0 : ℝ) ≤
      dpVorPrefix (fun l : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) i) :
    ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨l.1, by omega⟩) := by
  unfold checkCellRowVor2D at hrow_ok
  split_ifs at hrow_ok with hm_cond
  simp only [Bool.and_eq_true] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨_, hfs_le⟩, hpool⟩, _⟩
  cases hm_eq
  have hpref : ∀ k : Fin row.m,
      (listToFinNat row.m row.FsNat k : ℝ) / (hkz3Scale : ℝ) ≤
        dpVorPrefix (fun l : Fin row.m =>
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) k := by
    intro k
    have hleQ : ((listToFinNat row.m row.FsNat k : ℕ) : ℚ) / (hkz3Scale : ℚ) ≤
        LinearMetricW.listToFin row.m row.Fs k := by
      unfold checkFsNatLe at hfs_le; exact decide_eq_true_eq.mp hfs_le k
    have hdiv : ((listToFinNat row.m row.FsNat k : ℕ) : ℝ) / (hkz3Scale : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
    exact hdiv.trans (hsat k)
  have hprod := (prod_ge_of_checkPoolVor2DNat (listToFinNat row.m row.FsNat)
    (listToFinNat row.m row.PsNat) hpool
    (fun l : Fin row.m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩))
    (fun l => hb_pos ⟨l.1, by omega⟩) ht_kz ht_hkz3 hpref).2.2
  simpa [listToFinNat] using hprod

private theorem cell_chain_contradiction_n2 {n r m : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le : let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ); (A * Aᵀ).det ≤ D_cell)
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
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN2Entry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN2Entry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN2Cert}
    (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkQuarticCellChainN2 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
    exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
  let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
  let tBound : Fin m → ℝ := match c.mode with
    | .vor2D => fun i => dpVorPrefix tSeq i
    | .hkz3 => fun i => ∑ l ∈ Finset.Iic i, tSeq l
  unfold checkQuarticCellChainN2 at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨_, hr_le_n2, hm_pos, hmr_c, hhw_r, hinit_r, hinit_m,
      hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_eq_c : n - 1 - c.r = m := by omega
    rw [hm_eq_c] at hinit_m hinit_fs hrounds_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := by exact_mod_cast hX_posQ
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : (4 * (n : ℝ) ^ 2 * (c.dCell : ℝ)) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hX_leQ; push_cast at h'; exact h'
      have h2 := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2)
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        c.mode.checkCellRow n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → c.mode.checkCellRow n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D => rw [hmode] at hrok; exact prod_lb_of_checkCellRowVor2D_n2 hmr hb_pos ht_kz ht_hkz3 hrm hrok (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 => rw [hmode] at hrok; exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN2) (curr : QuarticStageRow) (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb → Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) → (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        c.mode.checkCellRow n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN2 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageStepsN2 at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageStepsN2 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN2 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hcurr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l :=
          hrow_prod_lb curr.row curr.B_stage hcm hcurr_ok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hcoord := hadv_all jIdx.1 jIdx.2
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcoord
          rcases hcoord with hmono | hadv_branch
          · exact (Rat.cast_le.mpr hmono).trans (hcurr_sat jIdx)
          · cases hfind : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind] at hadv_branch
            | some adv =>
              simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              by_contra hlt_tb; push Not at hlt_tb
              unfold checkQuarticLevelAdvanceN2 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                let j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := by omega
                have hjm : j ≤ m := by omega
                have hjn2 : j ≤ n - 2 := by omega
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                have hrpp_j_eq : rpp.j = j := by omega
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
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
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (hgauss_restrict hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                -- Extract violating rank-1 class `C` (with `qC`-aware `T3w` refutation at `R_eff` with `R_eff^2 ≤ Fj / 4`)!
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                  cases hrpp_c : rpp with
                  | ign e0 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                    simp only [QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                    have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                    have hRR : R ≤ (e0.r_rad : ℝ) := by
                      have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                        have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                      nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                      hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                      (tailGeListHead_valid hge) hround hrpp_ok
                    exact ⟨C, h1, h2, h3, h4, R, hR0, by simpa [QuarticRppN2Entry.effT3wFj] using hR_sq_Fj, hnot⟩
                  | aniso j0 sMax0 r0 rows0 s20 s10 =>
                    rw [hrpp_c] at hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk
                      have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [hrpp_c] at hFj_ok
                      unfold QuarticRppN2Entry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok
                      exact_mod_cast hFj_ok.1.1.1
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt ((rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot⟩
                    rw [← hrpp_c]
                    exact (Real.sq_sqrt (by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                        rw [hrpp_c]; simp [QuarticRppN2Entry.effT3wFj]
                      linarith)).le
                  | anisoFull j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                    rw [hrpp_c] at hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk
                      have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [hrpp_c] at hFj_ok
                      unfold QuarticRppN2Entry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok
                      exact_mod_cast hFj_ok.1.1.1.1.1
                    have heff_nn : (0 : ℝ) ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                        rw [hrpp_c]; simp [QuarticRppN2Entry.effT3wFj]
                      linarith
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt ((rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot⟩
                    rw [← hrpp_c]
                    exact (Real.sq_sqrt (by linarith)).le
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC⟩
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
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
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
                    rcases hs2_branch with ⟨hrhoOk, hs2_branch⟩
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l := Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | ign w0 =>
                      rw [hw_c] at hs2_branch
                      cases hw0 : w0 with
                      | dmax M_th2 row =>
                        rw [hw0] at hs2_branch
                        simp only [QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                        have hlam_le := lamHi_le_of_prod_lb_n2 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_dmax
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                          bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
                      | pdd M_th2 row =>
                        rw [hw0] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                          have hlam_le := lamHi_le_of_prod_lb_n2 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_pdd
                          exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                            Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                            h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                            (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                      | rhoT3wDmax M_th2 =>
                        rw [hw_c, hw0] at hrhoOk
                        rw [hw0] at hs2_branch
                        simp only [decide_eq_true_eq] at hrhoOk
                        have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                          hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                        simp only [QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                        rw [hj_eq_adv] at hrho_ok
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2RhoT3wEtaQ at hrho_ok; exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hReff0 hReff_sq_Fj hW_hi hd_le
                          (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
                      | rhoT3wPdd M_th2 row =>
                        rw [hw_c, hw0] at hrhoOk
                        rw [hw0] at hs2_branch
                        simp only [decide_eq_true_eq] at hrhoOk
                        have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                          hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          rw [hj_eq_adv] at hs2_branch
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hs2_branch
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                            exact hs2_branch.2.2.2.2.2.1
                          exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hReff0 hReff_sq_Fj hW_hi
                            (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hs2_branch
                      | pddLadder M_th2 row =>
                        rw [hw0] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessN2.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs2_branch
                          rcases hs2_branch with ⟨⟨⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, ⟨hk2, _⟩⟩, htop_ok⟩, hbuckets⟩
                          rw [hr_eq, hj_eq_adv] at hbuckets
                          have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                            fun b hb => lamHi_le_of_prod_lb_n2 hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
                          by_cases hge_g : row.gTop ≤ C.gcd v
                          · cases htp : row.topPdd with
                            | none =>
                              rw [htp] at htop_ok
                              rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, _, _, he_lt, hgTop_eq⟩
                              have hdle := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                        simp only [QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hwc_ok⟩
                        rw [hj_eq_adv] at hwc_ok
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2WComplEtaQ at hwc_ok; exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                          (hshare_fn M_th2 hMth_pos) hwc_ok
                      | wComplPdd M_th2 row =>
                        rw [hw0] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          rw [hj_eq_adv] at hs2_branch
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hs2_branch
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                            exact hs2_branch.2.2.2.2.2.1
                          exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hW_lo (hshare_fn M_th2 hMth_pos) hB0_log hs2_branch
                      | coloopComplement =>
                        rw [hw0] at hs2_branch
                        simp only [QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨hC_eq, hsj⟩
                        rw [hj_eq_adv] at hC_eq hsj
                        have hge_c := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_props.2.1 C hC_eq hC_rk
                        omega
                    | tailGeDmax M_th2 s_t W_cut =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessN2.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hn11, hn20, he_lt, hmem_ge⟩, hcut_ok⟩
                      rw [hj_eq_adv] at hcut_ok
                      have hMth_pos : 0 < M_th2 := by
                        unfold checkStage2TailGeDmaxEtaQ at hcut_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.1.1
                      have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_tailGe_dmax_eta_closed hv.1 k₀ hmax C rfl (hge _ hmem_ge).2.2.2 hW_hi
                        hd_le (hshare_fn M_th2 hMth_pos) hcut_ok
                    | tailGePdd M_th2 s_t W_cut row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessN2.check, hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨hmem_ge, hcut_ok⟩
                        rw [hj_eq_adv] at hcut_ok
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2TailGePddRowEtaQ checkStage2TailGeDmaxEtaQ at hcut_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.2.1.1
                        exact stage2_tailGe_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd
                          C rfl (hge _ hmem_ge).2.2.2 hW_hi (hshare_fn M_th2 hMth_pos) hB0_log hcut_ok
                    | tailLeLagrangeDmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessN2.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                      have hlam_le := lamHi_le_of_prod_lb_n2 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_ok
                      rw [htle_eq] at htailLe
                      have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_lagrange_tailLe_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
                    | tailLeLagrangePdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessN2.check, hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
                        have hlam_le := lamHi_le_of_prod_lb_n2 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok
                        rw [htle_eq] at htailLe
                        exact stage2_lagrange_tailLe_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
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
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN2) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN2 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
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
        unfold checkQuarticLadderRoundsN2 at hok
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

private theorem interval_contradiction_n2 {n r_hi : ℕ}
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
    {iv : WIntervalChainN2}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN2 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN2 at hcov_ok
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
      exact cell_chain_contradiction_n2 hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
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
    exact cell_chain_contradiction_n2 hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n2 {n r_hi : ℕ}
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
    ∀ (layers : List WTailLayerN2) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN2] at hchk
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
    unfold checkWTailLayersN2 at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n2 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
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
          exact tailLayers_contradiction_n2 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n2 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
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
          exact interval_contradiction_n2 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n2 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- **Flagship Sharded Round Soundness (`log_speedProd_lt_of_n2_sharded_round`):**
Given a single `N2ShardedRound` whose shards are independently verified (e.g. across 16 separate
`Shard00..15.lean` files), proves `Real.log (speedProd v : ℝ) < (rd.B_round : ℝ)`! -/
theorem log_speedProd_lt_of_n2_sharded_round {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N2ShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N2ShardedRoundValid n cap pddCtx bPrior rd)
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
  unfold N2Shard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n2 hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- **Flagship Multi-Round Sharded Ladder Soundness (`log_speedProd_lt_of_n2_sharded_ladder`):**
Inducts across an arbitrary list of `N2ShardedRound`s `B_0 > B_1 > ... > B_final`, proving
`Real.log (speedProd v : ℝ) < (B_final : ℝ)`! -/
theorem log_speedProd_lt_of_n2_sharded_ladder {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List N2ShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N2ShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N2ShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n2_sharded_round hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n2_sharded_ladder hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

private theorem lonelyRunnerPosInt_N2_core {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N2ShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N2ShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n2_sharded_ladder hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Flagship Sharded Endpoint 1 (`lonelyRunnerPosInt_N2_of_log_lb`):** -/
theorem lonelyRunnerPosInt_N2_of_log_lb {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N2ShardedRound)
    (B_target : ℚ)
    (hladder : N2ShardedLadderValid n cap none B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_N2_core hn hprev cap hcap rounds B_target none hladder
    (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Flagship Sharded Endpoint 2 (`lonelyRunnerPosInt_N2_of_primeCert`):**
100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`), zero-`hcell`, zero-`hcone`
sharded Wave N2 theorem taking a `W17QuarticPrimeCert` + `N2ShardedLadderValid` (compatible with
16 independent shard files `StagedCellsN2Delta{k}_Shard00..15.lean` aggregated in 40 lines)! -/
theorem lonelyRunnerPosInt_N2_of_primeCert {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N2ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N2ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_N2_core hn hprev cap hcap rounds B_target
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

/-- **Flagship Sharded Endpoint 3 (`lonelyRunnerPosInt_N2_of_primeCert_noImproper`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_N2_of_primeCert_noImproper {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N2ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N2ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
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
  refine lonelyRunnerPosInt_N2_of_primeCert hn hprev cap hcap rounds B_target pc facs
    hprime hfacs hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end ShardedDeltaEndpoint

/-! ## §6  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsN2

theorem smoke_submodular_constants :
    kUniqRank2Submod 19 4 = 9 ∧
    maxNonSupCardSubmod 19 6 0 10 2 = 5 ∧
    maxNonSupSdiffCardSubmod 19 6 0 10 2 = 4 := by
  decide +kernel

theorem smoke_hkz3_aniso_constants :
    hkz3TailConst 1 = 1 ∧
    hkz3TailConst 2 = 7 / 4 ∧
    hkz3TailConst 3 = 29 / 12 ∧
    hkz3AdjConst 2 = 1 ∧
    hkz3AdjConst 3 = 4 / 3 ∧
    liftAniso1Hkz3Q 4 1 (1 / 4) [1 / 5, 2 / 5, 3 / 5] > 1 ∧
    liftAniso2Hkz3ExactQ 4 1 (1 / 4) [1 / 5, 2 / 5, 3 / 5] > 1 := by
  decide +kernel

theorem smoke_stage2_tailGe_classCut :
    checkStage2TailGeClassCutQ 19 16 4 3 (1 / 4) (1 / 20) = true ∧
    checkStage2TailGeDmaxEtaQ 19 16 2 16 1 4 3 (1 / 4) (1 / 1000) 1 = true := by
  decide +kernel

theorem smoke_rppN2_sjm1_and_cover :
    checkRppN2Sjm1Q 17 2 3 (7 / 2) ⟨0, 4, 0, 1 / 4, 1 / 100, 1 / 50⟩ = true ∧
    checkRppN2CoverQ (1 / 2) 4 [⟨0, 4, 0, 1 / 4, 1 / 100, 1 / 50⟩] = true := by
  decide +kernel

end SmokeTestsN2

end LonelyRunner.QuarticN2Kernel
