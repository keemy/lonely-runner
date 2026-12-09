module

public import LonelyRunner.Sieve.LemmaWPlus
public import LonelyRunner.Sieve.ProductBound
public import LonelyRunner.Sieve.RppWSlice
public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.GcdShiftGen
public import LonelyRunner.Sieve.PddWaste

@[expose] public section

/-!
# Unconditional Flag Existence, Parallel-Class Covolume, and `W`-Sliced `r = 0` Stage-Chain Closure

Provides the general (`∀ n`) Lean machinery that eliminates the external `F₁_stage`/`hcell₁`,
`S₂`/`F₂_stage`/`hcell₂`, and coloop hypotheses from the `W`-sliced / staged-cell stack:

* **§1 Weighted KZ Flag Existence (`exists_kz_flag_weighted`):**
  Wraps `ProductBound.exists_unimodular_with_first_col` and `ProductBound.exists_kz_basis`
  in the `wInner q` metric to construct `(z, bStar)` satisfying `|det (borderedBasis v z)| = 1`,
  `wInner q`-orthogonality, Gram–Schmidt span property, and KZ ratios `3 * t_i ≤ 4 * t_{i+1}`.
* **§2 Unconditional `a = 0` Prefix Bound (`flagFdelta_zero_lt_prefix_sum`):**
  Wraps `ProductBound.exists_separated_on_rational_subspace` and
  `FlagGeometry.sum_bStar_gt_clearance` to prove `flagFdelta n j 0 < ∑_{i < j} wNormSq q (bStar i)`
  for all `1 ≤ j ≤ n - 1` unconditionally (only `hprev : ∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))`).
* **§3 Parallel-Class Covolume (`parallel_class_prod_le_of_rank_one`):**
  Proves `2^(-j) * classWeightShare u C / (Finset.gcd C v)^2 ≤ ∏_{l < j} wNormSq q (bStar l)`
  for every nonempty rank-1 coordinate set `C` of the `j`-th flag subspace `V_j`, via the
  weighted Gram–Schmidt determinant identity + Cauchy–Binet + `Finset.gcd` integrality.
* **§4 Unconditional `RppAllOKW 2` + Contraction Dispatch (`flagFdelta_lt_or_parallel_class`):**
  Handles ALL `0 ≤ s ≤ j` (both `s < j` and `s = j`, zero `hcoloop` assumption!):
  uses `LemmaWPlus`, Edmonds independence polytope, maximal rank-1 flat contraction,
  `theorem_G_T1_at_point`, and `theorem_G_T3w_of_L3_plus` to show that either
  `flagFdelta n j a < ∑_{i < j} wNormSq q (bStar i)` or there exists a parallel class `C`
  (`2 ≤ C.card ≤ n - j`, `matroidRank V_j C = 1`, `¬ t3wOkQ n j C.card a`) satisfying the
  exact `GcdShiftGen` / `PddWaste` covolume bound.
* **§5 `H₀` Shape Extraction (`h0_shape_of_ellipsoid_certs` & `h0_shape_twelve_659`):**
  Extracts `(H₀ : ℝ) * (∏ u_i)^(2/n) ≤ (∑ u_i^2 / q_i) * (∏ q_i)` from the `C1` interval-cut
  Bernstein certificates (and instantiates `n = 12, H₀ = 659`), bridging directly into
  `FlagGeometry.sectionBoundHolds_of_projected_covol_r0`.
* **§6–§7 Certified `W`-Sliced Stage-Chain Closure Engine (`r = 0` & Rational Radii):**
  Computable certificate structures (`ParallelClosureCert`, `StageRowRat`, `StageStepRat`,
  `WIntervalChainRat`), pure-`ℕ` cross-multiplied checkers (`checkRatCapsNat`,
  `checkWIntervalChainRat`), multi-phase `B_prior` bootstrapping (`log_lt_of_global_r0_chain_rat`),
  and the unconditional end-to-end theorem `lonelyRunnerPosInt_of_w_sliced_r0_chains_rat`.
* **§8 General-`n` Multi-Rank (`r ≥ 1`) Relation-Rank Partition & Cell-Dispatch Engine:**
  Support-restricted greedy odd-basis extraction (`exists_full_support_greedy_odd_basis`),
  zero-extension preserving Gram determinant (`extend_dual_basis_from_support`), general-`n`
  relation-rank partitions (`exists_dual_basis_of_oddDP`, `exists_dual_basis_of_oddDP335`,
  `exists_dual_basis_of_profile_partition`), `W_lo`-aware `r ≥ 1` Schur-W and Direct-W
  `SectionBoundHolds` / `WIntervalChainRat` bridges (`wIntervalChainRat_schurW_contradiction`,
  `wIntervalChainRat_directW_contradiction`), and unified multi-rank `W`-sliced combinators
  (`log_lt_of_w_sliced_multirank_chains_rat`, `lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat`).

All proofs use strictly standard axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.FlagDispatch

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry
open LonelyRunner.RppWSlice
open LonelyRunner.SchurShapeW
open LonelyRunner.LemmaWPlus

/-! ## §0  Basic Injectivity & Coordinate Helpers -/

section Helpers

/-- Any counterexample `v : Fin n → ℕ` is injective when all smaller dimensions satisfy LRC. -/
theorem injective_of_counterexample_of_prev {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) :
    Function.Injective v := by
  classical
  by_contra hnot
  rcases Function.not_injective_iff.mp hnot with ⟨i, j, hij_eq, hij_ne⟩
  let s : Finset ℕ := Finset.univ.image v
  have hs_eq : s = (Finset.univ.erase j).image v := by
    ext a
    simp only [s, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, _, rfl⟩
      by_cases hxj : x = j
      · exact ⟨i, ⟨hij_ne, Finset.mem_univ i⟩, hxj ▸ hij_eq⟩
      · exact ⟨x, ⟨hxj, Finset.mem_univ x⟩, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_univ x, rfl⟩
  have hs_lt : s.card < n := by
    rw [hs_eq]
    calc ((Finset.univ.erase j).image v).card
        ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin n)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = n := Finset.card_fin n
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hv.1 x
  rcases (lrc_of_lonelyRunnerPosInt (hprev s.card hs_lt)) s rfl hs_pos with ⟨t, ht⟩
  apply hv.2
  refine hasLR_of_exists_dist1 ⟨t, fun x => ?_⟩
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hs_lt.le 1)
  exact h1.trans (ht (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x)))

/-- Index a `List ℚ` as `Fin m → ℚ`. -/
def listToFin (m : ℕ) (xs : List ℚ) : Fin m → ℚ :=
  fun i => xs.getD i.1 0

/-- Recursive product of a `List ℚ`. -/
def listProd : List ℚ → ℚ
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_eq_fin_prod :
    ∀ (xs : List ℚ), listProd xs = ∏ i : Fin xs.length, listToFin xs.length xs i := by
  intro xs
  induction xs with
  | nil => simp [listProd]
  | cons x rest ih =>
    simp only [List.length_cons, listProd, Fin.prod_univ_succ]
    rw [ih]
    rfl

theorem listProd_eq_fin_prod_of_len {m : ℕ} {xs : List ℚ} (h : xs.length = m) :
    listProd xs = ∏ i : Fin m, listToFin m xs i := by
  subst h
  exact listProd_eq_fin_prod xs

/-- Prefix-sum threshold vector `Fin (n - 1) → ℚ` built from shift counts `a : List ℕ`. -/
def flagFsOfList (n : ℕ) (a : List ℕ) : Fin (n - 1) → ℚ :=
  fun i => Staged.flagFdelta n (i.1 + 1) (a.getD i.1 0)

/-- `rppW x` equals `x ^ 2 / Staged.speedWeight x`. -/
theorem rppW_eq_sq_div_speedWeight (x : ℝ) :
    rppW x = x ^ 2 / Staged.speedWeight x := rfl

/-- `∑ i, rppW (u i)` equals `totalW u`. -/
theorem sum_rppW_eq_totalW {n : ℕ} (u : Fin n → ℝ) :
    ∑ i : Fin n, rppW (u i) = totalW u := rfl

/-- `Staged.speedWeight x ≤ 2` for `x ∈ [0, 1]`. -/
theorem speedWeight_le_two {x : ℝ} (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    Staged.speedWeight x ≤ 2 := by
  unfold Staged.speedWeight
  nlinarith [sq_nonneg (x - 1)]

/-- If `a₁ ≤ a₂` and `2 < Budget.den n j a₂`, then `flagFdelta n j a₁ ≤ flagFdelta n j a₂`. -/
theorem flagFdelta_mono_a {n j a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (hden : 2 < Budget.den n j a₂) :
    Staged.flagFdelta n j a₁ ≤ Staged.flagFdelta n j a₂ := by
  have hd_le : Budget.den n j a₂ ≤ Budget.den n j a₁ := by
    unfold Budget.den
    have haQ : (a₁ : ℚ) ≤ (a₂ : ℚ) := by exact_mod_cast ha
    linarith
  have hd2_pos : (0 : ℚ) < Budget.den n j a₂ := by linarith
  have hd1_pos : (0 : ℚ) < Budget.den n j a₁ := lt_of_lt_of_le hd2_pos hd_le
  have hden1 : 2 < Budget.den n j a₁ := lt_of_lt_of_le hden hd_le
  have hR1 : 0 ≤ Budget.Rq n j a₁ := Budget.Rq_nonneg hden1
  have hle : Budget.Rq n j a₁ ≤ Budget.Rq n j a₂ := by
    unfold Budget.Rq Budget.deltaq
    have h1 := one_div_le_one_div_of_le hd2_pos hd_le
    linarith
  have hsq : Budget.Rq n j a₁ ^ 2 ≤ Budget.Rq n j a₂ ^ 2 := pow_le_pow_left₀ hR1 hle 2
  change 4 * Budget.Rq n j a₁ ^ 2 ≤ 4 * Budget.Rq n j a₂ ^ 2
  linarith

end Helpers

/-! ## §1  Weighted KZ Flag Existence (`exists_kz_flag_weighted`) -/

section KZFlag

/-- Linearity of `wProjOff q v` in its second argument. -/
private theorem wProjOff_add {n : ℕ} (q v x y : Fin n → ℝ) :
    wProjOff q v (x + y) = wProjOff q v x + wProjOff q v y := by
  ext k
  unfold wProjOff wInner
  have hnum : ∑ i : Fin n, (x i + y i) * v i / q i =
      (∑ i : Fin n, x i * v i / q i) + ∑ i : Fin n, y i * v i / q i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hnum]
  ring

private theorem wProjOff_smul {n : ℕ} (q v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    wProjOff q v (c • x) = c • wProjOff q v x := by
  ext k
  unfold wProjOff wInner
  have hnum : ∑ i : Fin n, (c * x i) * v i / q i = c * ∑ i : Fin n, x i * v i / q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [hnum]
  ring

private theorem wProjOff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (q v : Fin n → ℝ)
    (f : ι → Fin n → ℝ) :
    wProjOff q v (∑ i ∈ s, f i) = ∑ i ∈ s, wProjOff q v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k; simp [wProjOff, wInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wProjOff_add, ih]

/-- **Unconditional Weighted KZ Flag Existence (`exists_kz_flag_weighted`):**
For any primitive positive integer tuple `v : Fin n → ℕ` (`2 ≤ n`) and any positive weight vector
`q : Fin n → ℝ`, there exists a unimodular integer extension `z : Fin (n - 1) → Fin n → ℤ`
(`|(borderedBasis v z).det| = 1`) and `wInner q`-orthogonal Gram–Schmidt vectors `bStar`
satisfying the KZ inequality `3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar (i + 1))`. -/
theorem exists_kz_flag_weighted {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → ℕ) (_hv : ∀ k, 0 < v k) (hprim : speedGcd v = 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) :
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin (n - 1)) (h : i.1 + 1 < n - 1),
        3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar ⟨i.1 + 1, h⟩)) := by
  have hn1 : 1 ≤ n := by omega
  have hprimZ : Finset.univ.gcd (fun i : Fin n => ((v i : ℤ)).natAbs) = 1 := by
    simpa [speedGcd] using hprim
  obtain ⟨W, hW_det, hW_col0⟩ :=
    exists_unimodular_with_first_col hn1 (fun i => (v i : ℤ)) hprimZ
  let z₀ : Fin (n - 1) → Fin n → ℤ := fun j k => W k ⟨j.1 + 1, by omega⟩
  -- Check `borderedBasis v z₀ = (W.map Int.cast)ᵀ`, hence `|det| = 1`
  have hB0_eq : borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ)) =
      (W.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext r c
    unfold borderedBasis
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceDIte]
      have hr0 : r = ⟨0, hn1⟩ := Fin.ext hr
      rw [hr0, hW_col0 c]
      simp
    · simp only [hr, ↓reduceDIte, z₀]
      have hidx : (⟨r.1 - 1 + 1, by have := r.isLt; omega⟩ : Fin n) = r :=
        Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hidx]
  have hB0_det : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ))).det| = 1 := by
    rw [hB0_eq, Matrix.det_transpose]
    have hmap : (W.map (Int.cast : ℤ → ℝ)).det = (W.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap, ← Int.cast_abs, hW_det, Int.cast_one]
  -- Define weighted projected vectors `e₀ j k = wProjOff q v (z₀ j) k / √(q k)`
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  let e₀ : Fin (n - 1) → Fin n → ℝ :=
    fun j k => wProjOff q vR (fun s => (z₀ j s : ℝ)) k / Real.sqrt (q k)
  have hsq_pos : ∀ k, 0 < Real.sqrt (q k) := fun k => Real.sqrt_pos.mpr (hq k)
  -- `e₀` is linearly independent over `ℝ`
  have he₀_li : LinearIndependent ℝ e₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj0 : wProjOff q vR (∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))) = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀] at hk
      rw [wProjOff_sum]
      simp only [Finset.sum_apply, wProjOff_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hdiv : (∑ j : Fin (n - 1), c j * wProjOff q vR (fun s => (z₀ j s : ℝ)) k) /
          Real.sqrt (q k) = 0 := by
        rw [Finset.sum_div]
        simpa [mul_div_assoc] using hk
      exact (div_eq_zero_iff.mp hdiv).resolve_right (hsq_pos k).ne'
    -- Therefore `∑ j, c j • z₀ j = α • vR`, so a nontrivial row combination of `borderedBasis v z₀` vanishes!
    set y : Fin n → ℝ := ∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))
    set α : ℝ := wInner q y vR / wNormSq q vR
    have hy_eq : y = α • vR := by
      ext k
      have hk := congrFun hproj0 k
      simp only [wProjOff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      have : y k - α * vR k = 0 := hk
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    let u : Fin n → ℝ := fun r =>
      if h : r.1 = 0 then -α else c ⟨r.1 - 1, by omega⟩
    have hu_vec : u ᵥ* borderedBasis vR (fun i k => (z₀ i k : ℝ)) = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hsplit : ∑ r : Fin n, u r * borderedBasis vR (fun i k => (z₀ i k : ℝ)) r k =
          u ⟨0, hn1⟩ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨0, hn1⟩ k +
          ∑ j : Fin (n - 1), u ⟨j.1 + 1, by omega⟩ *
            borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨j.1 + 1, by omega⟩ k := by
        have hsum_eq : ∀ f : Fin n → ℝ, ∑ r : Fin n, f r =
            f ⟨0, hn1⟩ + ∑ j : Fin (n - 1), f ⟨j.1 + 1, by omega⟩ := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
          congr 1
          refine Finset.sum_bij (fun r hr => ⟨r.1 - 1, by
              have hne : r ≠ ⟨0, hn1⟩ := (Finset.mem_erase.mp hr).1
              have : r.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ hr₁ r₂ hr₂ h => by
              have h1 : r₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₁).1 (Fin.ext h0)
              have h2 : r₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₂).1 (Fin.ext h0)
              have hv := congrArg Fin.val h
              dsimp at hv
              exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
              Fin.ext (by simp)⟩)
            (fun r hr => by
              have h1 : r.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)
              have hlt := r.isLt
              congr 1; exact Fin.ext (by dsimp; omega))
        exact hsum_eq _
      rw [hsplit]
      have h0 : u ⟨0, hn1⟩ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨0, hn1⟩ k = -α * vR k := by
        simp [u, borderedBasis]
      have hrest : ∑ j : Fin (n - 1), u ⟨j.1 + 1, by omega⟩ *
            borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨j.1 + 1, by omega⟩ k = y k := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [u, borderedBasis]
      rw [h0, hrest, hy_eq, Pi.smul_apply, smul_eq_mul]
      ring
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 : (borderedBasis vR (fun i k => (z₀ i k : ℝ))).det = 0 :=
        Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hB0_det
      norm_num at hB0_det
    intro j
    have hj := congrFun hu0 ⟨j.1 + 1, by omega⟩
    have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    simpa [u, hne] using hj
  -- Apply `ProductBound.exists_kz_basis` to `e₀`!
  obtain ⟨T, hT_det, hT_kz⟩ := exists_kz_basis e₀ he₀_li
  let z : Fin (n - 1) → Fin n → ℤ := fun l k => ∑ j : Fin (n - 1), T j l * z₀ j k
  let e : Fin (n - 1) → Fin n → ℝ := fun l => ∑ j : Fin (n - 1), (T j l : ℝ) • e₀ j
  let bStar : Fin (n - 1) → Fin n → ℝ := fun l k => gramSchmidt e l k * Real.sqrt (q k)
  -- Helper: `e l k = wProjOff q vR (z l) k / √(q k)`
  have he_eq : ∀ (l : Fin (n - 1)) (k : Fin n),
      e l k = wProjOff q vR (fun s => (z l s : ℝ)) k / Real.sqrt (q k) := by
    intro l k
    have hz_eq : (fun s : Fin n => (z l s : ℝ)) =
        ∑ j : Fin (n - 1), (T j l : ℝ) • (fun s : Fin n => (z₀ j s : ℝ)) := by
      ext s; simp [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz_eq, wProjOff_sum]
    simp only [e, e₀, Finset.sum_apply, wProjOff_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- `e` is linearly independent (since `|T.det| = 1` and `e₀` is LI)
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : ∑ j : Fin (n - 1), ((T.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j = 0 := by
      have h1 : ∑ j : Fin (n - 1), ((T.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j =
          ∑ l : Fin (n - 1), c l • e l := by
        ext k
        simp only [e, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hc]
    have hTc0 : (T.map (Int.cast : ℤ → ℝ)).mulVec c = 0 := by
      ext j
      exact Fintype.linearIndependent_iff.mp he₀_li _ hcomb j
    have hTR_det : (T.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have hmap : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := ((Int.castRingHom ℝ).map_det T).symm
      rw [hmap]
      have hne : T.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hT_det; omega
      exact_mod_cast hne
    by_contra hne
    push Not at hne
    have hc_ne : c ≠ 0 := fun h0 => by rcases hne with ⟨l, hl⟩; exact hl (congrFun h0 l)
    exact hTR_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hTc0⟩)
  -- Determinant `|(borderedBasis vR z).det| = 1` via block-diagonal `BT * borderedBasis vR z₀`
  have hdet_z : |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 := by
    let BT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
      if hr : r.1 = 0 then (if c.1 = 0 then 1 else 0)
      else if hc : c.1 = 0 then 0
      else (T ⟨c.1 - 1, by omega⟩ ⟨r.1 - 1, by omega⟩ : ℝ)
    have hmul : BT * borderedBasis vR (fun i k => (z₀ i k : ℝ)) =
        borderedBasis vR (fun i k => (z i k : ℝ)) := by
      ext r k
      rw [Matrix.mul_apply]
      by_cases hr : r.1 = 0
      · have hterm : ∀ c : Fin n, BT r c * borderedBasis vR (fun i k => (z₀ i k : ℝ)) c k =
            if c = ⟨0, hn1⟩ then vR k else 0 := fun c => by
          by_cases hc : c.1 = 0
          · have hc0 : c = ⟨0, hn1⟩ := Fin.ext hc
            subst hc0
            simp [BT, hr, borderedBasis]
          · have hne : c ≠ ⟨0, hn1⟩ := fun h => hc (congrArg Fin.val h)
            simp [BT, hr, hc, hne]
        simp_rw [hterm]
        simp [borderedBasis, hr]
      · simp only [borderedBasis, Matrix.of_apply, hr, ↓reduceDIte, z, Int.cast_sum, Int.cast_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
        have h0 : BT r ⟨0, hn1⟩ *
            (if h : (⟨0, hn1⟩ : Fin n).1 = 0 then vR else fun k => (z₀ ⟨(⟨0, hn1⟩ : Fin n).1 - 1, by omega⟩ k : ℝ)) k = 0 := by
          simp [BT, hr]
        rw [h0, zero_add]
        refine Finset.sum_bij (fun c hc => ⟨c.1 - 1, by
            have : c.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc).1 (Fin.ext h0)
            have := c.isLt
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have h1 : c₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₁).1 (Fin.ext h0)
            have h2 : c₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun c hc => by
            have h1 : c.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc).1 (Fin.ext h0)
            simp only [BT, Matrix.of_apply, hr, h1, ↓reduceDIte])
    -- Compute `BT.det = (T.map Int.cast)ᵀ.det` by cofactor expansion on row `0`
    have hBT_det : |BT.det| = 1 := by
      have hsucc : n - 1 + 1 = n := by omega
      let eIdx : Fin (n - 1 + 1) ≃ Fin n := finCongr hsucc
      let BT' : Matrix (Fin (n - 1 + 1)) (Fin (n - 1 + 1)) ℝ := BT.submatrix eIdx eIdx
      have hdet_eq : BT'.det = BT.det := Matrix.det_reindex_self eIdx.symm BT
      rw [← hdet_eq, Matrix.det_succ_row_zero]
      have h0_only : ∀ j : Fin (n - 1 + 1),
          (-1 : ℝ) ^ (j : ℕ) * BT' 0 j * (BT'.submatrix Fin.succ j.succAbove).det =
          if j = 0 then (BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove).det else 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have h00 : BT' 0 0 = 1 := by simp [BT', BT, eIdx]
          simp [h00]
        · have hjv : (eIdx j).1 ≠ 0 := fun h0 => hj (eIdx.injective (Fin.ext (by simpa [eIdx] using h0)))
          have h0j : BT' 0 j = 0 := by
            have h0v : (eIdx 0).1 = 0 := by simp [eIdx]
            simp only [BT', BT, Matrix.submatrix_apply, Matrix.of_apply, h0v, hjv, ↓reduceDIte, ↓reduceIte]
          simp [hj, h0j]
      simp only [h0_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsub_eq : BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove =
          (T.map (Int.cast : ℤ → ℝ))ᵀ := by
        ext r c
        have hrne : (eIdx r.succ).1 ≠ 0 := by simp [eIdx]
        have hcne : (eIdx c.succ).1 ≠ 0 := by simp [eIdx]
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, BT', BT, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.map_apply, hrne, hcne, ↓reduceDIte]
        congr 1
      rw [hsub_eq, Matrix.det_transpose]
      have hmap : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := ((Int.castRingHom ℝ).map_det T).symm
      rw [hmap, ← Int.cast_abs, hT_det, Int.cast_one]
    rw [← hmul, Matrix.det_mul, abs_mul, hBT_det, hB0_det, mul_one]
  -- Weighted inner products of `bStar` match Euclidean `dotVec` of `gramSchmidt e`
  have hwInner_bStar : ∀ i k : Fin (n - 1),
      wInner q (bStar i) (bStar k) = dotVec (gramSchmidt e i) (gramSchmidt e k) := by
    intro i k
    unfold wInner dotVec
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [bStar]
    have hsq : Real.sqrt (q s) * Real.sqrt (q s) = q s := Real.mul_self_sqrt (hq s).le
    have hne : q s ≠ 0 := (hq s).ne'
    calc gramSchmidt e i s * Real.sqrt (q s) * (gramSchmidt e k s * Real.sqrt (q s)) / q s
        = gramSchmidt e i s * gramSchmidt e k s * (Real.sqrt (q s) * Real.sqrt (q s)) / q s := by ring
      _ = gramSchmidt e i s * gramSchmidt e k s := by rw [hsq, mul_div_cancel_right₀ _ hne]
  have hwNormSq_bStar : ∀ i : Fin (n - 1), wNormSq q (bStar i) = normSq (gramSchmidt e i) :=
    fun i => hwInner_bStar i i
  refine ⟨z, bStar, hdet_z, ?_, ?_, ?_⟩
  · intro i k hik
    rw [hwInner_bStar, gramSchmidt_orthog he_li (Fin.ne_of_lt hik)]
  · intro k
    -- `wProjOff q vR (z k) - bStar k` comes from `e k - gramSchmidt e k = ∑_{i < k} coeff • gramSchmidt e i`
    -- and each `gramSchmidt e i` lies in `span {e j : j ≤ i}` (`gramSchmidt_mem_span`)!
    have hdiff_e : e k - gramSchmidt e k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0 := by
      have h := eq_sum_gramSchmidt e k
      exact (eq_sub_of_add_eq' h.symm).symm
    have hmul_sqrt : wProjOff q vR (fun s => (z k s : ℝ)) - bStar k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then
          gsCoeff e k i • (fun s => gramSchmidt e i s * Real.sqrt (q s)) else 0 := by
      ext s
      have hek : wProjOff q vR (fun m => (z k m : ℝ)) s = e k s * Real.sqrt (q s) := by
        rw [he_eq k s, div_mul_cancel₀ _ (hsq_pos s).ne']
      have hd := congrFun hdiff_e s
      simp only [Pi.sub_apply, Finset.sum_apply] at hd ⊢
      calc wProjOff q vR (fun m => (z k m : ℝ)) s - bStar k s
          = (e k s - gramSchmidt e k s) * Real.sqrt (q s) := by rw [hek]; dsimp [bStar]; ring
        _ = (∑ i : Fin (n - 1), (if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0) s) *
              Real.sqrt (q s) := by rw [hd]
        _ = ∑ i : Fin (n - 1),
              (if i.1 < k.1 then gsCoeff e k i • (fun m => gramSchmidt e i m * Real.sqrt (q m)) else 0) s := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i.1 < k.1 <;> simp [hik, mul_assoc]
    rw [hmul_sqrt]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.1 < k.1
    · simp only [hik, ↓reduceIte]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨μ, _, hμ0, hgs_span⟩ := gramSchmidt_mem_span e i
      have hvec : (fun s : Fin n => gramSchmidt e i s * Real.sqrt (q s)) =
          ∑ j : Fin (n - 1), μ j • wProjOff q vR (fun m => (z j m : ℝ)) := by
        ext s
        have hgs_s := congrFun hgs_span s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgs_s ⊢
        rw [hgs_s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he_eq j s]
        field_simp [(hsq_pos s).ne']
      rw [hvec]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j.1 ≤ i.1
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨j, show j < k from Fin.lt_def.mpr (by omega), rfl⟩
      · have h0 : μ j = 0 := hμ0 j (by omega)
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · simp only [hik, ↓reduceIte]
      exact Submodule.zero_mem _
  · intro i hi
    rw [hwNormSq_bStar, hwNormSq_bStar]
    have hkz := hT_kz i hi
    linarith

/-- Gram–Schmidt on a prefix `Fin m` agrees with Gram–Schmidt on `Fin d` (`m ≤ d`). -/
private theorem gramSchmidt_prefix_eq {n m d : ℕ} (hmd : m ≤ d)
    (e : Fin d → Fin n → ℝ) (i : Fin m) :
    gramSchmidt (fun j : Fin m => e ⟨j.1, by omega⟩) i = gramSchmidt e ⟨i.1, by omega⟩ := by
  have main : ∀ (k : ℕ) (hk : k < m),
      gramSchmidt (fun j : Fin m => e ⟨j.1, by omega⟩) ⟨k, hk⟩ = gramSchmidt e ⟨k, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      ext coord
      rw [gramSchmidt_apply, gramSchmidt_apply]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < m)]
      have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 < m),
          (if j.1 < k then
            gsCoeff e ⟨k, by omega⟩ j * gramSchmidt e j coord
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hge : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
        have hnot : ¬ j.1 < k := by omega
        simp [hnot]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by
          by_cases hji : j.1 < k
          · simp only [hji, ↓reduceIte, gsCoeff]
            have hrec := ih j.1 hji j.isLt
            rw [hrec]
          · simp [hji])
  exact main i.1 i.isLt

/-- **General Dual-Annihilating Weighted KZ Flag Existence (`exists_kz_flag_weighted_ortho_dual`):**
For ANY primitive positive `v : Fin n → ℕ` (`2 ≤ n`), ANY `m, r` with `m + r = n - 1`, ANY
positive weights `q`, and ANY `r` integer dual vectors `h : Fin r → Fin n → ℤ`, constructs a
unimodular integer extension `z : Fin (n - 1) → Fin n → ℤ` (`|(borderedBasis v z).det| = 1`)
and `wInner q`-orthogonal Gram–Schmidt vectors `bStar` such that:
1. The first `m` vectors `z 0, ..., z (m - 1)` are annihilated by ALL `h a` (`∑ k, h a k * z j k = 0`),
2. `bStar` is `wInner q`-orthogonal and satisfies the full Gram–Schmidt span property `hgs`,
3. The first `m` projected Gram–Schmidt norms satisfy KZ reduction `3 * t_i ≤ 4 * t_{i+1}`. -/
theorem exists_kz_flag_weighted_ortho_dual {n r m : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (_hv : ∀ k, 0 < v k) (hprim : speedGcd v = 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (h : Fin r → Fin n → ℤ) :
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        3 * wNormSq q (bStar ⟨i.1, by omega⟩) ≤ 4 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩)) := by
  have hn1 : 1 ≤ n := by omega
  have hprimZ : Finset.univ.gcd (fun i : Fin n => ((v i : ℤ)).natAbs) = 1 := by
    simpa [speedGcd] using hprim
  obtain ⟨W, hW_det, hW_col0⟩ :=
    exists_unimodular_with_first_col hn1 (fun i => (v i : ℤ)) hprimZ
  let z₀ : Fin (n - 1) → Fin n → ℤ := fun j k => W k ⟨j.1 + 1, by omega⟩
  have hB0_eq : borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ)) =
      (W.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext r₀ c₀
    unfold borderedBasis
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply]
    by_cases hr₀ : r₀.1 = 0
    · simp only [hr₀, ↓reduceDIte]
      have h0 : r₀ = ⟨0, hn1⟩ := Fin.ext hr₀
      rw [h0, hW_col0 c₀]; simp
    · simp only [hr₀, ↓reduceDIte, z₀]
      have hidx : (⟨r₀.1 - 1 + 1, by have := r₀.isLt; omega⟩ : Fin n) = r₀ :=
        Fin.ext (by dsimp; have := r₀.isLt; omega)
      rw [hidx]
  have hB0_det : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ))).det| = 1 := by
    rw [hB0_eq, Matrix.det_transpose]
    have hmap : (W.map (Int.cast : ℤ → ℝ)).det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap, ← Int.cast_abs, hW_det, Int.cast_one]
  -- Step 1: Annihilate `h` on the first `m = n - 1 - r` basis vectors via `exists_unimodular_annihilating`
  let A : Matrix (Fin r) (Fin (n - 1)) ℤ := Matrix.of fun a j => ∑ k : Fin n, h a k * z₀ j k
  obtain ⟨U, hU_det, hU_ann⟩ := exists_unimodular_annihilating (r := r) (d := n - 1) (by omega) A
  let z₁ : Fin (n - 1) → Fin n → ℤ := fun l k => ∑ j : Fin (n - 1), U j l * z₀ j k
  have hz₁_ann : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z₁ ⟨j.1, by omega⟩ k = 0 := by
    intro a j
    have h1 := hU_ann a ⟨j.1, by omega⟩
    rw [Matrix.mul_apply] at h1
    have hEq : ∑ k : Fin n, h a k * z₁ ⟨j.1, by omega⟩ k =
        ∑ l : Fin (n - 1), A a l * U l ⟨j.1, by omega⟩ := by
      simp only [z₁, A, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hEq]
    exact h1
  -- Step 2: Weighted projections of `z₁` are linearly independent over `ℝ`
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hsq_pos : ∀ k, 0 < Real.sqrt (q k) := fun k => Real.sqrt_pos.mpr (hq k)
  let e₀ : Fin (n - 1) → Fin n → ℝ :=
    fun j k => wProjOff q vR (fun s => (z₀ j s : ℝ)) k / Real.sqrt (q k)
  have he₀_li : LinearIndependent ℝ e₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj0 : wProjOff q vR (∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))) = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀] at hk
      rw [wProjOff_sum]
      simp only [Finset.sum_apply, wProjOff_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hdiv : (∑ j : Fin (n - 1), c j * wProjOff q vR (fun s => (z₀ j s : ℝ)) k) /
          Real.sqrt (q k) = 0 := by
        rw [Finset.sum_div]; simpa [mul_div_assoc] using hk
      exact (div_eq_zero_iff.mp hdiv).resolve_right (hsq_pos k).ne'
    set y : Fin n → ℝ := ∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))
    set α : ℝ := wInner q y vR / wNormSq q vR
    have hy_eq : y = α • vR := by
      ext k
      have hk := congrFun hproj0 k
      simp only [wProjOff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    let u : Fin n → ℝ := fun r₀ => if h0 : r₀.1 = 0 then -α else c ⟨r₀.1 - 1, by omega⟩
    have hu_vec : u ᵥ* borderedBasis vR (fun i k => (z₀ i k : ℝ)) = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
      have h0 : u ⟨0, hn1⟩ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨0, hn1⟩ k = -α * vR k := by
        simp [u, borderedBasis]
      have hrest : ∑ r₀ ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n),
          u r₀ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) r₀ k = y k := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_bij (fun r₀ hr₀ => ⟨r₀.1 - 1, by
            have : r₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₀).1 (Fin.ext h0)
            have := r₀.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h => by
            have h1 : r₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₁).1 (Fin.ext h0)
            have h2 : r₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun r₀ hr₀ => by
            have h1 : r₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₀).1 (Fin.ext h0)
            simp [u, borderedBasis, h1])
      rw [h0, hrest, hy_eq, Pi.smul_apply, smul_eq_mul]; ring
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hB0_det; norm_num at hB0_det
    intro j
    have hj := congrFun hu0 ⟨j.1 + 1, by omega⟩
    have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    simpa [u, hne] using hj
  let e₁ : Fin (n - 1) → Fin n → ℝ := fun l => ∑ j : Fin (n - 1), (U j l : ℝ) • e₀ j
  have he₁_li : LinearIndependent ℝ e₁ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : ∑ j : Fin (n - 1), ((U.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j = 0 := by
      have h1 : ∑ j : Fin (n - 1), ((U.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j =
          ∑ l : Fin (n - 1), c l • e₁ l := by
        ext k
        simp only [e₁, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hc]
    have hUc0 : (U.map (Int.cast : ℤ → ℝ)).mulVec c = 0 := by
      ext j; exact Fintype.linearIndependent_iff.mp he₀_li _ hcomb j
    have hUR_det : (U.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have hmap : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
      rw [hmap]
      have hne : U.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hU_det; omega
      exact_mod_cast hne
    by_contra hne; push Not at hne
    have hc_ne : c ≠ 0 := fun h0 => by rcases hne with ⟨l, hl⟩; exact hl (congrFun h0 l)
    exact hUR_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hUc0⟩)
  -- Step 3: KZ-reduce ONLY the first `m` projected vectors `e₁_head`!
  let e₁_head : Fin m → Fin n → ℝ := fun j => e₁ ⟨j.1, by omega⟩
  have he₁_head_li : LinearIndependent ℝ e₁_head :=
    he₁_li.comp (fun j : Fin m => ⟨j.1, by omega⟩) (fun a b h => Fin.ext (Fin.mk.inj h))
  obtain ⟨Tm, hTm_det, hTm_kz⟩ := exists_kz_basis e₁_head he₁_head_li
  -- Embed `Tm` into `T_blk ∈ GL_{n-1}(ℤ)` as top-left `m × m` block and `1` on bottom-right `r × r`
  let eMR : Fin m ⊕ Fin r ≃ Fin (n - 1) := finSumFinEquiv.trans (finCongr hmr)
  let T_blk : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.reindex eMR eMR (Matrix.fromBlocks Tm 0 0 (1 : Matrix (Fin r) (Fin r) ℤ))
  have hTblk_det : |T_blk.det| = 1 := by
    dsimp only [T_blk]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hTm_det
  have hTblk_head : ∀ (j : Fin (n - 1)) (l : Fin m),
      T_blk j ⟨l.1, by omega⟩ = if hj : j.1 < m then Tm ⟨j.1, hj⟩ l else 0 := by
    intro j l
    dsimp only [T_blk]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hl_eq : eMR.symm ⟨l.1, by omega⟩ = Sum.inl l := by
      apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_left]
    rw [hl_eq]
    by_cases hj : j.1 < m
    · have hj_eq : eMR.symm j = Sum.inl ⟨j.1, hj⟩ := by
        apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_left]
      rw [hj_eq]; simp [hj]
    · have hj_eq : eMR.symm j = Sum.inr ⟨j.1 - m, by omega⟩ := by
        apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_right]; omega
      rw [hj_eq]; simp [hj]
  -- Combine `T := U * T_blk` (unimodular in `GL_{n-1}(ℤ)`)!
  let T : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := U * T_blk
  have hT_det : |T.det| = 1 := by
    rw [Matrix.det_mul, abs_mul, hU_det, hTblk_det, mul_one]
  let z : Fin (n - 1) → Fin n → ℤ := fun l k => ∑ j : Fin (n - 1), T j l * z₀ j k
  have hz_eq_z₁ : ∀ l k, z l k = ∑ j : Fin (n - 1), T_blk j l * z₁ j k := by
    intro l k
    simp only [z, z₁, T, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  let e : Fin (n - 1) → Fin n → ℝ := fun l => ∑ j : Fin (n - 1), (T j l : ℝ) • e₀ j
  have he_eq_e₁ : ∀ l, e l = ∑ j : Fin (n - 1), (T_blk j l : ℝ) • e₁ j := by
    intro l; ext k
    simp only [e, e₁, T, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have he_head_eq : ∀ l : Fin m, e ⟨l.1, by omega⟩ = ∑ j : Fin m, (Tm j l : ℝ) • e₁_head j := by
    intro l
    rw [he_eq_e₁]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n - 1) => j.1 < m)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => ¬ j.1 < m),
        (T_blk j ⟨l.1, by omega⟩ : ℝ) • e₁ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hge : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
      rw [hTblk_head j l]; simp [hge]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
        rw [hTblk_head j l]; simp [hlt, e₁_head])
  let bStar : Fin (n - 1) → Fin n → ℝ := fun l k => gramSchmidt e l k * Real.sqrt (q k)
  have he_eq : ∀ (l : Fin (n - 1)) (k : Fin n),
      e l k = wProjOff q vR (fun s => (z l s : ℝ)) k / Real.sqrt (q k) := by
    intro l k
    have hz_eq : (fun s : Fin n => (z l s : ℝ)) =
        ∑ j : Fin (n - 1), (T j l : ℝ) • (fun s : Fin n => (z₀ j s : ℝ)) := by
      ext s; simp [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz_eq, wProjOff_sum]
    simp only [e, e₀, Finset.sum_apply, wProjOff_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : ∑ j : Fin (n - 1), ((T.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j = 0 := by
      have h1 : ∑ j : Fin (n - 1), ((T.map (Int.cast : ℤ → ℝ)).mulVec c j) • e₀ j =
          ∑ l : Fin (n - 1), c l • e l := by
        ext k
        simp only [e, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hc]
    have hTc0 : (T.map (Int.cast : ℤ → ℝ)).mulVec c = 0 := by
      ext j; exact Fintype.linearIndependent_iff.mp he₀_li _ hcomb j
    have hTR_det : (T.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have hmap : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := ((Int.castRingHom ℝ).map_det T).symm
      rw [hmap]
      have hne : T.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hT_det; omega
      exact_mod_cast hne
    by_contra hne; push Not at hne
    have hc_ne : c ≠ 0 := fun h0 => by rcases hne with ⟨l, hl⟩; exact hl (congrFun h0 l)
    exact hTR_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hTc0⟩)
  have hdet_z : |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 := by
    let BT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r₀ c₀ =>
      if hr₀ : r₀.1 = 0 then (if c₀.1 = 0 then 1 else 0)
      else if hc₀ : c₀.1 = 0 then 0
      else (T ⟨c₀.1 - 1, by omega⟩ ⟨r₀.1 - 1, by omega⟩ : ℝ)
    have hmul : BT * borderedBasis vR (fun i k => (z₀ i k : ℝ)) =
        borderedBasis vR (fun i k => (z i k : ℝ)) := by
      ext r₀ k
      rw [Matrix.mul_apply]
      by_cases hr₀ : r₀.1 = 0
      · have hterm : ∀ c₀ : Fin n, BT r₀ c₀ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) c₀ k =
            if c₀ = ⟨0, hn1⟩ then vR k else 0 := fun c₀ => by
          by_cases hc₀ : c₀.1 = 0
          · have hc0 : c₀ = ⟨0, hn1⟩ := Fin.ext hc₀
            subst hc0; simp [BT, hr₀, borderedBasis]
          · have hne : c₀ ≠ ⟨0, hn1⟩ := fun h => hc₀ (congrArg Fin.val h)
            simp [BT, hr₀, hc₀, hne]
        simp_rw [hterm]; simp [borderedBasis, hr₀]
      · simp only [borderedBasis, Matrix.of_apply, hr₀, ↓reduceDIte, z, Int.cast_sum, Int.cast_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
        have h0 : BT r₀ ⟨0, hn1⟩ *
            (if h0 : (⟨0, hn1⟩ : Fin n).1 = 0 then vR else fun k => (z₀ ⟨(⟨0, hn1⟩ : Fin n).1 - 1, by omega⟩ k : ℝ)) k = 0 := by
          simp [BT, hr₀]
        rw [h0, zero_add]
        refine Finset.sum_bij (fun c₀ hc₀ => ⟨c₀.1 - 1, by
            have : c₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₀).1 (Fin.ext h0)
            have := c₀.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have h1 : c₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₁).1 (Fin.ext h0)
            have h2 : c₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun c₀ hc₀ => by
            have h1 : c₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₀).1 (Fin.ext h0)
            simp only [BT, Matrix.of_apply, hr₀, h1, ↓reduceDIte])
    have hBT_det : |BT.det| = 1 := by
      have hsucc : n - 1 + 1 = n := by omega
      let eIdx : Fin (n - 1 + 1) ≃ Fin n := finCongr hsucc
      let BT' : Matrix (Fin (n - 1 + 1)) (Fin (n - 1 + 1)) ℝ := BT.submatrix eIdx eIdx
      have hdet_eq : BT'.det = BT.det := Matrix.det_reindex_self eIdx.symm BT
      rw [← hdet_eq, Matrix.det_succ_row_zero]
      have h0_only : ∀ j : Fin (n - 1 + 1),
          (-1 : ℝ) ^ (j : ℕ) * BT' 0 j * (BT'.submatrix Fin.succ j.succAbove).det =
          if j = 0 then (BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove).det else 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have h00 : BT' 0 0 = 1 := by simp [BT', BT, eIdx]
          simp [h00]
        · have hjv : (eIdx j).1 ≠ 0 := fun h0 => hj (eIdx.injective (Fin.ext (by simpa [eIdx] using h0)))
          have h0j : BT' 0 j = 0 := by
            have h0v : (eIdx 0).1 = 0 := by simp [eIdx]
            simp only [BT', BT, Matrix.submatrix_apply, Matrix.of_apply, h0v, hjv, ↓reduceDIte, ↓reduceIte]
          simp [hj, h0j]
      simp only [h0_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsub_eq : BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove =
          (T.map (Int.cast : ℤ → ℝ))ᵀ := by
        ext r₀ c₀
        have hrne : (eIdx r₀.succ).1 ≠ 0 := by simp [eIdx]
        have hcne : (eIdx c₀.succ).1 ≠ 0 := by simp [eIdx]
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, BT', BT, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.map_apply, hrne, hcne, ↓reduceDIte]
        congr 1
      rw [hsub_eq, Matrix.det_transpose]
      have hmap : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := ((Int.castRingHom ℝ).map_det T).symm
      rw [hmap, ← Int.cast_abs, hT_det, Int.cast_one]
    rw [← hmul, Matrix.det_mul, abs_mul, hBT_det, hB0_det, mul_one]
  have hwInner_bStar : ∀ i k : Fin (n - 1),
      wInner q (bStar i) (bStar k) = dotVec (gramSchmidt e i) (gramSchmidt e k) := by
    intro i k; unfold wInner dotVec
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [bStar]
    have hsq : Real.sqrt (q s) * Real.sqrt (q s) = q s := Real.mul_self_sqrt (hq s).le
    calc gramSchmidt e i s * Real.sqrt (q s) * (gramSchmidt e k s * Real.sqrt (q s)) / q s
        = gramSchmidt e i s * gramSchmidt e k s * (Real.sqrt (q s) * Real.sqrt (q s)) / q s := by ring
      _ = gramSchmidt e i s * gramSchmidt e k s := by rw [hsq, mul_div_cancel_right₀ _ (hq s).ne']
  have hwNormSq_bStar : ∀ i : Fin (n - 1), wNormSq q (bStar i) = normSq (gramSchmidt e i) :=
    fun i => hwInner_bStar i i
  refine ⟨z, bStar, hdet_z, ?_, ?_, ?_, ?_⟩
  · -- Annihilation `∀ a j, ∑ k, h a k * z j k = 0`
    intro a l
    have hsum : ∑ k : Fin n, h a k * z ⟨l.1, by omega⟩ k =
        ∑ j : Fin (n - 1), T_blk j ⟨l.1, by omega⟩ * (∑ k : Fin n, h a k * z₁ j k) := by
      simp_rw [hz_eq_z₁, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hTblk_head j l]
    split_ifs with hj
    · rw [hz₁_ann a ⟨j.1, hj⟩, mul_zero]
    · simp
  · intro i k hik
    rw [hwInner_bStar, gramSchmidt_orthog he_li (Fin.ne_of_lt hik)]
  · intro k
    have hdiff_e : e k - gramSchmidt e k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0 := by
      have h := eq_sum_gramSchmidt e k
      exact (eq_sub_of_add_eq' h.symm).symm
    have hmul_sqrt : wProjOff q vR (fun s => (z k s : ℝ)) - bStar k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then
          gsCoeff e k i • (fun s => gramSchmidt e i s * Real.sqrt (q s)) else 0 := by
      ext s
      have hek : wProjOff q vR (fun m => (z k m : ℝ)) s = e k s * Real.sqrt (q s) := by
        rw [he_eq k s, div_mul_cancel₀ _ (hsq_pos s).ne']
      have hd := congrFun hdiff_e s
      simp only [Pi.sub_apply, Finset.sum_apply] at hd ⊢
      calc wProjOff q vR (fun m => (z k m : ℝ)) s - bStar k s
          = (e k s - gramSchmidt e k s) * Real.sqrt (q s) := by rw [hek]; dsimp [bStar]; ring
        _ = (∑ i : Fin (n - 1), (if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0) s) *
              Real.sqrt (q s) := by rw [hd]
        _ = ∑ i : Fin (n - 1),
              (if i.1 < k.1 then gsCoeff e k i • (fun m => gramSchmidt e i m * Real.sqrt (q m)) else 0) s := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i.1 < k.1 <;> simp [hik, mul_assoc]
    rw [hmul_sqrt]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.1 < k.1
    · simp only [hik, ↓reduceIte]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨μ, _, hμ0, hgs_span⟩ := gramSchmidt_mem_span e i
      have hvec : (fun s : Fin n => gramSchmidt e i s * Real.sqrt (q s)) =
          ∑ j : Fin (n - 1), μ j • wProjOff q vR (fun m => (z j m : ℝ)) := by
        ext s
        have hgs_s := congrFun hgs_span s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgs_s ⊢
        rw [hgs_s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he_eq j s]; field_simp [(hsq_pos s).ne']
      rw [hvec]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j.1 ≤ i.1
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨j, show j < k from Fin.lt_def.mpr (by omega), rfl⟩
      · rw [hμ0 j (by omega), zero_smul]; exact Submodule.zero_mem _
    · simp only [hik, ↓reduceIte]; exact Submodule.zero_mem _
  · -- KZ ratios on the first `m` projected Gram–Schmidt vectors via `gramSchmidt_prefix_eq`!
    intro i hi
    rw [hwNormSq_bStar, hwNormSq_bStar]
    have hpre1 := gramSchmidt_prefix_eq (by omega : m ≤ n - 1) e i
    have hpre2 := gramSchmidt_prefix_eq (by omega : m ≤ n - 1) e ⟨i.1 + 1, hi⟩
    have hfun : (fun j : Fin m => e ⟨j.1, by omega⟩) =
        (fun l : Fin m => ∑ j : Fin m, (Tm j l : ℝ) • e₁_head j) := funext he_head_eq
    rw [← hpre1, ← hpre2, hfun]
    have hkz := hTm_kz i hi
    linarith

end KZFlag

/-! ## §2  Unconditional `flagFdelta n j 0` (`a = 0`) Prefix Bound -/

section UnconditionalBasePrefix

/-- **Unconditional `a = 0` Prefix Sum Lower Bound (`flagFdelta_zero_lt_prefix_sum`):**
Assuming only `hprev : ∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))` and any counterexample `v`
with unimodular flag `(z, bStar)`, EVERY prefix `1 ≤ j ≤ n - 1` satisfies
`flagFdelta n j 0 < ∑ i : Fin j, wNormSq q (bStar i)` with ZERO coloop or R++ assumptions! -/
theorem flagFdelta_zero_lt_prefix_sum {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    ((Staged.flagFdelta n j 0 : ℚ) : ℝ) <
      ∑ i : Fin j, wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩) := by
  let B : Fin (j + 1) → Fin n → ℚ := fun r s =>
    if hr : r.1 = 0 then (v s : ℚ) else (z ⟨r.1 - 1, by omega⟩ s : ℚ)
  let VQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range B)
  -- `B` is `ℚ`-linearly independent because its rows are a subset of the rows of `borderedBasis v z`
  have hB_li : LinearIndependent ℚ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : Fin n → ℝ := fun r =>
      if hr : r.1 < j + 1 then (c ⟨r.1, hr⟩ : ℝ) else 0
    have hu_vec : u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hcast : ((∑ r : Fin (j + 1), c r * B r s : ℚ) : ℝ) = 0 := by
        have hs := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
        rw [hs, Rat.cast_zero]
      simp only [Rat.cast_sum, Rat.cast_mul] at hcast
      rw [← hcast]
      -- Sum over `r : Fin n` with `r.1 < j + 1` matches `Fin (j + 1)`
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot : ¬ r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          simp only [u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt : r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [u, borderedBasis, Matrix.of_apply, B, hr0, Nat.succ_pos, ↓reduceDIte, Rat.cast_natCast]
          · simp only [u, hlt, borderedBasis, Matrix.of_apply, B, hr0, ↓reduceDIte, Rat.cast_intCast])
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hdet
      norm_num at hdet
    intro r
    have hr := congrFun hu0 ⟨r.1, by omega⟩
    simp only [u, r.2, ↓reduceDIte, Pi.zero_apply] at hr
    exact_mod_cast hr
  have hVQ_dim : Module.finrank ℚ VQ = j + 1 := by
    rw [finrank_span_eq_card hB_li, Fintype.card_fin]
  have hnovan : ∀ s : Fin n, ∃ y ∈ VQ, y s ≠ 0 := by
    intro s
    refine ⟨B ⟨0, Nat.succ_pos j⟩, Submodule.subset_span ⟨⟨0, Nat.succ_pos j⟩, rfl⟩, ?_⟩
    simp only [B, ↓reduceDIte]
    exact Nat.cast_ne_zero.mpr (hv.1 s).ne'
  obtain ⟨k_sep, c_sep, y_sep, hy_mem, hdist⟩ :=
    exists_separated_on_rational_subspace (q := j + 1) (n := n) (by omega) (by omega)
      (fun m hm => hprev m (by omega)) VQ hVQ_dim hnovan
  let θ : Fin n → ℝ := fun s => ∑ r : Fin k_sep, c_sep r * (y_sep r s : ℝ)
  have hθ_span : θ ∈ Submodule.span ℝ (insert (fun s => (v s : ℝ))
      (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))) := by
    have hmem_one : ∀ r : Fin k_sep, (fun s => (y_sep r s : ℝ)) ∈
        Submodule.span ℝ (insert (fun s => (v s : ℝ))
          (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))) := by
      intro r
      have hmr := hy_mem r
      rw [Submodule.mem_span_range_iff_exists_fun] at hmr
      rcases hmr with ⟨a, ha⟩
      have hrew : (fun s : Fin n => (y_sep r s : ℝ)) =
          ∑ t : Fin (j + 1), (a t : ℝ) • (fun s : Fin n => (B t s : ℝ)) := by
        ext s
        have hs := congrFun ha s
        have hcast := congrArg (Rat.cast : ℚ → ℝ) hs
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at hcast ⊢
        exact hcast.symm
      rw [hrew]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      by_cases ht0 : t.1 = 0
      · left; ext s; simp only [B, ht0, ↓reduceDIte, Rat.cast_natCast]
      · right; exact ⟨⟨t.1 - 1, by have := t.isLt; omega⟩, by ext s; simp only [B, ht0, ↓reduceDIte, Rat.cast_intCast]⟩
    have hθ_eq : θ = ∑ r : Fin k_sep, c_sep r • (fun s : Fin n => (y_sep r s : ℝ)) := by
      ext s; simp [θ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hθ_eq]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hmem_one r)
  have hc_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((n + 2 - (j + 1) : ℕ) : ℝ) := by
    have hle : n + 2 - (j + 1) ≤ n + 1 := by omega
    have hpos : (0 : ℝ) < ((n + 2 - (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 2 - (j + 1))
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  have hclear := FlagGeometry.sum_bStar_gt_clearance (n := n) (m := j) (by omega) hjn hv k₀ hmax
    z bStar horth hgs θ hθ_span hc_ge hdist
  have hF0_eq : ((Staged.flagFdelta n j 0 : ℚ) : ℝ) =
      4 * (1 / ((n + 2 - (j + 1) : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    unfold Staged.flagFdelta Staged.Rq Staged.deltaq Staged.den Staged.gq
    have hsub : ((n + 2 - (j + 1) : ℕ) : ℝ) = (n : ℝ) + 1 - (j : ℝ) := by
      have hle : j + 1 ≤ n + 2 := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hsub]
    push_cast
    ring
  rw [hF0_eq]
  exact hclear

end UnconditionalBasePrefix

/-! ## §3  Parallel-Class Covolume Bound (`parallel_class_prod_le_of_rank_one`) -/

section ParallelClassCovolume

/-- Helper: if `C` is nonempty with `matroidRank V C = 1` and `v ∈ V` satisfies `v i ≠ 0` on `C`,
then every `x ∈ V` is proportional to `v` on `C`. -/
theorem eq_smul_on_of_matroidRank_one {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {C : Finset (Fin n)} (hC_rk : matroidRank V C = 1)
    {v : Fin n → ℝ} (hvV : v ∈ V) {i₀ : Fin n} (hi₀ : i₀ ∈ C) (hv0 : v i₀ ≠ 0)
    {x : Fin n → ℝ} (hxV : x ∈ V) :
    ∀ i ∈ C, x i = (x i₀ / v i₀) * v i := by
  let W : Submodule ℝ (C → ℝ) := V.map (restrictToF C)
  have hW_dim : Module.finrank ℝ W = 1 := hC_rk
  have hvC_mem : restrictToF C v ∈ W := Submodule.mem_map_of_mem hvV
  have hvC_ne : restrictToF C v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i₀, hi₀⟩
    exact hv0 this
  have hspan_eq : Submodule.span ℝ ({restrictToF C v} : Set (C → ℝ)) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvC_mem
    · rw [finrank_span_singleton hvC_ne, hW_dim]
  have hxC_mem : restrictToF C x ∈ Submodule.span ℝ ({restrictToF C v} : Set (C → ℝ)) := by
    rw [hspan_eq]; exact Submodule.mem_map_of_mem hxV
  rcases Submodule.mem_span_singleton.mp hxC_mem with ⟨α, hα⟩
  have hα_eq : α = x i₀ / v i₀ := by
    have hi := congrFun hα ⟨i₀, hi₀⟩
    simp only [Pi.smul_apply, smul_eq_mul, restrictToF] at hi
    exact eq_div_of_mul_eq hv0 hi
  intro i hi
  have hi_eq := congrFun hα ⟨i, hi⟩
  change α * v i = x i at hi_eq
  rw [← hi_eq, hα_eq]

/-- Weighted Gram–Schmidt determinant identity for the `(j + 1) × n` flag matrix `B`:
`(B * diagonal (fun k => (q k)⁻¹) * Bᵀ).det = wNormSq q v * ∏ l : Fin j, wNormSq q (bStar l)`. -/
theorem det_flag_weighted_gram {n j : ℕ} (_hn : 2 ≤ n) (hjn : j ≤ n - 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin (n - 1) → (Fin n → ℤ))
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q v (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff q v (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    let B : Matrix (Fin (j + 1)) (Fin n) ℝ := Matrix.of fun r s =>
      if hr : r.1 = 0 then v s else (z ⟨r.1 - 1, by omega⟩ s : ℝ)
    (B * Matrix.diagonal (fun k => (q k)⁻¹) * Bᵀ).det =
      wNormSq q v * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
  intro B
  -- Every `bStar l` is `wInner q`-orthogonal to `v` (by strong induction using `hgs` and `wInner_wProjOff_v = 0`)
  have hv_orth_proj : ∀ x : Fin n → ℝ, wInner q (wProjOff q v x) v = 0 := by
    intro x
    by_cases hv0 : wNormSq q v = 0
    · have hv_zero : ∀ k, v k = 0 := by
        intro k
        have hsum0 : ∑ i : Fin n, v i ^ 2 / q i = 0 := by
          simpa [wNormSq, wInner, sq] using hv0
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)).mp hsum0 k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm0).resolve_right (hq k).ne')
      simp [wInner, hv_zero]
    · unfold wProjOff wInner
      have h1 : ∑ k : Fin n, (x - (wInner q x v / wNormSq q v) • v) k * v k / q k =
          wInner q x v - wInner q x v / wNormSq q v * wNormSq q v := by
        unfold wNormSq wInner
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      change ∑ k : Fin n, (x - (wInner q x v / wNormSq q v) • v) k * v k / q k = 0
      rw [h1, div_mul_cancel₀ _ hv0, sub_self]
  have hbStar_orth_v : ∀ l : Fin (n - 1), wInner q (bStar l) v = 0 := by
    intro l
    have hmem := hgs l
    have hdiff0 : wInner q (wProjOff q v (fun s => (z l s : ℝ)) - bStar l) v = 0 := by
      refine Submodule.span_induction (p := fun y _ => wInner q y v = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, _, rfl⟩; exact hv_orth_proj _
      · simp [wInner]
      · intro x y _ _ hx hy
        unfold wInner at hx hy ⊢
        calc ∑ k, (x k + y k) * v k / q k
            = (∑ k, x k * v k / q k) + ∑ k, y k * v k / q k := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hx, hy, add_zero]
      · intro c x _ hx
        unfold wInner at hx ⊢
        calc ∑ k, (c * x k) * v k / q k
            = c * ∑ k, x k * v k / q k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hx, mul_zero]
    have hsub : wInner q (wProjOff q v (fun s => (z l s : ℝ)) - bStar l) v =
        wInner q (wProjOff q v (fun s => (z l s : ℝ))) v - wInner q (bStar l) v := by
      unfold wInner
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
    rw [hsub, hv_orth_proj] at hdiff0
    linarith
  -- Construct rows `A : Matrix (Fin (j + 1)) (Fin n) ℝ` with row 0 = `v`, row `l+1` = `bStar l`
  let A : Matrix (Fin (j + 1)) (Fin n) ℝ := Matrix.of fun r s =>
    if hr : r.1 = 0 then v s else bStar ⟨r.1 - 1, by omega⟩ s
  -- By induction on `l`, `wProjOff q v (z l) - bStar l ∈ span { bStar i : i < l }`,
  -- so there exists a lower unitriangular matrix `U` with `B = U * A`!
  have hproj_in_bStar : ∀ m : ℕ, ∀ l : Fin (n - 1), l.1 ≤ m →
      wProjOff q v (fun s => (z l s : ℝ)) ∈
        Submodule.span ℝ (bStar '' {i : Fin (n - 1) | i ≤ l}) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      have hl0 : l.1 = 0 := by omega
      have hmem := hgs l
      have hemp : {i : Fin (n - 1) | i < l} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hlt; have := Fin.lt_def.mp hlt; omega
      rw [hemp, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      have heq : wProjOff q v (fun s => (z l s : ℝ)) = bStar l := sub_eq_zero.mp hmem
      rw [heq]
      exact Submodule.subset_span ⟨l, show l ≤ l from le_rfl, rfl⟩
    | succ m ih =>
      intro l hl
      have hsub_mem : wProjOff q v (fun s => (z l s : ℝ)) - bStar l ∈
          Submodule.span ℝ (bStar '' {i : Fin (n - 1) | i < l}) := by
        have hle : Submodule.span ℝ ((fun i => wProjOff q v (fun s => (z i s : ℝ))) ''
            {i : Fin (n - 1) | i < l}) ≤
            Submodule.span ℝ (bStar '' {i : Fin (n - 1) | i < l}) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          have hil : i.1 ≤ m := by have := Fin.lt_def.mp hi; omega
          have h1 := ih i hil
          have hsub : {t : Fin (n - 1) | t ≤ i} ⊆ {t : Fin (n - 1) | t < l} :=
            fun t ht => lt_of_le_of_lt (show t ≤ i from ht) (show i < l from hi)
          exact Submodule.span_mono (Set.image_mono hsub) h1
        exact hle (hgs l)
      have h1 : wProjOff q v (fun s => (z l s : ℝ)) =
          (wProjOff q v (fun s => (z l s : ℝ)) - bStar l) + bStar l := by abel
      rw [h1]
      have hsub2 : {t : Fin (n - 1) | t < l} ⊆ {t : Fin (n - 1) | t ≤ l} :=
        fun t ht => le_of_lt (show t < l from ht)
      exact Submodule.add_mem _
        (Submodule.span_mono (Set.image_mono hsub2) hsub_mem)
        (Submodule.subset_span ⟨l, show l ≤ l from le_rfl, rfl⟩)
  -- Express every row `r` of `B` as `A r + ∑_{c < r} U r c * A c`
  have hrow_decomp : ∀ r : Fin (j + 1), ∃ u : Fin (j + 1) → ℝ,
      u r = 1 ∧ (∀ c : Fin (j + 1), r < c → u c = 0) ∧
      ∀ s : Fin n, B r s = ∑ c : Fin (j + 1), u c * A c s := by
    intro r
    by_cases hr : r.1 = 0
    · refine ⟨fun c => if c = r then 1 else 0, by simp, fun c hrc => by simp [(ne_of_lt hrc).symm],
        fun s => ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        B, A, Matrix.of_apply, hr, ↓reduceDIte]
    · set l : Fin (n - 1) := ⟨r.1 - 1, by have := r.isLt; omega⟩
      have hsub : wProjOff q v (fun s => (z l s : ℝ)) - bStar l ∈
          Submodule.span ℝ (bStar '' {i : Fin (n - 1) | i < l}) := by
        have hle : Submodule.span ℝ ((fun i => wProjOff q v (fun s => (z i s : ℝ))) ''
            {i : Fin (n - 1) | i < l}) ≤
            Submodule.span ℝ (bStar '' {i : Fin (n - 1) | i < l}) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          have hsub' : {t : Fin (n - 1) | t ≤ i} ⊆ {t : Fin (n - 1) | t < l} :=
            fun t ht => lt_of_le_of_lt (show t ≤ i from ht) (show i < l from hi)
          exact Submodule.span_mono (Set.image_mono hsub')
            (hproj_in_bStar i.1 i le_rfl)
        exact hle (hgs l)
      -- Write `wProjOff q v (z l) - bStar l = ∑_{i < l} coeff i • bStar i`
      have hrange : bStar '' {i : Fin (n - 1) | i < l} =
          Set.range (fun i : {i : Fin (n - 1) // i < l} => bStar i.1) := by
        ext x; simp
      rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hsub
      rcases hsub with ⟨coeff, hcoeff⟩
      let α : ℝ := wInner q (fun s => (z l s : ℝ)) v / wNormSq q v
      let u : Fin (j + 1) → ℝ := fun c =>
        if hc0 : c.1 = 0 then α
        else if hcr : c = r then 1
        else if hlt : c.1 < r.1 then coeff ⟨⟨c.1 - 1, by have := c.isLt; omega⟩, Fin.lt_def.mpr (by dsimp [l]; omega)⟩
        else 0
      refine ⟨u, ?_, ?_, ?_⟩
      · simp only [u, hr, ↓reduceDIte]
      · intro c hrc
        have hc0 : c.1 ≠ 0 := by have := Fin.lt_def.mp hrc; omega
        have hne : c ≠ r := ne_of_gt hrc
        have hnotlt : ¬ c.1 < r.1 := by have := Fin.lt_def.mp hrc; omega
        simp only [u, hc0, hne, hnotlt, ↓reduceDIte]
      · intro s
        have hgs_s := congrFun hcoeff s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, wProjOff] at hgs_s
        -- `B r s = (z l s : ℝ) = α * v s + bStar l s + ∑_{i < l} coeff i * bStar i s`
        have hBr : B r s = α * v s + bStar l s +
            ∑ i : {i : Fin (n - 1) // i < l}, coeff i * bStar i.1 s := by
          have : B r s = (z l s : ℝ) := by simp only [B, Matrix.of_apply, hr, ↓reduceDIte, l]
          rw [this]
          dsimp only [α]
          linarith
        rw [hBr]
        -- Split `∑ c : Fin (j + 1), u c * A c s` into `c = 0`, `c = r`, and `0 < c < r`
        let r0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
        have hr_ne0 : r ≠ r0 := fun h => hr (congrArg Fin.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr_ne0, Finset.mem_univ r⟩)]
        have h0_term : u r0 * A r0 s = α * v s := by
          simp only [u, A, Matrix.of_apply, r0, ↓reduceDIte]
        have hr_term : u r * A r s = bStar l s := by
          simp only [u, A, Matrix.of_apply, hr, ↓reduceDIte, one_mul, l]
        rw [h0_term, hr_term]
        have hrest : ∑ c ∈ (Finset.univ.erase r0).erase r, u c * A c s =
            ∑ i : {i : Fin (n - 1) // i < l}, coeff i * bStar i.1 s := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun c : Fin (j + 1) => c.1 < r.1)]
          have hgt0 : ∑ c ∈ ((Finset.univ.erase r0).erase r).filter (fun c : Fin (j + 1) => ¬ c.1 < r.1),
              u c * A c s = 0 := Finset.sum_eq_zero fun c hc => by
            rcases Finset.mem_filter.mp hc with ⟨hc_er, hnot⟩
            have hne_r : c ≠ r := (Finset.mem_erase.mp hc_er).1
            have hne_0 : c.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1 (Fin.ext h0)
            simp only [u, hne_0, hne_r, hnot, ↓reduceDIte, zero_mul]
          rw [hgt0, add_zero]
          refine Finset.sum_bij (fun c hc =>
              ⟨⟨c.1 - 1, by have := c.isLt; omega⟩, Fin.lt_def.mpr (by
                have hlt := (Finset.mem_filter.mp hc).2
                have hne0 : c.1 ≠ 0 := fun h0 =>
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2).1 (Fin.ext h0)
                change c.1 - 1 < r.1 - 1; omega)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ h => by
              have h1 : c₁.1 ≠ 0 := fun h0 =>
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc₁).1).2).1 (Fin.ext h0)
              have h2 : c₂.1 ≠ 0 := fun h0 =>
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc₂).1).2).1 (Fin.ext h0)
              have hv := congrArg (fun x : {i : Fin (n - 1) // i < l} => x.1.1) h
              dsimp at hv; exact Fin.ext (by omega))
            (fun i _ => ⟨⟨i.1.1 + 1, by have hlt : i.1.1 < r.1 - 1 := Fin.lt_def.mp i.2; have := r.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨
                fun h => by have hv := congrArg Fin.val h; dsimp at hv; have hlt : i.1.1 < r.1 - 1 := Fin.lt_def.mp i.2; omega,
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [r0] at this, Finset.mem_univ _⟩⟩,
                by change i.1.1 + 1 < r.1; have hlt : i.1.1 < r.1 - 1 := Fin.lt_def.mp i.2; omega⟩,
              Subtype.ext (Fin.ext (by simp))⟩)
            (fun c hc => by
              rcases Finset.mem_filter.mp hc with ⟨hc_er, hlt⟩
              have hne_r : c ≠ r := (Finset.mem_erase.mp hc_er).1
              have hne_0 : c.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1 (Fin.ext h0)
              simp only [u, A, Matrix.of_apply, hne_0, hne_r, hlt, ↓reduceDIte])
        rw [hrest]; ring
  choose uRow hu_diag hu_upper hB_eq_uA using hrow_decomp
  let U : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := Matrix.of uRow
  have hB_mul : B = U * A := by
    ext r s
    rw [Matrix.mul_apply, hB_eq_uA r s]
    rfl
  have hU_det : U.det = 1 := by
    have htri : U.IsLowerTriangular := fun r c hrc => hu_upper r c hrc
    rw [Matrix.det_of_isLowerTriangular U htri]
    exact Finset.prod_eq_one fun r _ => hu_diag r
  -- `A * diagonal (fun k => (q k)⁻¹) * Aᵀ` is diagonal!
  let diagVals : Fin (j + 1) → ℝ := fun r =>
    if hr : r.1 = 0 then wNormSq q v else wNormSq q (bStar ⟨r.1 - 1, by have := r.isLt; omega⟩)
  have hA_gram : A * Matrix.diagonal (fun k => (q k)⁻¹) * Aᵀ = Matrix.diagonal diagVals := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    have hsum : ∑ k : Fin n, (∑ i : Fin n, A r₁ i * (if i = k then (q i)⁻¹ else 0)) * A r₂ k =
        wInner q (fun k => A r₁ k) (fun k => A r₂ k) := by
      unfold wInner
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum]
    by_cases heq : r₁ = r₂
    · subst heq
      simp only [↓reduceIte, diagVals]
      by_cases hr : r₁.1 = 0
      · simp only [hr, ↓reduceDIte, wNormSq]; congr 1 <;> (ext k; simp only [A, Matrix.of_apply, hr, ↓reduceDIte])
      · simp only [hr, ↓reduceDIte, wNormSq]; congr 1 <;> (ext k; simp only [A, Matrix.of_apply, hr, ↓reduceDIte])
    · simp only [heq, ↓reduceIte]
      by_cases hr1 : r₁.1 = 0
      · have hr2 : r₂.1 ≠ 0 := fun h => heq (Fin.ext (by omega))
        have hA1 : (fun k => A r₁ k) = v := by ext k; simp only [A, Matrix.of_apply, hr1, ↓reduceDIte]
        have hA2 : (fun k => A r₂ k) = bStar ⟨r₂.1 - 1, by have := r₂.isLt; omega⟩ := by
          ext k; simp only [A, Matrix.of_apply, hr2, ↓reduceDIte]
        rw [hA1, hA2, wInner_comm, hbStar_orth_v]
      · by_cases hr2 : r₂.1 = 0
        · have hA1 : (fun k => A r₁ k) = bStar ⟨r₁.1 - 1, by have := r₁.isLt; omega⟩ := by
            ext k; simp only [A, Matrix.of_apply, hr1, ↓reduceDIte]
          have hA2 : (fun k => A r₂ k) = v := by ext k; simp only [A, Matrix.of_apply, hr2, ↓reduceDIte]
          rw [hA1, hA2, hbStar_orth_v]
        · have hA1 : (fun k => A r₁ k) = bStar ⟨r₁.1 - 1, by have := r₁.isLt; omega⟩ := by
            ext k; simp only [A, Matrix.of_apply, hr1, ↓reduceDIte]
          have hA2 : (fun k => A r₂ k) = bStar ⟨r₂.1 - 1, by have := r₂.isLt; omega⟩ := by
            ext k; simp only [A, Matrix.of_apply, hr2, ↓reduceDIte]
          rw [hA1, hA2]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
          · exact horth (Fin.lt_def.mpr (by dsimp; omega))
          · rw [wInner_comm]; exact horth (Fin.lt_def.mpr (by dsimp; omega))
  have hgram_eq : B * Matrix.diagonal (fun k => (q k)⁻¹) * Bᵀ =
      U * (A * Matrix.diagonal (fun k => (q k)⁻¹) * Aᵀ) * Uᵀ := by
    rw [hB_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    hA_gram, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hdiag0 : diagVals 0 = wNormSq q v := by simp [diagVals]
  rw [hdiag0]
  congr 1

/-- **Parallel-Class Covolume Inequality (`parallel_class_prod_le_of_rank_one`):**
For any nonempty rank-1 coordinate subset `C` of the `j`-th flag subspace `V_j` (`1 ≤ j ≤ n - 1`),
letting `d_div := Finset.gcd C v`, we have:
`(2 : ℝ) ^ (-(j : ℤ)) * classWeightShare u C / (d_div : ℝ) ^ 2 ≤ ∏ l : Fin j, wNormSq q (bStar l)`. -/
theorem parallel_class_prod_le_of_rank_one {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (C : Finset (Fin n)) (hC_ne : C.Nonempty)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1) :
    let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun s => Staged.speedWeight (u s)
    let d_div : ℕ := C.gcd v
    (2 : ℝ) ^ (-(j : ℤ)) * Staged.classWeightShare u C / (d_div : ℝ) ^ 2 ≤
      ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
  classical
  intro u q d_div
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hq_pos : ∀ s, 0 < q s := fun s => Staged.speedWeight_pos (hu s).1 (hu s).2
  have hq_le2 : ∀ s, q s ≤ 2 := fun s => speedWeight_le_two (hu s).1.le (hu s).2
  -- Integer matrix `BZ` and real matrix `B` of the `(j + 1)` flag rows
  let BZ : Matrix (Fin (j + 1)) (Fin n) ℤ := Matrix.of fun r s =>
    if hr : r.1 = 0 then (v s : ℤ) else z ⟨r.1 - 1, by have := r.isLt; omega⟩ s
  let B : Matrix (Fin (j + 1)) (Fin n) ℝ := Matrix.of fun r s => (BZ r s : ℝ)
  set V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
    (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
  have hB_row_mem : ∀ r : Fin (j + 1), (fun s => B r s) ∈ V := by
    intro r
    refine Submodule.subset_span ?_
    by_cases hr : r.1 = 0
    · left; ext s; simp only [B, BZ, Matrix.of_apply, hr, ↓reduceDIte, Int.cast_natCast]
    · right; exact ⟨⟨r.1 - 1, by have := r.isLt; omega⟩, by ext s; simp only [B, BZ, Matrix.of_apply, hr, ↓reduceDIte]⟩
  -- `B` has linearly independent rows, hence column rank `j + 1`!
  have hB_row_li : LinearIndependent ℝ (fun r : Fin (j + 1) => fun s : Fin n => B r s) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w_u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then c ⟨r.1, hr⟩ else 0
    have hw_vec : w_u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          w_u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot := (Finset.mem_filter.mp hr).2
          simp only [w_u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [w_u, borderedBasis, Matrix.of_apply, B, BZ, hr0, Nat.succ_pos, ↓reduceDIte, Int.cast_natCast]
          · simp only [w_u, hlt, borderedBasis, Matrix.of_apply, B, BZ, hr0, ↓reduceDIte])
    have hw0 : w_u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w_u, hne, hw_vec⟩
      rw [hdet0, abs_zero] at hdet
      norm_num at hdet
    intro r
    have hr := congrFun hw0 ⟨r.1, by omega⟩
    simpa only [w_u, Pi.zero_apply, r.isLt, ↓reduceDIte] using hr
  -- Pick `i₀ ∈ C`, extend column `i₀` of `B` to a `(j + 1)`-column basis `insert i₀ J` of `ℝ^(j+1)`!
  rcases hC_ne with ⟨i₀, hi₀⟩
  have hcol_span_top : Submodule.span ℝ (Set.range fun s : Fin n => fun r : Fin (j + 1) => B r s) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrg : Submodule.span ℝ (Set.range fun s : Fin n => fun r : Fin (j + 1) => B r s) =
        LinearMap.range B.mulVecLin := by
      ext y
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
      · rintro ⟨x, rfl⟩; exact ⟨x, by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
    have hrow_rg : Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun s : Fin n => B r s) =
        LinearMap.range Bᵀ.mulVecLin := by
      ext x
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, by ext s; simp [Matrix.vecMul, dotProduct]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, by ext s; simp [Matrix.vecMul, dotProduct]⟩
    rw [hrg, Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      ← hrow_rg, finrank_span_eq_card hB_row_li, Module.finrank_pi, Fintype.card_fin]
  have hcol_i0_ne : (fun r : Fin (j + 1) => B r i₀) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, Nat.succ_pos j⟩
    simp only [B, BZ, Matrix.of_apply, ↓reduceDIte, Int.cast_natCast, Pi.zero_apply] at this
    exact (hv i₀).ne' (Nat.cast_eq_zero.mp this)
  -- Extend `{i₀}` inside `Finset.univ` to a maximal linearly independent column set `I₀` of size `j + 1`
  have hex_basis : ∃ I₀ : Finset (Fin n), i₀ ∈ I₀ ∧ I₀.card = j + 1 ∧
      LinearIndependent ℝ (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) := by
    have hli0 : LinearIndepOn ℝ (fun s : Fin n => fun r : Fin (j + 1) => B r s) ({i₀} : Set (Fin n)) := by
      rw [LinearIndepOn, Fintype.linearIndependent_iff]
      intro c hc s
      have hs : s = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp s.2)
      subst hs
      have h1 : c ⟨i₀, Set.mem_singleton i₀⟩ • (fun r : Fin (j + 1) => B r i₀) = 0 := by
        simpa using hc
      exact (smul_eq_zero.mp h1).resolve_right hcol_i0_ne
    obtain ⟨S_set, _, hi0_S, hS_span, hS_li⟩ :=
      exists_linearIndepOn_extension hli0 (Set.subset_univ ({i₀} : Set (Fin n)))
    let I₀ : Finset (Fin n) := S_set.toFinset
    have hI0_eq : (I₀ : Set (Fin n)) = S_set := Set.coe_toFinset S_set
    have hI0_li : LinearIndependent ℝ (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) := by
      have hcomp := hS_li.comp (fun s : I₀ => (⟨s.1, hI0_eq ▸ s.2⟩ : S_set))
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
      exact hcomp
    have hI0_top : Submodule.span ℝ (Set.range fun s : I₀ => fun r : Fin (j + 1) => B r s.1) = ⊤ := by
      apply eq_top_iff.mpr
      have hrange : Set.range (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) =
          (fun s : Fin n => fun r : Fin (j + 1) => B r s) '' S_set := by
        ext y; simp [I₀]
      rw [hrange, ← hcol_span_top, Submodule.span_le, ← Set.image_univ]
      exact hS_span
    have hI0_card : I₀.card = j + 1 := by
      have hdim := finrank_span_eq_card hI0_li
      rw [hI0_top, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
      exact hdim.symm
    exact ⟨I₀, Set.mem_toFinset.mpr (hi0_S (Set.mem_singleton i₀)), hI0_card, hI0_li⟩
  obtain ⟨I₀, hi₀_I0, hI0_card, hI0_li⟩ := hex_basis
  let J : Finset (Fin n) := I₀.erase i₀
  have hJ_card : J.card = j := by rw [Finset.card_erase_of_mem hi₀_I0, hI0_card]; omega
  -- `J` is disjoint from `C` (because any column `i ∈ C` is a scalar multiple of column `i₀`!)
  have hprop_B : ∀ (r : Fin (j + 1)) (i : Fin n), i ∈ C →
      B r i = ((v i : ℝ) / (v i₀ : ℝ)) * B r i₀ := by
    intro r i hi
    have h1 := eq_smul_on_of_matroidRank_one hC_rk
      (Submodule.subset_span (Or.inl rfl) : (fun s => (v s : ℝ)) ∈ V) hi₀
      (Nat.cast_ne_zero.mpr (hv i₀).ne') (hB_row_mem r) i hi
    linarith [show (B r i₀ / (v i₀ : ℝ)) * (v i : ℝ) = ((v i : ℝ) / (v i₀ : ℝ)) * B r i₀ by ring]
  have hJ_disj_C : Disjoint J C := by
    rw [Finset.disjoint_left]
    intro i hiJ hiC
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hiJ).1
    have hi_I0 : i ∈ I₀ := (Finset.mem_erase.mp hiJ).2
    let f : I₀ → ℝ := fun s =>
      if s.1 = i then 1 else if s.1 = i₀ then -((v i : ℝ) / (v i₀ : ℝ)) else 0
    have hf0 : ∑ s : I₀, f s • (fun r : Fin (j + 1) => B r s.1) = 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi_I0⟩ : I₀)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨fun h => hi_ne.symm (congrArg Subtype.val h), Finset.mem_univ (⟨i₀, hi₀_I0⟩ : I₀)⟩)]
      have hrest : ∑ s ∈ (Finset.univ.erase (⟨i, hi_I0⟩ : I₀)).erase ⟨i₀, hi₀_I0⟩, f s * B r s.1 = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have h1 : s.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hs).1 (Subtype.ext h)
          have h2 : s.1 ≠ i := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Subtype.ext h)
          simp [f, h1, h2]
      rw [hrest, add_zero]
      simp only [f, ↓reduceIte, hi_ne.symm]
      rw [hprop_B r i hiC]
      ring
    have h10 := Fintype.linearIndependent_iff.mp hI0_li f hf0 ⟨i, hi_I0⟩
    simp [f] at h10
  -- Reduced speeds `m i = v i / d_div` on `C` have `C.gcd m = 1`
  have hd_pos : 0 < d_div := by
    have hne : d_div ≠ 0 := by
      intro h0
      have hdvd : 0 ∣ v i₀ := h0 ▸ Finset.gcd_dvd hi₀
      exact (hv i₀).ne' (zero_dvd_iff.mp hdvd)
    omega
  let m : Fin n → ℕ := fun i => v i / d_div
  have hv_eq_dm : ∀ i ∈ C, v i = d_div * m i := fun i hi =>
    (Nat.mul_div_cancel' (Finset.gcd_dvd hi)).symm
  have hm_pos : ∀ i ∈ C, 0 < m i := fun i hi => by
    have h1 := hv_eq_dm i hi
    have h2 := hv i
    rcases Nat.eq_zero_or_pos (m i) with h0 | hp
    · rw [h0, mul_zero] at h1; omega
    · exact hp
  have hm_gcd : C.gcd m = 1 := by
    have hmul_gcd : d_div * C.gcd m = C.gcd v := by
      have h1 : C.gcd (fun i => d_div * m i) = d_div * C.gcd m := by
        simpa using (Finset.gcd_mul_left (s := C) (a := d_div) (f := m))
      rw [← h1]
      exact Finset.gcd_congr rfl fun i hi => (hv_eq_dm i hi).symm
    have h1 : d_div * C.gcd m = d_div * 1 := by simpa [d_div] using hmul_gcd
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  -- For each `i ∈ C`, define the `(j+1)×(j+1)` integer minor `MZ i` (col 0 = `i`, cols 1..j = `J`)
  let embJ := J.orderEmbOfFin hJ_card
  let colIdx (i : Fin n) : Fin (j + 1) → Fin n := fun c =>
    if hc : c.1 = 0 then i else embJ ⟨c.1 - 1, by have := c.isLt; omega⟩
  let MZ (i : Fin n) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ := Matrix.of fun r c => BZ r (colIdx i c)
  let MR (i : Fin n) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := Matrix.of fun r c => B r (colIdx i c)
  have hMR_det_cast : ∀ i : Fin n, (MR i).det = ((MZ i).det : ℝ) := fun i => by
    have heq : MR i = (MZ i).map (Int.cast : ℤ → ℝ) := by ext r c; simp [MR, MZ, B]
    rw [heq]; exact ((Int.castRingHom ℝ).map_det (MZ i)).symm
  -- `MR i₀` has linearly independent columns (same column set as `I₀`), hence `(MR i₀).det ≠ 0`!
  have hMR_i0_ne : (MR i₀).det ≠ 0 := by
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨w, hw_ne, hw_eq⟩
    let f : I₀ → ℝ := fun s =>
      if h0 : s.1 = i₀ then w ⟨0, Nat.succ_pos j⟩
      else w ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, Finset.mem_erase.mpr ⟨h0, s.2⟩⟩).1 + 1, by omega⟩
    have hf0 : ∑ s : I₀, f s • (fun r : Fin (j + 1) => B r s.1) = 0 := by
      ext r
      have hr := congrFun hw_eq r
      simp only [Matrix.mulVec, dotProduct, MR, Matrix.of_apply, Pi.zero_apply] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hr]
      -- Match sum over `s : I₀` with sum over `c : Fin (j + 1)`
      refine Finset.sum_bij (fun s _ =>
          if h0 : s.1 = i₀ then ⟨0, Nat.succ_pos j⟩
          else ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, Finset.mem_erase.mpr ⟨h0, s.2⟩⟩).1 + 1, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ _ s₂ _ h => by
          by_cases h1 : s₁.1 = i₀ <;> by_cases h2 : s₂.1 = i₀
          · exact Subtype.ext (h1.trans h2.symm)
          · simp [h1, h2] at h
          · simp [h1, h2] at h
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp at hv
            have heq : (J.orderIsoOfFin hJ_card).symm ⟨s₁.1, Finset.mem_erase.mpr ⟨h1, s₁.2⟩⟩ =
                (J.orderIsoOfFin hJ_card).symm ⟨s₂.1, Finset.mem_erase.mpr ⟨h2, s₂.2⟩⟩ :=
              Fin.ext (by omega)
            have hinj := (J.orderIsoOfFin hJ_card).symm.injective heq
            exact Subtype.ext (Subtype.mk.inj hinj))
        (fun c _ => by
          by_cases hc : c.1 = 0
          · refine ⟨⟨i₀, hi₀_I0⟩, Finset.mem_univ _, ?_⟩
            have hc0 : (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) = c := Fin.ext hc.symm
            simpa using hc0
          · set a : Fin j := ⟨c.1 - 1, by have := c.isLt; omega⟩
            have ha_J : embJ a ∈ J := Finset.orderEmbOfFin_mem J hJ_card a
            have ha_ne : embJ a ≠ i₀ := (Finset.mem_erase.mp ha_J).1
            have ha_I0 : embJ a ∈ I₀ := (Finset.mem_erase.mp ha_J).2
            refine ⟨⟨embJ a, ha_I0⟩, Finset.mem_univ _, ?_⟩
            simp only [ha_ne, ↓reduceDIte]
            have hsym : ((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 = a.1 :=
              congrArg Fin.val ((J.orderIsoOfFin hJ_card).symm_apply_apply a)
            exact Fin.ext (by dsimp [a] at hsym ⊢; omega))
        (fun s _ => by
          by_cases h0 : s.1 = i₀
          · simp [f, colIdx, h0, mul_comm]
          · simp only [f, colIdx, h0, ↓reduceDIte, Nat.succ_ne_zero]
            have hmem : s.1 ∈ J := Finset.mem_erase.mpr ⟨h0, s.2⟩
            have happ : embJ ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).1 + 1 - 1,
                by have := ((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).isLt; omega⟩ = s.1 := by
              have hidx : (⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).1 + 1 - 1,
                  by have := ((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).isLt; omega⟩ : Fin j) =
                  (J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩ := Fin.ext (by simp)
              rw [hidx]
              exact congrArg Subtype.val ((J.orderIsoOfFin hJ_card).apply_symm_apply ⟨s.1, hmem⟩)
            rw [happ, mul_comm])
    have hf_all0 := Fintype.linearIndependent_iff.mp hI0_li f hf0
    apply hw_ne
    ext c
    by_cases hc : c.1 = 0
    · have hc0 : c = ⟨0, Nat.succ_pos j⟩ := Fin.ext hc
      rw [hc0]; simpa [f] using hf_all0 ⟨i₀, hi₀_I0⟩
    · set a : Fin j := ⟨c.1 - 1, by have := c.isLt; omega⟩
      have ha_J : embJ a ∈ J := Finset.orderEmbOfFin_mem J hJ_card a
      have ha_ne : embJ a ≠ i₀ := (Finset.mem_erase.mp ha_J).1
      have ha_I0 : embJ a ∈ I₀ := (Finset.mem_erase.mp ha_J).2
      have h1 := hf_all0 ⟨embJ a, ha_I0⟩
      simp only [f, ha_ne, ↓reduceDIte] at h1
      have hsym : ((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 = a.1 :=
        congrArg Fin.val ((J.orderIsoOfFin hJ_card).symm_apply_apply a)
      have hc_eq : (⟨((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 + 1, by omega⟩ : Fin (j + 1)) = c :=
        Fin.ext (by dsimp [a] at hsym ⊢; omega)
      rwa [hc_eq] at h1
  -- Multilinearity in column 0: `(MR i).det = ((m i : ℝ) / (m i₀ : ℝ)) * (MR i₀).det` for all `i ∈ C`!
  have hMR_scale : ∀ i ∈ C, (MR i).det = ((m i : ℝ) / (m i₀ : ℝ)) * (MR i₀).det := by
    intro i hi
    have hratio : (v i : ℝ) / (v i₀ : ℝ) = (m i : ℝ) / (m i₀ : ℝ) := by
      rw [hv_eq_dm i hi, hv_eq_dm i₀ hi₀]
      push_cast
      have hdR : (d_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdR]
    let Dcol : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
      Matrix.diagonal (fun c : Fin (j + 1) => if c.1 = 0 then (m i : ℝ) / (m i₀ : ℝ) else 1)
    have hmul : MR i = MR i₀ * Dcol := by
      ext r c
      rw [Matrix.mul_diagonal]
      by_cases hc : c.1 = 0
      · simp only [MR, Matrix.of_apply, colIdx, hc, ↓reduceDIte, ↓reduceIte]
        rw [hprop_B r i hi, hratio]; ring
      · simp only [MR, Matrix.of_apply, colIdx, hc, ↓reduceDIte, ↓reduceIte, mul_one]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [mul_comm]
  -- Integrality via `C.gcd m = 1`: `|(MZ i).det| ≥ m i` for ALL `i ∈ C`!!
  have hdet_ge_m : ∀ i ∈ C, (m i : ℝ) ^ 2 ≤ (MR i).det ^ 2 := by
    have hdiv_all : ∀ i ∈ C, (m i₀ : ℤ) ∣ (m i : ℤ) * (MZ i₀).det := by
      intro i hi
      refine ⟨(MZ i).det, ?_⟩
      have hR : ((m i : ℝ) * ((MZ i₀).det : ℝ)) = ((m i₀ : ℝ) * ((MZ i).det : ℝ)) := by
        have h1 := hMR_scale i hi
        rw [hMR_det_cast i, hMR_det_cast i₀] at h1
        have hm0 : (m i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos i₀ hi₀).ne'
        field_simp [hm0] at h1
        linarith
      exact_mod_cast hR
    have hdiv_nat : ∀ i ∈ C, m i₀ ∣ m i * (MZ i₀).det.natAbs := by
      intro i hi
      have h1 := Int.natAbs_dvd_natAbs.mpr (hdiv_all i hi)
      simpa [Int.natAbs_mul] using h1
    have hdiv_gcd : m i₀ ∣ C.gcd (fun i => m i * (MZ i₀).det.natAbs) :=
      Finset.dvd_gcd hdiv_nat
    have hgcd_pull : C.gcd (fun i => m i * (MZ i₀).det.natAbs) = C.gcd m * (MZ i₀).det.natAbs := by
      have h1 := Finset.gcd_mul_left (s := C) (a := (MZ i₀).det.natAbs) (f := m)
      simpa [mul_comm] using h1
    rw [hgcd_pull, hm_gcd, one_mul] at hdiv_gcd
    have hMZ_i0_pos : 0 < (MZ i₀).det.natAbs := by
      have hne : (MZ i₀).det ≠ 0 := by
        intro h0; rw [hMR_det_cast i₀, h0, Int.cast_zero] at hMR_i0_ne; exact hMR_i0_ne rfl
      exact Int.natAbs_pos.mpr hne
    have hge_m0 : m i₀ ≤ (MZ i₀).det.natAbs := Nat.le_of_dvd hMZ_i0_pos hdiv_gcd
    have hge_m0_R : (m i₀ : ℝ) ≤ |(MR i₀).det| := by
      rw [hMR_det_cast i₀, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hge_m0
    intro i hi
    rw [hMR_scale i hi, mul_pow, div_pow]
    have hm0_pos : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (hm_pos i₀ hi₀)
    have hsq_ge : (m i₀ : ℝ) ^ 2 ≤ (MR i₀).det ^ 2 := by
      have h1 := pow_le_pow_left₀ hm0_pos.le hge_m0_R 2
      rwa [sq_abs] at h1
    have hratio_ge : (1 : ℝ) ≤ (MR i₀).det ^ 2 / (m i₀ : ℝ) ^ 2 :=
      (one_le_div (sq_pos_of_pos hm0_pos)).mpr hsq_ge
    calc (m i : ℝ) ^ 2 = (m i : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (m i : ℝ) ^ 2 * ((MR i₀).det ^ 2 / (m i₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio_ge (sq_nonneg _)
      _ = (m i : ℝ) ^ 2 / (m i₀ : ℝ) ^ 2 * (MR i₀).det ^ 2 := by ring
  -- Now relate `(MR i).det ^ 2` to the Cauchy–Binet minor `(B.submatrix id emb_{insert i J}).det ^ 2`!
  have hminor_sq : ∀ i ∈ C,
      ∃ (I : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))}),
        I.1 = insert i J ∧
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 = (MR i).det ^ 2 := by
    intro i hi
    have hi_notJ : i ∉ J := Finset.disjoint_right.mp hJ_disj_C hi
    have hcard : (insert i J).card = j + 1 := by rw [Finset.card_insert_of_notMem hi_notJ, hJ_card]
    let I : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} :=
      ⟨insert i J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    refine ⟨I, rfl, ?_⟩
    set embI := I.1.orderEmbOfFin hcard
    -- `colIdx i` is a bijection `Fin (j + 1) ≃ I.1`, hence `embI ∘ σ = colIdx i` for a permutation `σ`!
    have hcol_mem : ∀ c : Fin (j + 1), colIdx i c ∈ I.1 := fun c => by
      by_cases hc : c.1 = 0
      · simp only [colIdx, I, hc, ↓reduceDIte]; exact Finset.mem_insert_self i J
      · simp only [colIdx, I, hc, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem J hJ_card _)
    have hcol_inj : Function.Injective (colIdx i) := by
      intro c₁ c₂ h
      by_cases h1 : c₁.1 = 0 <;> by_cases h2 : c₂.1 = 0
      · exact Fin.ext (h1.trans h2.symm)
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        exact (hi_notJ (h ▸ Finset.orderEmbOfFin_mem J hJ_card _)).elim
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        exact (hi_notJ (h.symm ▸ Finset.orderEmbOfFin_mem J hJ_card _)).elim
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        have h' := embJ.injective h
        have hv := congrArg Fin.val h'; dsimp at hv
        exact Fin.ext (by omega)
    let f_perm : Fin (j + 1) → Fin (j + 1) :=
      fun c => (I.1.orderIsoOfFin hcard).symm ⟨colIdx i c, hcol_mem c⟩
    have hf_inj : Function.Injective f_perm := fun c₁ c₂ h =>
      hcol_inj (congrArg Subtype.val ((I.1.orderIsoOfFin hcard).symm.injective h))
    let σ : Equiv.Perm (Fin (j + 1)) := Equiv.ofBijective f_perm (Finite.injective_iff_bijective.mp hf_inj)
    have hMR_sub : MR i = (B.submatrix id embI).submatrix id σ := by
      ext r c
      simp only [MR, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      congr 1
      have h1 : embI (σ c) = colIdx i c := by
        have h2 := congrArg Subtype.val ((I.1.orderIsoOfFin hcard).apply_symm_apply ⟨colIdx i c, hcol_mem c⟩)
        exact h2
      exact h1.symm
    rw [hMR_sub, Matrix.det_permute', mul_pow]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign, one_mul]
  -- Apply Gram–Schmidt determinant identity + Cauchy–Binet!
  have hB_def : B = Matrix.of (fun (r : Fin (j + 1)) (s : Fin n) =>
      if hr : r.1 = 0 then (v s : ℝ) else (z ⟨r.1 - 1, by have := r.isLt; omega⟩ s : ℝ)) := by
    ext r s; by_cases hr : r.1 = 0 <;> (dsimp only [B, BZ, Matrix.of_apply]; simp [hr])
  have hgram : (B * Matrix.diagonal (fun k => (q k)⁻¹) * Bᵀ).det =
      wNormSq q (fun s => (v s : ℝ)) * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
    have h0 := det_flag_weighted_gram hn hjn q hq_pos (fun s => (v s : ℝ)) z bStar horth hgs
    dsimp only at h0
    rwa [← hB_def] at h0
  rw [det_weighted_gram_eq_cauchy_binet B (fun k => (q k)⁻¹)] at hgram
  -- Keep only the `|C|` terms `I = insert i J` (`i ∈ C`) in Cauchy–Binet!
  let P := (Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))).attach
  let fI : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} → ℝ :=
    fun I => (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 *
      ∏ k ∈ I.1, (q k)⁻¹
  have hfI_nn : ∀ I ∈ P, 0 ≤ fI I := fun I _ =>
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => (inv_pos.mpr (hq_pos k)).le)
  let embC : Fin n → Finset (Fin n) := fun i => insert i J
  let PC : Finset {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} :=
    P.filter fun I => ∃ i ∈ C, I.1 = insert i J
  have hsum_ge_PC : ∑ I ∈ PC, fI I ≤ ∑ I ∈ P, fI I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I hI _ => hfI_nn I hI
  have hPC_eq : ∑ I ∈ PC, fI I = ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ * ∏ k ∈ J, (q k)⁻¹ := by
    refine Finset.sum_bij (fun I hI => (Finset.mem_filter.mp hI).2.choose)
      (fun I hI => (Finset.mem_filter.mp hI).2.choose_spec.1)
      (fun I₁ hI₁ I₂ hI₂ h => by
        have h1 := (Finset.mem_filter.mp hI₁).2.choose_spec.2
        have h2 := (Finset.mem_filter.mp hI₂).2.choose_spec.2
        exact Subtype.ext (h1.trans (h ▸ h2.symm)))
      (fun i hi => by
        obtain ⟨I, hI_eq, _⟩ := hminor_sq i hi
        have hI_mem : I ∈ PC := Finset.mem_filter.mpr ⟨Finset.mem_attach _ I, ⟨i, hi, hI_eq⟩⟩
        refine ⟨I, hI_mem, ?_⟩
        set i' := (Finset.mem_filter.mp hI_mem).2.choose
        have hi'_spec := (Finset.mem_filter.mp hI_mem).2.choose_spec
        have hmem : i' ∈ insert i J := by rw [← hI_eq, hi'_spec.2]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hJ_mem
        · rfl
        · exact (Finset.disjoint_right.mp hJ_disj_C hi'_spec.1 hJ_mem).elim)
      (fun I hI => by
        set i := (Finset.mem_filter.mp hI).2.choose
        have hi : i ∈ C := (Finset.mem_filter.mp hI).2.choose_spec.1
        have hI_eq : I.1 = insert i J := (Finset.mem_filter.mp hI).2.choose_spec.2
        have hi_notJ : i ∉ J := Finset.disjoint_right.mp hJ_disj_C hi
        obtain ⟨I', hI'_eq, hdet_sq⟩ := hminor_sq i hi
        have hII' : I = I' := Subtype.ext (hI_eq.trans hI'_eq.symm)
        subst hII'
        dsimp only [fI]
        rw [hdet_sq, hI'_eq, Finset.prod_insert hi_notJ, mul_assoc])
  -- Bound `∏_{k ∈ J} (q k)⁻¹ ≥ 2^(-j)` and `(MR i).det ^ 2 ≥ (m i)^2`
  have hprodJ_ge : (2 : ℝ) ^ (-(j : ℤ)) ≤ ∏ k ∈ J, (q k)⁻¹ := by
    have h2 : (2 : ℝ) ^ (-(j : ℤ)) = ∏ _k ∈ J, ((2 : ℝ)⁻¹) := by
      rw [Finset.prod_const, hJ_card, zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    exact prod_le_prod_nonneg J (fun _ _ => by norm_num) fun k _ => inv_anti₀ (hq_pos k) (hq_le2 k)
  have hsum_m : ∑ i ∈ C, (m i : ℝ) ^ 2 * (q i)⁻¹ ≤
      (∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hdet_ge_m i hi) (inv_pos.mpr (hq_pos i)).le
  have hPC_ge : (2 : ℝ) ^ (-(j : ℤ)) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) ≤ ∑ I ∈ PC, fI I := by
    rw [hPC_eq]
    have hpull : ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ * ∏ k ∈ J, (q k)⁻¹ =
        (∏ k ∈ J, (q k)⁻¹) * ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ := by
      rw [← Finset.sum_mul, mul_comm]
    rw [hpull]
    have hrew : ∑ i ∈ C, (m i : ℝ) ^ 2 / q i = ∑ i ∈ C, (m i : ℝ) ^ 2 * (q i)⁻¹ :=
      Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
    rw [hrew]
    exact mul_le_mul hprodJ_ge hsum_m
      (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (inv_pos.mpr (hq_pos i)).le)
      (Finset.prod_nonneg fun k _ => (inv_pos.mpr (hq_pos k)).le)
  have hgram_ge : (2 : ℝ) ^ (-(j : ℤ)) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) ≤
      wNormSq q (fun s => (v s : ℝ)) * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
    calc (2 : ℝ) ^ (-(j : ℤ)) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i)
        ≤ ∑ I ∈ PC, fI I := hPC_ge
      _ ≤ ∑ I ∈ P, fI I := hsum_ge_PC
      _ = wNormSq q (fun s => (v s : ℝ)) * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := hgram
  -- Divide both sides by `wNormSq q v > 0` and identify `classWeightShare u C / d_div^2`!
  have hwv_pos : 0 < wNormSq q (fun s => (v s : ℝ)) := by
    unfold wNormSq wInner
    refine Finset.sum_pos (fun s _ => div_pos (mul_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv s))) (hq_pos s))
      ⟨k₀, Finset.mem_univ k₀⟩
  have hshare_eq : (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) / wNormSq q (fun s => (v s : ℝ)) =
      Staged.classWeightShare u C / (d_div : ℝ) ^ 2 := by
    unfold Staged.classWeightShare
    have hvk0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv k₀)
    have hdR_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd_pos
    have hnum : ∑ i ∈ C, (m i : ℝ) ^ 2 / q i =
        ((v k₀ : ℝ) ^ 2 / (d_div : ℝ) ^ 2) * ∑ i ∈ C, (u i) ^ 2 / q i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hv_i : (v i : ℝ) = (d_div : ℝ) * (m i : ℝ) := by exact_mod_cast hv_eq_dm i hi
      dsimp only [u]
      rw [hv_i]
      field_simp [hvk0_pos.ne', hdR_pos.ne', (hq_pos i).ne']
    have hden : wNormSq q (fun s => (v s : ℝ)) =
        (v k₀ : ℝ) ^ 2 * ∑ s : Fin n, (u s) ^ 2 / q s := by
      unfold wNormSq wInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [u]
      field_simp [hvk0_pos.ne', (hq_pos s).ne']
    have hden_u_pos : 0 < ∑ s : Fin n, (u s) ^ 2 / q s :=
      Finset.sum_pos (fun s _ => div_pos (sq_pos_of_pos (hu s).1) (hq_pos s)) ⟨k₀, Finset.mem_univ k₀⟩
    rw [hnum, hden]
    change (((v k₀ : ℝ) ^ 2 / (d_div : ℝ) ^ 2) * ∑ i ∈ C, u i ^ 2 / q i) /
        ((v k₀ : ℝ) ^ 2 * ∑ s : Fin n, u s ^ 2 / q s) =
        ((∑ i ∈ C, u i ^ 2 / q i) / ∑ s : Fin n, u s ^ 2 / q s) / (d_div : ℝ) ^ 2
    field_simp [hvk0_pos.ne', hdR_pos.ne', hden_u_pos.ne']
  have hdiv := (div_le_iff₀ hwv_pos).mpr (by linarith [hgram_ge] :
    (2 : ℝ) ^ (-(j : ℤ)) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) ≤
      (∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩)) * wNormSq q (fun s => (v s : ℝ)))
  rw [mul_div_assoc, hshare_eq, ← mul_div_assoc] at hdiv
  exact hdiv

end ParallelClassCovolume

/-! ## §4  Unconditional `RppAllOKW 2` + Contraction Dispatch -/

section RppDispatch

/-- Computable `T3w` budget predicate `k < n ∧ 2 < den ∧ 2 R_δ² ≤ (1/(k+1) - 1/(n+1))²`. -/
def t3wOkQ (n j k a : ℕ) : Bool :=
  decide (k < n ∧ 2 < Budget.den n j a ∧
    2 * (Budget.Rq n j a) ^ 2 ≤ (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2)

theorem t3w_real_of_t3wOkQ {n j k a : ℕ} (h : t3wOkQ n j k a = true) :
    Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) ≤
      1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  unfold t3wOkQ at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨hkn, hden, hsq⟩
  have hR_nn : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast Budget.Rq_nonneg hden
  have hrhs_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn.le 1)
    linarith
  have hsqR : (Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ)) ^ 2 ≤
      (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcast : ((2 * (Budget.Rq n j a) ^ 2 : ℚ) : ℝ) ≤
        (((1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
    simpa using hcast
  have hprod_nn : 0 ≤ Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg 2) hR_nn
  nlinarith

/-- Helper: `coloop` inequality in `ℝ` from rational `2 R_δ² ≤ (1/2 - g)²`. -/
theorem coloop_real_of_sq {n j a : ℕ} (hn : 2 ≤ n) (hden : 2 < Budget.den n j a)
    (hcol : 2 * (Budget.Rq n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
  have hR_nn : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast Budget.Rq_nonneg hden
  have hrhs_nn : (0 : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqR : (Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ)) ^ 2 ≤
      (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcast : ((2 * (Budget.Rq n j a) ^ 2 : ℚ) : ℝ) ≤
        (((1 / 2 - Budget.gq n) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hcol
    simpa [Budget.gq] using hcast
  have hprod_nn : 0 ≤ Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg 2) hR_nn
  nlinarith

/-- Helper: for any subset `F ⊆ (coloopSet V)ᶜ` with `matroidRank V F = 1`, its closure
`C = (coloopSet V)ᶜ.filter (fun i => matroidRank V (insert i F) = 1)` also has `matroidRank V C = 1`. -/
private theorem matroidRank_flat_eq_one {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (F U : Finset (Fin n)) (hF_rk : matroidRank V F = 1) (hFU : F ⊆ U) :
    let C := U.filter fun i => matroidRank V (insert i F) = 1
    F ⊆ C ∧ matroidRank V C = 1 := by
  intro C
  have hFC : F ⊆ C := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hFU hi, by rw [Finset.insert_eq_of_mem hi, hF_rk]⟩
  refine ⟨hFC, ?_⟩
  -- Prove by induction on `T ⊆ C \ F` that `matroidRank V (F ∪ T) = 1`
  have hind : ∀ T : Finset (Fin n), T ⊆ C → matroidRank V (F ∪ T) = 1 := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _; simpa using hF_rk
    | insert a s ha ih =>
      intro hsub
      have haC : a ∈ C := hsub (Finset.mem_insert_self a s)
      have hsC : s ⊆ C := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have ha_rk : matroidRank V (insert a F) = 1 := (Finset.mem_filter.mp haC).2
      have hs_rk : matroidRank V (F ∪ s) = 1 := ih hsC
      have hsm := submodular_subspace_rank V (insert a F) (F ∪ s)
      have hunion : (insert a F) ∪ (F ∪ s) = F ∪ insert a s := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter_ge : 1 ≤ matroidRank V ((insert a F) ∩ (F ∪ s)) := by
        have hF_sub : F ⊆ (insert a F) ∩ (F ∪ s) := by
          intro x hx; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_left s hx⟩
        exact hF_rk ▸ matroidRank_mono V hF_sub
      have hge1 : 1 ≤ matroidRank V (F ∪ insert a s) :=
        hF_rk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hs_rk] at hsm
      omega
  have hFC_union : F ∪ C = C := Finset.union_eq_right.mpr hFC
  rw [← hFC_union]
  exact hind C (Finset.Subset.refl C)

/-- **Unconditional `RppAllOKW 2` + Contraction Dispatch (`flagFdelta_lt_or_parallel_class`):**
Handles ALL `0 ≤ s ≤ j` (zero `hcoloop` assumption!): given `∀ s < j, RppAllOKW 2 n j s a M W_hi`
and `2 * (Budget.Rq n j a)^2 ≤ (1/2 - Budget.gq n)^2`, EITHER:
- `((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i)`, OR
- there exists a parallel class `C : Finset (Fin n)` with `2 ≤ C.card ≤ n - j`,
  `t3wOkQ n j C.card a = false`, `∑ i : Fin j, wNormSq q (bStar i) ≤ flagFdelta n j a`, AND
  `2^(-j) * classWeightShare u C / (C.gcd v)^2 ≤ ∏ i : Fin j, wNormSq q (bStar i)`. -/
theorem flagFdelta_lt_or_parallel_class {n j a M : ℕ} {W_hi : ℚ}
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hden : 2 < Budget.den n j a)
    (hcol : 2 * (Budget.Rq n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)
    (hrpp : ∀ s < j, RppAllOKW 2 n j s a M W_hi) :
    let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun s => Staged.speedWeight (u s)
    (((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩)) ∨
    ∃ C : Finset (Fin n),
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      t3wOkQ n j C.card a = false ∧
      (∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤ ((Staged.flagFdelta n j a : ℚ) : ℝ)) ∧
      (2 : ℝ) ^ (-(j : ℤ)) * Staged.classWeightShare u C / ((C.gcd v : ℕ) : ℝ) ^ 2 ≤
        ∏ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
  classical
  intro u q
  by_cases hgt : ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩)
  · exact Or.inl hgt
  push Not at hgt
  -- Setup subspace `V_j` (integer-spanned of dimension `j + 1`)
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hq_pos : ∀ s, 0 < q s := fun s => Staged.speedWeight_pos (hu s).1 (hu s).2
  have hq_le2 : ∀ s, q s ≤ 2 := fun s => speedWeight_le_two (hu s).1.le (hu s).2
  have hvk0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  let B_int : Fin (j + 1) → Fin n → ℤ := fun r s =>
    if hr : r.1 = 0 then (v s : ℤ) else z ⟨r.1 - 1, by have := r.isLt; omega⟩ s
  set V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
    (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
  have hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun s : Fin n => (B_int r s : ℝ)) := by
    dsimp only [V]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos j⟩, by ext s; simp [B_int]⟩
      · exact ⟨⟨l.1 + 1, by omega⟩, by ext s; simp only [B_int, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]⟩
    · rintro ⟨r, rfl⟩
      by_cases hr : r.1 = 0
      · left; ext s; simp only [B_int, hr, ↓reduceDIte, Int.cast_natCast]
      · right; exact ⟨⟨r.1 - 1, by have := r.isLt; omega⟩, by ext s; simp only [B_int, hr, ↓reduceDIte]⟩
  have hB_li : LinearIndependent ℝ (fun r : Fin (j + 1) => fun s : Fin n => (B_int r s : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w_u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then c ⟨r.1, hr⟩ else 0
    have hw_vec : w_u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          w_u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot := (Finset.mem_filter.mp hr).2
          simp only [w_u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [w_u, borderedBasis, Matrix.of_apply, B_int, hr0, Nat.succ_pos, ↓reduceDIte, Int.cast_natCast]
          · simp only [w_u, hlt, borderedBasis, Matrix.of_apply, B_int, hr0, ↓reduceDIte])
    have hw0 : w_u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w_u, hne, hw_vec⟩
      rw [hdet0, abs_zero] at hdet
      norm_num at hdet
    intro r
    have hr := congrFun hw0 ⟨r.1, by omega⟩
    simpa only [w_u, Pi.zero_apply, r.isLt, ↓reduceDIte] using hr
  have hV_dim : Module.finrank ℝ V = j + 1 := by
    rw [hV_intSpan, finrank_span_eq_card hB_li, Fintype.card_fin]
  have hvV : (fun s => (v s : ℝ)) ∈ V := Submodule.subset_span (Or.inl rfl)
  have hvu_eq : ((v k₀ : ℝ) • u) = (fun s => (v s : ℝ)) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, u]; exact mul_div_cancel₀ _ hvk0_pos.ne'
  -- Rounding bound on `V` with `R = R_δ := Budget.Rq n j a`
  set R_δ : ℝ := ((Budget.Rq n j a : ℚ) : ℝ)
  have hR_nn : 0 ≤ R_δ := Rat.cast_nonneg.mpr (Budget.Rq_nonneg hden)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R_δ ^ 2 := by
    intro θ hθ
    have hnp := nearest_plane_weighted q hq_pos (fun s => (v s : ℝ))
      (fun i : Fin j => z ⟨i.1, by omega⟩) V
      (fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)) le_rfl
      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
      (fun i₁ i₂ h => horth (Fin.lt_def.mpr h))
      (fun k => by
        have hk := hgs ⟨k.1, by omega⟩
        refine Submodule.span_mono ?_ hk
        rintro _ ⟨i, hi, rfl⟩
        have hilt : i.1 < k.1 := Fin.lt_def.mp hi
        exact ⟨⟨i.1, by have := k.isLt; omega⟩, Fin.lt_def.mpr hilt, rfl⟩)
      hθ
    rcases hnp with ⟨z_sum, hz_V, hz_norm⟩
    refine ⟨z_sum, hz_V, hz_norm.trans ?_⟩
    have hF_eq : ((Staged.flagFdelta n j a : ℚ) : ℝ) = 4 * R_δ ^ 2 := by
      unfold Staged.flagFdelta; push_cast; rfl
    linarith
  have hS_bud : ∀ S : Finset (Fin n), S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1) :=
    fun _ _ => coloop_real_of_sq hn hden hcol
  -- `S := coloopSet V` has `S.card ≤ j`
  set S : Finset (Fin n) := coloopSet V
  set L : Submodule ℝ (Fin n → ℝ) := V ⊓ wOrthogonal q (fun s => (v s : ℝ))
  set g : ℝ := 1 / ((n : ℝ) + 1)
  let ℓ : Fin n → ℝ := flagMargin q hq_pos L S g R_δ
  have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i => by
    unfold ℓ flagMargin
    split_ifs
    · norm_num
    · have hlev_nn : 0 ≤ leverageScore q hq_pos L i := by
        rw [leverageScore_eq_norm_sq]; exact sq_nonneg _
      have hg_pos : 0 < g := by positivity
      positivity
  have hℓ_le1_off : ∀ i ∉ S, ℓ i ≤ 1 := fun i hi => by
    unfold ℓ flagMargin
    simp only [hi, ↓reduceIte]
    have hlev_le : leverageScore q hq_pos L i ≤ 1 := leverageScore_le_one q hq_pos L i
    have hlev_nn : 0 ≤ leverageScore q hq_pos L i := by
      rw [leverageScore_eq_norm_sq]; exact sq_nonneg _
    have hq_lev : q i * leverageScore q hq_pos L i ≤ 2 := by nlinarith [hq_le2 i]
    have hsqrt : Real.sqrt (q i * leverageScore q hq_pos L i) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hq_lev
    have hcol_R := coloop_real_of_sq hn hden hcol
    nlinarith [hR_nn]
  -- Helper: `S.card ≤ j` (since `j + 1 < n` and `v > 0` on `Sᶜ` gives a vector outside `span {e_i : i ∈ S}`)
  have hS_le_j : S.card ≤ j := by
    have hcol_rk := matroidRank_union_coloops V Finset.univ
    have hrk_univ : matroidRank V Finset.univ = j + 1 := by
      unfold matroidRank
      let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
        toFun := restrictToF Finset.univ
        invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
      rw [LinearEquiv.finrank_map_eq e V, hV_dim]
    rw [hrk_univ, Finset.univ_inter] at hcol_rk
    change j + 1 = S.card + matroidRank V (Finset.univ \ S) at hcol_rk
    by_contra hgt_j
    push Not at hgt_j
    have hS_eq : S.card = j + 1 := by omega
    have hSc_rk0 : matroidRank V (Finset.univ \ S) = 0 := by omega
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hcard : (Finset.univ \ S).card = 0 := by rw [hemp, Finset.card_empty]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hSc_ne with ⟨i₀, hi₀⟩
    have hv_ne : restrictToF (Finset.univ \ S) (fun s => (v s : ℝ)) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨i₀, hi₀⟩
      exact (hv.1 i₀).ne' (Nat.cast_eq_zero.mp this)
    have h1_le : 1 ≤ matroidRank V (Finset.univ \ S) := by
      unfold matroidRank
      have hspan : Submodule.span ℝ ({restrictToF (Finset.univ \ S) (fun s => (v s : ℝ))} : Set _) ≤
          V.map (restrictToF (Finset.univ \ S)) := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.mem_map_of_mem hvV
      have h1 := Submodule.finrank_mono hspan
      rwa [finrank_span_singleton hv_ne] at h1
    omega
  -- Helper: given `C` with `Disjoint S C`, `2 ≤ C.card ≤ n - j`, `matroidRank V C = 1`,
  -- and `HasTorusMargins (contractSubspace V C) ℓ'`, close if `t3wOkQ`, else return `Or.inr`!
  have hfinish_parallel : ∀ C : Finset (Fin n),
      Disjoint S C → 2 ≤ C.card → C.card ≤ n - j → matroidRank V C = 1 →
      HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) →
      ∃ C' : Finset (Fin n),
        2 ≤ C'.card ∧ C'.card ≤ n - j ∧
        t3wOkQ n j C'.card a = false ∧
        (∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤ ((Staged.flagFdelta n j a : ℚ) : ℝ)) ∧
        (2 : ℝ) ^ (-(j : ℤ)) * Staged.classWeightShare u C' / ((C'.gcd v : ℕ) : ℝ) ^ 2 ≤
          ∏ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
    intro C hdisj hC2 hC_le hC_rk htorus
    by_cases ht3 : t3wOkQ n j C.card a = true
    · exfalso
      have hC_lt_n : C.card < n := by omega
      have hLRC : LRC C.card := lrc_of_lonelyRunnerPosInt (hprev C.card hC_lt_n)
      have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
      refine theorem_G_T3w_of_L3_plus hv q hq_pos hq_le2 V hvV S C hdisj rfl hLRC
        v (fun i _ => hv.1 i) (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero
        (fun i _ => by simp) hR_nn le_rfl htorus
        (fun _ => t3w_real_of_t3wOkQ ht3) (hS_bud S) hround
    · have ht3_f : t3wOkQ n j C.card a = false := Bool.eq_false_iff.mpr ht3
      have hcov := parallel_class_prod_le_of_rank_one hn hj1 (by omega) v hv.1 k₀ hmax z hdet
        bStar horth hgs C (Finset.card_pos.mp (by omega)) hC_rk
      exact ⟨C, hC2, hC_le, ht3_f, hgt, hcov⟩
  -- Split into `S.card = j` vs `S.card < j`!
  rcases eq_or_lt_of_le hS_le_j with hSj | hS_lt_j
  · -- **Case A: `S.card = j`.** Then `C := Sᶜ` is a rank-1 parallel class of size `n - j ≥ 2`!
    let C : Finset (Fin n) := Sᶜ
    have hC_card : C.card = n - j := by
      rw [Finset.card_compl, Fintype.card_fin, hSj]
    have hC_rk : matroidRank V C = 1 := by
      have hcol_rk := matroidRank_union_coloops V Finset.univ
      have hrk_univ : matroidRank V Finset.univ = j + 1 := by
        unfold matroidRank
        let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
          toFun := restrictToF Finset.univ
          invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
        }
        change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
        rw [LinearEquiv.finrank_map_eq e V, hV_dim]
      have hcompl : Finset.univ \ S = C := by ext i; simp [C]
      rw [hrk_univ, Finset.univ_inter, hcompl, hSj] at hcol_rk
      omega
    -- On `V' = contractSubspace V C`, `ℓ' i = if i ∈ C then 0 else ℓ i = if i ∈ S then 1 else 0`
    -- is in `indepPolytope V'` (since `dim V' = j`, and `∀ i ∈ S, e_i ∈ V'`), hence `HasTorusMargins V' ℓ'`!
    have htorus_C : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) := by
      let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
      have hℓ'_eq : ∀ i, ℓ' i = if i ∈ S then 1 else 0 := fun i => by
        dsimp only [ℓ', ℓ, C, flagMargin]
        by_cases hi : i ∈ S <;> simp [hi]
      have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by rw [hℓ'_eq i]; split_ifs <;> norm_num
      have hℓ'_rk : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ' i ≤ (matroidRank (contractSubspace V C) E : ℝ) := by
        intro E
        have hsum : ∑ i ∈ E, ℓ' i = ((E ∩ S).card : ℝ) := by
          have h1 : ∀ i ∈ E, ℓ' i = if i ∈ S then (1 : ℝ) else 0 := fun i _ => hℓ'_eq i
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
        rw [hsum]
        -- Every `i ∈ E ∩ S` is a coloop of `contractSubspace V C` (since `e_i ∈ V` and `e_i|_C = 0`)!
        have hES_coloop : E ∩ S ⊆ coloopSet (contractSubspace V C) := by
          intro i hi
          rcases Finset.mem_inter.mp hi with ⟨_, hiS⟩
          have hei_V : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ V := mem_coloopSet.mp hiS
          have hei_C : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ contractSubspace V C := by
            rw [mem_contractSubspace]
            refine ⟨hei_V, fun k hkC => ?_⟩
            have hki : k ≠ i := fun h => (Finset.mem_compl.mp hkC) (h ▸ hiS)
            simp [Pi.single_eq_of_ne hki]
          exact mem_coloopSet.mpr hei_C
        have hrk_E := matroidRank_union_coloops (contractSubspace V C) E
        have hle_card : (E ∩ S).card ≤ (E ∩ coloopSet (contractSubspace V C)).card :=
          Finset.card_le_card (fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hES_coloop hi⟩)
        exact_mod_cast (by omega : (E ∩ S).card ≤ matroidRank (contractSubspace V C) E)
      obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
        indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
      have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
        rw [hV_intSpan] at hℓ''_mem ⊢
        exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
      exact hmar''.mono hℓ''_ge
    exact Or.inr (hfinish_parallel C disjoint_compl_right (by omega) (by omega) hC_rk htorus_C)
  · -- **Case B: `S.card < j`.** Apply `hrpp S.card hS_lt_j : RppAllOKW 2 n j S.card a M W_hi`!
    have hok := hrpp S.card hS_lt_j
    -- Check if `ℓ` lies in the independence polytope of `V`
    by_cases hindep : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ i ≤ (matroidRank V E : ℝ)
    · -- Subcase B1: `ℓ` in independence polytope of `V` → Edmonds + Lemma W+ + `theorem_G_T1_at_point` → `False`!
      exfalso
      obtain ⟨ℓ', hℓ'_mem, hℓ'_ge⟩ := indep_polytope_le_convex_bases V ℓ hℓ_nn hindep
      have hmar' : HasTorusMargins V ℓ' := by
        rw [hV_intSpan] at hℓ'_mem ⊢
        exact hasTorusMargins_of_intSpan_mem_convexHull_bases B_int hℓ'_mem
      have hmar : HasTorusMargins V ℓ := hmar'.mono hℓ'_ge
      rcases hmar 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
      have hθ_off : ∀ i ∉ S, g + R_δ * Real.sqrt (q i * leverageScore q hq_pos L i) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]
          exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1
        unfold ℓ flagMargin at h1
        simp only [hi, ↓reduceIte] at h1
        linarith
      have hθ_on : ∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]
          exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1
        unfold ℓ flagMargin at h1
        simp only [hi, ↓reduceIte] at h1
        linarith
      rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
      exact theorem_G_T1_at_point hv q hq_pos hq_le2 V hvV S hR_nn le_rfl θ
        hθ_off hθ_on (hS_bud S) z_sum hyV hnorm
    · -- Subcase B2: `∃ E, matroidRank V E < ∑_{i ∈ E} ℓ i` → extract maximal rank-1 flat `C ⊆ Sᶜ`!
      push Not at hindep
      rcases hindep with ⟨E, hE_viol⟩
      let F : Finset (Fin n) := E \ S
      have hF_sub : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      have hsplit_E : ∑ i ∈ E, ℓ i = ((E ∩ S).card : ℝ) + ∑ i ∈ F, ℓ i := by
        have hunion : (E ∩ S) ∪ F = E := by ext i; simp only [F, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (E ∩ S) F := Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by
          have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
          simp only [ℓ, flagMargin, hiS, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hrk_E := matroidRank_union_coloops V E
      have hF_viol : (matroidRank V F : ℝ) < ∑ i ∈ F, ℓ i := by
        rw [hsplit_E, hrk_E, Nat.cast_add] at hE_viol
        linarith
      -- Helper: `RppAllOKW 2` implies `∑ i ∈ G, ℓ i ≤ matroidRank V G` for EVERY `G ⊆ Sᶜ` with `2 ≤ matroidRank V G`!
      have hRpp_ge2 : ∀ G : Finset (Fin n), G ⊆ Sᶜ → 2 ≤ matroidRank V G →
          ∑ i ∈ G, ℓ i ≤ (matroidRank V G : ℝ) := by
        intro G hG_sub hG_rk2
        have hG_disj_S : G ∩ S = ∅ := by
          ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hiG hiS; exact (Finset.mem_compl.mp (hG_sub hiG)) hiS
        have hG_sdiff : G \ S = G := Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_iff_inter_eq_empty.mpr hG_disj_S)
        have hG_rk_le : matroidRank V G ≤ j - S.card + 1 := by
          have hcol_rk := matroidRank_union_coloops V Finset.univ
          have hrk_univ : matroidRank V Finset.univ = j + 1 := by
            unfold matroidRank
            let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
              toFun := restrictToF Finset.univ
              invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
            }
            change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
            rw [LinearEquiv.finrank_map_eq e V, hV_dim]
          have hcompl : Finset.univ \ S = Sᶜ := by ext i; simp
          rw [hrk_univ, Finset.univ_inter, hcompl] at hcol_rk
          change j + 1 = S.card + matroidRank V Sᶜ at hcol_rk
          have hmono := matroidRank_mono V hG_sub
          omega
        have hG_card_le : G.card ≤ n - S.card := by
          have h1 := Finset.card_le_card hG_sub
          rw [Finset.card_compl, Fintype.card_fin] at h1; exact h1
        have hG_rk_card : matroidRank V G ≤ G.card := matroidRank_le_card V G
        rcases hok with ⟨hM, hden', hinter, hedge, _⟩
        have hL_rk : Module.finrank ℝ ↥(V ⊓ wOrthogonal q ((v k₀ : ℝ) • u)) ≤ j := by
          rw [hvu_eq]
          have hker_dim : Module.finrank ℝ L + 1 = Module.finrank ℝ V := by
            let φ : V →ₗ[ℝ] ℝ := {
              toFun := fun x => wInner q x.1 (fun s => (v s : ℝ))
              map_add' := fun x y => by
                unfold wInner
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun s _ => by simp only [Submodule.coe_add, Pi.add_apply]; ring
              map_smul' := fun c x => by
                unfold wInner
                rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring
            }
            have hsurj : LinearMap.range φ = ⊤ := by
              rw [Submodule.eq_top_iff']
              intro t
              have hwv_pos : 0 < wNormSq q (fun s => (v s : ℝ)) := by
                unfold wNormSq wInner
                exact Finset.sum_pos (fun s _ => div_pos (mul_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 s))) (hq_pos s))
                  ⟨k₀, Finset.mem_univ k₀⟩
              refine ⟨(t / wNormSq q (fun s => (v s : ℝ))) • ⟨fun s => (v s : ℝ), hvV⟩, ?_⟩
              rw [map_smul, smul_eq_mul]
              exact div_mul_cancel₀ t hwv_pos.ne'
            have hker_eq : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ L := by
              let eL : LinearMap.ker φ ≃ₗ[ℝ] L := {
                toFun := fun x => ⟨x.1.1, x.1.2, by
                  show wInner q (fun s => (v s : ℝ)) x.1.1 = 0
                  rw [wInner_comm]; exact LinearMap.mem_ker.mp x.2⟩
                invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
                  rw [LinearMap.mem_ker]; dsimp [φ]; rw [wInner_comm]; exact x.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
              }
              exact eL.finrank_eq
            have h1 := LinearMap.finrank_range_add_finrank_ker φ
            rw [hsurj, finrank_top, Module.finrank_self, hker_eq] at h1
            omega
          rw [hV_dim] at hker_dim
          change Module.finrank ℝ L ≤ j
          omega
        have hw_within : withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) G.card (matroidRank V G) M W_hi = true := by
          rcases lt_or_eq_of_le hG_rk_le with hlt | heq
          · have ht7 := subspace_proper_flat_card_le V hV_dim rfl (by omega : S.card ≤ j) hG_sub rfl hlt
            exact hinter (matroidRank V G) (Finset.mem_Icc.mpr ⟨hG_rk2, hlt.le⟩)
              G.card (Finset.mem_Icc.mpr ⟨by omega, ht7.2⟩)
          · rcases eq_or_lt_of_le hG_card_le with hcard_eq | hcard_lt
            · rw [heq, hcard_eq]; exact hedge
            · have hcard_sub : G.card ≤ n - j - 2 + matroidRank V G := by rw [heq]; omega
              exact hinter (matroidRank V G) (Finset.mem_Icc.mpr ⟨hG_rk2, heq.le⟩)
                G.card (Finset.mem_Icc.mpr ⟨by omega, hcard_sub⟩)
        have hsum_le := margin_with_coloops_sum_le_of_withinRppWQ hM u hu hvk0_pos V
          (hvu_eq.symm ▸ hvV) hL_rk S G (by rw [hG_sdiff])
          (by simpa [sum_rppW_eq_totalW] using hW_hi) (Budget.Rq_nonneg hden) (by rw [hG_sdiff]; exact hw_within)
        have hsum_eq : ∑ i ∈ G, flagMargin q hq_pos L S ((Budget.gq n : ℚ) : ℝ) R_δ i = ∑ i ∈ G, ℓ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hg_eq : ((Budget.gq n : ℚ) : ℝ) = g := by unfold Budget.gq g; push_cast; rfl
          rw [hg_eq]
        rw [hG_disj_S, Finset.card_empty, zero_add, hvu_eq] at hsum_le
        rw [← hsum_eq]
        exact hsum_le
      -- Deduce `matroidRank V F = 1` and `2 ≤ F.card`
      have hF_ne : F.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : matroidRank V ∅ = 0 :=
          Nat.eq_zero_of_le_zero (by simpa using matroidRank_le_card V ∅)
        rw [hemp, h0, Finset.sum_empty, Nat.cast_zero] at hF_viol
        linarith
      have hF_rk_pos : 1 ≤ matroidRank V F := by
        rcases hF_ne with ⟨i₀, hi₀⟩
        unfold matroidRank
        have hv_ne : restrictToF F (fun s => (v s : ℝ)) ≠ 0 := fun h0 =>
          (hv.1 i₀).ne' (Nat.cast_eq_zero.mp (congrFun h0 ⟨i₀, hi₀⟩))
        have hspan : Submodule.span ℝ ({restrictToF F (fun s => (v s : ℝ))} : Set _) ≤
            V.map (restrictToF F) := by
          rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.mem_map_of_mem hvV
        have h1 := Submodule.finrank_mono hspan
        rwa [finrank_span_singleton hv_ne] at h1
      have hF_rk1 : matroidRank V F = 1 := by
        by_contra hne
        have hge2 : 2 ≤ matroidRank V F := by omega
        linarith [hRpp_ge2 F hF_sub hge2]
      have hF_card2 : 2 ≤ F.card := by
        by_contra hlt2
        have h1 : F.card = 1 := by have := hF_ne.card_pos; omega
        rcases Finset.card_eq_one.mp h1 with ⟨i₀, hF_eq⟩
        have hi₀_notS : i₀ ∉ S := Finset.mem_compl.mp (hF_sub (hF_eq ▸ Finset.mem_singleton_self i₀))
        rw [hF_rk1, Nat.cast_one] at hF_viol
        rw [hF_eq, Finset.sum_singleton] at hF_viol
        linarith [hℓ_le1_off i₀ hi₀_notS]
      -- Form maximal rank-1 flat `C` in `Sᶜ` containing `F`
      let C : Finset (Fin n) := Sᶜ.filter fun i => matroidRank V (insert i F) = 1
      have hFC_and_rk := matroidRank_flat_eq_one V F Sᶜ hF_rk1 hF_sub
      have hFC : F ⊆ C := hFC_and_rk.1
      have hC_rk : matroidRank V C = 1 := hFC_and_rk.2
      have hC_sub_Sc : C ⊆ Sᶜ := Finset.filter_subset _ _
      have hC_disj_S : Disjoint S C :=
        Finset.disjoint_left.mpr fun i hiS hiC => (Finset.mem_compl.mp (hC_sub_Sc hiC)) hiS
      have hC_card2 : 2 ≤ C.card := hF_card2.trans (Finset.card_le_card hFC)
      have hC_card_le : C.card ≤ n - j := by
        have hsm := submodular_subspace_rank V C Cᶜ
        have hunion : C ∪ Cᶜ = Finset.univ := Finset.union_compl C
        have hrk_univ : matroidRank V Finset.univ = j + 1 := by
          unfold matroidRank
          let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
            toFun := restrictToF Finset.univ
            invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
          }
          change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
          rw [LinearEquiv.finrank_map_eq e V, hV_dim]
        have hle_Cc : matroidRank V Cᶜ ≤ Cᶜ.card := matroidRank_le_card V Cᶜ
        have hCc_card : Cᶜ.card = n - C.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [hunion, hrk_univ, hC_rk] at hsm
        omega
      have hC_sum_gt1 : 1 < ∑ i ∈ C, ℓ i := by
        have h1 : ∑ i ∈ F, ℓ i ≤ ∑ i ∈ C, ℓ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hFC fun i _ _ => hℓ_nn i
        rw [hF_rk1, Nat.cast_one] at hF_viol
        linarith
      -- Check independence polytope of `ℓ' := if i ∈ C then 0 else ℓ i` on `V' := contractSubspace V C`!
      have htorus_C : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) := by
        let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
        have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by dsimp [ℓ']; split_ifs; exact le_rfl; exact hℓ_nn i
        have hℓ'_rk : ∀ E' : Finset (Fin n),
            ∑ i ∈ E', ℓ' i ≤ (matroidRank (contractSubspace V C) E' : ℝ) := by
          intro E'
          let G : Finset (Fin n) := (E' \ S) \ C
          -- `∑_{i ∈ E'} ℓ' i = (E' ∩ S).card + ∑_{i ∈ G} ℓ i`
          have hsum_E' : ∑ i ∈ E', ℓ' i = ((E' ∩ S).card : ℝ) + ∑ i ∈ G, ℓ i := by
            have hdisj1 : Disjoint (E' ∩ S) (E' \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            have hunion1 : (E' ∩ S) ∪ (E' \ S) = E' := by
              ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            conv_lhs => rw [← hunion1]
            rw [Finset.sum_union hdisj1]
            congr 1
            · have h1 : ∀ i ∈ E' ∩ S, ℓ' i = 1 := fun i hi => by
                have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
                have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj_S hiS
                simp only [ℓ', ℓ, flagMargin, hiS, hiC, ↓reduceIte]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            · have hdisj2 : Disjoint ((E' \ S) ∩ C) G := Finset.disjoint_left.mpr fun i h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
              have hunion2 : ((E' \ S) ∩ C) ∪ G = E' \ S := by
                ext i; simp only [G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [← hunion2, Finset.sum_union hdisj2]
              have h0 : ∑ i ∈ (E' \ S) ∩ C, ℓ' i = 0 :=
                Finset.sum_eq_zero fun i hi => by simp [ℓ', (Finset.mem_inter.mp hi).2]
              rw [h0, zero_add]
              exact Finset.sum_congr rfl fun i hi => by simp [ℓ', (Finset.mem_sdiff.mp hi).2]
          -- Lower bound `matroidRank (contractSubspace V C) E' ≥ (E' ∩ S).card + matroidRank (contractSubspace V C) G`
          have hrk_E' : (E' ∩ S).card + matroidRank (contractSubspace V C) G ≤
              matroidRank (contractSubspace V C) E' := by
            have hsub_E' : (E' ∩ S) ∪ G ⊆ E' := by
              intro i hi
              rcases Finset.mem_union.mp hi with h1 | h2
              · exact (Finset.mem_inter.mp h1).1
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
            have hmono := matroidRank_mono (contractSubspace V C) hsub_E'
            have hcon1 := matroidRank_contractSubspace V C ((E' ∩ S) ∪ G)
            have hcon2 := matroidRank_contractSubspace V C G
            have hcol_V := matroidRank_union_coloops V (((E' ∩ S) ∪ G) ∪ C)
            have hinter_S : (((E' ∩ S) ∪ G) ∪ C) ∩ S = E' ∩ S := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_union, G, Finset.mem_sdiff]
              constructor
              · rintro ⟨(⟨hiE, hiS⟩ | ⟨⟨_, hnotS⟩, _⟩) | hiC, hiS'⟩
                · exact ⟨hiE, hiS⟩
                · exact (hnotS hiS').elim
                · exact (Finset.disjoint_left.mp hC_disj_S hiS' hiC).elim
              · rintro ⟨hiE, hiS⟩
                exact ⟨Or.inl (Or.inl ⟨hiE, hiS⟩), hiS⟩
            have hsdiff_S : (((E' ∩ S) ∪ G) ∪ C) \ S = G ∪ C := by
              ext i
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, G]
              constructor
              · rintro ⟨(⟨_, hiS⟩ | ⟨⟨hiE, hnotS⟩, hnotC⟩) | hiC, hnotS'⟩
                · exact (hnotS' hiS).elim
                · exact Or.inl ⟨⟨hiE, hnotS⟩, hnotC⟩
                · exact Or.inr hiC
              · rintro (⟨⟨hiE, hnotS⟩, hnotC⟩ | hiC)
                · exact ⟨Or.inl (Or.inr ⟨⟨hiE, hnotS⟩, hnotC⟩), hnotS⟩
                · exact ⟨Or.inr hiC, fun hiS => Finset.disjoint_left.mp hC_disj_S hiS hiC⟩
            rw [hinter_S, hsdiff_S] at hcol_V
            omega
          -- Bound `∑_{i ∈ G} ℓ i ≤ matroidRank (contractSubspace V C) G`
          have hG_bound : ∑ i ∈ G, ℓ i ≤ (matroidRank (contractSubspace V C) G : ℝ) := by
            by_cases hG_emp : G = ∅
            · simp [hG_emp]
            · rcases Finset.ne_empty_iff_nonempty.mp hG_emp with ⟨g₀, hg₀⟩
              have hg₀_notC : g₀ ∉ C := (Finset.mem_sdiff.mp hg₀).2
              have hg₀_Sc : g₀ ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg₀).1).2
              have hrk_ins : 2 ≤ matroidRank V (insert g₀ F) := by
                have hne1 : matroidRank V (insert g₀ F) ≠ 1 := fun h1 =>
                  hg₀_notC (Finset.mem_filter.mpr ⟨hg₀_Sc, h1⟩)
                have hge1 : 1 ≤ matroidRank V (insert g₀ F) :=
                  hF_rk1 ▸ matroidRank_mono V (Finset.subset_insert g₀ F)
                omega
              have hGC_sub_Sc : G ∪ C ⊆ Sᶜ := by
                intro i hi
                rcases Finset.mem_union.mp hi with hiG | hiC
                · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiG).1).2
                · exact hC_sub_Sc hiC
              have hGC_rk2 : 2 ≤ matroidRank V (G ∪ C) := by
                have hsub_GC : insert g₀ F ⊆ G ∪ C := by
                  intro i hi
                  rcases Finset.mem_insert.mp hi with rfl | hiF
                  · exact Finset.mem_union_left C hg₀
                  · exact Finset.mem_union_right G (hFC hiF)
                exact hrk_ins.trans (matroidRank_mono V hsub_GC)
              have hGC_sum := hRpp_ge2 (G ∪ C) hGC_sub_Sc hGC_rk2
              have hdisj_GC : Disjoint G C := Finset.disjoint_left.mpr fun i hiG hiC =>
                (Finset.mem_sdiff.mp hiG).2 hiC
              rw [Finset.sum_union hdisj_GC] at hGC_sum
              have hcon := matroidRank_contractSubspace V C G
              rw [hC_rk] at hcon
              have hconR : (matroidRank (contractSubspace V C) G : ℝ) + 1 = (matroidRank V (G ∪ C) : ℝ) := by
                exact_mod_cast hcon
              linarith
          rw [hsum_E']
          have hrk_E'R : ((E' ∩ S).card : ℝ) + (matroidRank (contractSubspace V C) G : ℝ) ≤
              (matroidRank (contractSubspace V C) E' : ℝ) := by exact_mod_cast hrk_E'
          linarith
        obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
          indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
        have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
          rw [hV_intSpan] at hℓ''_mem ⊢
          exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
        exact hmar''.mono hℓ''_ge
      exact Or.inr (hfinish_parallel C hC_disj_S hC_card2 hC_card_le hC_rk htorus_C)

end RppDispatch

/-! ## §5  `H₀` Shape Extraction & `SectionBoundHolds` (`r = 0`) -/

section H0Shape

/-- **General `C1` Ellipsoid Shape Extraction (`h0_shape_of_ellipsoid_certs`):**
Extracts the pure shape inequality
`(H₀ : ℝ) * (∏ i, u i) ^ ((2 : ℝ) / n) ≤ (∑ i, shapeW (u i)) * (∏ i, shapeQ (u i))`
from the `C1` interval-cut Bernstein certificates (`hmid`, `hpair`, `hH`), matching
`ProductBound.ellipsoid_speed_product_bound` without requiring uniform `flagK`. -/
theorem h0_shape_of_ellipsoid_certs {n K p₁ p₂ pm : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ : ℚ} (hCm_pos : 0 < Cm) (_hCp_pos : 0 < Cp) (hH₀_pos : 0 < H₀)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun i => Staged.speedWeight (u i)
    (H₀ : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2 / q i) * (∏ i : Fin n, q i) := by
  intro u q
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hi1_max, hi_rest, hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  have hv_k0_eq : v k₀ = v i₁ := le_antisymm (hi1_max k₀) (hmax i₁)
  have hu_eq : ∀ i, u i = (v i : ℝ) / (v i₁ : ℝ) := fun i => by simp [u, hv_k0_eq]
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  have hu_pos : ∀ i, 0 < u i := fun i => by rw [hu_eq]; exact div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => by
    rw [hu_eq, div_le_one hv1_pos]; exact_mod_cast hi1_max i
  have hu1 : u i₁ = 1 := by rw [hu_eq]; exact div_self hv1_pos.ne'
  have hq_pos : ∀ i, 0 < q i := fun i => shapeQ_pos (hu_pos i) (hu_le1 i)
  set M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hpm_le_M : pm ≤ M := by
    have hK_le_M : K ≤ M := Nat.le_mul_of_pos_left K (by omega)
    omega
  have hp2_le_M : p₂ ≤ M := by
    have h2K_le_M : 2 * K ≤ M := by
      have : 2 ≤ n := by omega
      exact Nat.mul_le_mul_right K this
    omega
  have hp1_le_M : p₁ ≤ M := by omega
  -- Step 1: Weighted AM-GM on `s = univ.erase iₙ`
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  let p : Fin n → ℕ := fun i => if i = i₁ then p₁ else if i = i₂ then p₂ else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by dsimp only [p]; split_ifs <;> assumption
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hp_sum : ∑ i ∈ s, p i = M := by
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s']
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = p₂ := by simp [p, h12.symm]
    have hmid_eq : ∑ i ∈ smid, p i = (n - 3) * pm := by
      have hcongr : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hmid_eq]; omega
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by rw [← Nat.cast_sum, hp_sum]
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos
    (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  rw [hp_sum, hp_sumR] at hamgm
  have hsum_le_univ : ∑ i ∈ s, shapeW (u i) ≤ ∑ i : Fin n, shapeW (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => le_of_lt (hw_pos i))
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) hsum_le_univ M)
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s']
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) = (shapeW (u i₂)) ^ p₂ / (p₂ : ℝ) ^ p₂ := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - 3) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3]; ring
  have hprod_q : (∏ i : Fin n, q i) ^ M =
      (2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1]; exact shapeQ_one
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]; ring
  -- Step 2: Middle factors via `hmid`
  have hmid_prod : (Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm : ℝ) := by
      rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos))
        (pow_nonneg (le_of_lt (hu_pos i)) _)) fun i _ => ?_
    have h1 := hmid (u i) (hu_pos i) (hu_le1 i)
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hu_pos i)) (2 * pm))
    have hL : (Cm : ℝ) * (u i) ^ (2 * K - 2 * pm) * (u i) ^ (2 * pm) = (Cm : ℝ) * (u i) ^ (2 * K) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hR : (shapeQ (u i)) ^ (M - pm) * (u i) ^ (2 * pm) = (shapeW (u i)) ^ pm * (q i) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i) (hu_le1 i) hpm_le_M
    linarith
  -- Step 3: Pair factor `(i₂, iₙ)` via `C1` + `shapeA_antitoneOn` + `hpair`
  have hpair_prod : (Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]
      rw [div_le_div_iff₀ hden2_pos (by linarith)]
      nlinarith [hu_le1 i₂]
    have hun_lt_y2 : u iₙ < y₂ := by
      rw [hu_eq iₙ]; dsimp only [y₂]; rw [hu_eq i₂]; exact hC1
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hun_lt_y2) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hun_lt_y2)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _))
        hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]; rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 K]; rfl
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hdenA_pos : 0 < (u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
      mul_pos (pow_pos (hu_pos i₂) _) (pow_pos hden2_pos _)
    have hdenB_pos : 0 < (u iₙ) ^ (2 * K) := pow_pos (hu_pos iₙ) _
    have hcross : ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M * (u iₙ) ^ (2 * K) ≤
        (q iₙ) ^ M * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      (div_le_div_iff₀ hdenA_pos hdenB_pos).mp hanti_K
    have hp := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
    have h1 := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (pow_nonneg (le_of_lt (hu_pos i₂)) (2 * p₂)) (pow_nonneg (le_of_lt (hu_pos iₙ)) (2 * K)))
    have h2 := mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (pow_nonneg (le_of_lt (hq_pos i₂)) (M - p₂)) (pow_nonneg (le_of_lt (hu_pos i₂)) (2 * p₂)))
    have hpow2 : (u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂) = (u i₂) ^ (4 * K) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hsplit4 : (u i₂) ^ (4 * K) = (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
      rw [← pow_add]; congr 1; omega
    have hL : (Cp : ℝ) * (u i₂) ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) *
          ((u i₂) ^ (2 * p₂) * (u iₙ) ^ (2 * K)) =
        ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) *
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) := by
      calc _ = (Cp : ℝ) * ((u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂)) *
            ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) * (u iₙ) ^ (2 * K) := by ring
        _ = _ := by rw [hpow2, hsplit4]; ring
    have hR1 : (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
          ((u i₂) ^ (2 * p₂) * (u iₙ) ^ (2 * K)) =
        ((q i₂) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
          (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M * (u iₙ) ^ (2 * K)) := by
      change (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
          ((u i₂) ^ (2 * p₂) * (u iₙ) ^ (2 * K)) =
        ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
          (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M * (u iₙ) ^ (2 * K))
      ring
    have hR2 : ((q i₂) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
          ((q iₙ) ^ M * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) =
        ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) *
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) := by
      have hsw := shapeW_mul_shapeQ_pow (hu_pos i₂) (hu_le1 i₂) hp2_le_M
      change ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
          ((q iₙ) ^ M * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) =
        ((shapeW (u i₂)) ^ p₂ * (shapeQ (u i₂)) ^ M * (q iₙ) ^ M) *
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))
      rw [hsw]; ring
    have hcomb := (h1.trans_eq hR1).trans h2
    rw [hL, hR2] at hcomb
    exact le_of_mul_le_mul_right hcomb hdenA_pos
  -- Step 4: Combine into `(H₀ : ℝ)^M * (∏ u)^(2*K) ≤ ((∑ shapeW u) * (∏ q))^M`, then take `M`-th root!
  have hP_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm) := by positivity
  have hHR : (H₀ : ℝ) ^ M * ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) ≤
      (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hH
    simpa [M] using this
  have hpowM : (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ M := by
    have h2_id : (1 / 2 : ℝ) ^ p₁ * (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p₁) := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, pow_sub₀ (2 : ℝ) (by norm_num) hp1_le_M, div_eq_mul_inv]
    have hRHS_ge : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ M := by
      have hmul_amgm := mul_le_mul_of_nonneg_right hamgm_univ
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => (hq_pos i).le) M)
      rw [← mul_pow, hprod_w, hprod_q] at hmul_amgm
      have hmul_P := mul_le_mul_of_nonneg_left hmul_amgm hP_pos.le
      have hcancel : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((M : ℝ) ^ M *
            (((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
              ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm))) *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) := by
        have hP_ne := hP_pos.ne'
        field_simp [hP_ne]
        rw [← h2_id]; ring
      rw [hcancel] at hmul_P
      have hmid_pair := mul_le_mul hpair_prod hmid_prod
        (mul_nonneg (pow_nonneg (Rat.cast_nonneg.mpr hCm_pos.le) _) (Finset.prod_nonneg fun i _ => pow_nonneg (hu_pos i).le _))
        (mul_nonneg (mul_nonneg (pow_nonneg (hw_pos i₂).le _) (pow_nonneg (hq_pos i₂).le _)) (pow_nonneg (hq_pos iₙ).le _))
      have hscaled := mul_le_mul_of_nonneg_left hmid_pair
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) M) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (M - p₁)))
      have hLHS_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
          ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) *
            ((Cm : ℝ) ^ (n - 3) * ∏ i ∈ smid, (u i) ^ (2 * K))) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
            (∏ i : Fin n, u i) ^ (2 * K) := by
        rw [hprod_u]; ring
      rw [hLHS_eq] at hscaled
      linarith
    have hstep := mul_le_mul_of_nonneg_right hHR
      (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => (hu_pos i).le) (2 * K))
    have hcomb : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ M := by linarith
    exact le_of_mul_le_mul_left hcomb hP_pos
  -- Take `M`-th root: `((H₀ : ℝ) * (∏ u)^(2/n))^M = H₀^M * (∏ u)^(2*K)`!
  have hprod_u_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => hu_pos i
  have hLHS_pow : ((H₀ : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))) ^ M =
      (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) := by
    rw [mul_pow, ← Real.rpow_natCast ((∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))) M,
      ← Real.rpow_mul hprod_u_pos.le]
    have hexp : (2 : ℝ) / (n : ℝ) * (M : ℝ) = ((2 * K : ℕ) : ℝ) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [M]; push_cast; field_simp [hnR]
    rw [hexp, Real.rpow_natCast]
  rw [← hLHS_pow] at hpowM
  have hRHS_nn : 0 ≤ (∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i) :=
    mul_nonneg (Finset.sum_nonneg fun i _ => (hw_pos i).le) (Finset.prod_nonneg fun i _ => (hq_pos i).le)
  have hLHS_nn : 0 ≤ (H₀ : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
    mul_nonneg (Rat.cast_nonneg.mpr hH₀_pos.le) (Real.rpow_nonneg hprod_u_pos.le _)
  have hfinal : (H₀ : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i) :=
    le_of_pow_le_pow_left₀ hM_pos.ne' hRHS_nn hpowM
  exact hfinal

/-- Bridge from `(H₀ : ℝ) * (∏ u_i)^(2/n) ≤ totalW u * ∏ q_i` into
`Staged.SectionBoundHolds v 0 (n - 1) (4 * n^2 / H₀) tSum`. -/
theorem sectionBoundHolds_r0_of_h0_shape {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * wNormSq (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (tSum : Fin (n - 1) → ℝ)
    (htSum : ∀ j : Fin (n - 1),
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun m => Staged.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    {H₀ : ℚ} (hH₀_pos : 0 < H₀)
    (hshape :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
      (H₀ : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k)) :
    Staged.SectionBoundHolds v 0 (n - 1) (4 * (n : ℚ) ^ 2 / H₀) tSum := by
  have hH₀R : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀_pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < ((4 * (n : ℚ) ^ 2 / H₀ : ℚ) : ℝ) := by
    push_cast; positivity
  refine sectionBoundHolds_of_projected_covol_r0 (by omega) v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos hX_pos.le le_rfl ?_
  intro u q
  dsimp only at hshape
  have hmul := mul_le_mul_of_nonneg_left hshape (div_nonneg (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 by positivity) hH₀R.le)
  have hL : 4 * (n : ℝ) ^ 2 / (H₀ : ℝ) * ((H₀ : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ))) =
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) := by
    field_simp [hH₀R.ne']
  have hR : 4 * (n : ℝ) ^ 2 / (H₀ : ℝ) * ((∑ k : Fin n, u k ^ 2 / q k) * ∏ k : Fin n, q k) =
      ((4 * (n : ℚ) ^ 2 / H₀ : ℚ) : ℝ) * ((∏ k : Fin n, q k) * ∑ k : Fin n, u k ^ 2 / q k) := by
    push_cast; ring
  change 4 * (n : ℝ) ^ 2 / (H₀ : ℝ) * ((H₀ : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ))) ≤
      4 * (n : ℝ) ^ 2 / (H₀ : ℝ) * ((∑ k : Fin n, u k ^ 2 / q k) * ∏ k : Fin n, q k) at hmul
  linarith

/-- Reindexing helper: a `directW` theorem (`u 0 = 1`) transfers to ANY `v : Fin n → ℕ` with max at `k₀`
by swapping `0` and `k₀` (since `∏ u_i`, `∏ shapeQ (u_i)`, and `totalW u` are permutation-invariant!). -/
theorem shape_of_directW_r0 {n : ℕ} (hn : 0 < n) {W_lo H₀ : ℚ}
    (hdirect : ∀ (u : Fin n → ℝ), u ⟨0, hn⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (W_lo : ℝ) ≤ totalW u →
      (H₀ : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalW u * ∏ i : Fin n, shapeQ (u i))
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (hW : (W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ))) :
    let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
    (H₀ : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k) := by
  intro u q
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ k₀
  let u' : Fin n → ℝ := fun i => u (σ i)
  have hu'0 : u' ⟨0, hn⟩ = 1 := by
    have hvk0_ne : (v k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hv k₀).ne'
    simp [u', σ, u, div_self hvk0_ne]
  have hu' : ∀ i, 0 < u' i ∧ u' i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax (σ i))⟩
  have hW_eq : totalW u' = totalW u :=
    Equiv.sum_comp σ (fun i => u i ^ 2 / Staged.speedWeight (u i))
  have hprod_u : (∏ i : Fin n, u' i) = ∏ i : Fin n, u i := Equiv.prod_comp σ u
  have hprod_q : (∏ i : Fin n, shapeQ (u' i)) = ∏ i : Fin n, q i :=
    Equiv.prod_comp σ (fun i => shapeQ (u i))
  have hres := hdirect u' hu'0 hu' (hW_eq.symm ▸ hW)
  rwa [hprod_u, hprod_q, hW_eq] at hres

end H0Shape

/-! ## §6  Certified `W`-Sliced `r = 0` Stage-Chain Closure Engine -/

section StageChainR0

/-- Certified closure for a single parallel-class size `(j, k)` during an `r = 0` stage step. -/
inductive ParallelClosureCert where
  | dmax (uCert : Staged.RatLogCert)
  | pdd (Gp : ℚ) (uCert : Staged.RatLogCert) (mPd kPd cPd dPd : ℕ)
  deriving DecidableEq, Repr

/-- Certified `r = 0` stage row (`a` shifts, pooled `ds`, upper bound `B'`, log cert). -/
structure StageRowR0 where
  a : List ℕ
  ds : List ℚ
  B' : ℚ
  cert : Staged.RatLogCert
  deriving DecidableEq, Repr

/-- One certified transition `prevRow → nextRow` at `r = 0`. -/
structure StageStepR0 where
  lamPrev : ℚ
  nextRow : StageRowR0
  closures : List ((ℕ × ℕ) × ParallelClosureCert)
  deriving DecidableEq, Repr

/-- Complete certified `r = 0` stage chain for a single `W`-interval `[W_lo, W_hi]`. -/
structure WIntervalChainR0 where
  W_lo : ℚ
  W_hi : ℚ
  H0 : ℚ
  initRow : StageRowR0
  steps : List StageStepR0
  deriving DecidableEq, Repr

/-- Computable checker verifying that `caps : List ℕ` (length `n - 1`) is dominated at every
`1 ≤ j ≤ n - 2` (with `caps[j - 1] > 0`) and EVERY `0 ≤ s < j` by some entry in an `RppAllOKW 2`
table `tab : List (ℕ × ℕ × ℕ × ℕ)`. -/
def checkCapsFromRppTable (n : ℕ) (caps : List ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (caps.length = n - 1) &&
  (List.range (n - 2)).all fun j0 =>
    let j := j0 + 1
    let c := caps.getD j0 0
    decide (c = 0) ||
      (List.range j).all fun s =>
        tab.any fun e => decide (e.1 = n ∧ e.2.1 = j ∧ e.2.2.1 = s ∧ c ≤ e.2.2.2)

theorem rppAllOKW_of_checkCapsFromRppTable {n M : ℕ} {W_hi : ℚ}
    {caps : List ℕ} {tab : List (ℕ × ℕ × ℕ × ℕ)}
    (htab : ∀ e ∈ tab, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 M W_hi)
    (hchk : checkCapsFromRppTable n caps tab = true) :
    ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ a, 0 < a → a ≤ caps.getD (j - 1) 0 →
      ∀ s < j, RppAllOKW 2 n j s a M W_hi := by
  unfold checkCapsFromRppTable at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hchk
  intro j hj1 hjn a ha0 ha_le s hs
  have hj0 : j - 1 < n - 2 := by omega
  have h1 := hchk.2 (j - 1) hj0
  have hne0 : caps.getD (j - 1) 0 ≠ 0 := by omega
  rcases h1 with h0 | hall
  · exact (hne0 h0).elim
  · have hjeq : j - 1 + 1 = j := by omega
    rcases hall s (hjeq.symm ▸ hs) with ⟨e, he_mem, he_n, he_j, he_s, he_a⟩
    have hok := htab e he_mem
    rw [he_n, he_j, he_s, hjeq] at hok
    exact rppAllOKW_mono_a hok (ha_le.trans he_a)

/-- Computable `r = 0` row checker wrapping `Staged.checkCellFinal`. -/
def checkStageRowR0 (n : ℕ) (H0 B : ℚ) (row : StageRowR0) : Bool :=
  decide (0 < H0 ∧ row.a.length = n - 1 ∧ row.ds.length = n - 1) &&
  Staged.checkCellFinal n 0 (n - 1) (4 * (n : ℚ) ^ 2 / H0)
    (flagFsOfList n row.a) (listToFin (n - 1) row.ds) row.B' B row.cert

/-- Computable closure checker for a single `(j, k)` parallel-class certificate. -/
def checkClosureCert (n : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (B_prev B_tgt lamPrev : ℚ) (j k a : ℕ) : ParallelClosureCert → Bool
  | .dmax uCert =>
      decide (n - k < tab.length) &&
      GcdShiftGen.checkDmaxWitnessCellSharp n j k (tab.getD (n - k) 1) Mn
        (Staged.flagFdelta n j a) 1 B_tgt [(0, lamPrev)] uCert
  | .pdd Gp uCert mPd kPd cPd dPd =>
      PddWaste.checkPDWitnessCellSharpPdd n B_prev Mn [(0, lamPrev)] N_Q facs
        j k a Gp uCert mPd kPd cPd dPd

/-- Computable checker for one `r = 0` stage step `prevRow → step.nextRow`. -/
def checkStageStepR0 (n : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (H0 B_tgt : ℚ) (caps : List ℕ) (prevRow : StageRowR0) (step : StageStepR0) : Bool :=
  decide (0 < step.lamPrev ∧ prevRow.ds.length = n - 1 ∧
    1 / listProd prevRow.ds ≤ step.lamPrev) &&
  checkStageRowR0 n H0 step.nextRow.B' step.nextRow &&
  (List.range (n - 1)).all fun j0 =>
    let j := j0 + 1
    let ap := prevRow.a.getD j0 0
    let an := step.nextRow.a.getD j0 0
    decide (an = ap) ||
      (decide (j ≤ n - 2 ∧ 0 < an ∧ an ≤ caps.getD j0 0 ∧
        2 < Budget.den n j an ∧
        2 * (Budget.Rq n j an) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) &&
       (List.range (n - j - 1)).all fun k0 =>
         let k := k0 + 2
         t3wOkQ n j k an ||
           step.closures.any fun p =>
             decide (p.1 = (j, k)) &&
             checkClosureCert n tab Mn N_Q facs prevRow.B' B_tgt step.lamPrev j k an p.2)

/-- Recursive checker for a sequence of `StageStepR0` transitions ending at `B' ≤ B_tgt`. -/
def checkStageStepsR0 (n : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (H0 B_tgt : ℚ) (caps : List ℕ) (prevRow : StageRowR0) : List StageStepR0 → Bool
  | [] => decide (prevRow.B' ≤ B_tgt)
  | step :: rest =>
      checkStageStepR0 n tab Mn N_Q facs H0 B_tgt caps prevRow step &&
      checkStageStepsR0 n tab Mn N_Q facs H0 B_tgt caps step.nextRow rest

/-- Complete pure-kernel checker for a `WIntervalChainR0`. -/
def checkWIntervalChainR0 (n : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (B_tgt : ℚ) (caps : List ℕ) (chain : WIntervalChainR0) : Bool :=
  decide (chain.initRow.a = List.replicate (n - 1) 0) &&
  checkStageRowR0 n chain.H0 chain.initRow.B' chain.initRow &&
  checkStageStepsR0 n tab Mn N_Q facs chain.H0 B_tgt caps chain.initRow chain.steps

/-- Soundness of a single `StageStepR0` transition at `r = 0`. -/
private theorem stageStepR0_sound {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {W_hi H0 B_tgt : ℚ} (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℕ}
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ a, 0 < a → a ≤ caps.getD (j - 1) 0 →
      ∀ s < j, RppAllOKW 2 n j s a M W_hi)
    {prevRow : StageRowR0} {step : StageStepR0}
    (hprev_row : checkStageRowR0 n H0 prevRow.B' prevRow = true)
    (hprev_sat : ∀ j : Fin (n - 1),
      ((flagFsOfList n prevRow.a j : ℚ) : ℝ) ≤
        ∑ i ∈ Finset.Iic j, wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (hprev_B : Real.log (speedProd v : ℝ) < (prevRow.B' : ℝ))
    (hstep : checkStageStepR0 n tab Mn N_Q facs H0 B_tgt caps prevRow step = true) :
    ∀ j : Fin (n - 1),
      ((flagFsOfList n step.nextRow.a j : ℚ) : ℝ) ≤
        ∑ i ∈ Finset.Iic j, wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) := by
  unfold checkStageStepR0 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hstep
  rcases hstep with ⟨⟨⟨_, hds_len, hlam_le⟩, _⟩, hall_j⟩
  -- Extract `checkPool` for `prevRow`
  unfold checkStageRowR0 Staged.checkCellFinal at hprev_row
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hprev_row
  have hpool_prev : Staged.checkPool (flagFsOfList n prevRow.a) (listToFin (n - 1) prevRow.ds) = true :=
    hprev_row.2.1.1
  have hlam_fin : ((1 : ℕ) : ℚ) / (∏ i : Fin (n - 1), listToFin (n - 1) prevRow.ds i) ≤ step.lamPrev := by
    rw [← listProd_eq_fin_prod_of_len hds_len]
    simpa using hlam_le
  -- Sum helper: `∑ i : Fin (j.1 + 1), f ⟨i.1, _⟩ = ∑ i ∈ Finset.Iic j, f i`
  have hsum_Iic : ∀ (j : Fin (n - 1)) (f : Fin (n - 1) → ℝ),
      ∑ i : Fin (j.1 + 1), f ⟨i.1, by omega⟩ = ∑ i ∈ Finset.Iic j, f i := fun j f =>
    Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun i _ => Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)))
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i hi => ⟨⟨i.1, by have := Fin.le_def.mp (Finset.mem_Iic.mp hi); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  intro j
  have hj_chk := hall_j j.1 j.2
  set ap := prevRow.a.getD j.1 0
  set an := step.nextRow.a.getD j.1 0
  rcases hj_chk with han_eq | ⟨⟨hj_le, han_pos, han_cap, hden, hcol⟩, hall_k⟩
  · -- `an = ap`: reuse `hprev_sat j`!
    have hEq : flagFsOfList n step.nextRow.a j = flagFsOfList n prevRow.a j := by
      unfold flagFsOfList; exact congrArg (Staged.flagFdelta n (j.1 + 1)) han_eq
    rw [hEq]; exact hprev_sat j
  · -- `an > 0`, `j + 1 ≤ n - 2`, `an ≤ caps[j]`: run unconditional §4 dispatch!
    have hrpp := hcaps (j.1 + 1) (by omega) hj_le an han_pos (by simpa using han_cap)
    have hdisp := flagFdelta_lt_or_parallel_class hn (by omega) hj_le hprev hv k₀ hmax z hdet
      bStar horth hgs hW_hi hden hcol hrpp
    rcases hdisp with hlt | ⟨C, hC2, hC_le, ht3_f, hsum_sub, hprod_sub⟩
    · have hsum_j := hsum_Iic j (fun i => wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
      dsimp only at hlt
      rw [hsum_j] at hlt
      exact hlt.le
    · exfalso
      have hk0 : C.card - 2 < n - (j.1 + 1) - 1 := by omega
      have hk_chk := hall_k (C.card - 2) hk0
      have hk_eq : C.card - 2 + 2 = C.card := by omega
      rw [hk_eq, ht3_f] at hk_chk
      rcases hk_chk with hfalse | ⟨p, _, hp_eq, hp_chk⟩
      · exact absurd hfalse (by decide)
      -- Close `C` via `Dmax` or `Pdd`!
      set d_div : ℕ := C.gcd v
      have hd_pos : 1 ≤ d_div := by
        rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨i₀, hi₀⟩
        have hne : d_div ≠ 0 := fun h0 => (hv.1 i₀).ne' (zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd hi₀))
        omega
      have hdiv : ∀ i ∈ C, d_div ∣ v i := fun i hi => Finset.gcd_dvd hi
      let t_sub : Fin (j.1 + 1) → ℝ := fun i =>
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)
      have ht_sub_nn : ∀ i : Fin (j.1 + 1), 0 ≤ t_sub i := fun i => by
        dsimp only [t_sub]; unfold wNormSq wInner
        exact Finset.sum_nonneg fun s _ => div_nonneg (mul_self_nonneg _)
          (Staged.speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)))
            ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s))).le
      cases hcert : p.2 with
      | dmax uCert =>
        rw [hcert] at hp_chk
        unfold checkClosureCert at hp_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_chk
        exact GcdShiftGen.heavy_class_closed_Dmax_of_cell_table hprev v hv.1 hprim hv.2 k₀ hmax
          z hdet bStar horth hgs (r := 0) (m := n - 1) (by omega) ht_kz
          (flagFsOfList n prevRow.a) (listToFin (n - 1) prevRow.ds) hpool_prev hprev_sat
          Fin.elim0 (linearIndependent_empty_type) (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
          (Dcell := 1) one_pos (fun _ => rfl) (by simp) htab hp_chk.1
          (lamList := [(0, step.lamPrev)]) (lam := step.lamPrev) (by simp) hlam_fin hMn_bound
          hp_chk.2 C rfl d_div hd_pos hdiv hB_tgt_le t_sub ht_sub_nn hsum_sub
          (by simpa [one_mul] using hprod_sub)
      | pdd Gp uCert mPd kPd cPd dPd =>
        rw [hcert] at hp_chk
        unfold checkClosureCert at hp_chk
        exact PddWaste.heavy_class_closed_PD_pdd_of_cell_table v hv.1 k₀ hmax
          z hdet bStar horth hgs (r := 0) (m := n - 1) (by omega) ht_kz
          (flagFsOfList n prevRow.a) (listToFin (n - 1) prevRow.ds) hpool_prev hprev_sat
          Fin.elim0 (linearIndependent_empty_type) (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
          (Dcell := 1) one_pos (fun _ => rfl) (by simp) hD hQ hNQ hfacs hdvd
          (lamList := [(0, step.lamPrev)]) (lam := step.lamPrev) (by simp) hlam_fin hMn_bound
          hp_chk C rfl d_div hd_pos hdiv hprev_B t_sub ht_sub_nn hsum_sub hprod_sub

/-- Soundness of a full `WIntervalChainR0` on a single `W`-interval `[W_lo, W_hi]`:
derives `False` from `totalW u ∈ [W_lo, W_hi]` and `B_tgt ≤ log (speedProd v)`! -/
theorem wIntervalChainR0_contradiction {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℕ}
    (chain : WIntervalChainR0)
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hshape :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
      (chain.H0 : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ a, 0 < a → a ≤ caps.getD (j - 1) 0 →
      ∀ s < j, RppAllOKW 2 n j s a M chain.W_hi)
    (hchk : checkWIntervalChainR0 n tab Mn N_Q facs B_tgt caps chain = true) :
    False := by
  let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
  let q : Fin n → ℝ := fun s => Staged.speedWeight (u s)
  have hq_pos : ∀ s, 0 < q s := fun s =>
    Staged.speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)))
      ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s))
  obtain ⟨z, bStar, hdet, horth, hgs, ht_kz⟩ := exists_kz_flag_weighted hn v hv.1 hprim q hq_pos
  unfold checkWIntervalChainR0 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hinit_a, hinit_row⟩, hsteps⟩
  have hH0_pos : 0 < chain.H0 := by
    unfold checkStageRowR0 at hinit_row
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinit_row
    exact hinit_row.1.1
  let tSum : Fin (n - 1) → ℝ := fun j => ∑ i ∈ Finset.Iic j, wNormSq q (bStar i)
  have hsec : Staged.SectionBoundHolds v 0 (n - 1) (4 * (n : ℚ) ^ 2 / chain.H0) tSum :=
    sectionBoundHolds_r0_of_h0_shape (by omega) v hv.1 k₀ hmax z hdet bStar horth hgs
      ht_kz tSum (fun _ => le_rfl) hH0_pos hshape
  -- Helper: from `checkStageRowR0` + `hsat` deduce `Real.log (speedProd v : ℝ) < row.B'`
  have hlog_of_row : ∀ row : StageRowR0,
      checkStageRowR0 n chain.H0 row.B' row = true →
      (∀ j : Fin (n - 1), ((flagFsOfList n row.a j : ℚ) : ℝ) ≤ tSum j) →
      Real.log (speedProd v : ℝ) < (row.B' : ℝ) := by
    intro row hrow hsat
    unfold checkStageRowR0 at hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hlog := (Staged.log_prod_lt_of_checkCellFinal v hsec hsat hrow.2).1
    have hprod_eq : (∏ i : Fin n, (v i : ℝ)) = (speedProd v : ℝ) := by
      unfold speedProd; push_cast; rfl
    rwa [hprod_eq] at hlog
  -- Initial stage `a = [0, ..., 0]` holds unconditionally by §2!
  have hinit_sat : ∀ j : Fin (n - 1), ((flagFsOfList n chain.initRow.a j : ℚ) : ℝ) ≤ tSum j := by
    intro j
    have hget0 : chain.initRow.a.getD j.1 0 = 0 := by
      rw [hinit_a]; simp [List.getD, j.2]
    have h0 := flagFdelta_zero_lt_prefix_sum hn (by omega) (by omega : j.1 + 1 ≤ n - 1)
      hprev hv k₀ hmax z hdet bStar horth hgs
    have hsum_Iic : ∑ i : Fin (j.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) = tSum j :=
      Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)))
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i hi => ⟨⟨i.1, by have := Fin.le_def.mp (Finset.mem_Iic.mp hi); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_Iic] at h0
    unfold flagFsOfList
    rw [hget0]
    exact h0.le
  -- Induct along `chain.steps`!
  have hind : ∀ (steps : List StageStepR0) (currRow : StageRowR0),
      checkStageRowR0 n chain.H0 currRow.B' currRow = true →
      (∀ j : Fin (n - 1), ((flagFsOfList n currRow.a j : ℚ) : ℝ) ≤ tSum j) →
      checkStageStepsR0 n tab Mn N_Q facs chain.H0 B_tgt caps currRow steps = true →
      False := by
    intro steps
    induction steps with
    | nil =>
      intro currRow hrow hsat hfin
      unfold checkStageStepsR0 at hfin
      rw [decide_eq_true_eq] at hfin
      have hlt := hlog_of_row currRow hrow hsat
      have hle : (currRow.B' : ℝ) ≤ (B_tgt : ℝ) := by exact_mod_cast hfin
      linarith
    | cons step rest ih =>
      intro currRow hrow hsat hcons
      unfold checkStageStepsR0 at hcons
      rw [Bool.and_eq_true] at hcons
      have hcurr_B := hlog_of_row currRow hrow hsat
      have hnext_sat := stageStepR0_sound hn hprev v hv hprim k₀ hmax z hdet bStar horth hgs
        ht_kz hD hQ hNQ hfacs hdvd htab hMn_bound hW_hi hB_tgt_le hcaps hrow hsat hcurr_B hcons.1
      have hnext_row : checkStageRowR0 n chain.H0 step.nextRow.B' step.nextRow = true := by
        unfold checkStageStepR0 at hcons
        simp only [Bool.and_eq_true] at hcons
        exact hcons.1.1.2
      exact ih step.nextRow hnext_row hnext_sat hcons.2
  exact hind chain.steps chain.initRow hinit_row hinit_sat hsteps

/-- **Unconditional `W`-Sliced `r = 0` `LonelyRunnerPosInt` Combinator
(`lonelyRunnerPosInt_of_w_sliced_r0_chains`):**
Eliminates ALL external `hcell₁`/`hcell₂`/`hcoloop` parameters for any `n ≥ 2`!
Given a list of `W`-interval packages covering `[1/2, n/2]`, each supplying a verified
`WIntervalChainR0`, an `r = 0` `H₀` shape certificate on `[W_lo, W_hi]`, and `RppAllOKW 2`
caps for all `0 ≤ s < j`, concludes `LonelyRunnerPosInt n (1 / (n + 1))` unconditionally. -/
theorem lonelyRunnerPosInt_of_w_sliced_r0_chains {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    {tab : List ℕ} {Mn B_tgt : ℚ}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd_ce : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      D * N_Q ∣ speedProd v)
    (hlog_ge : (B_tgt : ℝ) ≤ Real.log ((D * N_Q : ℕ) : ℝ))
    (htab : GcdShiftGen.checkDmaxTable n tab = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {I : Type*} (intervals : List I)
    (chainOf : I → WIntervalChainR0)
    (capsOf : I → List ℕ)
    (hcover : ∀ w : ℝ, (1 : ℝ) / 2 ≤ w → w ≤ (n : ℝ) / 2 →
      ∃ idx ∈ intervals, ((chainOf idx).W_lo : ℝ) ≤ w ∧ w ≤ ((chainOf idx).W_hi : ℝ))
    (hshape : ∀ idx ∈ intervals,
      ∀ (v : Fin n → ℕ) (_hv : IsCounterexample v) (k₀ : Fin n) (_hmax : ∀ k, v k ≤ v k₀),
        ((chainOf idx).W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
        let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
        let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
        ((chainOf idx).H0 : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
          (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k))
    (hcaps : ∀ idx ∈ intervals, ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      ∀ a, 0 < a → a ≤ (capsOf idx).getD (j - 1) 0 →
      ∀ s < j, RppAllOKW 2 n j s a M (chainOf idx).W_hi)
    (hchk : ∀ idx ∈ intervals,
      checkWIntervalChainR0 n tab Mn N_Q facs B_tgt (capsOf idx) (chainOf idx) = true) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hv_k0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hu : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hv_k0_pos,
     (div_le_one hv_k0_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
      div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu i).1 (hu i).2).le
    have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
      have huk0 : u k₀ = 1 := div_self hv_k0_pos.ne'
      rw [huk0]; unfold Staged.speedWeight; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hk0_eq]
      exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
    · calc totalW u
          ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
            Finset.sum_le_sum fun i _ =>
              Staged.sq_div_speedWeight_le_half (hu i).1.le (hu i).2
        _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨idx, hidx, hW_lo, hW_hi⟩ := hcover (totalW u) hW_bounds.1 hW_bounds.2
  have hdvd : D * N_Q ∣ speedProd v := hdvd_ce v hv hprim
  have hsp_pos : 0 < speedProd v := by
    unfold speedProd
    exact Finset.prod_pos fun i _ => hv.1 i
  have hDNQ_pos : 0 < D * N_Q := by
    refine Nat.mul_pos (by omega) ?_
    rw [← hNQ]
    exact Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    hlog_ge.trans (Real.log_le_log (Nat.cast_pos.mpr hDNQ_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hsp_pos hdvd)))
  exact wIntervalChainR0_contradiction hn hprev v hv
    ((WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim)
    k₀ (fun i => hk₀_max i (Finset.mem_univ i))
    hD hQ hNQ hfacs hdvd htab hMn_bound hB_tgt_le (chainOf idx) hW_hi
    (hshape idx hidx v hv k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hW_lo)
    (hcaps idx hidx) (hchk idx hidx)

end StageChainR0

/-! ## §7  General Rational-Radius `RppAllOKWRat`, Pure-`ℕ` Fast Checker, `PddWaste` `Fj`-Wrapper,
    General `r ≥ 0` Stage-Chain Closure, and Multi-Phase Bootstrap Engine -/

section GeneralRatAndRankR

/-- Arbitrary rational-radius sliced R++ budget predicate `RppAllOKWRat`. -/
def RppAllOKWRat (ρmin n j s : ℕ) (R : ℚ) (M : ℕ) (W_hi : ℚ) : Prop :=
  0 < M ∧
  0 ≤ R ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinRppWQ n j (Budget.gq n) R k ρ M W_hi = true) ∧
  withinRppWQ n j (Budget.gq n) R (n - s) (j - s + 1) M W_hi = true ∧
  (1 ≤ s → 2 * R ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)

theorem rppAllOKWRat_mono_R {ρmin n j s M : ℕ} {R₁ R₂ W_hi : ℚ}
    (hR1 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) (hok : RppAllOKWRat ρmin n j s R₂ M W_hi) :
    RppAllOKWRat ρmin n j s R₁ M W_hi := by
  rcases hok with ⟨hM, _, hinter, hedge, hcol⟩
  refine ⟨hM, hR1, ?_, withinRppWQ_mono_R hR1 h12 hedge, ?_⟩
  · intro ρ hρ k hk
    exact withinRppWQ_mono_R hR1 h12 (hinter ρ hρ k hk)
  · intro hs
    have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ hR1 h12 2
    linarith [hcol hs]

/-- Pure-`ℕ` cross-multiplied checker for `withinRppWQ n j (Budget.gq n) (rp / rq) k ρ M (wp / wq)`. -/
def withinRppWRatNat (n j rp rq k ρ M wp wq : ℕ) : Bool :=
  let m1 := n + 1
  if 2 * k ≤ ρ * m1 then
    let rad := rppRadWNat n j k ρ M wp wq
    let diff := ρ * m1 - 2 * k
    decide (4 * rp ^ 2 * m1 ^ 2 * rad.1 ≤ diff ^ 2 * rq ^ 2 * rad.2)
  else false

theorem withinRppWQ_of_withinRppWRatNat {n j rp rq k ρ M wp wq : ℕ}
    (hM : 0 < M) (hrq : 0 < rq) (hwp : 0 < wp) (hwq : 0 < wq)
    (hchk : withinRppWRatNat n j rp rq k ρ M wp wq = true) :
    withinRppWQ n j (Budget.gq n) ((rp : ℚ) / (rq : ℚ)) k ρ M ((wp : ℚ) / (wq : ℚ)) = true := by
  unfold withinRppWRatNat at hchk
  dsimp only at hchk
  split_ifs at hchk with hgk
  · rw [decide_eq_true_eq] at hchk
    have hrad := rppRadWQ_eq_rppRadWNat (n := n) (j := j) (k := k) (ρ := ρ) hM hwp hwq
    set rad := rppRadWNat n j k ρ M wp wq
    have hm1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrq_pos : (0 : ℚ) < (rq : ℚ) := Nat.cast_pos.mpr hrq
    have hrad2_pos : (0 : ℚ) < (rad.2 : ℚ) := Nat.cast_pos.mpr hrad.1
    unfold withinRppWQ Budget.gq
    rw [decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · have hgkQ : ((2 * k : ℕ) : ℚ) ≤ ((ρ * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hgk
      rw [show 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) by
        push_cast; ring]
      rw [div_le_iff₀ hm1_pos]
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hgkQ
    · rw [hrad.2]
      have hdiff_cast : (((ρ * (n + 1) - 2 * k : ℕ) : ℚ)) =
          (ρ : ℚ) * ((n + 1 : ℕ) : ℚ) - 2 * (k : ℚ) := by
        rw [Nat.cast_sub hgk]; push_cast; ring
      have hrhs_eq : ((ρ : ℚ) - 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ)) ^ 2 =
          (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2) / ((n + 1 : ℕ) : ℚ) ^ 2 := by
        rw [hdiff_cast]; push_cast; field_simp [hm1_pos.ne']
      have hlhs_eq : 4 * ((rp : ℚ) / (rq : ℚ)) ^ 2 * ((rad.1 : ℚ) / (rad.2 : ℚ)) =
          (4 * (rp : ℚ) ^ 2 * (rad.1 : ℚ)) / ((rq : ℚ) ^ 2 * (rad.2 : ℚ)) := by
        field_simp [hrq_pos.ne', hrad2_pos.ne']
      rw [hlhs_eq, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hchkQ : ((4 * rp ^ 2 * (n + 1) ^ 2 * rad.1 : ℕ) : ℚ) ≤
          (((ρ * (n + 1) - 2 * k) ^ 2 * rq ^ 2 * rad.2 : ℕ) : ℚ) := by exact_mod_cast hchk
      push_cast at hchkQ ⊢
      linarith

/-- Pure-`ℕ` checker for `RppAllOKWRat 2 n j s (rp / rq) M (wp / wq)` across ALL `0 ≤ s < j`. -/
def checkRatCapAtJNat (n j rp rq M wp wq : ℕ) : Bool :=
  decide (0 < rq ∧ 0 < M ∧ 0 < wp ∧ 0 < wq ∧ 2 ≤ n ∧
    8 * rp ^ 2 * (n + 1) ^ 2 ≤ (n - 1) ^ 2 * rq ^ 2) &&
  RppWSlice.natAllLt j fun s =>
    let rmax := j - s + 1
    withinRppWRatNat n j rp rq (n - s) rmax M wp wq &&
    RppWSlice.natAllLt (rmax + 1 - 2) fun dr =>
      let ρ := dr + 2
      RppWSlice.natAllLt (n - j - 2 + ρ) fun dk =>
        withinRppWRatNat n j rp rq (dk + 1) ρ M wp wq

theorem rppAllOKWRat_of_checkRatCapAtJNat {n j rp rq M wp wq : ℕ}
    (hchk : checkRatCapAtJNat n j rp rq M wp wq = true) :
    ∀ s < j, RppAllOKWRat 2 n j s ((rp : ℚ) / (rq : ℚ)) M ((wp : ℚ) / (wq : ℚ)) := by
  unfold checkRatCapAtJNat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, RppWSlice.natAllLt_eq_true] at hchk
  rcases hchk with ⟨⟨hrq, hM, hwp, hwq, hn2, hcolN⟩, hall_s⟩
  intro s hs
  have hs_chk := hall_s s hs
  refine ⟨hM, by positivity, ?_, ?_, ?_⟩
  · intro ρ hρ k hk
    rw [Finset.mem_Icc] at hρ hk
    have hρ1 := hs_chk.2 (ρ - 2) (by omega) (k - 1) (by omega)
    have hρeq : ρ - 2 + 2 = ρ := by omega
    have hkeq : k - 1 + 1 = k := by omega
    rw [hρeq, hkeq] at hρ1
    exact withinRppWQ_of_withinRppWRatNat hM hrq hwp hwq hρ1
  · exact withinRppWQ_of_withinRppWRatNat hM hrq hwp hwq hs_chk.1
  · intro _
    have hm1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrq_pos : (0 : ℚ) < (rq : ℚ) := Nat.cast_pos.mpr hrq
    have hsub : 1 / 2 - Budget.gq n = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
      unfold Budget.gq
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; field_simp [hm1_pos.ne']; ring
    rw [hsub]
    have hL : 2 * ((rp : ℚ) / (rq : ℚ)) ^ 2 = (8 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) /
        (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) := by
      field_simp [hm1_pos.ne', hrq_pos.ne']; ring
    have hR : (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 =
        (((n - 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) /
        (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) := by
      field_simp [hm1_pos.ne', hrq_pos.ne']; ring
    rw [hL, hR, div_le_div_iff_of_pos_right (by positivity)]
    have hcolQ : ((8 * rp ^ 2 * (n + 1) ^ 2 : ℕ) : ℚ) ≤
        (((n - 1) ^ 2 * rq ^ 2 : ℕ) : ℚ) := by exact_mod_cast hcolN
    push_cast at hcolQ ⊢
    linarith

/-- Batch pure-`ℕ` checker for a full list of rational caps `caps : List (ℕ × ℕ)` (length `n - 1`,
where entry `j0` is `(rp, rq)` for `j = j0 + 1`, checked on `1 ≤ j ≤ n - 2`). -/
def checkRatCapsNat (n M wp wq : ℕ) (caps : List (ℕ × ℕ)) : Bool :=
  decide (caps.length = n - 1) &&
  (List.range (n - 2)).all fun j0 =>
    let p := caps.getD j0 (0, 1)
    decide (p.1 = 0) || checkRatCapAtJNat n (j0 + 1) p.1 p.2 M wp wq

def ratCapsToList (caps : List (ℕ × ℕ)) : List ℚ :=
  caps.map fun p => (p.1 : ℚ) / (p.2 : ℚ)

theorem rppAllOKWRat_of_checkRatCapsNat {n M wp wq : ℕ} {caps : List (ℕ × ℕ)}
    (hchk : checkRatCapsNat n M wp wq caps = true) :
    ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ (ratCapsToList caps).getD (j - 1) 0 →
      (ratCapsToList caps).getD (j - 1) 0 ≠ 0 →
      ∀ s < j, RppAllOKWRat 2 n j s R M ((wp : ℚ) / (wq : ℚ)) := by
  unfold checkRatCapsNat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hchk
  intro j hj1 hjn R hR0 hRle hcap_ne s hs
  have hj0 : j - 1 < n - 2 := by omega
  have hlen : j - 1 < caps.length := by omega
  have h1 := hchk.2 (j - 1) hj0
  have hget_rat : (ratCapsToList caps).getD (j - 1) 0 =
      ((caps.getD (j - 1) (0, 1)).1 : ℚ) / ((caps.getD (j - 1) (0, 1)).2 : ℚ) := by
    simp [ratCapsToList, List.getD, hlen]
  rw [hget_rat] at hRle hcap_ne
  rcases h1 with hp0 | hok
  · exfalso; apply hcap_ne; rw [hp0]; simp
  · have hjeq : j - 1 + 1 = j := by omega
    have hsat := rppAllOKWRat_of_checkRatCapAtJNat hok s (hjeq.symm ▸ hs)
    rw [hjeq] at hsat
    exact rppAllOKWRat_mono_R hR0 hRle hsat

/-- Dyadic coarse-to-fine pure-`ℕ` checker for `withinRppWQ n j (Budget.gq n) (rp / rq) k ρ M (wp / wq)`.
Checks the `O(1)` coarse bound `2 * k * min ρ j` first, then runs `RppWSlice.checkPhiBlockDyadic`
(fuel `16`, supporting `M ≤ 65536`, e.g. `M = 2048` in milliseconds under `decide +kernel`). -/
def withinRppWRatNatDyadic (n j rp rq k ρ M wp wq : ℕ) : Bool :=
  let m1 := n + 1
  if ρ * m1 < 2 * k then false
  else
    let lhsCoeff := 4 * rp ^ 2 * m1 ^ 2
    let rhsBase := (ρ * m1 - 2 * k) ^ 2 * rq ^ 2
    if lhsCoeff * (2 * k * min ρ j) ≤ rhsBase then true
    else if n ≤ k then false
    else RppWSlice.checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase 16 0 M

theorem withinRppWQ_of_withinRppWRatNatDyadic {n j rp rq k ρ M wp wq : ℕ}
    (hM : 0 < M) (hrq : 0 < rq) (hwp : 0 < wp) (hwq : 0 < wq)
    (hchk : withinRppWRatNatDyadic n j rp rq k ρ M wp wq = true) :
    withinRppWQ n j (Budget.gq n) ((rp : ℚ) / (rq : ℚ)) k ρ M ((wp : ℚ) / (wq : ℚ)) = true := by
  unfold withinRppWRatNatDyadic at hchk
  dsimp only at hchk
  by_cases hlt : ρ * (n + 1) < 2 * k
  · simp only [hlt, ↓reduceIte] at hchk; cases hchk
  simp only [hlt, ↓reduceIte] at hchk
  have hgk : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt hlt
  have hm1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hrq_pos : (0 : ℚ) < (rq : ℚ) := Nat.cast_pos.mpr hrq
  have hden_pos : (0 : ℚ) < (rq : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2 := by positivity
  unfold withinRppWQ Budget.gq
  rw [decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have hgkQ : ((2 * k : ℕ) : ℚ) ≤ ((ρ * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hgk
    rw [show 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) by
      push_cast; ring]
    rw [div_le_iff₀ hm1_pos]
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hgkQ
  · have hdiff_cast : (((ρ * (n + 1) - 2 * k : ℕ) : ℚ)) =
        (ρ : ℚ) * ((n + 1 : ℕ) : ℚ) - 2 * (k : ℚ) := by
      rw [Nat.cast_sub hgk]; push_cast; ring
    have hrhs_eq : ((ρ : ℚ) - 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ)) ^ 2 =
        (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) /
          ((rq : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) := by
      rw [hdiff_cast]; push_cast; field_simp [hm1_pos.ne', hrq_pos.ne']
    have hlhs_eq : 4 * ((rp : ℚ) / (rq : ℚ)) ^ 2 *
          rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) =
        ((4 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) *
          rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ))) /
          ((rq : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) := by
      field_simp [hm1_pos.ne', hrq_pos.ne']
    rw [hlhs_eq, hrhs_eq, div_le_div_iff_of_pos_right hden_pos]
    by_cases hfast : 4 * rp ^ 2 * (n + 1) ^ 2 * (2 * k * min ρ j) ≤
        (ρ * (n + 1) - 2 * k) ^ 2 * rq ^ 2
    · have hrad_le : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
          2 * (k : ℚ) * (min ρ j : ℚ) := min_le_left _ _
      have hmul : (4 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) *
            rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
          (4 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) * (2 * (k : ℚ) * (min ρ j : ℚ)) :=
        mul_le_mul_of_nonneg_left hrad_le (by positivity)
      have hfastQ : ((4 * rp ^ 2 * (n + 1) ^ 2 * (2 * k * min ρ j) : ℕ) : ℚ) ≤
          (((ρ * (n + 1) - 2 * k) ^ 2 * rq ^ 2 : ℕ) : ℚ) := by exact_mod_cast hfast
      push_cast at hfastQ hmul ⊢
      linarith
    · simp only [hfast, ↓reduceIte] at hchk
      by_cases hnk : n ≤ k
      · simp only [hnk, ↓reduceIte] at hchk; cases hchk
      · simp only [hnk, ↓reduceIte] at hchk
        have hkn : k < n := Nat.lt_of_not_le hnk
        have hdy := RppWSlice.lhsCoeff_mul_phiUpWQ_le_of_checkPhiBlockDyadic hkn hM hwp hwq hchk
        have hrad_le : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
            phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) := min_le_right _ _
        have hmul : (4 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) *
              rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
            (4 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) *
              phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) :=
          mul_le_mul_of_nonneg_left hrad_le (by positivity)
        push_cast at hdy hmul ⊢
        linarith

/-- Dyadic coarse-to-fine pure-`ℕ` checker for `RppAllOKWRat 2 n j s (rp / rq) M (wp / wq)`
across ALL `0 ≤ s < j`. Checks the interior `(ρ, k)` pairs ONCE (`ρ ∈ [2, j + 1]`) instead of
re-checking them for every `s < j`, plus each edge `(n - s, j - s + 1)` for `s < j`. -/
def checkRatCapAtJNatDyadic (n j rp rq M wp wq : ℕ) : Bool :=
  decide (0 < rq ∧ 0 < M ∧ 0 < wp ∧ 0 < wq ∧ 2 ≤ n ∧
    8 * rp ^ 2 * (n + 1) ^ 2 ≤ (n - 1) ^ 2 * rq ^ 2) &&
  RppWSlice.natAllLt j (fun s =>
    withinRppWRatNatDyadic n j rp rq (n - s) (j - s + 1) M wp wq) &&
  RppWSlice.natAllLt j (fun dr =>
    let ρ := dr + 2
    RppWSlice.natAllLt (n - j - 2 + ρ) fun dk =>
      withinRppWRatNatDyadic n j rp rq (dk + 1) ρ M wp wq)

theorem rppAllOKWRat_of_checkRatCapAtJNatDyadic {n j rp rq M wp wq : ℕ}
    (hchk : checkRatCapAtJNatDyadic n j rp rq M wp wq = true) :
    ∀ s < j, RppAllOKWRat 2 n j s ((rp : ℚ) / (rq : ℚ)) M ((wp : ℚ) / (wq : ℚ)) := by
  unfold checkRatCapAtJNatDyadic at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, RppWSlice.natAllLt_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hrq, hM, hwp, hwq, hn2, hcolN⟩, hedges⟩, hinter⟩
  intro s hs
  refine ⟨hM, by positivity, ?_, ?_, ?_⟩
  · intro ρ hρ k hk
    rw [Finset.mem_Icc] at hρ hk
    have hρ1 := hinter (ρ - 2) (by omega) (k - 1) (by omega)
    have hρeq : ρ - 2 + 2 = ρ := by omega
    have hkeq : k - 1 + 1 = k := by omega
    rw [hρeq, hkeq] at hρ1
    exact withinRppWQ_of_withinRppWRatNatDyadic hM hrq hwp hwq hρ1
  · exact withinRppWQ_of_withinRppWRatNatDyadic hM hrq hwp hwq (hedges s hs)
  · intro _
    have hm1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrq_pos : (0 : ℚ) < (rq : ℚ) := Nat.cast_pos.mpr hrq
    have hsub : 1 / 2 - Budget.gq n = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
      unfold Budget.gq
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; field_simp [hm1_pos.ne']; ring
    rw [hsub]
    have hL : 2 * ((rp : ℚ) / (rq : ℚ)) ^ 2 = (8 * (rp : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2) /
        (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) := by
      field_simp [hm1_pos.ne', hrq_pos.ne']; ring
    have hR : (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 =
        (((n - 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) /
        (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (rq : ℚ) ^ 2) := by
      field_simp [hm1_pos.ne', hrq_pos.ne']; ring
    rw [hL, hR, div_le_div_iff_of_pos_right (by positivity)]
    have hcolQ : ((8 * rp ^ 2 * (n + 1) ^ 2 : ℕ) : ℚ) ≤
        (((n - 1) ^ 2 * rq ^ 2 : ℕ) : ℚ) := by exact_mod_cast hcolN
    push_cast at hcolQ ⊢
    linarith

/-- Dyadic coarse-to-fine batch pure-`ℕ` checker for a full list of rational caps
`caps : List (ℕ × ℕ)` (length `n - 1`, where entry `j0` is `(rp, rq)` for `j = j0 + 1`,
checked on `1 ≤ j ≤ n - 2`). Supports `M ≤ 65536` (e.g., `M = 2048`) in milliseconds under
`decide +kernel`. -/
def checkRatCapsNatDyadic (n M wp wq : ℕ) (caps : List (ℕ × ℕ)) : Bool :=
  decide (caps.length = n - 1) &&
  (List.range (n - 2)).all fun j0 =>
    let p := caps.getD j0 (0, 1)
    decide (p.1 = 0) || checkRatCapAtJNatDyadic n (j0 + 1) p.1 p.2 M wp wq

theorem rppAllOKWRat_of_checkRatCapsNatDyadic {n M wp wq : ℕ} {caps : List (ℕ × ℕ)}
    (hchk : checkRatCapsNatDyadic n M wp wq caps = true) :
    ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ (ratCapsToList caps).getD (j - 1) 0 →
      (ratCapsToList caps).getD (j - 1) 0 ≠ 0 →
      ∀ s < j, RppAllOKWRat 2 n j s R M ((wp : ℚ) / (wq : ℚ)) := by
  unfold checkRatCapsNatDyadic at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hchk
  intro j hj1 hjn R hR0 hRle hcap_ne s hs
  have hj0 : j - 1 < n - 2 := by omega
  have hlen : j - 1 < caps.length := by omega
  have h1 := hchk.2 (j - 1) hj0
  have hget_rat : (ratCapsToList caps).getD (j - 1) 0 =
      ((caps.getD (j - 1) (0, 1)).1 : ℚ) / ((caps.getD (j - 1) (0, 1)).2 : ℚ) := by
    simp [ratCapsToList, List.getD, hlen]
  rw [hget_rat] at hRle hcap_ne
  rcases h1 with hp0 | hok
  · exfalso; apply hcap_ne; rw [hp0]; simp
  · have hjeq : j - 1 + 1 = j := by omega
    have hsat := rppAllOKWRat_of_checkRatCapAtJNatDyadic hok s (hjeq.symm ▸ hs)
    rw [hjeq] at hsat
    exact rppAllOKWRat_mono_R hR0 hRle hsat

/-- Computable `T3w` predicate for arbitrary rational radius `R : ℚ`. -/
def t3wOkRat (n k : ℕ) (R : ℚ) : Bool :=
  decide (k < n ∧ 0 ≤ R ∧ 2 * R ^ 2 ≤ (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2)

theorem t3w_real_of_t3wOkRat {n k : ℕ} {R : ℚ} (h : t3wOkRat n k R = true) :
    Real.sqrt 2 * (R : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  unfold t3wOkRat at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨hkn, hR0, hsq⟩
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hrhs_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn.le 1)
    linarith
  have hsqR : (Real.sqrt 2 * (R : ℝ)) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcast : ((2 * R ^ 2 : ℚ) : ℝ) ≤
        (((1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
    simpa using hcast
  have hprod_nn : 0 ≤ Real.sqrt 2 * (R : ℝ) := mul_nonneg (Real.sqrt_nonneg 2) hR_nn
  nlinarith

theorem coloop_real_of_sq_rat {n : ℕ} {R : ℚ} (hn : 2 ≤ n) (hR0 : 0 ≤ R)
    (hcol : 2 * R ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    Real.sqrt 2 * (R : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hrhs_nn : (0 : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqR : (Real.sqrt 2 * (R : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcast : ((2 * R ^ 2 : ℚ) : ℝ) ≤ (((1 / 2 - Budget.gq n) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hcol
    simpa [Budget.gq] using hcast
  have hprod_nn : 0 ≤ Real.sqrt 2 * (R : ℝ) := mul_nonneg (Real.sqrt_nonneg 2) hR_nn
  nlinarith

/-- **Unconditional Rational-Radius `RppAllOKWRat 2` + Contraction Dispatch
(`flagFdelta_rat_lt_or_parallel_class`):**
Eliminates the `1/8`-grid flooring waste of `Budget.Rq n j a`: works for ANY rational radius
`R : ℚ` (`0 ≤ R`) with `4 * R^2` as the prefix-sum threshold! -/
theorem flagFdelta_rat_lt_or_parallel_class {n j M : ℕ} {R W_hi : ℚ}
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hR0 : 0 ≤ R)
    (hcol : 2 * R ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)
    (hrpp : ∀ s < j, RppAllOKWRat 2 n j s R M W_hi) :
    let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun s => Staged.speedWeight (u s)
    (((4 * R ^ 2 : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩)) ∨
    ∃ C : Finset (Fin n),
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      t3wOkRat n C.card R = false ∧
      (∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤ ((4 * R ^ 2 : ℚ) : ℝ)) ∧
      (2 : ℝ) ^ (-(j : ℤ)) * Staged.classWeightShare u C / ((C.gcd v : ℕ) : ℝ) ^ 2 ≤
        ∏ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
  classical
  intro u q
  by_cases hgt : ((4 * R ^ 2 : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩)
  · exact Or.inl hgt
  push Not at hgt
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hq_pos : ∀ s, 0 < q s := fun s => Staged.speedWeight_pos (hu s).1 (hu s).2
  have hq_le2 : ∀ s, q s ≤ 2 := fun s => speedWeight_le_two (hu s).1.le (hu s).2
  have hvk0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  let B_int : Fin (j + 1) → Fin n → ℤ := fun r s =>
    if hr : r.1 = 0 then (v s : ℤ) else z ⟨r.1 - 1, by have := r.isLt; omega⟩ s
  set V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
    (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
  have hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun s : Fin n => (B_int r s : ℝ)) := by
    dsimp only [V]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos j⟩, by ext s; simp [B_int]⟩
      · exact ⟨⟨l.1 + 1, by omega⟩, by ext s; simp only [B_int, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]⟩
    · rintro ⟨r, rfl⟩
      by_cases hr : r.1 = 0
      · left; ext s; simp only [B_int, hr, ↓reduceDIte, Int.cast_natCast]
      · right; exact ⟨⟨r.1 - 1, by have := r.isLt; omega⟩, by ext s; simp only [B_int, hr, ↓reduceDIte]⟩
  have hB_li : LinearIndependent ℝ (fun r : Fin (j + 1) => fun s : Fin n => (B_int r s : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w_u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then c ⟨r.1, hr⟩ else 0
    have hw_vec : w_u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          w_u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot := (Finset.mem_filter.mp hr).2
          simp only [w_u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [w_u, borderedBasis, Matrix.of_apply, B_int, hr0, Nat.succ_pos, ↓reduceDIte, Int.cast_natCast]
          · simp only [w_u, hlt, borderedBasis, Matrix.of_apply, B_int, hr0, ↓reduceDIte])
    have hw0 : w_u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w_u, hne, hw_vec⟩
      rw [hdet0, abs_zero] at hdet; norm_num at hdet
    intro r
    have hr := congrFun hw0 ⟨r.1, by omega⟩
    simpa only [w_u, Pi.zero_apply, r.isLt, ↓reduceDIte] using hr
  have hV_dim : Module.finrank ℝ V = j + 1 := by
    rw [hV_intSpan, finrank_span_eq_card hB_li, Fintype.card_fin]
  have hvV : (fun s => (v s : ℝ)) ∈ V := Submodule.subset_span (Or.inl rfl)
  have hvu_eq : ((v k₀ : ℝ) • u) = (fun s => (v s : ℝ)) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, u]; exact mul_div_cancel₀ _ hvk0_pos.ne'
  set R_δ : ℝ := (R : ℝ)
  have hR_nn : 0 ≤ R_δ := Rat.cast_nonneg.mpr hR0
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R_δ ^ 2 := by
    intro θ hθ
    have hnp := nearest_plane_weighted q hq_pos (fun s => (v s : ℝ))
      (fun i : Fin j => z ⟨i.1, by omega⟩) V
      (fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)) le_rfl
      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
      (fun i₁ i₂ h => horth (Fin.lt_def.mpr h))
      (fun k => by
        have hk := hgs ⟨k.1, by omega⟩
        refine Submodule.span_mono ?_ hk
        rintro _ ⟨i, hi, rfl⟩
        have hilt : i.1 < k.1 := Fin.lt_def.mp hi
        exact ⟨⟨i.1, by have := k.isLt; omega⟩, Fin.lt_def.mpr hilt, rfl⟩)
      hθ
    rcases hnp with ⟨z_sum, hz_V, hz_norm⟩
    refine ⟨z_sum, hz_V, hz_norm.trans ?_⟩
    have hF_eq : ((4 * R ^ 2 : ℚ) : ℝ) = 4 * R_δ ^ 2 := by push_cast; rfl
    linarith
  have hS_bud : ∀ S : Finset (Fin n), S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1) :=
    fun _ _ => coloop_real_of_sq_rat hn hR0 hcol
  set S : Finset (Fin n) := coloopSet V
  set L : Submodule ℝ (Fin n → ℝ) := V ⊓ wOrthogonal q (fun s => (v s : ℝ))
  set g : ℝ := 1 / ((n : ℝ) + 1)
  let ℓ : Fin n → ℝ := flagMargin q hq_pos L S g R_δ
  have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i => by
    unfold ℓ flagMargin; split_ifs
    · norm_num
    · have hlev_nn : 0 ≤ leverageScore q hq_pos L i := by rw [leverageScore_eq_norm_sq]; exact sq_nonneg _
      have hg_pos : 0 < g := by positivity
      positivity
  have hℓ_le1_off : ∀ i ∉ S, ℓ i ≤ 1 := fun i hi => by
    unfold ℓ flagMargin; simp only [hi, ↓reduceIte]
    have hlev_le := leverageScore_le_one q hq_pos L i
    have hlev_nn : 0 ≤ leverageScore q hq_pos L i := by rw [leverageScore_eq_norm_sq]; exact sq_nonneg _
    have hsqrt : Real.sqrt (q i * leverageScore q hq_pos L i) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by nlinarith [hq_le2 i])
    have hcol_R := coloop_real_of_sq_rat hn hR0 hcol
    nlinarith [hR_nn]
  have hrk_univ : matroidRank V Finset.univ = j + 1 := by
    unfold matroidRank
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
      toFun := restrictToF Finset.univ
      invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
    rw [LinearEquiv.finrank_map_eq e V, hV_dim]
  have hS_le_j : S.card ≤ j := by
    have hcol_rk := matroidRank_union_coloops V Finset.univ
    rw [hrk_univ, Finset.univ_inter] at hcol_rk
    change j + 1 = S.card + matroidRank V (Finset.univ \ S) at hcol_rk
    by_contra hgt_j; push Not at hgt_j
    have hS_eq : S.card = j + 1 := by omega
    have hSc_rk0 : matroidRank V (Finset.univ \ S) = 0 := by omega
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hemp
      have hcard : (Finset.univ \ S).card = 0 := by rw [hemp, Finset.card_empty]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard; omega
    rcases hSc_ne with ⟨i₀, hi₀⟩
    have hv_ne : restrictToF (Finset.univ \ S) (fun s => (v s : ℝ)) ≠ 0 := fun h0 =>
      (hv.1 i₀).ne' (Nat.cast_eq_zero.mp (congrFun h0 ⟨i₀, hi₀⟩))
    have h1_le : 1 ≤ matroidRank V (Finset.univ \ S) := by
      unfold matroidRank
      have hspan : Submodule.span ℝ ({restrictToF (Finset.univ \ S) (fun s => (v s : ℝ))} : Set _) ≤
          V.map (restrictToF (Finset.univ \ S)) := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.mem_map_of_mem hvV
      have h1 := Submodule.finrank_mono hspan
      rwa [finrank_span_singleton hv_ne] at h1
    omega
  have hfinish_parallel : ∀ C : Finset (Fin n),
      Disjoint S C → 2 ≤ C.card → C.card ≤ n - j → matroidRank V C = 1 →
      HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) →
      ∃ C' : Finset (Fin n),
        2 ≤ C'.card ∧ C'.card ≤ n - j ∧
        t3wOkRat n C'.card R = false ∧
        (∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤ ((4 * R ^ 2 : ℚ) : ℝ)) ∧
        (2 : ℝ) ^ (-(j : ℤ)) * Staged.classWeightShare u C' / ((C'.gcd v : ℕ) : ℝ) ^ 2 ≤
          ∏ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
    intro C hdisj hC2 hC_le hC_rk htorus
    by_cases ht3 : t3wOkRat n C.card R = true
    · exfalso
      have hC_lt_n : C.card < n := by omega
      have hLRC : LRC C.card := lrc_of_lonelyRunnerPosInt (hprev C.card hC_lt_n)
      have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
      refine theorem_G_T3w_of_L3_plus hv q hq_pos hq_le2 V hvV S C hdisj rfl hLRC
        v (fun i _ => hv.1 i) (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero
        (fun i _ => by simp) hR_nn le_rfl htorus
        (fun _ => t3w_real_of_t3wOkRat ht3) (hS_bud S) hround
    · have ht3_f : t3wOkRat n C.card R = false := Bool.eq_false_iff.mpr ht3
      have hcov := parallel_class_prod_le_of_rank_one hn hj1 (by omega) v hv.1 k₀ hmax z hdet
        bStar horth hgs C (Finset.card_pos.mp (by omega)) hC_rk
      exact ⟨C, hC2, hC_le, ht3_f, hgt, hcov⟩
  rcases eq_or_lt_of_le hS_le_j with hSj | hS_lt_j
  · let C : Finset (Fin n) := Sᶜ
    have hC_card : C.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hSj]
    have hC_rk : matroidRank V C = 1 := by
      have hcol_rk := matroidRank_union_coloops V Finset.univ
      have hcompl : Finset.univ \ S = C := by ext i; simp [C]
      rw [hrk_univ, Finset.univ_inter, hcompl, hSj] at hcol_rk; omega
    have htorus_C : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) := by
      let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
      have hℓ'_eq : ∀ i, ℓ' i = if i ∈ S then 1 else 0 := fun i => by
        dsimp only [ℓ', ℓ, C, flagMargin]; by_cases hi : i ∈ S <;> simp [hi]
      have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by rw [hℓ'_eq i]; split_ifs <;> norm_num
      have hℓ'_rk : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ' i ≤ (matroidRank (contractSubspace V C) E : ℝ) := by
        intro E
        have hsum : ∑ i ∈ E, ℓ' i = ((E ∩ S).card : ℝ) := by
          have h1 : ∀ i ∈ E, ℓ' i = if i ∈ S then (1 : ℝ) else 0 := fun i _ => hℓ'_eq i
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2
        rw [hsum]
        have hES_coloop : E ∩ S ⊆ coloopSet (contractSubspace V C) := by
          intro i hi; rcases Finset.mem_inter.mp hi with ⟨_, hiS⟩
          refine mem_coloopSet.mpr (mem_contractSubspace.mpr ⟨mem_coloopSet.mp hiS, fun k hkC => ?_⟩)
          have hki : k ≠ i := fun h => (Finset.mem_compl.mp hkC) (h ▸ hiS)
          simp [Pi.single_eq_of_ne hki]
        have hrk_E := matroidRank_union_coloops (contractSubspace V C) E
        have hle_card : (E ∩ S).card ≤ (E ∩ coloopSet (contractSubspace V C)).card :=
          Finset.card_le_card (fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hES_coloop hi⟩)
        exact_mod_cast (by omega : (E ∩ S).card ≤ matroidRank (contractSubspace V C) E)
      obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
        indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
      have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
        rw [hV_intSpan] at hℓ''_mem ⊢
        exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
      exact hmar''.mono hℓ''_ge
    exact Or.inr (hfinish_parallel C disjoint_compl_right (by omega) (by omega) hC_rk htorus_C)
  · have hok := hrpp S.card hS_lt_j
    by_cases hindep : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ i ≤ (matroidRank V E : ℝ)
    · exfalso
      obtain ⟨ℓ', hℓ'_mem, hℓ'_ge⟩ := indep_polytope_le_convex_bases V ℓ hℓ_nn hindep
      have hmar' : HasTorusMargins V ℓ' := by
        rw [hV_intSpan] at hℓ'_mem ⊢
        exact hasTorusMargins_of_intSpan_mem_convexHull_bases B_int hℓ'_mem
      rcases (hmar'.mono hℓ'_ge) 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
      have hθ_off : ∀ i ∉ S, g + R_δ * Real.sqrt (q i * leverageScore q hq_pos L i) ≤ dist1 (θ i) := by
        intro i hi; have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1; unfold ℓ flagMargin at h1; simp only [hi, ↓reduceIte] at h1; linarith
      have hθ_on : ∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i) := by
        intro i hi; have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1; unfold ℓ flagMargin at h1; simp only [hi, ↓reduceIte] at h1; linarith
      rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
      exact theorem_G_T1_at_point hv q hq_pos hq_le2 V hvV S hR_nn le_rfl θ
        hθ_off hθ_on (hS_bud S) z_sum hyV hnorm
    · push Not at hindep
      rcases hindep with ⟨E, hE_viol⟩
      let F : Finset (Fin n) := E \ S
      have hF_sub : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      have hsplit_E : ∑ i ∈ E, ℓ i = ((E ∩ S).card : ℝ) + ∑ i ∈ F, ℓ i := by
        have hunion : (E ∩ S) ∪ F = E := by ext i; simp only [F, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (E ∩ S) F := Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj]; congr 1
        have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by simp only [ℓ, flagMargin, (Finset.mem_inter.mp hi).2, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hF_viol : (matroidRank V F : ℝ) < ∑ i ∈ F, ℓ i := by
        have hrk_E := matroidRank_union_coloops V E
        rw [hsplit_E, hrk_E, Nat.cast_add] at hE_viol; linarith
      have hRpp_ge2 : ∀ G : Finset (Fin n), G ⊆ Sᶜ → 2 ≤ matroidRank V G →
          ∑ i ∈ G, ℓ i ≤ (matroidRank V G : ℝ) := by
        intro G hG_sub hG_rk2
        have hG_disj_S : G ∩ S = ∅ := by
          ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hiG hiS; exact (Finset.mem_compl.mp (hG_sub hiG)) hiS
        have hG_sdiff : G \ S = G := Finset.sdiff_eq_self_iff_disjoint.mpr
          (Finset.disjoint_iff_inter_eq_empty.mpr hG_disj_S)
        have hG_rk_le : matroidRank V G ≤ j - S.card + 1 := by
          have hcol_rk := matroidRank_union_coloops V Finset.univ
          have hcompl : Finset.univ \ S = Sᶜ := by ext i; simp
          rw [hrk_univ, Finset.univ_inter, hcompl] at hcol_rk
          change j + 1 = S.card + matroidRank V Sᶜ at hcol_rk
          have hmono := matroidRank_mono V hG_sub; omega
        have hG_card_le : G.card ≤ n - S.card := by
          have h1 := Finset.card_le_card hG_sub
          rw [Finset.card_compl, Fintype.card_fin] at h1; exact h1
        have hG_rk_card : matroidRank V G ≤ G.card := matroidRank_le_card V G
        rcases hok with ⟨hM, _, hinter, hedge, _⟩
        have hL_rk : Module.finrank ℝ ↥(V ⊓ wOrthogonal q ((v k₀ : ℝ) • u)) ≤ j := by
          rw [hvu_eq]
          have hker_dim : Module.finrank ℝ L + 1 = Module.finrank ℝ V := by
            let φ : V →ₗ[ℝ] ℝ := {
              toFun := fun x => wInner q x.1 (fun s => (v s : ℝ))
              map_add' := fun x y => by
                unfold wInner; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun s _ => by simp only [Submodule.coe_add, Pi.add_apply]; ring
              map_smul' := fun c x => by
                unfold wInner; rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring
            }
            have hsurj : LinearMap.range φ = ⊤ := by
              rw [Submodule.eq_top_iff']; intro t
              have hwv_pos : 0 < wNormSq q (fun s => (v s : ℝ)) := by
                unfold wNormSq wInner
                exact Finset.sum_pos (fun s _ => div_pos (mul_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 s))) (hq_pos s))
                  ⟨k₀, Finset.mem_univ k₀⟩
              refine ⟨(t / wNormSq q (fun s => (v s : ℝ))) • ⟨fun s => (v s : ℝ), hvV⟩, ?_⟩
              rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ t hwv_pos.ne'
            have hker_eq : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ L := by
              let eL : LinearMap.ker φ ≃ₗ[ℝ] L := {
                toFun := fun x => ⟨x.1.1, x.1.2, by
                  show wInner q (fun s => (v s : ℝ)) x.1.1 = 0
                  rw [wInner_comm]; exact LinearMap.mem_ker.mp x.2⟩
                invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
                  rw [LinearMap.mem_ker]; dsimp [φ]; rw [wInner_comm]; exact x.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
              }
              exact eL.finrank_eq
            have h1 := LinearMap.finrank_range_add_finrank_ker φ
            rw [hsurj, finrank_top, Module.finrank_self, hker_eq] at h1; omega
          rw [hV_dim] at hker_dim; change Module.finrank ℝ L ≤ j; omega
        have hw_within : withinRppWQ n j (Budget.gq n) R G.card (matroidRank V G) M W_hi = true := by
          rcases lt_or_eq_of_le hG_rk_le with hlt | heq
          · have ht7 := subspace_proper_flat_card_le V hV_dim rfl (by omega : S.card ≤ j) hG_sub rfl hlt
            exact hinter (matroidRank V G) (Finset.mem_Icc.mpr ⟨hG_rk2, hlt.le⟩)
              G.card (Finset.mem_Icc.mpr ⟨by omega, ht7.2⟩)
          · rcases eq_or_lt_of_le hG_card_le with hcard_eq | hcard_lt
            · rw [heq, hcard_eq]; exact hedge
            · have hcard_sub : G.card ≤ n - j - 2 + matroidRank V G := by rw [heq]; omega
              exact hinter (matroidRank V G) (Finset.mem_Icc.mpr ⟨hG_rk2, heq.le⟩)
                G.card (Finset.mem_Icc.mpr ⟨by omega, hcard_sub⟩)
        have hsum_le := margin_with_coloops_sum_le_of_withinRppWQ hM u hu hvk0_pos V
          (hvu_eq.symm ▸ hvV) hL_rk S G (by rw [hG_sdiff])
          (by simpa [sum_rppW_eq_totalW] using hW_hi) hR0 (by rw [hG_sdiff]; exact hw_within)
        have hsum_eq : ∑ i ∈ G, flagMargin q hq_pos L S ((Budget.gq n : ℚ) : ℝ) R_δ i = ∑ i ∈ G, ℓ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hg_eq : ((Budget.gq n : ℚ) : ℝ) = g := by unfold Budget.gq g; push_cast; rfl
          rw [hg_eq]
        rw [hG_disj_S, Finset.card_empty, zero_add, hvu_eq] at hsum_le
        rw [← hsum_eq]; exact hsum_le
      have hF_ne : F.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : matroidRank V ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using matroidRank_le_card V ∅)
        rw [hemp, h0, Finset.sum_empty, Nat.cast_zero] at hF_viol; linarith
      have hF_rk_pos : 1 ≤ matroidRank V F := by
        rcases hF_ne with ⟨i₀, hi₀⟩; unfold matroidRank
        have hv_ne : restrictToF F (fun s => (v s : ℝ)) ≠ 0 := fun h0 =>
          (hv.1 i₀).ne' (Nat.cast_eq_zero.mp (congrFun h0 ⟨i₀, hi₀⟩))
        have hspan : Submodule.span ℝ ({restrictToF F (fun s => (v s : ℝ))} : Set _) ≤ V.map (restrictToF F) := by
          rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.mem_map_of_mem hvV
        have h1 := Submodule.finrank_mono hspan; rwa [finrank_span_singleton hv_ne] at h1
      have hF_rk1 : matroidRank V F = 1 := by
        by_contra hne; linarith [hRpp_ge2 F hF_sub (by omega)]
      have hF_card2 : 2 ≤ F.card := by
        by_contra hlt2
        have h1 : F.card = 1 := by have := hF_ne.card_pos; omega
        rcases Finset.card_eq_one.mp h1 with ⟨i₀, hF_eq⟩
        have hi₀_notS : i₀ ∉ S := Finset.mem_compl.mp (hF_sub (hF_eq ▸ Finset.mem_singleton_self i₀))
        rw [hF_rk1, Nat.cast_one] at hF_viol; rw [hF_eq, Finset.sum_singleton] at hF_viol
        linarith [hℓ_le1_off i₀ hi₀_notS]
      let C : Finset (Fin n) := Sᶜ.filter fun i => matroidRank V (insert i F) = 1
      have hFC_and_rk := matroidRank_flat_eq_one V F Sᶜ hF_rk1 hF_sub
      have hFC : F ⊆ C := hFC_and_rk.1
      have hC_rk : matroidRank V C = 1 := hFC_and_rk.2
      have hC_sub_Sc : C ⊆ Sᶜ := Finset.filter_subset _ _
      have hC_disj_S : Disjoint S C := Finset.disjoint_left.mpr fun i hiS hiC => (Finset.mem_compl.mp (hC_sub_Sc hiC)) hiS
      have hC_card2 : 2 ≤ C.card := hF_card2.trans (Finset.card_le_card hFC)
      have hC_card_le : C.card ≤ n - j := by
        have hsm := submodular_subspace_rank V C Cᶜ
        have hle_Cc : matroidRank V Cᶜ ≤ Cᶜ.card := matroidRank_le_card V Cᶜ
        have hCc_card : Cᶜ.card = n - C.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [Finset.union_compl, hrk_univ, hC_rk] at hsm; omega
      have hC_sum_gt1 : 1 < ∑ i ∈ C, ℓ i := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hFC fun i _ _ => hℓ_nn i
        rw [hF_rk1, Nat.cast_one] at hF_viol; linarith
      have htorus_C : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i) := by
        let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
        have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by dsimp [ℓ']; split_ifs; exact le_rfl; exact hℓ_nn i
        have hℓ'_rk : ∀ E' : Finset (Fin n), ∑ i ∈ E', ℓ' i ≤ (matroidRank (contractSubspace V C) E' : ℝ) := by
          intro E'
          let G : Finset (Fin n) := (E' \ S) \ C
          have hsum_E' : ∑ i ∈ E', ℓ' i = ((E' ∩ S).card : ℝ) + ∑ i ∈ G, ℓ i := by
            have hdisj1 : Disjoint (E' ∩ S) (E' \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            have hunion1 : (E' ∩ S) ∪ (E' \ S) = E' := by ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            conv_lhs => rw [← hunion1]
            rw [Finset.sum_union hdisj1]; congr 1
            · have h1 : ∀ i ∈ E' ∩ S, ℓ' i = 1 := fun i hi => by
                have hiS := (Finset.mem_inter.mp hi).2
                have hiC := Finset.disjoint_left.mp hC_disj_S hiS
                simp only [ℓ', ℓ, flagMargin, hiS, hiC, ↓reduceIte]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            · have hdisj2 : Disjoint ((E' \ S) ∩ C) G := Finset.disjoint_left.mpr fun i h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
              have hunion2 : ((E' \ S) ∩ C) ∪ G = E' \ S := by ext i; simp only [G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [← hunion2, Finset.sum_union hdisj2]
              have h0 : ∑ i ∈ (E' \ S) ∩ C, ℓ' i = 0 := Finset.sum_eq_zero fun i hi => by simp [ℓ', (Finset.mem_inter.mp hi).2]
              rw [h0, zero_add]; exact Finset.sum_congr rfl fun i hi => by simp [ℓ', (Finset.mem_sdiff.mp hi).2]
          have hrk_E' : (E' ∩ S).card + matroidRank (contractSubspace V C) G ≤ matroidRank (contractSubspace V C) E' := by
            have hsub_E' : (E' ∩ S) ∪ G ⊆ E' := fun i hi => by
              rcases Finset.mem_union.mp hi with h1 | h2
              · exact (Finset.mem_inter.mp h1).1
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
            have hmono := matroidRank_mono (contractSubspace V C) hsub_E'
            have hcon1 := matroidRank_contractSubspace V C ((E' ∩ S) ∪ G)
            have hcon2 := matroidRank_contractSubspace V C G
            have hcol_V := matroidRank_union_coloops V (((E' ∩ S) ∪ G) ∪ C)
            have hinter_S : (((E' ∩ S) ∪ G) ∪ C) ∩ S = E' ∩ S := by
              ext i; simp only [Finset.mem_inter, Finset.mem_union, G, Finset.mem_sdiff]
              constructor
              · rintro ⟨(⟨hiE, hiS⟩ | ⟨⟨_, hnotS⟩, _⟩) | hiC, hiS'⟩
                · exact ⟨hiE, hiS⟩
                · exact (hnotS hiS').elim
                · exact (Finset.disjoint_left.mp hC_disj_S hiS' hiC).elim
              · rintro ⟨hiE, hiS⟩; exact ⟨Or.inl (Or.inl ⟨hiE, hiS⟩), hiS⟩
            have hsdiff_S : (((E' ∩ S) ∪ G) ∪ C) \ S = G ∪ C := by
              ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, G]
              constructor
              · rintro ⟨(⟨_, hiS⟩ | ⟨⟨hiE, hnotS⟩, hnotC⟩) | hiC, hnotS'⟩
                · exact (hnotS' hiS).elim
                · exact Or.inl ⟨⟨hiE, hnotS⟩, hnotC⟩
                · exact Or.inr hiC
              · rintro (⟨⟨hiE, hnotS⟩, hnotC⟩ | hiC)
                · exact ⟨Or.inl (Or.inr ⟨⟨hiE, hnotS⟩, hnotC⟩), hnotS⟩
                · exact ⟨Or.inr hiC, fun hiS => Finset.disjoint_left.mp hC_disj_S hiS hiC⟩
            rw [hinter_S, hsdiff_S] at hcol_V; omega
          have hG_bound : ∑ i ∈ G, ℓ i ≤ (matroidRank (contractSubspace V C) G : ℝ) := by
            by_cases hG_emp : G = ∅
            · simp [hG_emp]
            · rcases Finset.ne_empty_iff_nonempty.mp hG_emp with ⟨g₀, hg₀⟩
              have hg₀_notC : g₀ ∉ C := (Finset.mem_sdiff.mp hg₀).2
              have hg₀_Sc : g₀ ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg₀).1).2
              have hrk_ins : 2 ≤ matroidRank V (insert g₀ F) := by
                have hne1 : matroidRank V (insert g₀ F) ≠ 1 := fun h1 => hg₀_notC (Finset.mem_filter.mpr ⟨hg₀_Sc, h1⟩)
                have hge1 : 1 ≤ matroidRank V (insert g₀ F) := hF_rk1 ▸ matroidRank_mono V (Finset.subset_insert g₀ F)
                omega
              have hGC_sub_Sc : G ∪ C ⊆ Sᶜ := fun i hi => by
                rcases Finset.mem_union.mp hi with hiG | hiC
                · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiG).1).2
                · exact hC_sub_Sc hiC
              have hGC_rk2 : 2 ≤ matroidRank V (G ∪ C) := by
                have hsub_GC : insert g₀ F ⊆ G ∪ C := fun i hi => by
                  rcases Finset.mem_insert.mp hi with rfl | hiF
                  · exact Finset.mem_union_left C hg₀
                  · exact Finset.mem_union_right G (hFC hiF)
                exact hrk_ins.trans (matroidRank_mono V hsub_GC)
              have hGC_sum := hRpp_ge2 (G ∪ C) hGC_sub_Sc hGC_rk2
              have hdisj_GC : Disjoint G C := Finset.disjoint_left.mpr fun i hiG hiC => (Finset.mem_sdiff.mp hiG).2 hiC
              rw [Finset.sum_union hdisj_GC] at hGC_sum
              have hcon := matroidRank_contractSubspace V C G; rw [hC_rk] at hcon
              have hconR : (matroidRank (contractSubspace V C) G : ℝ) + 1 = (matroidRank V (G ∪ C) : ℝ) := by exact_mod_cast hcon
              linarith
          rw [hsum_E']
          have hrk_E'R : ((E' ∩ S).card : ℝ) + (matroidRank (contractSubspace V C) G : ℝ) ≤
              (matroidRank (contractSubspace V C) E' : ℝ) := by exact_mod_cast hrk_E'
          linarith
        obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
          indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
        have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
          rw [hV_intSpan] at hℓ''_mem ⊢
          exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
        exact hmar''.mono hℓ''_ge
      exact Or.inr (hfinish_parallel C hC_disj_S hC_card2 hC_card_le hC_rk htorus_C)

private theorem pdd_log_rat_gt_of_cert_sub_local (m k c d Nnum Nden : ℕ) (B : ℚ)
    (hd : 0 < d) (hNnum : 0 < Nnum) (hNden : 0 < Nden)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow : 13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k) :
    (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hNnumR : (0 : ℝ) < (Nnum : ℝ) := Nat.cast_pos.mpr hNnum
  have hNdenR : (0 : ℝ) < (Nden : ℝ) := Nat.cast_pos.mpr hNden
  have hcdR : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by positivity
  have he_lt : Real.exp 1 < (13591409143 : ℝ) / 5000000000 := by
    have hd9 := Real.exp_one_lt_d9; linarith
  have hm_le : Real.exp (m : ℝ) ≤ ((13591409143 : ℝ) / 5000000000) ^ m := by
    calc Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ ((13591409143 : ℝ) / 5000000000) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le m
  have h1c_le : ((c : ℝ) + (d : ℝ)) / (d : ℝ) ≤ Real.exp ((c : ℝ) / (d : ℝ)) := by
    have hadd := Real.add_one_le_exp ((c : ℝ) / (d : ℝ))
    have heq : (c : ℝ) / (d : ℝ) + 1 = ((c : ℝ) + (d : ℝ)) / (d : ℝ) := by field_simp [hdR.ne']
    linarith
  have hcdk_le : ((c : ℝ) + (d : ℝ)) ^ k ≤ (d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
    have hpow_le : (((c : ℝ) + (d : ℝ)) / (d : ℝ)) ^ k ≤ (Real.exp ((c : ℝ) / (d : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hcdR.le hdR.le) h1c_le k
    rw [div_pow, ← Real.exp_natCast_mul, div_le_iff₀ (pow_pos hdR k), mul_comm] at hpow_le
    exact hpow_le
  have hBR : (B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr hB
    push_cast at hq; rw [← mul_div_assoc]; exact hq
  have hpowR : (13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ) <
      (Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k := by exact_mod_cast hpow
  have h5_pos : (0 : ℝ) < (5000000000 : ℝ) ^ m := by positivity
  have hchain : Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k * (Nden : ℝ) <
      (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
    have hstep1 : Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k ≤
        (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m := by
      calc Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k
          ≤ Real.exp (B : ℝ) * ((d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcdk_le (Real.exp_pos _).le
        _ = (d : ℝ) ^ k * Real.exp ((B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ))) := by rw [Real.exp_add]; ring
        _ ≤ (d : ℝ) ^ k * Real.exp (m : ℝ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBR) (pow_nonneg hdR.le k)
        _ ≤ (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m := mul_le_mul_of_nonneg_left hm_le (pow_nonneg hdR.le k)
    have hstep2 : (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ) <
        (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
      calc (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ)
          = ((13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ)) / (5000000000 : ℝ) ^ m := by rw [div_pow]; ring
        _ < ((Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k) / (5000000000 : ℝ) ^ m :=
            div_lt_div_of_pos_right hpowR h5_pos
        _ = (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by field_simp [h5_pos.ne']
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hstep1 hNdenR.le) hstep2
  have hexp_lt : Real.exp (B : ℝ) < (Nnum : ℝ) / (Nden : ℝ) := by
    have hpos_ck : (0 : ℝ) < ((c : ℝ) + (d : ℝ)) ^ k := pow_pos hcdR k
    rw [lt_div_iff₀ hNdenR]; nlinarith
  exact (Real.lt_log_iff_exp_lt (div_pos hNnumR hNdenR)).mpr hexp_lt

private theorem pdd_log_rat_gt_of_cert_sub_rat_local (m k c d : ℕ) (B Nq : ℚ)
    (hd : 0 < d) (hNq : 0 < Nq)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow : (13591409143 : ℚ) ^ m * (d : ℚ) ^ k <
      Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k) :
    (B : ℝ) < Real.log (Nq : ℝ) := by
  have hNnum : 0 < Nq.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hNq).ne'
  have hNnum_eq : (Nq.num.natAbs : ℤ) = Nq.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hNq).le
  have hNq_q : ((Nq.num.natAbs : ℚ) / (Nq.den : ℚ)) = Nq := by
    have hnum : (Nq.num.natAbs : ℚ) = (Nq.num : ℚ) := by
      have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
      simpa using this
    rw [hnum, Rat.num_div_den]
  have hNq_eq : ((Nq.num.natAbs : ℝ) / (Nq.den : ℝ)) = (Nq : ℝ) := by
    have hq : (((Nq.num.natAbs : ℚ) / (Nq.den : ℚ) : ℚ) : ℝ) = (Nq : ℝ) := by exact_mod_cast hNq_q
    simpa using hq
  rw [← hNq_eq]
  refine pdd_log_rat_gt_of_cert_sub_local m k c d Nq.num.natAbs Nq.den B hd hNnum Nq.den_pos hB ?_
  have hpowQ : ((13591409143 ^ m * d ^ k * Nq.den : ℕ) : ℚ) <
      ((Nq.num.natAbs * 5000000000 ^ m * (c + d) ^ k : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < (Nq.den : ℚ) := Nat.cast_pos.mpr Nq.den_pos
    have hmul := mul_lt_mul_of_pos_right hpow hden_pos
    have hnd : Nq * (Nq.den : ℚ) = (Nq.num.natAbs : ℚ) := by
      calc Nq * (Nq.den : ℚ) = ((Nq.num : ℚ) / (Nq.den : ℚ)) * (Nq.den : ℚ) := by
              conv_lhs => left; rw [← Rat.num_div_den Nq]
        _ = (Nq.num : ℚ) := div_mul_cancel₀ _ hden_pos.ne'
        _ = (Nq.num.natAbs : ℚ) := by
              have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
              simpa using this.symm
    have hrhs : Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ) =
        (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by
      calc Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ)
          = (Nq * (Nq.den : ℚ)) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by ring
        _ = (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by rw [hnd]
    rw [hrhs] at hmul; push_cast at hmul ⊢; exact hmul
  exact_mod_cast hpowQ

private lemma half_mul_log_eq_U_bound_pdd_local {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
    {prefQ th2 x : ℝ} (hprefQ : 0 < prefQ) (hth2 : 0 < th2) (hx : 0 < x) (hx_lt : x ^ 2 * th2 < 1) :
    ((1 : ℝ) / 2) *
        Real.log (prefQ * (((n - k : ℕ) : ℝ) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))) ^ k) =
      Staged.U_bound n k (4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ))) 1 th2 x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn; linarith
  have h1_sub_pos : 0 < 1 - x ^ 2 * th2 := sub_pos.mpr hx_lt
  let inner : ℝ := ((n : ℝ) - (k : ℝ)) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))
  have hinner_pos : 0 < inner := by dsimp [inner]; positivity
  have hpref_rp_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hprefQ _
  have harg_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) :=
    mul_pos hpref_rp_pos (Real.rpow_pos_of_pos hinner_pos _)
  have hrpow : (prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ) =
      prefQ * inner ^ k := by
    rw [Real.mul_rpow hpref_rp_pos.le (Real.rpow_nonneg hinner_pos.le _),
      ← Real.rpow_mul hprefQ.le, ← Real.rpow_mul hinner_pos.le,
      div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne',
      Real.rpow_one, Real.rpow_natCast]
  have hfrac : 4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) /
      (4 * (n : ℝ) ^ 2 * 1) = prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  unfold Staged.U_bound
  dsimp only [inner] at hrpow harg_pos hfrac
  conv_lhs => rw [hnk_cast]
  rw [← hrpow, Real.log_rpow harg_pos, hfrac]; ring

/-- Arbitrary-`Fj` version of `PddWaste.checkPDWitnessCellSharpPdd` (eliminates `a : ℕ` `1/8`-grid). -/
def checkPDWitnessCellSharpPddF (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (j k : ℕ) (Fj Gp : ℚ) (uCert : Staged.RatLogCert) (mPd kPd cPd dPd : ℕ) : Bool :=
  let th2 := (2 : ℚ) ^ j * (Fj / (j : ℚ)) ^ j
  let gp2th2 := Gp ^ 2 * th2
  let isSharp := decide (gp2th2 < 1 / (n : ℚ))
  let inner := ((n - k : ℕ) : ℚ) * gp2th2 / ((k : ℚ) * (1 - gp2th2))
  let prefPowN := GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList
  let Xu := prefPowN * inner ^ k
  let N_eff := N_Q * PddWaste.pddBonusList facs k
  decide (0 < Gp ∧ 0 < Mn ∧ 2 * Mn ≤ 1 ∧ 0 < Fj ∧ 1 ≤ j ∧ 2 ≤ k ∧ k < n ∧
    gp2th2 < 1 ∧ 0 < inner ∧ 0 < prefPowN ∧ 0 < N_eff ∧ 0 < dPd ∧
    B0 + ((kPd * cPd : ℕ) : ℚ) / (dPd : ℚ) ≤ (mPd : ℚ) ∧
    (13591409143 : ℚ) ^ mPd * (dPd : ℚ) ^ kPd <
      (N_eff : ℚ) * Gp ^ (k - 1) * (5000000000 : ℚ) ^ mPd *
        ((cPd + dPd : ℕ) : ℚ) ^ kPd) &&
  Staged.checkRatLogCert 1 Xu B0 uCert

/-- Soundness of `checkPDWitnessCellSharpPddF` for ANY rank `r ≥ 0` and ANY rational threshold `Fj : ℚ`. -/
theorem heavy_class_closed_PD_pdd_of_cell_table_F {n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    {r m : ℕ} (hmr : m + r = n - 1)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {Dcell : ℕ} (hD_pos : 0 < Dcell) (hD_zero : r = 0 → Dcell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {lam : ℚ}
    (hlam_mem : (r, lam) ∈ lamList)
    (hlam_le : (Dcell : ℚ) / (∏ i : Fin m, ds i) ≤ lam)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {j k : ℕ} {FjQ Gp : ℚ} {uCert : Staged.RatLogCert} {mPd kPd cPd dPd : ℕ}
    (hw : checkPDWitnessCellSharpPddF n B0 Mn lamList N_Q facs j k FjQ Gp uCert mPd kPd cPd dPd = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (FjQ : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False := by
  unfold checkPDWitnessCellSharpPddF at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hGp, hMn, hMn2, hFj, hj1, hk2, hkn, hgp2, hinner, _hpref_posQ, hNeff, hdPd, hBpd, hpow⟩, hu⟩
  have hn_pos : 0 < n := by omega
  have hk1 : 0 < k := by omega
  set N_eff : ℕ := N_Q * PddWaste.pddBonusList facs k
  set th2Q : ℚ := (2 : ℚ) ^ j * (FjQ / (j : ℚ)) ^ j
  set gp2th2Q : ℚ := Gp ^ 2 * th2Q
  set isSharp : Bool := decide (gp2th2Q < 1 / (n : ℚ))
  set innerQ : ℚ := ((n - k : ℕ) : ℚ) * gp2th2Q / ((k : ℚ) * (1 - gp2th2Q))
  set XuQ : ℚ := GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList * innerQ ^ k
  set th2R : ℝ := (2 : ℝ) ^ j * ((FjQ : ℝ) / (j : ℝ)) ^ j
  have hth2_eq : (th2Q : ℝ) = th2R := by simp only [th2Q, th2R]; push_cast; rfl
  have hGpR : (0 : ℝ) < (Gp : ℝ) := by exact_mod_cast hGp
  have hMnR : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn
  have hMn2R : 2 * (Mn : ℝ) ≤ 1 := by exact_mod_cast hMn2
  have hFjR : (0 : ℝ) < (FjQ : ℝ) := by exact_mod_cast hFj
  have hth2_pos : 0 < th2R := by positivity
  have hgp2_eq : (gp2th2Q : ℝ) = (Gp : ℝ) ^ 2 * th2R := by simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
  have hgp2_lt : (Gp : ℝ) ^ 2 * th2R < 1 := by rw [← hgp2_eq]; exact_mod_cast hgp2
  have hinner_eq : (innerQ : ℝ) =
      ((n - k : ℕ) : ℝ) * ((Gp : ℝ) ^ 2 * th2R) / ((k : ℝ) * (1 - (Gp : ℝ) ^ 2 * th2R)) := by
    simp only [innerQ]; push_cast [hgp2_eq]; rfl
  have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
  have hlam_geR : (Dcell : ℝ) / (∏ i : Fin m, (ds i : ℝ)) ≤ (lam : ℝ) := by
    have h1 : (((Dcell : ℚ) / (∏ i : Fin m, ds i) : ℚ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_le
    simpa using h1
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, _, _⟩
  have hds_prod_pos : (0 : ℝ) < ∏ i : Fin m, (ds i : ℝ) := Finset.prod_pos fun i _ => hds_pos i
  have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_geR
  have hNq_pos : (0 : ℚ) < (N_eff : ℚ) * Gp ^ (k - 1) := by positivity
  have hlog_pd := pdd_log_rat_gt_of_cert_sub_rat_local mPd kPd cPd dPd B0
    ((N_eff : ℚ) * Gp ^ (k - 1)) hdPd hNq_pos hBpd hpow
  have hbonus_eq : PddWaste.pddBonusProd D k = PddWaste.pddBonusList facs k :=
    PddWaste.pddBonusProd_eq_of_facs hfacs k
  have hNeff_eq : (∏ q ∈ Q, q) * PddWaste.pddBonusProd D k = N_eff := by rw [hNQ, hbonus_eq]
  have hPD_Gp : (B0 : ℝ) ≤ Real.log (N_eff : ℝ) + ((k : ℝ) - 1) * Real.log (Gp : ℝ) := by
    have hNeffR : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
    have hlog_pd_eq : Real.log (((N_eff : ℚ) * Gp ^ (k - 1) : ℚ) : ℝ) =
        Real.log (N_eff : ℝ) + ((k : ℝ) - 1) * Real.log (Gp : ℝ) := by
      push_cast
      rw [Real.log_mul hNeffR.ne' (pow_pos hGpR _).ne', Real.log_pow]
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
      rw [hk1']
    rw [← hlog_pd_eq]; exact hlog_pd.le
  have hm1 : 1 ≤ C.card := by omega
  have hdvd' : D * (∏ q ∈ Q, q) ∣ speedProd v := by rwa [hNQ]
  have hwaste := PddWaste.pdd_log_speedProd v hv D hD Q hQ hdvd' d_div hd C hdiv hm1
  rw [hk_eq, hNeff_eq] at hwaste
  have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
  have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert hu
  have hXu_log' : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) < (B0 : ℝ) := by simpa using hXu_log
  have hth2_div : th2R = (2 : ℝ) ^ j * ((FjQ : ℝ) / (j : ℝ)) ^ j / (1 : ℝ) := by dsimp [th2R]; simp
  let prefQ : ℚ := GcdShiftGen.rankPrefPowN n k Mn isSharp r lam
  have hprefQ_pos : 0 < prefQ := by
    dsimp [prefQ, GcdShiftGen.rankPrefPowN]
    have he_posQ : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hk_posQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hlamQ_pos : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
    split_ifs <;> positivity
  have hprefR_pos : (0 : ℝ) < (prefQ : ℝ) := by exact_mod_cast hprefQ_pos
  have hpref_leQ : prefQ ≤ GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList :=
    GcdShiftGen.rankPrefPowN_le_maxCellPrefPowN hlam_mem
  let prefR : ℝ := 4 * (n : ℝ) ^ 2 * (prefQ : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hprefR_val_pos : 0 < prefR := by
    dsimp [prefR]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hprefR_pos _)
  have hGp_U : Staged.U_bound n k prefR 1 th2R (Gp : ℝ) ≤ (B0 : ℝ) := by
    rw [← half_mul_log_eq_U_bound_pdd_local hn_pos hk1 hkn hprefR_pos hth2_pos hGpR hgp2_lt]
    have hpref_leR : (prefQ : ℝ) ≤ (GcdShiftGen.maxCellPrefPowN n k Mn isSharp lamList : ℝ) := by
      exact_mod_cast hpref_leQ
    have harg_le : (prefQ : ℝ) * (innerQ : ℝ) ^ k ≤ (XuQ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpref_leR (pow_nonneg hinner_pos.le k)
      refine h1.trans_eq ?_; simp only [XuQ]; push_cast; rfl
    have hlhs_pos : 0 < (prefQ : ℝ) * (innerQ : ℝ) ^ k := mul_pos hprefR_pos (pow_pos hinner_pos k)
    have hlog_le : ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * (innerQ : ℝ) ^ k) ≤
        ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hlhs_pos harg_le) (by norm_num)
    simpa [hinner_eq] using hlog_le.trans hXu_log'.le
  by_cases hcmp : (Gp : ℝ) ≤ (d_div : ℝ)
  · have hlog_le : Real.log (Gp : ℝ) ≤ Real.log (d_div : ℝ) := Real.log_le_log hGpR hcmp
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le hk1_nn
    linarith
  · push Not at hcmp
    have hd_sq_lt : (d_div : ℝ) ^ 2 < (Gp : ℝ) ^ 2 := pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
    have hd_lt1 : (d_div : ℝ) ^ 2 * th2R < 1 := (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_lt
    have hU_le : Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k prefR 1 th2R (d_div : ℝ) := by
      by_cases hsharp : gp2th2Q < 1 / (n : ℚ)
      · have hsh_true : isSharp = true := decide_eq_true hsharp
        have hgp2_inv_n : (Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := by
          have h1 : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
          rw [← hgp2_eq, ← h1]; exact_mod_cast hsharp
        have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2R < 1 / (n : ℝ) :=
          (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_inv_n
        have hbound_sh := FlagGeometry.log_prod_le_cell_sharp hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hMnR hMn2R hMn_bound hFjR zero_lt_one hd_pos hth2_div
          hd_lt_inv_n hsum_sub (by simpa using hprod_sub)
        have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hFjR zero_lt_one hd_pos hth2_div hd_lt1 hsum_sub
          (by simpa using hprod_sub)
        rw [← half_mul_log_eq_U_bound_pdd_local hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt1]
        by_cases hr0 : r = 0
        · set shR : ℝ := (lam : ℝ) ^ n * (Mn : ℝ) ^ ((n - k) - 1) / ((2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k)
          set amR : ℝ := (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
          have hpref_min : (prefQ : ℝ) = min shR amR := by
            dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
            simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]; push_cast [shR, amR]; rfl
          rw [hpref_min]
          rcases min_choice shR amR with hmin | hmin
          · rw [hmin]; simpa [shR, hr0] using hbound_sh
          · rw [hmin]; simpa [amR, hr0] using hbound_am
        · set shR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ ((n - k) + r - min r (n - k)) *
              (Mn : ℝ) ^ ((n - k) - min r (n - k)) / ((n - k : ℕ) : ℝ) ^ k
          set amR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n
          have hpref_min : (prefQ : ℝ) = min shR amR := by
            dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
            simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]; push_cast [shR, amR]; rfl
          rw [hpref_min]
          rcases min_choice shR amR with hmin | hmin
          · rw [hmin]; simpa [shR, hr0] using hbound_sh
          · rw [hmin]; simpa [amR, hr0] using hbound_am
      · have hsh_false : isSharp = false := decide_eq_false hsharp
        have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
          hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
          hlam_geR C hk_eq t_sub ht_sub hFjR zero_lt_one hd_pos hth2_div hd_lt1 hsum_sub
          (by simpa using hprod_sub)
        rw [← half_mul_log_eq_U_bound_pdd_local hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt1]
        have hpref_eqR : (prefQ : ℝ) =
            if r = 0 then (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
            else (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n := by
          dsimp only [prefQ, GcdShiftGen.rankPrefPowN]; by_cases hr0 : r = 0 <;> simp [hr0, hsh_false]
        rw [hpref_eqR]; exact hbound_am
    have hstrict := Staged.U_sub_PD_strictMono hk2 hkn (Real.log (N_eff : ℝ))
      hprefR_val_pos zero_lt_one hth2_pos hd_pos hcmp hgp2_lt
    linarith

/-- Prefix-sum threshold vector `Fin m → ℚ` from arbitrary rational radii `Rs : List ℚ` (`4 * R_j^2`). -/
def flagFsOfRatList (m : ℕ) (Rs : List ℚ) : Fin m → ℚ :=
  fun i => 4 * (Rs.getD i.1 0) ^ 2

/-- Baseline `a = 0` rational radii `[1/(n + 1 - j) - 1/(n + 1)]_{j=1..m}`. -/
def baseRatRadii (n m : ℕ) : List ℚ :=
  (List.range m).map fun j0 => 1 / ((n - j0 : ℕ) : ℚ) - 1 / ((n + 1 : ℕ) : ℚ)

theorem flagFsOfRatList_baseRatRadii {n m : ℕ} (hm : m ≤ n - 1) (j : Fin m) :
    flagFsOfRatList m (baseRatRadii n m) j = Staged.flagFdelta n (j.1 + 1) 0 := by
  have hget : (baseRatRadii n m).getD j.1 0 =
      1 / ((n - j.1 : ℕ) : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
    simp [baseRatRadii, List.getD, j.2]
  unfold flagFsOfRatList Staged.flagFdelta Staged.Rq Staged.deltaq Staged.den Staged.gq
  rw [hget]
  have hsub : ((n : ℚ) + 1 - ((j.1 + 1 : ℕ) : ℚ) - (0 : ℚ) / 8) = ((n - j.1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : j.1 ≤ n)]; push_cast; ring
  simp only [Nat.cast_zero]
  rw [hsub]; push_cast; ring

/-- Certified rational-radius stage row for ANY rank `r` (`m + r = n - 1`). -/
structure StageRowRat where
  Rs : List ℚ
  ds : List ℚ
  B' : ℚ
  cert : Staged.RatLogCert
  deriving DecidableEq, Repr

/-- One certified rational-radius transition `prevRow → nextRow`. -/
structure StageStepRat where
  lamPrev : ℚ
  nextRow : StageRowRat
  closures : List ((ℕ × ℕ) × ParallelClosureCert)
  deriving DecidableEq, Repr

/-- Complete certified rational-radius stage chain for a `W`-interval `[W_lo, W_hi]` and rank `r`. -/
structure WIntervalChainRat where
  r : ℕ
  X : ℚ
  Dcell : ℕ
  W_lo : ℚ
  W_hi : ℚ
  initRow : StageRowRat
  steps : List StageStepRat
  deriving DecidableEq, Repr

/-- Computable row checker for ANY rank `r` (`m = n - 1 - r`) and rational radii `row.Rs`. -/
def checkStageRowRat (n r : ℕ) (X B : ℚ) (row : StageRowRat) : Bool :=
  let m := n - 1 - r
  decide (0 < X ∧ row.Rs.length = m ∧ row.ds.length = m) &&
  Staged.checkCellFinal n r m X (flagFsOfRatList m row.Rs) (listToFin m row.ds) row.B' B row.cert

/-- Computable closure checker for arbitrary rational `R : ℚ` and optional upper bound `B_upper`. -/
def checkClosureCertRat (n r : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (B_upper B_tgt lamPrev : ℚ) (j k : ℕ) (R : ℚ) : ParallelClosureCert → Bool
  | .dmax uCert =>
      decide (n - k < tab.length) &&
      GcdShiftGen.checkDmaxWitnessCellSharp n j k (tab.getD (n - k) 1) Mn
        (4 * R ^ 2) 1 B_tgt [(r, lamPrev)] uCert
  | .pdd Gp uCert mPd kPd cPd dPd =>
      checkPDWitnessCellSharpPddF n B_upper Mn [(r, lamPrev)] N_Q facs
        j k (4 * R ^ 2) Gp uCert mPd kPd cPd dPd

/-- Combine row upper bound with optional prior bound. -/
def optMinB (B_row : ℚ) : Option ℚ → ℚ
  | none => B_row
  | some Bp => min B_row Bp

/-- Computable checker for one rational-radius stage step `prevRow → step.nextRow` at rank `r`
with optional global upper bound `B_prior`. -/
def checkStageStepRat (n r Dcell : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (X B_tgt : ℚ) (B_prior : Option ℚ) (caps : List ℚ)
    (prevRow : StageRowRat) (step : StageStepRat) : Bool :=
  let m := n - 1 - r
  let B_upper := optMinB prevRow.B' B_prior
  decide (0 < step.lamPrev ∧ prevRow.ds.length = m ∧
    (Dcell : ℚ) / listProd prevRow.ds ≤ step.lamPrev) &&
  checkStageRowRat n r X step.nextRow.B' step.nextRow &&
  (List.range m).all fun j0 =>
    let j := j0 + 1
    let Rp := prevRow.Rs.getD j0 0
    let Rn := step.nextRow.Rs.getD j0 0
    let cap := caps.getD j0 0
    decide (Rn = Rp) ||
      (decide (j ≤ n - 2 ∧ 0 ≤ Rn ∧ Rn ≤ cap ∧ cap ≠ 0 ∧
        2 * Rn ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) &&
       (List.range (n - j - 1)).all fun k0 =>
         let k := k0 + 2
         t3wOkRat n k Rn ||
           step.closures.any fun p =>
             decide (p.1 = (j, k)) &&
             checkClosureCertRat n r tab Mn N_Q facs B_upper B_tgt step.lamPrev j k Rn p.2)

/-- Recursive checker for a sequence of `StageStepRat` transitions ending at `B' ≤ B_tgt`. -/
def checkStageStepsRat (n r Dcell : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (X B_tgt : ℚ) (B_prior : Option ℚ) (caps : List ℚ) (prevRow : StageRowRat) :
    List StageStepRat → Bool
  | [] => decide (prevRow.B' ≤ B_tgt)
  | step :: rest =>
      checkStageStepRat n r Dcell tab Mn N_Q facs X B_tgt B_prior caps prevRow step &&
      checkStageStepsRat n r Dcell tab Mn N_Q facs X B_tgt B_prior caps step.nextRow rest

/-- Complete pure-kernel checker for a general-rank rational-radius `WIntervalChainRat`. -/
def checkWIntervalChainRat (n : ℕ) (tab : List ℕ) (Mn : ℚ) (N_Q : ℕ) (facs : List (ℕ × ℕ))
    (B_tgt : ℚ) (B_prior : Option ℚ) (caps : List ℚ) (chain : WIntervalChainRat) : Bool :=
  let m := n - 1 - chain.r
  decide (chain.r ≤ n - 1 ∧ 0 < chain.Dcell ∧ (chain.r = 0 → chain.Dcell = 1) ∧
    chain.initRow.Rs = baseRatRadii n m) &&
  checkStageRowRat n chain.r chain.X chain.initRow.B' chain.initRow &&
  checkStageStepsRat n chain.r chain.Dcell tab Mn N_Q facs chain.X B_tgt B_prior caps
    chain.initRow chain.steps

/-- Soundness of a single `StageStepRat` transition for ANY rank `r ≥ 0` (`m + r = n - 1`). -/
private theorem stageStepRat_sound {n r m M Dcell : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (hi : i.val + 1 < m),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    (hDcell_pos : 0 < Dcell) (hDcell_zero : r = 0 → Dcell = 1)
    (hDcell_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {W_hi X B_tgt : ℚ} {B_prior : Option ℚ}
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ}
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M W_hi)
    {prevRow : StageRowRat} {step : StageStepRat}
    (hprev_row : checkStageRowRat n r X prevRow.B' prevRow = true)
    (hprev_sat : ∀ j : Fin m,
      ((flagFsOfRatList m prevRow.Rs j : ℚ) : ℝ) ≤
        ∑ i ∈ Finset.Iic j, wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hprev_B : Real.log (speedProd v : ℝ) < (prevRow.B' : ℝ))
    (hstep : checkStageStepRat n r Dcell tab Mn N_Q facs X B_tgt B_prior caps prevRow step = true) :
    ∀ j : Fin m,
      ((flagFsOfRatList m step.nextRow.Rs j : ℚ) : ℝ) ≤
        ∑ i ∈ Finset.Iic j, wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  have hm_eq : m = n - 1 - r := by omega
  subst hm_eq
  unfold checkStageStepRat at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hstep
  rcases hstep with ⟨⟨⟨_, hds_len, hlam_le⟩, _⟩, hall_j⟩
  unfold checkStageRowRat Staged.checkCellFinal at hprev_row
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hprev_row
  have hpool_prev : Staged.checkPool (flagFsOfRatList (n - 1 - r) prevRow.Rs)
      (listToFin (n - 1 - r) prevRow.ds) = true := hprev_row.2.1.1
  have hlam_fin : (Dcell : ℚ) / (∏ i : Fin (n - 1 - r), listToFin (n - 1 - r) prevRow.ds i) ≤
      step.lamPrev := by
    rw [← listProd_eq_fin_prod_of_len hds_len]; exact hlam_le
  have hB_upper : Real.log (speedProd v : ℝ) < (optMinB prevRow.B' B_prior : ℝ) := by
    cases B_prior with
    | none => simpa [optMinB] using hprev_B
    | some Bp =>
      simp only [optMinB, Rat.cast_min]
      exact lt_min hprev_B (hB_prior Bp rfl)
  have hsum_Iic : ∀ (j : Fin (n - 1 - r)) (f : Fin (n - 1) → ℝ),
      ∑ i : Fin (j.1 + 1), f ⟨i.1, by omega⟩ = ∑ i ∈ Finset.Iic j, f ⟨i.1, by omega⟩ := fun j f =>
    Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun i _ => Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)))
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i hi => ⟨⟨i.1, by have := Fin.le_def.mp (Finset.mem_Iic.mp hi); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  intro j
  have hj_chk := hall_j j.1 j.2
  rcases hj_chk with hRn_eq | ⟨⟨hj_le, hRn0, hRn_cap, hcap_ne, hcol⟩, hall_k⟩
  · have hEq : flagFsOfRatList (n - 1 - r) step.nextRow.Rs j =
        flagFsOfRatList (n - 1 - r) prevRow.Rs j := by
      unfold flagFsOfRatList; rw [hRn_eq]
    rw [hEq]; exact hprev_sat j
  · set Rn := step.nextRow.Rs.getD j.1 0
    have hrpp := hcaps (j.1 + 1) (by omega) hj_le Rn hRn0 (by simpa using hRn_cap) (by simpa using hcap_ne)
    have hdisp := flagFdelta_rat_lt_or_parallel_class hn (by omega) hj_le hprev hv k₀ hmax z hdet
      bStar horth hgs hW_hi hRn0 hcol hrpp
    rcases hdisp with hlt | ⟨C, hC2, hC_le, ht3_f, hsum_sub, hprod_sub⟩
    · have hsum_j := hsum_Iic j (fun i => wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
      dsimp only at hlt
      rw [hsum_j] at hlt
      exact hlt.le
    · exfalso
      have hk0 : C.card - 2 < n - (j.1 + 1) - 1 := by omega
      have hk_chk := hall_k (C.card - 2) hk0
      have hk_eq : C.card - 2 + 2 = C.card := by omega
      rw [hk_eq, ht3_f] at hk_chk
      rcases hk_chk with hfalse | ⟨p, _, hp_eq, hp_chk⟩
      · exact absurd hfalse (by decide)
      set d_div : ℕ := C.gcd v
      have hd_pos : 1 ≤ d_div := by
        rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨i₀, hi₀⟩
        have hne : d_div ≠ 0 := fun h0 => (hv.1 i₀).ne' (zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd hi₀))
        omega
      have hdiv : ∀ i ∈ C, d_div ∣ v i := fun i hi => Finset.gcd_dvd hi
      let t_sub : Fin (j.1 + 1) → ℝ := fun i =>
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)
      have ht_sub_nn : ∀ i : Fin (j.1 + 1), 0 ≤ t_sub i := fun i => by
        dsimp only [t_sub]; unfold wNormSq wInner
        exact Finset.sum_nonneg fun s _ => div_nonneg (mul_self_nonneg _)
          (Staged.speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)))
            ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s))).le
      cases hcert : p.2 with
      | dmax uCert =>
        rw [hcert] at hp_chk
        unfold checkClosureCertRat at hp_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_chk
        exact GcdShiftGen.heavy_class_closed_Dmax_of_cell_table hprev v hv.1 hprim hv.2 k₀ hmax
          z hdet bStar horth hgs hmr ht_kz
          (flagFsOfRatList (n - 1 - r) prevRow.Rs) (listToFin (n - 1 - r) prevRow.ds) hpool_prev hprev_sat
          h hh_li hh_v hh_z hDcell_pos hDcell_zero hDcell_le htab hp_chk.1
          (lamList := [(r, step.lamPrev)]) (lam := step.lamPrev) (by simp) hlam_fin hMn_bound
          hp_chk.2 C rfl d_div hd_pos hdiv hB_tgt_le t_sub ht_sub_nn hsum_sub
          (by simpa [one_mul] using hprod_sub)
      | pdd Gp uCert mPd kPd cPd dPd =>
        rw [hcert] at hp_chk
        unfold checkClosureCertRat at hp_chk
        exact heavy_class_closed_PD_pdd_of_cell_table_F v hv.1 k₀ hmax
          z hdet bStar horth hgs hmr ht_kz
          (flagFsOfRatList (n - 1 - r) prevRow.Rs) (listToFin (n - 1 - r) prevRow.ds) hpool_prev hprev_sat
          h hh_li hh_v hh_z hDcell_pos hDcell_zero hDcell_le hD hQ hNQ hfacs hdvd
          (lamList := [(r, step.lamPrev)]) (lam := step.lamPrev) (by simp) hlam_fin hMn_bound
          hp_chk C rfl d_div hd_pos hdiv hB_upper t_sub ht_sub_nn hsum_sub hprod_sub

/-- **General Rank-`r` Rational-Radius `WIntervalChainRat` Soundness (`wIntervalChainRat_contradiction`):**
Works uniformly for ANY `r ≥ 0` (`m + r = n - 1`), any dual-relation basis `h : Fin r → Fin n → ℤ`
satisfying `(H Hᵀ).det ≤ chain.Dcell`, any `SectionBoundHolds v r m chain.X tSum`, and any
optional prior upper bound `B_prior`. -/
theorem wIntervalChainRat_contradiction {n m M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} {B_prior : Option ℚ}
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ}
    (chain : WIntervalChainRat) (hmr : m + chain.r = n - 1)
    (h : Fin chain.r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin chain.r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin chain.r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hDcell_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (chain.Dcell : ℝ))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hsec_of_flag : ∀ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      (∀ (a : Fin chain.r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) →
      (∀ ⦃i k : Fin (n - 1)⦄, i < k →
        wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0) →
      (∀ k : Fin (n - 1),
        wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
              (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) →
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
          4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩)) →
      Staged.SectionBoundHolds v chain.r m chain.X
        (fun j : Fin m => ∑ i ∈ Finset.Iic j,
          wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior caps chain = true) :
    False := by
  let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
  let q : Fin n → ℝ := fun s => Staged.speedWeight (u s)
  have hq_pos : ∀ s, 0 < q s := fun s =>
    Staged.speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 s)) (Nat.cast_pos.mpr (hv.1 k₀)))
      ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax s))
  have hm_eq : m = n - 1 - chain.r := by omega
  subst hm_eq
  obtain ⟨z, bStar, hdet, hh_z, horth, hgs, ht_kz⟩ :=
    exists_kz_flag_weighted_ortho_dual hn hmr v hv.1 hprim q hq_pos h
  unfold checkWIntervalChainRat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hDcell_pos, hDcell_zero, hinit_R⟩, hinit_row⟩, hsteps⟩
  let tSum : Fin (n - 1 - chain.r) → ℝ := fun j => ∑ i ∈ Finset.Iic j, wNormSq q (bStar ⟨i.1, by omega⟩)
  have hsec : Staged.SectionBoundHolds v chain.r (n - 1 - chain.r) chain.X tSum :=
    hsec_of_flag z bStar hdet hh_z horth hgs ht_kz
  have hlog_of_row : ∀ row : StageRowRat,
      checkStageRowRat n chain.r chain.X row.B' row = true →
      (∀ j : Fin (n - 1 - chain.r), ((flagFsOfRatList (n - 1 - chain.r) row.Rs j : ℚ) : ℝ) ≤ tSum j) →
      Real.log (speedProd v : ℝ) < (row.B' : ℝ) := by
    intro row hrow hsat
    unfold checkStageRowRat at hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hlog := (Staged.log_prod_lt_of_checkCellFinal v hsec hsat hrow.2).1
    have hprod_eq : (∏ i : Fin n, (v i : ℝ)) = (speedProd v : ℝ) := by
      unfold speedProd; push_cast; rfl
    rwa [hprod_eq] at hlog
  have hinit_sat : ∀ j : Fin (n - 1 - chain.r),
      ((flagFsOfRatList (n - 1 - chain.r) chain.initRow.Rs j : ℚ) : ℝ) ≤ tSum j := by
    intro j
    rw [hinit_R, flagFsOfRatList_baseRatRadii (by omega) j]
    have h0 := flagFdelta_zero_lt_prefix_sum hn (by omega) (by omega : j.1 + 1 ≤ n - 1)
      hprev hv k₀ hmax z hdet bStar horth hgs
    have hsum_Iic : ∑ i : Fin (j.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) = tSum j :=
      Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_Iic.mpr (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)))
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i hi => ⟨⟨i.1, by have := Fin.le_def.mp (Finset.mem_Iic.mp hi); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_Iic] at h0
    exact h0.le
  have hind : ∀ (steps : List StageStepRat) (currRow : StageRowRat),
      checkStageRowRat n chain.r chain.X currRow.B' currRow = true →
      (∀ j : Fin (n - 1 - chain.r), ((flagFsOfRatList (n - 1 - chain.r) currRow.Rs j : ℚ) : ℝ) ≤ tSum j) →
      checkStageStepsRat n chain.r chain.Dcell tab Mn N_Q facs chain.X B_tgt B_prior caps currRow steps = true →
      False := by
    intro steps
    induction steps with
    | nil =>
      intro currRow hrow hsat hfin
      unfold checkStageStepsRat at hfin; rw [decide_eq_true_eq] at hfin
      have hlt := hlog_of_row currRow hrow hsat
      have hle : (currRow.B' : ℝ) ≤ (B_tgt : ℝ) := by exact_mod_cast hfin
      linarith
    | cons step rest ih =>
      intro currRow hrow hsat hcons
      unfold checkStageStepsRat at hcons; rw [Bool.and_eq_true] at hcons
      have hcurr_B := hlog_of_row currRow hrow hsat
      have hnext_sat := stageStepRat_sound hn hmr hprev v hv hprim k₀ hmax z hdet bStar horth hgs
        ht_kz h hh_li hh_v hh_z hDcell_pos hDcell_zero hDcell_le hD hQ hNQ hfacs hdvd htab
        hMn_bound hW_hi hB_prior hB_tgt_le hcaps hrow hsat hcurr_B hcons.1
      have hnext_row : checkStageRowRat n chain.r chain.X step.nextRow.B' step.nextRow = true := by
        unfold checkStageStepRat at hcons; simp only [Bool.and_eq_true] at hcons; exact hcons.1.1.2
      exact ih step.nextRow hnext_row hnext_sat hcons.2
  exact hind chain.steps chain.initRow hinit_row hinit_sat hsteps

/-- Monotonicity of `Staged.SectionBoundHolds` in the upper constant `X`. -/
theorem sectionBoundHolds_mono_X {n r m : ℕ} (hn : 0 < n) (hm : m ≤ n - 1) (hr : r ≤ n - 1)
    {v : Fin n → ℕ} {X₁ X₂ : ℚ} {tSum : Fin m → ℝ}
    (hX₁_pos : 0 < X₁) (hX_le : X₁ ≤ X₂) (hsec : Staged.SectionBoundHolds v r m X₁ tSum) :
    Staged.SectionBoundHolds v r m X₂ tSum := by
  intro d hd_pos hkz hsum
  have hbase := hsec d hd_pos hkz hsum
  have hX₁R : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast hX₁_pos
  have hXleR : (X₁ : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hX_le
  have htau_pos : (0 : ℝ) < (Staged.flagTau n r : ℝ) := by
    unfold Staged.flagTau; push_cast
    exact Finset.prod_pos fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      exact_mod_cast Staged.flagC_pos (by omega) (by omega)
  have hK_pos : (0 : ℝ) < (Staged.flagK n : ℝ) := by
    unfold Staged.flagK; push_cast
    exact Finset.prod_pos fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      exact_mod_cast Staged.flagC_pos (by omega) (by omega)
  have hden_pos : (0 : ℝ) < ∏ j : Fin m, d j / (Staged.flagC n (j.val + 1) : ℝ) :=
    Finset.prod_pos fun j _ => div_pos (hd_pos j) (by exact_mod_cast Staged.flagC_pos (by omega) (by omega))
  have h4n2K_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ) := by positivity
  have harg_pos : (0 : ℝ) < (((X₁ : ℝ) * (Staged.flagTau n r : ℝ)) /
      (∏ j : Fin m, d j / (Staged.flagC n (j.val + 1) : ℝ))) /
        (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by positivity
  have harg_le : (((X₁ : ℝ) * (Staged.flagTau n r : ℝ)) /
      (∏ j : Fin m, d j / (Staged.flagC n (j.val + 1) : ℝ))) /
        (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) ≤
      (((X₂ : ℝ) * (Staged.flagTau n r : ℝ)) /
      (∏ j : Fin m, d j / (Staged.flagC n (j.val + 1) : ℝ))) /
        (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
    gcongr
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.log_le_log harg_pos harg_le) (by positivity))

/-- Specialization of `wIntervalChainRat_contradiction` to `r = 0` (`4 * n^2 / H0 ≤ X`, `Dcell = 1`). -/
theorem wIntervalChainRat_r0_contradiction {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} {B_prior : Option ℚ}
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ} {H0 : ℚ} (hH0_pos : 0 < H0)
    (chain : WIntervalChainRat)
    (hr0 : chain.r = 0) (hX_ge : 4 * (n : ℚ) ^ 2 / H0 ≤ chain.X) (hDc : chain.Dcell = 1)
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hshape :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
      (H0 : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior caps chain = true) :
    False := by
  cases chain with
  | mk r X Dcell W_lo W_hi initRow steps =>
    dsimp only at hr0 hX_ge hDc hW_hi hcaps hchk
    subst hr0; subst hDc
    exact wIntervalChainRat_contradiction (m := n - 1) hn hprev v hv hprim k₀ hmax
      hD hQ hNQ hfacs hdvd htab hMn_bound hB_prior hB_tgt_le
      ⟨0, X, 1, W_lo, W_hi, initRow, steps⟩ (by simp)
      Fin.elim0 linearIndependent_empty_type (fun a => Fin.elim0 a) (by simp)
      hW_hi
      (fun z bStar hdet _ horth hgs ht_kz =>
        sectionBoundHolds_mono_X (by omega) le_rfl (Nat.zero_le _)
          (div_pos (by positivity) hH0_pos) hX_ge
          (sectionBoundHolds_r0_of_h0_shape (by omega) v hv.1 k₀ hmax z hdet bStar horth hgs
            ht_kz _ (fun _ => le_rfl) hH0_pos hshape))
      hcaps hchk

/-- **Bootstrap Upper-Bound Extractor (`log_lt_of_w_sliced_r0_chain_rat`):**
Proves `Real.log (speedProd v : ℝ) < (B_mid : ℝ)` from a single global `[1/2, n/2]` rational-radius
chain certified down to `B_mid`, enabling multi-phase `B_prior` bootstrapping! -/
theorem log_lt_of_global_r0_chain_rat {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    {tab : List ℕ} {Mn B_mid H0 : ℚ} {B_prior : Option ℚ}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    (htab : GcdShiftGen.checkDmaxTable n tab = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hH0_pos : 0 < H0)
    (caps : List ℚ) (chain : WIntervalChainRat)
    (hr0 : chain.r = 0) (hX_eq : chain.X = 4 * (n : ℚ) ^ 2 / H0) (hDc : chain.Dcell = 1)
    (hWhi_ge : ((n : ℝ) / 2) ≤ (chain.W_hi : ℝ))
    (hshape : ∀ (k₀ : Fin n), (∀ k, v k ≤ v k₀) →
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
      (H0 : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_mid B_prior caps chain = true) :
    Real.log (speedProd v : ℝ) < (B_mid : ℝ) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hv_k0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hu : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hv_k0_pos,
     (div_le_one hv_k0_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_le : totalW u ≤ (chain.W_hi : ℝ) := by
    calc totalW u
        ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
          Finset.sum_le_sum fun i _ => Staged.sq_div_speedWeight_le_half (hu i).1.le (hu i).2
      _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (chain.W_hi : ℝ) := hWhi_ge
  exact wIntervalChainRat_r0_contradiction hn hprev v hv
    ((WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim)
    k₀ (fun i => hk₀_max i (Finset.mem_univ i))
    hD hQ hNQ hfacs hdvd htab hMn_bound hB_prior hnot hH0_pos chain hr0 hX_eq.ge hDc hW_le
    (hshape k₀ (fun i => hk₀_max i (Finset.mem_univ i))) hcaps hchk

/-- **Unconditional Rational-Radius + `B_prior` `W`-Sliced `LonelyRunnerPosInt` Combinator:**
Eliminates ALL external `hcell₁`/`hcell₂`/`hcoloop` parameters for ANY `n ≥ 2` using exact
rational radii (`0` `1/8`-flooring waste) and an optional prior bound `hB_prior` (e.g. from
`log_lt_of_global_r0_chain_rat`)! -/
theorem lonelyRunnerPosInt_of_w_sliced_r0_chains_rat {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    {tab : List ℕ} {Mn B_tgt : ℚ} {B_prior : Option ℚ}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd_ce : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      D * N_Q ∣ speedProd v)
    (hlog_ge : (B_tgt : ℝ) ≤ Real.log ((D * N_Q : ℕ) : ℝ))
    (hB_prior : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (htab : GcdShiftGen.checkDmaxTable n tab = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {I : Type*} (intervals : List I)
    (H0Of : I → ℚ)
    (chainOf : I → WIntervalChainRat)
    (capsOf : I → List ℚ)
    (hH0_pos : ∀ idx ∈ intervals, 0 < H0Of idx)
    (hr0 : ∀ idx ∈ intervals, (chainOf idx).r = 0 ∧
      (chainOf idx).X = 4 * (n : ℚ) ^ 2 / H0Of idx ∧ (chainOf idx).Dcell = 1)
    (hcover : ∀ w : ℝ, (1 : ℝ) / 2 ≤ w → w ≤ (n : ℝ) / 2 →
      ∃ idx ∈ intervals, ((chainOf idx).W_lo : ℝ) ≤ w ∧ w ≤ ((chainOf idx).W_hi : ℝ))
    (hshape : ∀ idx ∈ intervals,
      ∀ (v : Fin n → ℕ) (_hv : IsCounterexample v) (k₀ : Fin n) (_hmax : ∀ k, v k ≤ v k₀),
        ((chainOf idx).W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
        let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
        let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
        (H0Of idx : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
          (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k))
    (hcaps : ∀ idx ∈ intervals, ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      ∀ R : ℚ, 0 ≤ R → R ≤ (capsOf idx).getD (j - 1) 0 → (capsOf idx).getD (j - 1) 0 ≠ 0 →
      ∀ s < j, RppAllOKWRat 2 n j s R M (chainOf idx).W_hi)
    (hchk : ∀ idx ∈ intervals,
      checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior (capsOf idx) (chainOf idx) = true) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hv_k0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hu : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hv_k0_pos,
     (div_le_one hv_k0_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
      div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu i).1 (hu i).2).le
    have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
      have huk0 : u k₀ = 1 := div_self hv_k0_pos.ne'
      rw [huk0]; unfold Staged.speedWeight; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hk0_eq]; exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
    · calc totalW u
          ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
            Finset.sum_le_sum fun i _ => Staged.sq_div_speedWeight_le_half (hu i).1.le (hu i).2
        _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨idx, hidx, hW_lo, hW_hi⟩ := hcover (totalW u) hW_bounds.1 hW_bounds.2
  have hdvd : D * N_Q ∣ speedProd v := hdvd_ce v hv hprim
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hDNQ_pos : 0 < D * N_Q := by
    refine Nat.mul_pos (by omega) ?_
    rw [← hNQ]; exact Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    hlog_ge.trans (Real.log_le_log (Nat.cast_pos.mpr hDNQ_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hsp_pos hdvd)))
  rcases hr0 idx hidx with ⟨hr0_i, hX_i, hDc_i⟩
  exact wIntervalChainRat_r0_contradiction hn hprev v hv
    ((WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim)
    k₀ (fun i => hk₀_max i (Finset.mem_univ i))
    hD hQ hNQ hfacs hdvd htab hMn_bound (hB_prior v hv hprim) hB_tgt_le
    (hH0_pos idx hidx) (chainOf idx) hr0_i hX_i.ge hDc_i hW_hi
    (hshape idx hidx v hv k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hW_lo)
    (hcaps idx hidx) (hchk idx hidx)

end GeneralRatAndRankR

/-! ## §8  General-`n` Multi-Rank (`r ≥ 1`) Relation-Rank Partition & Cell-Dispatch Engine -/

section MultiRankDispatch

/-! ### §8.1  Support-Restricted Greedy Odd Basis & Zero-Extension Bridge -/

/-- Zero-extension of an integer vector `b : Fin a → ℤ` supported on `S` (`S.card = a`) to `Fin n → ℤ`. -/
def extendFromSupport {n a : ℕ} (S : Finset (Fin n)) (hcard : S.card = a)
    (b : Fin a → ℤ) : Fin n → ℤ :=
  fun s => if hs : s ∈ S then b ((S.orderIsoOfFin hcard).symm ⟨s, hs⟩) else 0

theorem extendFromSupport_apply_emb {n a : ℕ} (S : Finset (Fin n)) (hcard : S.card = a)
    (b : Fin a → ℤ) (i : Fin a) :
    extendFromSupport S hcard b (S.orderEmbOfFin hcard i) = b i := by
  have hmem : S.orderEmbOfFin hcard i ∈ S := Finset.orderEmbOfFin_mem S hcard i
  unfold extendFromSupport
  simp only [hmem, ↓reduceDIte]
  have hsym : (S.orderIsoOfFin hcard).symm ⟨S.orderEmbOfFin hcard i, hmem⟩ = i :=
    (S.orderIsoOfFin hcard).symm_apply_apply i
  rw [hsym]

theorem extendFromSupport_apply_notMem {n a : ℕ} (S : Finset (Fin n)) (hcard : S.card = a)
    (b : Fin a → ℤ) {s : Fin n} (hs : s ∉ S) :
    extendFromSupport S hcard b s = 0 := by
  unfold extendFromSupport
  simp [hs]

theorem extendFromSupport_l1Weight {n a : ℕ} (S : Finset (Fin n)) (hcard : S.card = a)
    (b : Fin a → ℤ) :
    l1Weight (extendFromSupport S hcard b) = l1Weight b := by
  unfold l1Weight
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_attach S]
    refine Finset.sum_bij (fun (x : {y // y ∈ S}) _ => (S.orderIsoOfFin hcard).symm x)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => (S.orderIsoOfFin hcard).symm.injective h)
      (fun i _ => ⟨S.orderIsoOfFin hcard i, Finset.mem_univ _, (S.orderIsoOfFin hcard).symm_apply_apply i⟩)
      (fun x _ => by simp [extendFromSupport, x.2])
  · intro s _ hs
    simp [extendFromSupport, hs]

theorem extendFromSupport_dot_eq {n a : ℕ} (S : Finset (Fin n)) (hcard : S.card = a)
    (b : Fin a → ℤ) (v : Fin n → ℕ) :
    ∑ s : Fin n, extendFromSupport S hcard b s * (v s : ℤ) =
      ∑ i : Fin a, b i * (v (S.orderEmbOfFin hcard i) : ℤ) := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_attach S]
    refine Finset.sum_bij (fun (x : {y // y ∈ S}) _ => (S.orderIsoOfFin hcard).symm x)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => (S.orderIsoOfFin hcard).symm.injective h)
      (fun i _ => ⟨S.orderIsoOfFin hcard i, Finset.mem_univ _, (S.orderIsoOfFin hcard).symm_apply_apply i⟩)
      (fun x _ => by
        have hval : S.orderEmbOfFin hcard ((S.orderIsoOfFin hcard).symm x) = x.1 := by
          change ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm x)).1 = x.1
          simp
        simp [extendFromSupport, x.2, hval])
  · intro s _ hs
    simp [extendFromSupport, hs]

/-- **Zero-Extension of a Support-Restricted Dual Basis (`extend_dual_basis_from_support`):**
Extends any dual integer basis `b : Fin r → Fin a → ℤ` supported on `S` (`S.card = a`) by zeros
outside `S` to `h_ext : Fin r → Fin n → ℤ`, preserving `ℝ`-linear independence, orthogonality to
`v` (over both `ℤ` and `ℝ`), and the EXACT Gram matrix `(H_ext * H_extᵀ) = gramMat (vecR ∘ b)`. -/
theorem extend_dual_basis_from_support {n a r : ℕ}
    (S : Finset (Fin n)) (hcard : S.card = a) (v : Fin n → ℕ)
    (b : Fin r → Fin a → ℤ)
    (hb_li : LinearIndependent ℝ (fun k : Fin r => vecR (b k)))
    (hb_v : ∀ k : Fin r, ∑ i : Fin a, b k i * (v (S.orderEmbOfFin hcard i) : ℤ) = 0) :
    let h_ext : Fin r → Fin n → ℤ := fun k => extendFromSupport S hcard (b k)
    LinearIndependent ℝ (fun k : Fin r => fun s : Fin n => (h_ext k s : ℝ)) ∧
    (∀ k : Fin r, ∑ s : Fin n, h_ext k s * (v s : ℤ) = 0) ∧
    (∀ k : Fin r, ∑ s : Fin n, (h_ext k s : ℝ) * (v s : ℝ) = 0) ∧
    ((Matrix.of fun k s => (h_ext k s : ℝ)) *
      (Matrix.of fun k s => (h_ext k s : ℝ))ᵀ).det =
      (gramMat (fun k : Fin r => vecR (b k))).det ∧
    (∀ (k : Fin r) (s : Fin n), s ∉ S → h_ext k s = 0) := by
  intro h_ext
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hb_li c ?_
    funext i
    have hi := congrFun hc (S.orderEmbOfFin hcard i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h_ext,
      extendFromSupport_apply_emb, vecR] at hi ⊢
    exact hi
  · intro k
    rw [extendFromSupport_dot_eq S hcard (b k) v]
    exact hb_v k
  · intro k
    have hZ : ((∑ s : Fin n, h_ext k s * (v s : ℤ) : ℤ) : ℝ) = 0 := by
      rw [extendFromSupport_dot_eq S hcard (b k) v, hb_v k, Int.cast_zero]
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  · congr 1
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, gramMat, dotVec, vecR]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_attach S]
      refine Finset.sum_bij (fun (x : {y // y ∈ S}) _ => (S.orderIsoOfFin hcard).symm x)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (S.orderIsoOfFin hcard).symm.injective h)
        (fun i _ => ⟨S.orderIsoOfFin hcard i, Finset.mem_univ _, (S.orderIsoOfFin hcard).symm_apply_apply i⟩)
        (fun x _ => by simp [h_ext, extendFromSupport, x.2])
    · intro s _ hs
      simp [h_ext, extendFromSupport, hs]
  · intro k s hs
    exact extendFromSupport_apply_notMem S hcard (b k) hs

/-- **Unconditional Full-Support Greedy Odd-Basis Extraction (`exists_full_support_greedy_odd_basis`):**
For ANY `n ≥ 2` and ANY positive injective counterexample `v : Fin n → ℕ` (`¬ HasLR v`) with
`0 ≤ rieszDelta n`, extracts the greedy odd-relation basis `(R, S, h_sub)` restricted to its exact
union support `S` (`a = S.card ≤ n`), satisfying ALL hypotheses of
`RelationCaps.rankR_profile_det_le_of_check` (and `RelationCapsLow.rankR_det_le_scCap13..16`),
including `1 ≤ R → R + 1 ≤ a`, `0 < rieszDelta n → 1 ≤ R`, full support `hh_full`, and the
restricted Riesz inequality `rieszDelta n < Riesz_odd(v_sub) - Riesz_even(v_sub)`. -/
theorem exists_full_support_greedy_odd_basis {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    (hδ_nn : 0 ≤ rieszDelta n) :
    ∃ (R : ℕ) (S : Finset (Fin n)) (h_sub : Fin R → Fin S.card → ℤ),
      let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      R ≤ S.card ∧
      (1 ≤ R → R + 1 ≤ S.card) ∧
      (0 < rieszDelta n → 1 ≤ R) ∧
      S.card ≤ n ∧
      (∀ i, 0 < v_sub i) ∧
      Function.Injective v_sub ∧
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) ∧
      (∀ k : Fin R, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) ∧
      LinearIndependent ℚ (fun k : Fin R => vecQ (h_sub k)) ∧
      (∀ k₁ k₂ : Fin R, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) ∧
      (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_sub k))) ∧
      (∀ (j : Fin R) (x : Fin S.card → ℤ),
        x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
        l1Weight (h_sub j) ≤ l1Weight x) ∧
      (∀ i : Fin S.card, ∃ k : Fin R, h_sub k i ≠ 0) := by
  classical
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n => ∃ k : Fin R, h_raw k s ≠ 0
  let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let v_sub : Fin S.card → ℕ := fun i => v (emb i)
  let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
  have hraw_zero_out : ∀ (k : Fin R) (s : Fin n), s ∉ S → h_raw k s = 0 := by
    intro k s hs
    by_contra hne
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
  have hspan_zero_out : ∀ {x : Fin n → ℤ},
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)) →
      ∀ s ∉ S, x s = 0 := by
    intro x hx s hs
    have hq : vecQ x s = 0 := by
      refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        simp [vecQ, hraw_zero_out k s hs]
      · simp
      · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
      · intro c y _ hy; simp [hy]
    exact Int.cast_eq_zero.mp hq
  have hO_zero_out : ∀ {x : Fin n → ℤ},
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
    fun hx => hspan_zero_out (hh_span _ hx)
  have hext_restrict : ∀ {x : Fin n → ℤ}, (∀ s ∉ S, x s = 0) →
      extendFromSupport S rfl (fun i => x (emb i)) = x := by
    intro x hx
    funext s
    by_cases hs : s ∈ S
    · unfold extendFromSupport
      simp only [hs, ↓reduceDIte]
      have hval : emb ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩) = s := by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s
        simp
      rw [hval]
    · rw [extendFromSupport_apply_notMem S rfl _ hs, hx s hs]
  have hrestrict_ext : ∀ (y : Fin S.card → ℤ),
      (fun i => extendFromSupport S rfl y (emb i)) = y := fun y => by
    funext i; exact extendFromSupport_apply_emb S rfl y i
  have hext_mem_ter : ∀ {y : Fin S.card → ℤ},
      y ∈ ternaryRels v_sub ↔ extendFromSupport S rfl y ∈ ternaryRels v := by
    intro y
    rw [mem_ternaryRels, mem_ternaryRels, extendFromSupport_dot_eq S rfl y v]
    constructor
    · rintro ⟨hbox, hdot⟩
      refine ⟨fun s => ?_, hdot⟩
      by_cases hs : s ∈ S
      · unfold extendFromSupport; simp only [hs, ↓reduceDIte]; exact hbox _
      · rw [extendFromSupport_apply_notMem S rfl y hs]; exact Or.inr (Or.inl rfl)
    · rintro ⟨hbox, hdot⟩
      refine ⟨fun i => ?_, hdot⟩
      have h1 := hbox (emb i)
      rwa [extendFromSupport_apply_emb S rfl y i] at h1
  have hv_sub_pos : ∀ i, 0 < v_sub i := fun i => hv_pos (emb i)
  have hv_sub_inj : Function.Injective v_sub := fun i₁ i₂ h => emb.injective (hv_inj h)
  have hh_sub_li : LinearIndependent ℚ (fun k : Fin R => vecQ (h_sub k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hh_li c ?_
    funext s
    by_cases hs : s ∈ S
    · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
      have hval : emb i = s := by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s
        simp
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, h_sub, hval] at hi ⊢
      exact hi
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
      exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out k s hs]
  have hh_sub_O : ∀ k : Fin R, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) := by
    intro k
    have hk := hh_O k
    have hzero := hraw_zero_out k
    have heq : extendFromSupport S rfl (h_sub k) = h_raw k := hext_restrict hzero
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hext_mem_ter.mpr (heq.symm ▸ hk.1), ?_⟩
    have hwt : l1Weight (h_sub k) = l1Weight (h_raw k) := by
      rw [← extendFromSupport_l1Weight S rfl (h_sub k), heq]
    rw [hwt]; exact hk.2
  have hwt_sub_eq : ∀ k : Fin R, l1Weight (h_sub k) = l1Weight (h_raw k) := fun k => by
    rw [← extendFromSupport_l1Weight S rfl (h_sub k), hext_restrict (hraw_zero_out k)]
  have hR_le_a : R ≤ S.card := by
    have h := hh_sub_li.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_fin] using h
  have hRa : 1 ≤ R → R + 1 ≤ S.card := by
    intro hR1
    have ha_pos : 0 < S.card := by omega
    let f : Option (Fin R) → (Fin S.card → ℚ) := fun o =>
      match o with
      | none => fun i => (v_sub i : ℚ)
      | some k => vecQ (h_sub k)
    have hf_li : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hdot_v : c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) = 0 := by
        have h0 : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          rw [hi, zero_mul]
        have hsplit : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) =
            c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) +
            ∑ k : Fin R, c (some k) * (∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ)) := by
          simp_rw [Fintype.sum_option, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by simp [f, sq]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
              simp [f, vecQ]; ring
        have horth_k : ∀ k : Fin R, ∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ) = 0 := fun k => by
          have hZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_sub_O k)).1).2
          have hQ : ((∑ i : Fin S.card, h_sub k i * (v_sub i : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hZ
          simpa [Int.cast_sum, Int.cast_mul] using hQ
        rw [hsplit] at h0
        simp only [horth_k, mul_zero, Finset.sum_const_zero, add_zero] at h0
        exact h0
      have hv2_pos : (0 : ℚ) < ∑ i : Fin S.card, (v_sub i : ℚ) ^ 2 :=
        Finset.sum_pos (fun i _ => sq_pos_of_pos (Nat.cast_pos.mpr (hv_sub_pos i)))
          ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
      have hc_none : c none = 0 := (mul_eq_zero.mp hdot_v).resolve_right hv2_pos.ne'
      have hc_some : ∀ k : Fin R, c (some k) = 0 := by
        refine Fintype.linearIndependent_iff.mp hh_sub_li (fun k => c (some k)) ?_
        funext i
        have hi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_option, hc_none, zero_mul, zero_add] at hi ⊢
        exact hi
      intro o
      cases o with
      | none => exact hc_none
      | some k => exact hc_some k
    have hcard_le := hf_li.fintype_card_le_finrank
    simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_pi] at hcard_le
    omega
  have hriesz_orig := riesz_odd_sub_even_gt_delta hn hv_pos hce
  have hR_pos : 0 < rieszDelta n → 1 ≤ R := by
    intro hδp
    by_contra hR0
    have hRz : R = 0 := by omega
    have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsp := hh_span x hx
      have h0 : vecQ x = 0 := by
        have hemp : (Set.range fun k : Fin R => vecQ (h_raw k)) = ∅ := by
          subst hRz; exact Set.range_eq_empty _
        rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hsp
        exact hsp
      have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun h0 i)
      have hodd := (Finset.mem_filter.mp hx).2
      rw [hx0, l1Weight_zero] at hodd
      exact Nat.not_odd_zero hodd
    rw [hO_empty, Finset.sum_empty] at hriesz_orig
    have hE_nn : 0 ≤ ∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
        (rieszDelta n + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  have hodd_sum_eq :
      ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
      ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
    refine Finset.sum_bij (fun x _ => fun i => x (emb i))
      (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢
        have hzero := hO_zero_out (Finset.mem_filter.mpr hx)
        have heq := hext_restrict hzero
        refine ⟨hext_mem_ter.mpr (heq.symm ▸ hx.1), ?_⟩
        have hwt : l1Weight (fun i => x (emb i)) = l1Weight x := by
          rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)), heq]
        rw [hwt]; exact hx.2)
      (fun x₁ hx₁ x₂ hx₂ h => by
        have h1 := hext_restrict (hO_zero_out hx₁)
        have h2 := hext_restrict (hO_zero_out hx₂)
        rw [← h1, ← h2, h])
      (fun y hy => by
        rw [Finset.mem_filter] at hy
        refine ⟨extendFromSupport S rfl y, ?_, hrestrict_ext y⟩
        rw [Finset.mem_filter, extendFromSupport_l1Weight]
        exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)
      (fun x hx => by
        have hwt : l1Weight (fun i => x (emb i)) = l1Weight x := by
          rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)),
            hext_restrict (hO_zero_out hx)]
        rw [hwt])
  have heven_sum_le :
      ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
      ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image
      (extendFromSupport S rfl)
    have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
      intro h0
      apply hy.2.1
      rw [← hrestrict_ext y, h0]; rfl
    have hEq_img :
        ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
        ∑ x ∈ imgE, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Finset.sum_image (fun y₁ _ y₂ _ h => by
        rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
      refine Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
    rw [hEq_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ =>
      div_nonneg (by positivity) (by positivity)
  have hriesz_sub :
      rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
    linarith
  -- Span preservation between `Fin S.card` and `Fin n`
  have hspan_iff : ∀ (m_k : ℕ) (hm_k : m_k ≤ R) (y : Fin S.card → ℤ),
      vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_sub ⟨k.1, by omega⟩)) ↔
      vecQ (extendFromSupport S rfl y) ∈
        Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_raw ⟨k.1, by omega⟩)) := by
    intro m_k hm_k y
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      funext s
      by_cases hs : s ∈ S
      · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
        have hval : emb i = s := by
          change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s
          simp
        have hi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub, hval] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, extendFromSupport, hs, ↓reduceDIte]
        exact hi
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ,
          extendFromSupport_apply_notMem S rfl y hs, Int.cast_zero]
        exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out ⟨k.1, by omega⟩ s hs]
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      funext i
      have hi := congrFun hc (emb i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub] at hi ⊢
      rwa [extendFromSupport_apply_emb S rfl y i] at hi
  refine ⟨R, S, h_sub, hR_le_a, hRa, hR_pos,
    (Finset.card_le_univ S).trans (by simp), hv_sub_pos, hv_sub_inj, hriesz_sub,
    hh_sub_O, hh_sub_li, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hle
    rw [hwt_sub_eq k₁, hwt_sub_eq k₂]
    exact hh_mono k₁ k₂ hle
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hmem_O : extendFromSupport S rfl y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
      rw [Finset.mem_filter, extendFromSupport_l1Weight]
      exact ⟨hext_mem_ter.mp hy.1, hy.2⟩
    exact (hspan_iff R le_rfl y).mpr (hh_span _ hmem_O)
  · intro j y hy hnot
    rw [Finset.mem_filter] at hy
    have hmem_O : extendFromSupport S rfl y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
      rw [Finset.mem_filter, extendFromSupport_l1Weight]
      exact ⟨hext_mem_ter.mp hy.1, hy.2⟩
    have hnot_raw : vecQ (extendFromSupport S rfl y) ∉
        Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_raw ⟨k.1, by omega⟩)) :=
      fun hmem => hnot ((hspan_iff j.1 j.isLt.le y).mpr hmem)
    rw [hwt_sub_eq j, ← extendFromSupport_l1Weight S rfl y]
    exact hh_greedy j _ hmem_O hnot_raw
  · intro i
    have hiS : emb i ∈ S := Finset.orderEmbOfFin_mem S rfl i
    exact (Finset.mem_filter.mp hiS).2

/-! ### §8.2  Unconditional Relation-Rank Partition Extractors -/

/-- **Unconditional `checkOddDP` Dual-Basis Partition (`exists_dual_basis_of_oddDP`):**
Wraps `RelationRank.exists_low_det_of_checkOddDP` to produce `(r, h)` (`3 ≤ r ≤ 8`) orthogonal to
`v` with `((Matrix.of h) * (Matrix.of h)ᵀ).det ≤ Dmax r`. -/
theorem exists_dual_basis_of_oddDP {n maxR : ℕ} (hn3 : 3 ≤ n) (hn18 : n ≤ 18)
    (hmaxR2 : 2 ≤ maxR) (hmaxR7 : maxR ≤ 7)
    (Dmax : ℕ → ℕ)
    (hmaxR_prune : ∀ s, Odd s → s ≤ n → s ^ (maxR + 1) ≤ Dmax (maxR + 1))
    {d_num d_den : ℕ} (hden : 0 < d_den) (hd_pos : 0 < d_num)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ rieszDelta n)
    (hdp : checkOddDP n maxR Dmax d_num d_den = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) :
    ∃ (r : ℕ) (h : Fin r → Fin n → ℤ),
      3 ≤ r ∧ r ≤ 8 ∧
      LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)) ∧
      (∀ a : Fin r, ∑ s : Fin n, h a s * (v s : ℤ) = 0) ∧
      (∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun a s => (h a s : ℝ)) *
        (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dmax r : ℝ) := by
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  obtain ⟨r, hr3, hr8, h, hh_ter, hh_li, hdet⟩ :=
    exists_low_det_of_checkOddDP hn3 hn18 hmaxR2 hmaxR7 Dmax hmaxR_prune hden hd_pos hδ_ge hdp
      hv.1 hv_inj hv.2
  have hh_vZ : ∀ a : Fin r, ∑ s : Fin n, h a s * (v s : ℤ) = 0 :=
    fun a => (mem_ternaryRels.mp (hh_ter a)).2
  have hh_vR : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0 := fun a => by
    have hZ : ((∑ s : Fin n, h a s * (v s : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_vZ a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  refine ⟨r, h, hr3, hr8, hh_li, hh_vZ, hh_vR, ?_⟩
  rwa [← gramMat_eq_mul_transpose (fun a s => (h a s : ℝ))]

/-- **Unconditional `checkOddDP335` Dual-Basis Partition (`exists_dual_basis_of_oddDP335`):**
Wraps `RelationRankLow.exists_low_det_of_checkOddDP335` (`n = 7..18`, e.g. `k = 16`) to produce
`(r, h)` (`3 ≤ r ≤ 8`) orthogonal to `v` with `((Matrix.of h) * (Matrix.of h)ᵀ).det ≤ Dmax r`. -/
theorem exists_dual_basis_of_oddDP335 {n maxR : ℕ} (hn7 : 7 ≤ n) (hn18 : n ≤ 18)
    (hmaxR2 : 2 ≤ maxR) (hmaxR7 : maxR ≤ 7)
    (Dmax : ℕ → ℕ)
    (hmaxR_prune : ∀ s, Odd s → s ≤ n → s ^ (maxR + 1) ≤ Dmax (maxR + 1))
    {d_num d_den : ℕ} (hden : 0 < d_den) (hd_pos : 0 < d_num)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ rieszDelta n)
    (hdp : checkOddDP335 n maxR Dmax d_num d_den = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) :
    ∃ (r : ℕ) (h : Fin r → Fin n → ℤ),
      3 ≤ r ∧ r ≤ 8 ∧
      LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)) ∧
      (∀ a : Fin r, ∑ s : Fin n, h a s * (v s : ℤ) = 0) ∧
      (∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun a s => (h a s : ℝ)) *
        (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dmax r : ℝ) := by
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  obtain ⟨r, hr3, hr8, h, hh_ter, hh_li, hdet⟩ :=
    exists_low_det_of_checkOddDP335 hn7 hn18 hmaxR2 hmaxR7 Dmax hmaxR_prune hden hd_pos hδ_ge hdp
      hv.1 hv_inj hv.2
  have hh_vZ : ∀ a : Fin r, ∑ s : Fin n, h a s * (v s : ℤ) = 0 :=
    fun a => (mem_ternaryRels.mp (hh_ter a)).2
  have hh_vR : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0 := fun a => by
    have hZ : ((∑ s : Fin n, h a s * (v s : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_vZ a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  refine ⟨r, h, hr3, hr8, hh_li, hh_vZ, hh_vR, ?_⟩
  rwa [← gramMat_eq_mul_transpose (fun a s => (h a s : ℝ))]

/-- Any `ℝ`-linearly independent family `w : Fin r → Fin a → ℝ` has strictly positive Gram determinant. -/
theorem gramMat_det_pos_of_linearIndependent {r a : ℕ} {w : Fin r → Fin a → ℝ}
    (hli : LinearIndependent ℝ w) : 0 < (gramMat w).det := by
  have hposDef : (gramMat w).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, gramMat, dotVec, mul_comm]
    · intro x hx
      have hlin : ∑ k : Fin r, x k • w k ≠ 0 := by
        intro h0
        exact hx (funext fun k => Fintype.linearIndependent_iff.mp hli x h0 k)
      have hne : ∃ s : Fin a, (∑ k : Fin r, x k * w k s) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hlin
        funext s
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall s
      have hquad : star x ⬝ᵥ (gramMat w).mulVec x = ∑ s : Fin a, (∑ k : Fin r, x k * w k s) ^ 2 := by
        calc star x ⬝ᵥ (gramMat w).mulVec x
            = ∑ i : Fin r, ∑ j : Fin r, x i * ((∑ s : Fin a, w i s * w j s) * x j) := by
              simp only [dotProduct, Matrix.mulVec, gramMat, dotVec, Matrix.of_apply,
                star_trivial, Finset.mul_sum]
          _ = ∑ i : Fin r, ∑ j : Fin r, ∑ s : Fin a, x i * w i s * (x j * w j s) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ i : Fin r, ∑ s : Fin a, ∑ j : Fin r, x i * w i s * (x j * w j s) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ s : Fin a, ∑ i : Fin r, ∑ j : Fin r, x i * w i s * (x j * w j s) :=
              Finset.sum_comm
          _ = ∑ s : Fin a, (∑ i : Fin r, x i * w i s) ^ 2 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hquad]
      rcases hne with ⟨s₀, hs₀⟩
      exact Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero hs₀⟩
  exact hposDef.det_pos

/-- **Universal Occupied Odd-Coset Riesz Bound (`riesz_odd_sub_even_le_occupied_oddCosets`):**
For ANY `a ≥ 1`, ANY `δ ≥ 0`, and ANY counterexample `v : Fin a → ℕ` (`hv_pos`, `hv_inj`) whose
occupied odd support image `U_occ = O.image suppVec` has cardinality `≤ 4` (in particular whenever
the odd-relation rank `R` satisfies `1 ≤ R ≤ 3`), we have
`Riesz_odd - Riesz_even ≤ ∑ u ∈ U_occ, 2 * wfn (wt u)` (with ZERO upper limit on `a`!). -/
theorem riesz_odd_sub_even_le_occupied_oddCosets {a : ℕ}
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU_card : (((ternaryRels v).filter (fun z => Odd (l1Weight z))).image suppVec).card ≤ 4) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    let U_occ := O.image suppVec
    let wt : (Fin a → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin a => u i ≠ 0).card
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤
      ∑ u ∈ U_occ, 2 * wfn (wt u) := by
  classical
  intro O E U_occ wt wfn
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  have hE_nn : 0 ≤ ∑ e ∈ E, wfn (l1Weight e) := Finset.sum_nonneg fun e _ => hwfn_nn _
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt, supp]; congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, suppVec]
    rcases (mem_ternaryBox.mp hbox) i with hi | hi | hi <;> rw [hi] <;> decide
  have hO_part : O = U_occ.biUnion fun u => O.filter fun x => suppVec x = u := by
    ext x; simp only [U_occ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx => ⟨suppVec x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hO_disj : Set.PairwiseDisjoint (U_occ : Set (Fin a → ZMod 2))
      fun u => O.filter fun x => suppVec x = u := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hfib_bound : ∀ u ∈ U_occ,
      ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
        2 * wfn (wt u) + (1 / 4 : ℝ) * ∑ e ∈ E, wfn (l1Weight e) := by
    intro u hu
    let H := O.filter fun x => suppVec x = u
    have hsum_H : ∑ x ∈ H, wfn (l1Weight x) = (H.card : ℝ) * wfn (wt u) := by
      have hc : ∀ x ∈ H, wfn (l1Weight x) = wfn (wt u) := fun x hx => by
        rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_H]
    rcases Finset.mem_image.mp hu with ⟨x₀, hx₀O, rfl⟩
    have hs_odd : Odd (wt (suppVec x₀)) := by
      rw [hwt_eq_l1 x₀ hx₀O]; exact (Finset.mem_filter.mp hx₀O).2
    by_cases hs5 : wt (suppVec x₀) ≤ 5
    · have hle2 : H.card ≤ 2 := card_H_S_le_two_of_le_five hv_pos hv_inj (suppVec x₀) H
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => by
          have hxO := (Finset.mem_filter.mp hx).1
          rw [← hwt_eq_l1 x hxO, (Finset.mem_filter.mp hx).2]; exact hs5)
      have hle2R : (H.card : ℝ) ≤ 2 := by exact_mod_cast hle2
      nlinarith [hwfn_nn (wt (suppVec x₀))]
    · have hs1_le : ∀ x ∈ O, 3 ≤ l1Weight x := fun x hx => by
        have ho := (Finset.mem_filter.mp hx).2
        have hne : x ≠ 0 := by rintro rfl; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
        exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx).1 hne
      let Gset : Finset ℕ := Finset.range (wt (suppVec x₀) + 1)
      have hsp := card_H_S_split_bound hv_pos hv_inj (suppVec x₀) (wt (suppVec x₀)) 3 hs_odd hs1_le H
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
        Gset
      dsimp only at hsp
      let js := Gset.filter fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt (suppVec x₀)
      let E_wt : ℕ → Finset (Fin a → ℤ) := fun j =>
        (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
      have hcard_le : H.card ≤ 2 + ∑ j ∈ js, (E_wt j).card := by
        have h1 : js.filter (fun j => j ∈ Gset) = js := by
          ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj; exact (Finset.mem_filter.mp hj).1
        have h2 : js.filter (fun j => j ∉ Gset) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj; exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        rw [h1, h2, Finset.sum_empty, add_zero] at hsp
        exact hsp
      have hwfn_q : ∀ j ∈ js, wfn (wt (suppVec x₀)) ≤ (1 / 4 : ℝ) * wfn j := fun j hj => by
        have hj_p := (Finset.mem_filter.mp hj).2
        have hanti := riesz_weight_anti hδ (by omega : 3 ≤ j + 3) hj_p.2.2
        have hstep : wfn (j + 3) ≤ (1 / 4 : ℝ) * wfn j := by
          dsimp only [wfn]
          have hpow : (2 : ℝ) ^ (j + 3) = 8 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
          rw [hpow, show (1 / 4 : ℝ) * ((δ + (j : ℝ)) / (2 : ℝ) ^ j) =
            (2 * δ + 2 * (j : ℝ)) / (8 * (2 : ℝ) ^ j) by ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hjR : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_p.2.1
          push_cast; linarith
        exact hanti.trans hstep
      have hsum_js_le : ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn j ≤ ∑ e ∈ E, wfn (l1Weight e) := by
        have hdisj_E : Set.PairwiseDisjoint (js : Set ℕ) E_wt := by
          intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e he₁ he₂; exact hne ((Finset.mem_filter.mp he₁).2.2.symm.trans (Finset.mem_filter.mp he₂).2.2)
        have hsub_E : js.biUnion E_wt ⊆ E := by
          intro e he; rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
          rcases Finset.mem_filter.mp hej with ⟨her, hene, hewt⟩
          exact Finset.mem_filter.mpr ⟨her, hene, hewt ▸ (Finset.mem_filter.mp hj).2.1⟩
        have hbi_eq : ∑ e ∈ js.biUnion E_wt, wfn (l1Weight e) = ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn j := by
          rw [Finset.sum_biUnion hdisj_E]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2.2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [← hbi_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_E fun e _ _ => hwfn_nn _
      have hstep_sum : ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn (wt (suppVec x₀)) ≤
          ∑ j ∈ js, ((E_wt j).card : ℝ) * ((1 / 4 : ℝ) * wfn j) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hwfn_q j hj) (Nat.cast_nonneg _)
      have hfactor : ∑ j ∈ js, ((E_wt j).card : ℝ) * ((1 / 4 : ℝ) * wfn j) =
          (1 / 4 : ℝ) * ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      calc (H.card : ℝ) * wfn (wt (suppVec x₀))
          ≤ ((2 + ∑ j ∈ js, (E_wt j).card : ℕ) : ℝ) * wfn (wt (suppVec x₀)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hwfn_nn _)
        _ = 2 * wfn (wt (suppVec x₀)) + ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn (wt (suppVec x₀)) := by
            push_cast; rw [add_mul, Finset.sum_mul]
        _ ≤ 2 * wfn (wt (suppVec x₀)) + (1 / 4 : ℝ) * ∑ j ∈ js, ((E_wt j).card : ℝ) * wfn j := by
            linarith [hstep_sum, hfactor]
        _ ≤ 2 * wfn (wt (suppVec x₀)) + (1 / 4 : ℝ) * ∑ e ∈ E, wfn (l1Weight e) := by
            linarith [hsum_js_le]
  have hO_le : ∑ x ∈ O, wfn (l1Weight x) ≤
      (∑ u ∈ U_occ, 2 * wfn (wt u)) + (U_occ.card : ℝ) * ((1 / 4 : ℝ) * ∑ e ∈ E, wfn (l1Weight e)) := by
    conv_lhs => rw [hO_part, Finset.sum_biUnion hO_disj]
    calc ∑ u ∈ U_occ, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x)
        ≤ ∑ u ∈ U_occ, (2 * wfn (wt u) + (1 / 4 : ℝ) * ∑ e ∈ E, wfn (l1Weight e)) :=
          Finset.sum_le_sum hfib_bound
      _ = (∑ u ∈ U_occ, 2 * wfn (wt u)) + (U_occ.card : ℝ) * ((1 / 4 : ℝ) * ∑ e ∈ E, wfn (l1Weight e)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hUcR : (U_occ.card : ℝ) ≤ 4 := by exact_mod_cast hU_card
  nlinarith

/-- **Unconditional Elimination of Ranks `R ∈ {1, 2}` (`no_greedy_odd_rank_le_two`):**
Works for ALL `a ≥ 1` and ALL `δ ≥ 3` (hence ALL `n ≥ 13`, i.e., `k ≥ 14`, with zero
`checkCapRowRange` or `n ≤ 18` restrictions!). -/
theorem no_greedy_odd_rank_le_two {R a : ℕ} (hR1 : 1 ≤ R) (hR2 : R ≤ 2) (hRa : R ≤ a)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ3 : 3 ≤ δ)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin R → Fin a → ℤ}
    (hh_O : ∀ k : Fin R, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k : Fin R => vecQ (h k)))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k))) :
    False := by
  classical
  have hδ0 : 0 ≤ δ := by linarith
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let U_occ := O.image suppVec
  let wt : (Fin a → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin a => u i ≠ 0).card
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hcard_cosets : (oddCosets h).card ≤ 2 := by
    have h0_mem := hh_O ⟨0, by omega⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp h0_mem).1).1
    rw [card_oddCosets_eq hR1 hRa hh_li (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp h0_mem).2)]
    have : 2 ^ (R - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hU_sub : U_occ ⊆ oddCosets h := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hx, rfl⟩,
      (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hx).2⟩
  have hU_card : U_occ.card ≤ 2 := (Finset.card_le_card hU_sub).trans hcard_cosets
  have hU_sum := riesz_odd_sub_even_le_occupied_oddCosets hv_pos hv_inj hδ0 (hU_card.trans (by omega))
  dsimp only at hU_sum
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt, supp]; congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, suppVec]
    rcases (mem_ternaryBox.mp hbox) i with hi | hi | hi <;> rw [hi] <;> decide
  have hU_wt3 : ∀ u ∈ U_occ, 3 ≤ wt u := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [hwt_eq_l1 x hx]
    have ho := (Finset.mem_filter.mp hx).2
    have hne : x ≠ 0 := by rintro rfl; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx).1 hne
  have hsum_le : ∑ u ∈ U_occ, 2 * wfn (wt u) ≤ (1 / 2 : ℝ) * δ + 3 / 2 := by
    calc ∑ u ∈ U_occ, 2 * wfn (wt u)
        ≤ ∑ _u ∈ U_occ, 2 * wfn 3 := Finset.sum_le_sum fun u hu => by
          have := riesz_weight_anti hδ0 (le_refl 3) (hU_wt3 u hu); dsimp only [wfn] at this ⊢; linarith
      _ = (U_occ.card : ℝ) * (2 * wfn 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * wfn 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hU_card) (by dsimp only [wfn]; positivity)
      _ = (1 / 2 : ℝ) * δ + 3 / 2 := by dsimp only [wfn]; norm_num; ring
  have hriesz' : δ < (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) := hriesz
  linarith

/-- **Unconditional Elimination of Rank `R = 3` (`no_greedy_odd_rank_three`):**
Works for ALL `a ≥ 3` and ALL `δ ≥ 14 / 3` (hence ALL `n ≥ 15`, i.e., `k = 16..21` and beyond,
fixing the failure of `checkCapRowRange n 3 dNum dDen (fun _ _ => 0)` at `n = 15..20`!).
Handles `[3, 3, 3]` via `riesz_T3_bound` (`(5/8) δ + 7/4 ≤ δ`), `[3, 3, 5]` via
`riesz_335_V3_bound` (`(37/64) δ + 125/64 ≤ δ` / `(1/2) δ + 7/4 ≤ δ`), and all remaining triples
(`w₁ ≥ 5` or `w₂ ≥ 7`) via `riesz_odd_sub_even_le_occupied_oddCosets` (`≤ max((17/32) δ + 55/32, (7/16) δ + 27/16)`). -/
theorem no_greedy_odd_rank_three {a : ℕ} (ha3 : 3 ≤ a)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ_ge : (14 : ℝ) / 3 ≤ δ)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin 3 → Fin a → ℤ}
    (hh_O : ∀ k : Fin 3, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k : Fin 3 => vecQ (h k)))
    (hh_mono : ∀ k₁ k₂ : Fin 3, k₁ ≤ k₂ → l1Weight (h k₁) ≤ l1Weight (h k₂))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 3) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x) :
    False := by
  classical
  have hδ0 : 0 ≤ δ := by linarith
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  have hh_rels : ∀ k : Fin 3, h k ∈ ternaryRels v := fun k => (Finset.mem_filter.mp (hh_O k)).1
  have hh_odd : ∀ k : Fin 3, Odd (l1Weight (h k)) := fun k => (Finset.mem_filter.mp (hh_O k)).2
  have hh_wt3 : ∀ k : Fin 3, 3 ≤ l1Weight (h k) := fun k => by
    have hne : h k ≠ 0 := by rintro h0; have := hh_odd k; rw [h0, l1Weight_zero] at this; exact Nat.not_odd_zero this
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (hh_rels k) hne
  have h01 : l1Weight (h 0) ≤ l1Weight (h 1) := hh_mono 0 1 (by decide)
  have h12 : l1Weight (h 1) ≤ l1Weight (h 2) := hh_mono 1 2 (by decide)
  let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h k))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := T3.filter fun x => Odd (l1Weight x)
  let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  have hO_eq_O3 : O = O3 := by
    ext x; simp only [O, O3, T3, Finset.mem_filter]
    exact ⟨fun ⟨hr, ho⟩ => ⟨⟨hr, hh_span x (Finset.mem_filter.mpr ⟨hr, ho⟩)⟩, ho⟩, fun ⟨⟨hr, _⟩, ho⟩ => ⟨hr, ho⟩⟩
  have hE3_sub_E : E3 ⊆ E := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨ht, hne, hev⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hne, hev⟩
  by_cases hw2_3 : l1Weight (h 2) = 3
  · -- Case 1: weights `[3, 3, 3]` → `riesz_T3_bound` gives `(5/8) δ + 7/4 ≤ δ`!
    have hwt_all : ∀ k : Fin 3, l1Weight (h k) = 3 := fun k => by
      have hw0 := hh_wt3 0; have hw1 := hh_wt3 1; have hw2 := hh_wt3 2
      fin_cases k
      · change l1Weight (h 0) = 3; omega
      · change l1Weight (h 1) = 3; omega
      · change l1Weight (h 2) = 3; omega
    have hT3 := (riesz_T3_bound ha3 hv_pos hv_inj hh_rels hwt_all hh_li hδ0).1
    have hE_ge : ∑ x ∈ E3, wfn (l1Weight x) ≤ ∑ x ∈ E, wfn (l1Weight x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE3_sub_E fun _ _ _ => hwfn_nn _
    have hriesz' : δ < (∑ x ∈ O3, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) := by
      rw [← hO_eq_O3]; exact hriesz
    linarith
  · have hw2_ge5 : 5 ≤ l1Weight (h 2) := by
      rcases hh_odd 2 with ⟨m, hm⟩; have := hh_wt3 2; omega
    by_cases h335 : l1Weight (h 1) = 3 ∧ l1Weight (h 2) = 5
    · -- Case 2: weights `[3, 3, 5]` → `riesz_335_V3_bound`!
      have hwt_335 : l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3 ∧ l1Weight (h 2) = 5 := by
        have := hh_wt3 0; omega
      have hgreedy2 : ∀ x ∈ O,
          vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin 2 => vecQ (h ⟨k.1, by omega⟩)) →
          5 ≤ l1Weight x := fun x hx hnot => hwt_335.2.2 ▸ hh_greedy 2 x hx hnot
      have h335b := riesz_335_V3_bound ha3 hv_pos hv_inj hh_rels hwt_335 hh_li hgreedy2 hδ0
      dsimp only at h335b
      let E3_4 := T3.filter fun x => x ≠ 0 ∧ l1Weight x = 4
      have hriesz' : δ < (∑ x ∈ O3, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) := by
        rw [← hO_eq_O3]; exact hriesz
      by_cases hE4 : E3_4 = ∅
      · have hO_le := h335b.1 hE4
        have hE_nn : 0 ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_nonneg fun _ _ => hwfn_nn _
        linarith
      · obtain ⟨hO_le, hE4_card⟩ := h335b.2 hE4
        have hE4_sub_E : E3_4 ⊆ E := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨ht, hne, h4⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hne, h4 ▸ even_iff_two_dvd.mpr ⟨2, rfl⟩⟩
        have hE_ge : (2 : ℝ) * wfn 4 ≤ ∑ x ∈ E, wfn (l1Weight x) := by
          have hsum4 : ∑ x ∈ E3_4, wfn (l1Weight x) = (E3_4.card : ℝ) * wfn 4 := by
            rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2.2]),
              Finset.sum_const, nsmul_eq_mul]
          calc (2 : ℝ) * wfn 4
              ≤ (E3_4.card : ℝ) * wfn 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hE4_card) (hwfn_nn 4)
            _ = ∑ x ∈ E3_4, wfn (l1Weight x) := hsum4.symm
            _ ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hE4_sub_E fun _ _ _ => hwfn_nn _
        have hw4 : (2 : ℝ) * wfn 4 = (1 / 8 : ℝ) * δ + 1 / 2 := by dsimp only [wfn]; norm_num; ring
        linarith
    · -- Case 3: `5 ≤ l1Weight (h 1)` OR `7 ≤ l1Weight (h 2)` → occupied odd-coset layer bound!
      have hcase3 : 5 ≤ l1Weight (h 1) ∨ 7 ≤ l1Weight (h 2) := by
        by_cases h1_3 : l1Weight (h 1) = 3
        · right
          have hne5 : l1Weight (h 2) ≠ 5 := fun h5 => h335 ⟨h1_3, h5⟩
          rcases hh_odd 2 with ⟨m, hm⟩; omega
        · left; rcases hh_odd 1 with ⟨m, hm⟩; have := hh_wt3 1; omega
      let wt : (Fin a → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin a => u i ≠ 0).card
      let U_occ := O.image suppVec
      have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
        rw [← supp_card_eq_l1Weight hbox]
        dsimp only [wt, supp]; congr 1; ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, suppVec]
        rcases (mem_ternaryBox.mp hbox) i with hi | hi | hi <;> rw [hi] <;> decide
      let Lsub : ∀ k (hk : k ≤ 3), Finset (Fin a → ZMod 2) := fun k hk =>
        oddCosets (fun i : Fin k => h ⟨i.1, by omega⟩)
      have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hk3 : k ≤ 3), (Lsub k hk3).card = 2 ^ (k - 1) := fun k hk1 hk3 => by
        let hk_fn : Fin k → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
        have hli_k : LinearIndependent ℚ (fun i : Fin k => vecQ (hk_fn i)) :=
          hh_li.comp (fun i : Fin k => (⟨i.1, by omega⟩ : Fin 3))
            (fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1
        exact card_oddCosets_eq hk1 (by omega) hli_k (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
          ((mod2Parity_eq_one_iff_odd h0_box).mpr (hh_odd 0))
      have hLsub_mono : ∀ {k₁ k₂} (hk₁ : k₁ ≤ 3) (hk₂ : k₂ ≤ 3), k₁ ≤ k₂ → Lsub k₁ hk₁ ⊆ Lsub k₂ hk₂ := by
        intro k₁ k₂ hk₁ hk₂ hle u hu
        dsimp only [Lsub] at hu ⊢
        rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
        rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
        refine ⟨⟨z, ?_, rfl⟩, hp⟩
        refine Submodule.span_mono ?_ hz
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
      have hU_sub : U_occ ⊆ Lsub 3 le_rfl := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hx, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hx).2⟩
      have hU_card : U_occ.card ≤ 4 :=
        (Finset.card_le_card hU_sub).trans (by rw [hLsub_card 3 (by omega) le_rfl]; norm_num)
      have hU_sum := riesz_odd_sub_even_le_occupied_oddCosets hv_pos hv_inj hδ0 hU_card
      dsimp only at hU_sum
      let U0 := U_occ ∩ Lsub 1 (by omega)
      let U1 := U_occ ∩ (Lsub 2 (by omega) \ Lsub 1 (by omega))
      let U2 := U_occ ∩ (Lsub 3 le_rfl \ Lsub 2 (by omega))
      have hU_split : U_occ = U0 ∪ U1 ∪ U2 := by
        ext u; simp only [U0, U1, U2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hu
          have hu3 := hU_sub hu
          by_cases h1 : u ∈ Lsub 1 (by omega)
          · exact Or.inl (Or.inl ⟨hu, h1⟩)
          · by_cases h2 : u ∈ Lsub 2 (by omega)
            · exact Or.inl (Or.inr ⟨hu, h2, h1⟩)
            · exact Or.inr ⟨hu, hu3, h2⟩
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
      have hd01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun u h0 h1 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h0).2
      have hd012 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_left.mpr fun u h01 h2 => by
        have hnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · exact hnot2 (hLsub_mono (by omega) (by omega) (by omega) (Finset.mem_inter.mp h0).2)
        · exact hnot2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
      have hc0 : U0.card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans
        (by rw [hLsub_card 1 (by omega) (by omega)]; norm_num)
      have hc1 : U1.card ≤ 1 := by
        have hc := Finset.card_le_card (Finset.inter_subset_right : U1 ⊆ Lsub 2 (by omega) \ Lsub 1 (by omega))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono (by omega) (by omega) (by omega)),
          hLsub_card 2 (by omega) (by omega), hLsub_card 1 (by omega) (by omega)] at hc
        norm_num at hc; exact hc
      have hc2 : U2.card ≤ 2 := by
        have hc := Finset.card_le_card (Finset.inter_subset_right : U2 ⊆ Lsub 3 le_rfl \ Lsub 2 (by omega))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono (by omega) le_rfl (by omega)),
          hLsub_card 3 (by omega) le_rfl, hLsub_card 2 (by omega) (by omega)] at hc
        norm_num at hc; exact hc
      have hwt_layer : ∀ (j : Fin 3) (u : Fin a → ZMod 2), u ∈ U_occ →
          (j.1 = 0 ∨ u ∉ Lsub j.1 (by omega)) → l1Weight (h j) ≤ wt u := by
        intro j u hu hnot
        rcases Finset.mem_image.mp hu with ⟨x, hxO, rfl⟩
        rw [hwt_eq_l1 x hxO]
        refine hh_greedy j x hxO ?_
        intro hspan
        rcases hnot with hj0 | hnotL
        · have hemp : (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) = ∅ :=
            Set.eq_empty_of_forall_notMem fun y hy => by
              rcases hy with ⟨k, _⟩; exact absurd k.2 (by omega)
          rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hspan
          have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun hspan i)
          have ho := (Finset.mem_filter.mp hxO).2; rw [hx0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
        · apply hnotL
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
          exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hspan, rfl⟩,
            (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      have hS0 : ∑ u ∈ U0, 2 * wfn (wt u) ≤ 2 * wfn (l1Weight (h 0)) := by
        calc ∑ u ∈ U0, 2 * wfn (wt u)
            ≤ ∑ _u ∈ U0, 2 * wfn (l1Weight (h 0)) := Finset.sum_le_sum fun u hu => by
              have := riesz_weight_anti hδ0 (hh_wt3 0)
                (hwt_layer 0 u (Finset.mem_inter.mp hu).1 (Or.inl rfl))
              dsimp only [wfn] at this ⊢; linarith
          _ = (U0.card : ℝ) * (2 * wfn (l1Weight (h 0))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (2 * wfn (l1Weight (h 0))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc0) (by linarith [hwfn_nn (l1Weight (h 0))])
          _ = 2 * wfn (l1Weight (h 0)) := one_mul _
      have hS1 : ∑ u ∈ U1, 2 * wfn (wt u) ≤ 2 * wfn (l1Weight (h 1)) := by
        calc ∑ u ∈ U1, 2 * wfn (wt u)
            ≤ ∑ _u ∈ U1, 2 * wfn (l1Weight (h 1)) := Finset.sum_le_sum fun u hu => by
              have := riesz_weight_anti hδ0 (hh_wt3 1)
                (hwt_layer 1 u (Finset.mem_inter.mp hu).1 (Or.inr (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2))
              dsimp only [wfn] at this ⊢; linarith
          _ = (U1.card : ℝ) * (2 * wfn (l1Weight (h 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (2 * wfn (l1Weight (h 1))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (by linarith [hwfn_nn (l1Weight (h 1))])
          _ = 2 * wfn (l1Weight (h 1)) := one_mul _
      have hS2 : ∑ u ∈ U2, 2 * wfn (wt u) ≤ 4 * wfn (l1Weight (h 2)) := by
        calc ∑ u ∈ U2, 2 * wfn (wt u)
            ≤ ∑ _u ∈ U2, 2 * wfn (l1Weight (h 2)) := Finset.sum_le_sum fun u hu => by
              have := riesz_weight_anti hδ0 (hh_wt3 2)
                (hwt_layer 2 u (Finset.mem_inter.mp hu).1 (Or.inr (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2))
              dsimp only [wfn] at this ⊢; linarith
          _ = (U2.card : ℝ) * (2 * wfn (l1Weight (h 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (2 * wfn (l1Weight (h 2))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (by linarith [hwfn_nn (l1Weight (h 2))])
          _ = 4 * wfn (l1Weight (h 2)) := by ring
      have htot : ∑ u ∈ U_occ, 2 * wfn (wt u) ≤
          2 * wfn (l1Weight (h 0)) + 2 * wfn (l1Weight (h 1)) + 4 * wfn (l1Weight (h 2)) := by
        rw [hU_split, Finset.sum_union hd012, Finset.sum_union hd01]; linarith
      have hw0_le : wfn (l1Weight (h 0)) ≤ wfn 3 := riesz_weight_anti hδ0 (le_refl 3) (hh_wt3 0)
      have hriesz' : δ < (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) := hriesz
      rcases hcase3 with hw1_5 | hw2_7
      · have hw1_le : wfn (l1Weight (h 1)) ≤ wfn 5 := riesz_weight_anti hδ0 (by omega) hw1_5
        have hw2_le : wfn (l1Weight (h 2)) ≤ wfn 5 := riesz_weight_anti hδ0 (by omega) hw2_ge5
        have hval : 2 * wfn 3 + 2 * wfn 5 + 4 * wfn 5 = (7 / 16 : ℝ) * δ + 27 / 16 := by
          dsimp only [wfn]; norm_num; ring
        linarith
      · have hw1_le : wfn (l1Weight (h 1)) ≤ wfn 3 := riesz_weight_anti hδ0 (le_refl 3) (hh_wt3 1)
        have hw2_le : wfn (l1Weight (h 2)) ≤ wfn 7 := riesz_weight_anti hδ0 (by omega) hw2_7
        have hval : 2 * wfn 3 + 2 * wfn 3 + 4 * wfn 7 = (17 / 32 : ℝ) * δ + 55 / 32 := by
          dsimp only [wfn]; norm_num; ring
        linarith

/-- Largest odd integer `≤ n` (`n` if `n` is odd, `n - 1` if `n` is even). -/
def maxOddLe (n : ℕ) : ℕ :=
  if n % 2 = 1 then n else n - 1

/-- **General-`n` Profile-Level Relation-Rank Partition (`exists_dual_basis_of_profile_partition`):**
Works for ANY `n ≥ 3` (including `k = 14..21` where `n = 13..20`!), plugging directly into
`RelationCaps.rankR_profile_det_le_of_check` / `RelationCapsLow.rankR_det_le_scCap13..16`.
For any counterexample `v : Fin n → ℕ` with `0 < rieszDelta n`:
- If `1 ≤ R < r_lo`, discharged by `hno_small`;
- If `r_lo ≤ R ≤ r_hi`, extracts a full-support `(R, a)` dual basis via `hcap` with `0 < D_cap R a`
  (automatically ruling out `0`-capped impossible profiles like `scCap14 3 12..14`), exact support
  set `S` (`S.card = a`, `∀ k s, s ∉ S → h k s = 0`), and `((Matrix.of h) * (Matrix.of h)ᵀ).det ≤ D_cap R a`;
- If `R > r_hi`, truncates to the first `r_hi` odd ternary basis vectors with sharp odd-weight
  Hadamard determinant bound `≤ (maxOddLe n) ^ r_hi ≤ D_overflow`! -/
theorem exists_dual_basis_of_profile_partition {n r_lo r_hi : ℕ} (hn : 3 ≤ n)
    (hδ_pos : 0 < rieszDelta n)
    (D_cap : ℕ → ℕ → ℕ) (D_overflow : ℕ) (hD_over : (maxOddLe n) ^ r_hi ≤ D_overflow)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (hno_small : ∀ (R a : ℕ), 1 ≤ R → R < r_lo → R + 1 ≤ a → a ≤ n →
      ∀ (v_sub : Fin a → ℕ), (∀ i, 0 < v_sub i) → Function.Injective v_sub →
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) →
      ∀ (h_sub : Fin R → Fin a → ℤ),
      (∀ k : Fin R, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h_sub k)) →
      (∀ k₁ k₂ : Fin R, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) →
      (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_sub k))) →
      (∀ (j : Fin R) (x : Fin a → ℤ),
        x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
        l1Weight (h_sub j) ≤ l1Weight x) →
      (∀ i : Fin a, ∃ k : Fin R, h_sub k i ≠ 0) → False)
    (hcap : ∀ (r a : ℕ), r_lo ≤ r → r ≤ r_hi → r + 1 ≤ a → a ≤ n →
      ∀ (v_sub : Fin a → ℕ), (∀ i, 0 < v_sub i) → Function.Injective v_sub →
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) →
      ∀ (h_sub : Fin r → Fin a → ℤ),
      (∀ k : Fin r, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h_sub k)) →
      (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) →
      (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h_sub k))) →
      (∀ (j : Fin r) (x : Fin a → ℤ),
        x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
        l1Weight (h_sub j) ≤ l1Weight x) →
      (∀ i : Fin a, ∃ k : Fin r, h_sub k i ≠ 0) →
      ∃ b : Fin r → Fin a → ℤ,
        LinearIndependent ℝ (fun k => vecR (b k)) ∧
        (∀ k : Fin r, ∑ i : Fin a, b k i * (v_sub i : ℤ) = 0) ∧
        (gramMat (fun k => vecR (b k))).det ≤ (D_cap r a : ℝ)) :
    (∃ (r a : ℕ) (S : Finset (Fin n)) (h : Fin r → Fin n → ℤ),
      r_lo ≤ r ∧ r ≤ r_hi ∧ r + 1 ≤ a ∧ a ≤ n ∧ S.card = a ∧ 0 < D_cap r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_cap r a : ℝ)) ∨
    (∃ (h : Fin r_hi → Fin n → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_overflow : ℝ)) := by
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  obtain ⟨R, S, h_sub, _, hRa, hR_pos, ha_le, hv_sub_pos, hv_sub_inj, hriesz_sub,
      hh_sub_O, hh_sub_li, hh_sub_mono, hh_sub_span, hh_sub_greedy, hh_sub_full⟩ :=
    exists_full_support_greedy_odd_basis (by omega) hv.1 hv_inj hv.2 hδ_pos.le
  have hR1 : 1 ≤ R := hR_pos hδ_pos
  have hR_lt_a : R + 1 ≤ S.card := hRa hR1
  by_cases hlt : R < r_lo
  · exact (hno_small R S.card hR1 hlt hR_lt_a ha_le _ hv_sub_pos hv_sub_inj hriesz_sub
      h_sub hh_sub_O hh_sub_li hh_sub_mono hh_sub_span hh_sub_greedy hh_sub_full).elim
  · by_cases hle : R ≤ r_hi
    · left
      obtain ⟨b, hb_li, hb_v, hb_det⟩ := hcap R S.card (by omega) hle hR_lt_a ha_le
        _ hv_sub_pos hv_sub_inj hriesz_sub h_sub hh_sub_O hh_sub_li hh_sub_mono
        hh_sub_span hh_sub_greedy hh_sub_full
      have hdet_pos : 0 < (gramMat (fun k => vecR (b k))).det :=
        gramMat_det_pos_of_linearIndependent hb_li
      have hD_pos : 0 < D_cap R S.card := by
        have hposR : (0 : ℝ) < (D_cap R S.card : ℝ) := lt_of_lt_of_le hdet_pos hb_det
        exact_mod_cast hposR
      have hext := extend_dual_basis_from_support S rfl v b hb_li hb_v
      exact ⟨R, S.card, S, fun k => extendFromSupport S rfl (b k),
        by omega, hle, hR_lt_a, ha_le, rfl, hD_pos, hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.2,
        hext.2.2.2.1.trans_le hb_det⟩
    · right
      let b_tr : Fin r_hi → Fin S.card → ℤ := fun k => h_sub ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin r_hi => vecQ (b_tr k)) :=
        hh_sub_li.comp (fun k : Fin r_hi => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin r_hi => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin r_hi, ∑ i : Fin S.card, b_tr k i * (v (S.orderEmbOfFin rfl i) : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_sub_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin r_hi => vecR (b_tr k))).det ≤ (D_overflow : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin r_hi => vecR (b_tr k))
        have hterm : ∀ k : Fin r_hi, normSq (vecR (b_tr k)) ≤ (maxOddLe n : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_sub_O ⟨k.1, by omega⟩)
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hkO.1).1
          rw [normSq_vecR_eq_l1Weight hbox]
          have hle_n : l1Weight (b_tr k) ≤ n := (l1Weight_le_n hbox).trans ha_le
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          have hle_odd : l1Weight (b_tr k) ≤ maxOddLe n := by
            unfold maxOddLe; split_ifs with hn_odd <;> omega
          exact_mod_cast hle_odd
        have hprod : ∏ k : Fin r_hi, normSq (vecR (b_tr k)) ≤ (((maxOddLe n) ^ r_hi : ℕ) : ℝ) := by
          calc ∏ k : Fin r_hi, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin r_hi, (maxOddLe n : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = (((maxOddLe n) ^ r_hi : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
        have hoverR : (((maxOddLe n) ^ r_hi : ℕ) : ℝ) ≤ (D_overflow : ℝ) := by exact_mod_cast hD_over
        exact hhad.trans (hprod.trans hoverR)
      have hext := extend_dual_basis_from_support S rfl v b_tr hb_liR hb_v
      exact ⟨fun k => extendFromSupport S rfl (b_tr k),
        hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.1.trans_le hdet_tr⟩

/-- **Zero-Boilerplate `r ≥ 3` Profile Partition (`exists_dual_basis_of_profile_partition_ge3`):**
For ANY `n ≥ 13` (`3 ≤ rieszDelta n`, e.g. `scCap13`, `scCap14`), discharges `R ∈ {1, 2}`
automatically via `no_greedy_odd_rank_le_two` (ZERO `hno_small` or `checkCapRowRange` needed!). -/
theorem exists_dual_basis_of_profile_partition_ge3 {n r_hi : ℕ} (hn : 3 ≤ n)
    (hδ3 : 3 ≤ rieszDelta n)
    (D_cap : ℕ → ℕ → ℕ) (D_overflow : ℕ) (hD_over : (maxOddLe n) ^ r_hi ≤ D_overflow)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (hcap : ∀ (r a : ℕ), 3 ≤ r → r ≤ r_hi → r + 1 ≤ a → a ≤ n →
      ∀ (v_sub : Fin a → ℕ), (∀ i, 0 < v_sub i) → Function.Injective v_sub →
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) →
      ∀ (h_sub : Fin r → Fin a → ℤ),
      (∀ k : Fin r, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h_sub k)) →
      (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) →
      (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h_sub k))) →
      (∀ (j : Fin r) (x : Fin a → ℤ),
        x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
        l1Weight (h_sub j) ≤ l1Weight x) →
      (∀ i : Fin a, ∃ k : Fin r, h_sub k i ≠ 0) →
      ∃ b : Fin r → Fin a → ℤ,
        LinearIndependent ℝ (fun k => vecR (b k)) ∧
        (∀ k : Fin r, ∑ i : Fin a, b k i * (v_sub i : ℤ) = 0) ∧
        (gramMat (fun k => vecR (b k))).det ≤ (D_cap r a : ℝ)) :
    (∃ (r a : ℕ) (S : Finset (Fin n)) (h : Fin r → Fin n → ℤ),
      3 ≤ r ∧ r ≤ r_hi ∧ r + 1 ≤ a ∧ a ≤ n ∧ S.card = a ∧ 0 < D_cap r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_cap r a : ℝ)) ∨
    (∃ (h : Fin r_hi → Fin n → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_overflow : ℝ)) :=
  exists_dual_basis_of_profile_partition hn (by linarith) D_cap D_overflow hD_over hprev hv
    (fun R a hR1 hR3 hRa _ _ hv_pos hv_inj hriesz _ hh_O hh_li _ hh_span _ _ =>
      no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv_pos hv_inj hδ3 hriesz hh_O hh_li hh_span)
    hcap

/-- **Zero-Boilerplate `r ≥ 4` Profile Partition (`exists_dual_basis_of_profile_partition_ge4`):**
For ANY `n ≥ 15` (`14 / 3 ≤ rieszDelta n`, covering ALL of `scCap15`, `scCap16`, `scCap17`,
`scCap18`, `scCap19`, `scCap20`, i.e., `k = 16..21`!), discharges `R ∈ {1, 2, 3}` automatically
via `no_greedy_odd_rank_le_two` + `no_greedy_odd_rank_three` (ZERO `hno_small` needed!). -/
theorem exists_dual_basis_of_profile_partition_ge4 {n r_hi : ℕ} (hn : 3 ≤ n)
    (hδ : (14 : ℝ) / 3 ≤ rieszDelta n)
    (D_cap : ℕ → ℕ → ℕ) (D_overflow : ℕ) (hD_over : (maxOddLe n) ^ r_hi ≤ D_overflow)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (hcap : ∀ (r a : ℕ), 4 ≤ r → r ≤ r_hi → r + 1 ≤ a → a ≤ n →
      ∀ (v_sub : Fin a → ℕ), (∀ i, 0 < v_sub i) → Function.Injective v_sub →
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) →
      ∀ (h_sub : Fin r → Fin a → ℤ),
      (∀ k : Fin r, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h_sub k)) →
      (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) →
      (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h_sub k))) →
      (∀ (j : Fin r) (x : Fin a → ℤ),
        x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
        l1Weight (h_sub j) ≤ l1Weight x) →
      (∀ i : Fin a, ∃ k : Fin r, h_sub k i ≠ 0) →
      ∃ b : Fin r → Fin a → ℤ,
        LinearIndependent ℝ (fun k => vecR (b k)) ∧
        (∀ k : Fin r, ∑ i : Fin a, b k i * (v_sub i : ℤ) = 0) ∧
        (gramMat (fun k => vecR (b k))).det ≤ (D_cap r a : ℝ)) :
    (∃ (r a : ℕ) (S : Finset (Fin n)) (h : Fin r → Fin n → ℤ),
      4 ≤ r ∧ r ≤ r_hi ∧ r + 1 ≤ a ∧ a ≤ n ∧ S.card = a ∧ 0 < D_cap r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_cap r a : ℝ)) ∨
    (∃ (h : Fin r_hi → Fin n → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (D_overflow : ℝ)) :=
  exists_dual_basis_of_profile_partition hn (by linarith) D_cap D_overflow hD_over hprev hv
    (fun R a hR1 hR4 hRa _ _ hv_pos hv_inj hriesz _ hh_O hh_li hh_mono hh_span hh_greedy _ => by
      by_cases hR3 : R = 3
      · subst hR3
        exact no_greedy_odd_rank_three (by omega) hv_pos hv_inj hδ hriesz hh_O hh_li hh_mono hh_span hh_greedy
      · exact no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv_pos hv_inj (by linarith) hriesz hh_O hh_li hh_span)
    hcap

/-! ### §8.3  `W_lo`-Aware `r ≥ 1` `SectionBoundHolds` & `WIntervalChainRat` Bridges -/

private theorem fin_prod_split2_local {a b n : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  subst hab
  simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.prod_univ_add f

/-- **`W_lo`-Aware Schur-Shape `SectionBoundHolds` Bridge (`sectionBoundHolds_of_dual_lattice_schurW`):**
Matches `SchurShapeW.schur_W_jensen_cert` and `SchurShapeWCerts*` theorems verbatim (taking a
`W_lo`-conditioned Schur-shape lower bound `(W_lo : ℝ) ≤ totalW u' → ...`). -/
theorem sectionBoundHolds_of_dual_lattice_schurW {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (hi : i.val + 1 < m),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo X : ℚ} {H_schur D_cell twoR_sq : ℝ}
    (hW_lo : (W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_schur) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_schur ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_schurW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
      (W_lo : ℝ) ≤ totalW u' →
      H_schur * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ i : Fin n, u' i ^ 2) * ∏ j : Fin m, Staged.speedWeight (u' ⟨r + 1 + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    Staged.SectionBoundHolds v r m X tSum := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := fun i j hij => by
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    have h1 := hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa using h1
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => Staged.speedWeight (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => Staged.speedWeight (u i)
  have hq_eq : ∀ i, q_orig (σ i) = q i := fun _ => rfl
  have hu0 : u i0 = 1 := by dsimp [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => by
    have h1 := hq_pos (σ.symm k); rw [← hq_eq (σ.symm k), Equiv.apply_symm_apply] at h1; exact h1
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => by
    dsimp [q]; unfold Staged.speedWeight; have := hu_anti hij
    nlinarith [(hu_bounds i).1, (hu_bounds i).2, (hu_bounds j).1, (hu_bounds j).2]
  have hW_u : (W_lo : ℝ) ≤ totalW u := by
    have hperm : totalW u = totalW u_orig := Equiv.sum_comp σ (fun k => u_orig k ^ 2 / Staged.speedWeight (u_orig k))
    rw [hperm]; exact hW_lo
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_li : LinearIndependent ℝ (fun a i => Hperm a i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    apply Fintype.linearIndependent_iff.mp hh_li g _ a
    funext j; have h1 := congrFun hg (σ.symm j)
    simpa [Hperm, Finset.sum_apply, Pi.smul_apply] using h1
  have hHperm_u : ∀ a : Fin r, ∑ i : Fin n, Hperm a i * u i = 0 := fun a => by
    have ho : ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hh_v a
    have hsum : ∑ i : Fin n, Hperm a i * u i = (∑ k : Fin n, (h a k : ℝ) * (v k : ℝ)) / M := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Equiv.sum_comp σ (fun k => (h a k : ℝ) * (v k : ℝ) * M⁻¹)]
      refine Finset.sum_congr rfl fun i _ => by dsimp [Hperm, u, u_orig]; ring
    rw [hsum, ho, zero_div]
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b; simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b = (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) :=
      fun i => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b = (h a k : ℝ) * q_orig k * (h b k : ℝ) :=
      fun k => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]; exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin (r + 1), q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r + 1 → (∏ j ∈ I, q j) ≤ Qmax := fun I hIcard => by
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin (r + 1), q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          have : emb ((I.orderIsoOfFin hIcard).symm x) = x.1 := by
            change ((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1 = x.1; simp
          rw [this])
    rw [hprod_I]; dsimp only [Qmax]; gcongr with a _
    · exact fun _ _ => (hq_pos _).le
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k (hk : k < r + 1), k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          have hlt := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k') : (⟨k', by omega⟩ : Fin (r + 1)) < ⟨k' + 1, hk⟩)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hSchur := LonelyRunner.det_gram_schur_bound hn Hperm hHperm_li u (fun i => (hu_bounds i).1)
    hHperm_u q hq_pos Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩ :=
    fin_prod_split2_local (a := r + 1) (b := m) (by omega) q
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos := wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l := Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  let S2 : ℝ := ∑ i : Fin n, u i ^ 2
  let E2 : ℝ := ∑ i : Fin n, u i ^ 2 / q i
  have hS2_pos : 0 < S2 := Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_bounds i).1) ⟨i0, Finset.mem_univ i0⟩
  have hE2_pos : 0 < E2 := Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu_bounds i).1) (hq_pos i)) ⟨i0, Finset.mem_univ i0⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hEQ_pos : 0 < E2 * Qmax := mul_pos hE2_pos hQmax_pos
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hE2_eq : E2 = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_schurW u hu0 hu_bounds hW_u
  have h1 : H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) * (E2 * Qmax) ≤
      S2 * (∏ k : Fin n, q_orig k) * E2 := by
    rw [← hu_perm_prod, ← hq_perm_prod, hq_prod_split]
    have hmul := mul_le_mul_of_nonneg_right hH_cert hEQ_pos.le
    calc H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) * (E2 * Qmax)
        ≤ (S2 * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩) * (E2 * Qmax) := hmul
      _ = S2 * (Qmax * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩) * E2 := by ring
  have hq_orig_prod_nn : 0 ≤ ∏ k : Fin n, q_orig k := Finset.prod_nonneg fun k _ => (hq_orig_pos k).le
  have h2 : S2 * (∏ k : Fin n, q_orig k) * E2 ≤
      (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := by
    have hS2_prod : S2 * (∏ k : Fin n, q_orig k) * E2 ≤
        (S2 * ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l)) *
          ((∏ k : Fin n, q_orig k) * E2) := by
      have hfac := mul_le_mul_of_nonneg_left htail (mul_nonneg hS2_pos.le (mul_nonneg hq_orig_prod_nn hE2_pos.le))
      linarith
    have hSchur' : (A_orig * Matrix.diagonal q_orig * A_origᵀ).det * S2 ≤ E2 * Qmax * D_cell := by
      rw [← hHperm_Qdet]
      have h3 := mul_le_mul_of_nonneg_left hdetH_le (mul_nonneg hE2_pos.le hQmax_pos.le)
      rw [← hHperm_det] at h3; exact hSchur.trans h3
    have hmul_rhs := mul_le_mul_of_nonneg_right hSchur' (mul_nonneg htail_pos.le (mul_nonneg hq_orig_prod_nn hE2_pos.le))
    calc S2 * (∏ k : Fin n, q_orig k) * E2
        ≤ (S2 * ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l)) *
            ((∏ k : Fin n, q_orig k) * E2) := hS2_prod
      _ = ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * S2) *
            ((∏ l : Fin r, t_tail l) * ((∏ k : Fin n, q_orig k) * E2)) := by ring
      _ ≤ (E2 * Qmax * D_cell) * ((∏ l : Fin r, t_tail l) * ((∏ k : Fin n, q_orig k) * E2)) := hmul_rhs
      _ = (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := by ring
  have hred : H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l) :=
    le_of_mul_le_mul_left (by linarith [h1, h2]) hEQ_pos
  have htwoR_nn : 0 ≤ twoR_sq := le_trans (div_nonneg (by positivity) hH_pos.le) htwoR_le
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn (mul_nonneg (mul_nonneg hq_orig_prod_nn hE2_pos.le) htail_pos.le)
  have hfinal : 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) := by
    rw [← hE2_eq]
    have hmul := mul_le_mul_of_nonneg_left hred (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_schur) * (H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by field_simp [hH_pos.ne']
    have hstep : 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (4 * (n : ℝ) ^ 2 / H_schur) * (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) := by
      linarith [hmul, hlhs]
    calc 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (4 * (n : ℝ) ^ 2 / H_schur) * (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) := hstep
      _ ≤ twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) :=
          mul_le_mul_of_nonneg_right htwoR_le hrhs_nn
      _ = twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l) := by ring
  exact sectionBoundHolds_of_projected_covol hn hmr v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos htwoR_nn hD_nn hX_le hfinal

/-- **`W_lo`-Aware Direct-W `SectionBoundHolds` Bridge (`sectionBoundHolds_of_projected_covol_directW_W`):**
Matches `SchurShapeW.direct_W_cert` and `SchurShapeWCerts*` theorems verbatim (taking a
`W_lo`-conditioned Direct-W shape lower bound `(W_lo : ℝ) ≤ totalW u' → ...`). -/
theorem sectionBoundHolds_of_projected_covol_directW_W {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (hi : i.val + 1 < m),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo X : ℚ} {H_directW D_cell twoR_sq : ℝ}
    (hW_lo : (W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_directW ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
      (W_lo : ℝ) ≤ totalW u' →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalW u' * ∏ j : Fin (n - r), Staged.speedWeight (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    Staged.SectionBoundHolds v r m X tSum := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := fun i j hij => by
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    have h1 := hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa using h1
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => Staged.speedWeight (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => Staged.speedWeight (u i)
  have hq_eq : ∀ i, q_orig (σ i) = q i := fun _ => rfl
  have hu0 : u i0 = 1 := by dsimp [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => by
    have h1 := hq_pos (σ.symm k); rw [← hq_eq (σ.symm k), Equiv.apply_symm_apply] at h1; exact h1
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => by
    dsimp [q]; unfold Staged.speedWeight; have := hu_anti hij
    nlinarith [(hu_bounds i).1, (hu_bounds i).2, (hu_bounds j).1, (hu_bounds j).2]
  have hW_u : (W_lo : ℝ) ≤ totalW u := by
    have hperm : totalW u = totalW u_orig := Equiv.sum_comp σ (fun k => u_orig k ^ 2 / Staged.speedWeight (u_orig k))
    rw [hperm]; exact hW_lo
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b; simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b = (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) :=
      fun i => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b = (h a k : ℝ) * q_orig k * (h b k : ℝ) :=
      fun k => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]; exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin r, q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax := fun I hIcard => by
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin r, q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          have : emb ((I.orderIsoOfFin hIcard).symm x) = x.1 := by
            change ((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1 = x.1; simp
          rw [this])
    rw [hprod_I]; dsimp only [Qmax]; gcongr with a _
    · exact fun _ _ => (hq_pos _).le
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k (hk : k < r), k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          have hlt := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k') : (⟨k', by omega⟩ : Fin r) < ⟨k' + 1, hk⟩)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB := FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    fin_prod_split2_local (a := r) (b := n - r) (by omega) q
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos := wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l := Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalW u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k :=
    Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hW_u
  have hq_tail_nn : 0 ≤ totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le)
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain : H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalW u * ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by
          rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have htwoR_nn : 0 ≤ twoR_sq := le_trans (div_nonneg (by positivity) hH_pos.le) htwoR_le
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le)
  have hbound : 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
      twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) * (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    calc 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (4 * (n : ℝ) ^ 2 / H_directW) *
            (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) := hmul
      _ ≤ twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) :=
          mul_le_mul_of_nonneg_right htwoR_le hrhs_nn
      _ = twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by ring
  exact sectionBoundHolds_of_projected_covol hn hmr v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos htwoR_nn hD_nn hX_le hbound

/-- **Rank-`r` (`r ≥ 1`) Schur-W `WIntervalChainRat` Contradiction (`wIntervalChainRat_schurW_contradiction`):**
Eliminates `hsec_of_flag` for any `r ≥ 1` cell using `exists_kz_flag_weighted_ortho_dual` +
`sectionBoundHolds_of_dual_lattice_schurW` + `wIntervalChainRat_contradiction`. -/
theorem wIntervalChainRat_schurW_contradiction {n m M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} {B_prior : Option ℚ}
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ} {H_schur : ℚ} (hH_pos : 0 < H_schur)
    (chain : WIntervalChainRat) (hmr : m + chain.r = n - 1)
    (hX_ge : 4 * (n : ℚ) ^ 2 * (chain.Dcell : ℚ) / H_schur ≤ chain.X)
    (h : Fin chain.r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin chain.r => fun s : Fin n => (h a s : ℝ)))
    (hh_vZ : ∀ a : Fin chain.r, ∑ s : Fin n, h a s * (v s : ℤ) = 0)
    (hDcell_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (chain.Dcell : ℝ))
    (hW_lo : (chain.W_lo : ℝ) ≤ totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hH_schurW : ∀ u' : Fin n → ℝ, u' ⟨0, by omega⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
      (chain.W_lo : ℝ) ≤ totalW u' →
      (H_schur : ℝ) * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ i : Fin n, u' i ^ 2) * ∏ j : Fin m, Staged.speedWeight (u' ⟨chain.r + 1 + j.1, by omega⟩))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior caps chain = true) :
    False := by
  have hh_vR : ∀ a : Fin chain.r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0 := fun a => by
    have hZ : ((∑ s : Fin n, h a s * (v s : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_vZ a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have hX_pos : (0 : ℝ) < (chain.X : ℝ) := by
    have hchk' := hchk
    unfold checkWIntervalChainRat checkStageRowRat at hchk'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
    exact_mod_cast hchk'.1.2.1.1
  have hH_posR : (0 : ℝ) < (H_schur : ℝ) := by exact_mod_cast hH_pos
  have hX_geR : 4 * (n : ℝ) ^ 2 / (H_schur : ℝ) * (chain.Dcell : ℝ) ≤ (chain.X : ℝ) := by
    have hq : ((4 * (n : ℚ) ^ 2 * (chain.Dcell : ℚ) / H_schur : ℚ) : ℝ) ≤ (chain.X : ℝ) := by
      exact_mod_cast hX_ge
    push_cast at hq
    linarith [show 4 * (n : ℝ) ^ 2 * (chain.Dcell : ℝ) / (H_schur : ℝ) =
      4 * (n : ℝ) ^ 2 / (H_schur : ℝ) * (chain.Dcell : ℝ) by ring]
  exact wIntervalChainRat_contradiction hn hprev v hv hprim k₀ hmax hD hQ hNQ hfacs hdvd
    htab hMn_bound hB_prior hB_tgt_le chain hmr h hh_li hh_vR hDcell_le hW_hi
    (fun z bStar hdet hh_z horth hgs ht_kz =>
      sectionBoundHolds_of_dual_lattice_schurW (by omega) hmr v hv.1 k₀ hmax z hdet bStar
        horth hgs ht_kz _ (fun _ => le_rfl) h hh_li hh_vZ hh_z hW_lo hX_pos hH_posR
        (Nat.cast_nonneg _) le_rfl hX_geR hH_schurW hDcell_le)
    hcaps hchk

/-- **Rank-`r` (`r ≥ 1`) Direct-W `WIntervalChainRat` Contradiction (`wIntervalChainRat_directW_contradiction`):**
Eliminates `hsec_of_flag` for any `r ≥ 1` Direct-W cell using `exists_kz_flag_weighted_ortho_dual` +
`sectionBoundHolds_of_projected_covol_directW_W` + `wIntervalChainRat_contradiction`. -/
theorem wIntervalChainRat_directW_contradiction {n m M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} {B_prior : Option ℚ}
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ} {H_directW : ℚ} (hH_pos : 0 < H_directW)
    (chain : WIntervalChainRat) (hmr : m + chain.r = n - 1)
    (hX_ge : 4 * (n : ℚ) ^ 2 * (chain.Dcell : ℚ) / H_directW ≤ chain.X)
    (h : Fin chain.r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin chain.r => fun s : Fin n => (h a s : ℝ)))
    (hh_vZ : ∀ a : Fin chain.r, ∑ s : Fin n, h a s * (v s : ℤ) = 0)
    (hDcell_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (chain.Dcell : ℝ))
    (hW_lo : (chain.W_lo : ℝ) ≤ totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, by omega⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
      (chain.W_lo : ℝ) ≤ totalW u' →
      (H_directW : ℝ) * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalW u' * ∏ j : Fin (n - chain.r), Staged.speedWeight (u' ⟨chain.r + j.1, by omega⟩))
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior caps chain = true) :
    False := by
  have hh_vR : ∀ a : Fin chain.r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0 := fun a => by
    have hZ : ((∑ s : Fin n, h a s * (v s : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_vZ a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have hX_pos : (0 : ℝ) < (chain.X : ℝ) := by
    have hchk' := hchk
    unfold checkWIntervalChainRat checkStageRowRat at hchk'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
    exact_mod_cast hchk'.1.2.1.1
  have hH_posR : (0 : ℝ) < (H_directW : ℝ) := by exact_mod_cast hH_pos
  have hX_geR : 4 * (n : ℝ) ^ 2 / (H_directW : ℝ) * (chain.Dcell : ℝ) ≤ (chain.X : ℝ) := by
    have hq : ((4 * (n : ℚ) ^ 2 * (chain.Dcell : ℚ) / H_directW : ℚ) : ℝ) ≤ (chain.X : ℝ) := by
      exact_mod_cast hX_ge
    push_cast at hq
    linarith [show 4 * (n : ℝ) ^ 2 * (chain.Dcell : ℝ) / (H_directW : ℝ) =
      4 * (n : ℝ) ^ 2 / (H_directW : ℝ) * (chain.Dcell : ℝ) by ring]
  exact wIntervalChainRat_contradiction hn hprev v hv hprim k₀ hmax hD hQ hNQ hfacs hdvd
    htab hMn_bound hB_prior hB_tgt_le chain hmr h hh_li hh_vR hDcell_le hW_hi
    (fun z bStar hdet hh_z horth hgs ht_kz =>
      sectionBoundHolds_of_projected_covol_directW_W (by omega) hmr v hv.1 k₀ hmax z hdet bStar
        horth hgs ht_kz _ (fun _ => le_rfl) h hh_li hh_vZ hh_z hW_lo hX_pos hH_posR
        (Nat.cast_nonneg _) le_rfl hX_geR hH_directW hDcell_le)
    hcaps hchk

/-! ### §8.4  Unified Multi-Rank Shape Certificates & `W`-Sliced Combinators -/

/-- Unified shape certificate for a single `(n, r, W_lo, X, Dcell)` cell: supports `r = 0` (`H₀`),
`r ≥ 1` Schur-W (`SchurShapeW.schur_W_jensen_cert` / `schur_amgm_cert`), and `r ≥ 1` Direct-W
(`SchurShapeW.direct_W_cert`). -/
inductive MultiRankShapeCert (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (W_lo X : ℚ) (Dcell : ℕ) : Prop where
  | r0 (hr0 : r = 0) (hDc : Dcell = 1) (H0 : ℚ) (hH0 : 0 < H0)
      (hX : 4 * (n : ℚ) ^ 2 / H0 ≤ X)
      (hshape : ∀ (v : Fin n → ℕ), IsCounterexample v → ∀ (k₀ : Fin n), (∀ k, v k ≤ v k₀) →
        (W_lo : ℝ) ≤ totalW (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
        let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
        let q : Fin n → ℝ := fun k => Staged.speedWeight (u k)
        (H0 : ℝ) * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
          (∑ k : Fin n, u k ^ 2 / q k) * (∏ k : Fin n, q k)) :
      MultiRankShapeCert n hn r W_lo X Dcell
  | schurW (hr_le : r ≤ n - 1) (H_schur : ℚ) (hH : 0 < H_schur)
      (hX : 4 * (n : ℚ) ^ 2 * (Dcell : ℚ) / H_schur ≤ X)
      (hshape : ∀ u' : Fin n → ℝ, u' ⟨0, by omega⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
        (W_lo : ℝ) ≤ totalW u' →
        (H_schur : ℝ) * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
          (∑ i : Fin n, u' i ^ 2) *
            ∏ j : Fin (n - 1 - r), Staged.speedWeight (u' ⟨r + 1 + j.1, by omega⟩)) :
      MultiRankShapeCert n hn r W_lo X Dcell
  | directW (hr_le : r ≤ n - 1) (H_directW : ℚ) (hH : 0 < H_directW)
      (hX : 4 * (n : ℚ) ^ 2 * (Dcell : ℚ) / H_directW ≤ X)
      (hshape : ∀ u' : Fin n → ℝ, u' ⟨0, by omega⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) →
        (W_lo : ℝ) ≤ totalW u' →
        (H_directW : ℝ) * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
          totalW u' * ∏ j : Fin (n - r), Staged.speedWeight (u' ⟨r + j.1, by omega⟩)) :
      MultiRankShapeCert n hn r W_lo X Dcell

/-- Dispatches ANY `MultiRankShapeCert` (`r = 0`, `r ≥ 1` Schur-W, or `r ≥ 1` Direct-W) directly
into `wIntervalChainRat_contradiction`. -/
theorem wIntervalChainRat_of_shapeCert_contradiction {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {tab : List ℕ} (htab : GcdShiftGen.checkDmaxTable n tab = true)
    {Mn : ℚ} (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {B_tgt : ℚ} {B_prior : Option ℚ}
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {caps : List ℚ} (chain : WIntervalChainRat)
    (h : Fin chain.r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin chain.r => fun s : Fin n => (h a s : ℝ)))
    (hh_vZ : ∀ a : Fin chain.r, ∑ s : Fin n, h a s * (v s : ℤ) = 0)
    (hDcell_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (chain.Dcell : ℝ))
    (hW_lo : (chain.W_lo : ℝ) ≤ totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalW (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (chain.W_hi : ℝ))
    (hcert : MultiRankShapeCert n hn chain.r chain.W_lo chain.X chain.Dcell)
    (hcaps : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ R : ℚ, 0 ≤ R → R ≤ caps.getD (j - 1) 0 →
      caps.getD (j - 1) 0 ≠ 0 → ∀ s < j, RppAllOKWRat 2 n j s R M chain.W_hi)
    (hchk : checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior caps chain = true) :
    False := by
  cases hcert with
  | r0 hr0 hDc H0 hH0 hX hshape =>
    exact wIntervalChainRat_r0_contradiction hn hprev v hv hprim k₀ hmax hD hQ hNQ hfacs hdvd
      htab hMn_bound hB_prior hB_tgt_le hH0 chain hr0 hX hDc hW_hi
      (hshape v hv k₀ hmax hW_lo) hcaps hchk
  | schurW hr_le H_schur hH hX hshape =>
    exact wIntervalChainRat_schurW_contradiction (m := n - 1 - chain.r) hn hprev v hv hprim k₀ hmax
      hD hQ hNQ hfacs hdvd htab hMn_bound hB_prior hB_tgt_le hH chain (by omega) hX h hh_li hh_vZ
      hDcell_le hW_lo hW_hi hshape hcaps hchk
  | directW hr_le H_directW hH hX hshape =>
    exact wIntervalChainRat_directW_contradiction (m := n - 1 - chain.r) hn hprev v hv hprim k₀ hmax
      hD hQ hNQ hfacs hdvd htab hMn_bound hB_prior hB_tgt_le hH chain (by omega) hX h hh_li hh_vZ
      hDcell_le hW_lo hW_hi hshape hcaps hchk

/-- **Unconditional `W`-Sliced Multi-Rank Log-Bound Extractor (`log_lt_of_w_sliced_multirank_chains_rat`):**
Proves `Real.log (speedProd v : ℝ) < (B_mid : ℝ)` unconditionally for ANY `n ≥ 2` across a
`W`-interval cover and a relation-rank cell partition (`r ≥ 0`, mixing `r = 0`, `r ≥ 1` Schur-W,
and `r ≥ 1` Direct-W cells), with ZERO `hcell₁`/`hcell₂`/`hcoloop` parameters!
Drives both prime-free multi-rank bounds and multi-phase `B_prior` bootstrapping for `k = 14..21`. -/
theorem log_lt_of_w_sliced_multirank_chains_rat {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    {tab : List ℕ} {Mn B_mid : ℚ} {B_prior : Option ℚ}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    (htab : GcdShiftGen.checkDmaxTable n tab = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    (hB_prior : ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    {I : Type*} (intervals : List I)
    (W_loOf W_hiOf : I → ℚ)
    (capsOf : I → List ℚ)
    (Cell : I → Type*)
    (chainOf : ∀ idx, Cell idx → WIntervalChainRat)
    (hcover : ∀ w : ℝ, (1 : ℝ) / 2 ≤ w → w ≤ (n : ℝ) / 2 →
      ∃ idx ∈ intervals, (W_loOf idx : ℝ) ≤ w ∧ w ≤ (W_hiOf idx : ℝ))
    (hW_match : ∀ idx ∈ intervals, ∀ c : Cell idx,
      (chainOf idx c).W_lo = W_loOf idx ∧ (chainOf idx c).W_hi = W_hiOf idx)
    (hdispatch : ∀ idx ∈ intervals,
      ∃ (c : Cell idx) (h : Fin (chainOf idx c).r → (Fin n → ℤ)),
        LinearIndependent ℝ (fun a s => (h a s : ℝ)) ∧
        (∀ a, ∑ s : Fin n, h a s * (v s : ℤ) = 0) ∧
        ((Matrix.of fun a s => (h a s : ℝ)) *
          (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ ((chainOf idx c).Dcell : ℝ))
    (hshape : ∀ idx ∈ intervals, ∀ c : Cell idx,
      MultiRankShapeCert n hn (chainOf idx c).r (chainOf idx c).W_lo (chainOf idx c).X (chainOf idx c).Dcell)
    (hcaps : ∀ idx ∈ intervals, ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      ∀ R : ℚ, 0 ≤ R → R ≤ (capsOf idx).getD (j - 1) 0 → (capsOf idx).getD (j - 1) 0 ≠ 0 →
      ∀ s < j, RppAllOKWRat 2 n j s R M (W_hiOf idx))
    (hchk : ∀ idx ∈ intervals, ∀ c : Cell idx,
      checkWIntervalChainRat n tab Mn N_Q facs B_mid B_prior (capsOf idx) (chainOf idx c) = true) :
    Real.log (speedProd v : ℝ) < (B_mid : ℝ) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hv_k0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hu : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hv_k0_pos,
     (div_le_one hv_k0_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
      div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu i).1 (hu i).2).le
    have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
      have huk0 : u k₀ = 1 := div_self hv_k0_pos.ne'
      rw [huk0]; unfold Staged.speedWeight; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hk0_eq]; exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
    · calc totalW u
          ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
            Finset.sum_le_sum fun i _ => Staged.sq_div_speedWeight_le_half (hu i).1.le (hu i).2
        _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨idx, hidx, hW_lo, hW_hi⟩ := hcover (totalW u) hW_bounds.1 hW_bounds.2
  obtain ⟨c, h, hh_li, hh_vZ, hDcell_le⟩ := hdispatch idx hidx
  rcases hW_match idx hidx c with ⟨hlo_eq, hhi_eq⟩
  exact wIntervalChainRat_of_shapeCert_contradiction hn hprev v hv
    ((WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim)
    k₀ (fun i => hk₀_max i (Finset.mem_univ i))
    hD hQ hNQ hfacs hdvd htab hMn_bound hB_prior hnot (chainOf idx c)
    h hh_li hh_vZ hDcell_le (hlo_eq.symm ▸ hW_lo) (hhi_eq.symm ▸ hW_hi)
    (hshape idx hidx c) (hhi_eq.symm ▸ hcaps idx hidx) (hchk idx hidx c)

/-- **Unconditional `W`-Sliced Multi-Rank `LonelyRunnerPosInt` Combinator
(`lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat`):**
Eliminates ALL external `hcell₁`/`hcell₂`/`hcoloop` parameters for ANY `n ≥ 2` and ANY multi-rank
(`r ≥ 0`) `W`-sliced cell partition (`k = 14..21` ready)! -/
theorem lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat {n M : ℕ} (hn : 2 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    {tab : List ℕ} {Mn B_tgt : ℚ} {B_prior : Option ℚ}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd_ce : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      D * N_Q ∣ speedProd v)
    (hlog_ge : (B_tgt : ℝ) ≤ Real.log ((D * N_Q : ℕ) : ℝ))
    (hB_prior : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ Bp, B_prior = some Bp → Real.log (speedProd v : ℝ) < (Bp : ℝ))
    (htab : GcdShiftGen.checkDmaxTable n tab = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (Staged.speedWeight x) ^ n ≤ (Mn : ℝ))
    {I : Type*} (intervals : List I)
    (W_loOf W_hiOf : I → ℚ)
    (capsOf : I → List ℚ)
    (Cell : I → Type*)
    (chainOf : ∀ idx, Cell idx → WIntervalChainRat)
    (hcover : ∀ w : ℝ, (1 : ℝ) / 2 ≤ w → w ≤ (n : ℝ) / 2 →
      ∃ idx ∈ intervals, (W_loOf idx : ℝ) ≤ w ∧ w ≤ (W_hiOf idx : ℝ))
    (hW_match : ∀ idx ∈ intervals, ∀ c : Cell idx,
      (chainOf idx c).W_lo = W_loOf idx ∧ (chainOf idx c).W_hi = W_hiOf idx)
    (hdispatch : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ idx ∈ intervals,
        ∃ (c : Cell idx) (h : Fin (chainOf idx c).r → (Fin n → ℤ)),
          LinearIndependent ℝ (fun a s => (h a s : ℝ)) ∧
          (∀ a, ∑ s : Fin n, h a s * (v s : ℤ) = 0) ∧
          ((Matrix.of fun a s => (h a s : ℝ)) *
            (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ ((chainOf idx c).Dcell : ℝ))
    (hshape : ∀ idx ∈ intervals, ∀ c : Cell idx,
      MultiRankShapeCert n hn (chainOf idx c).r (chainOf idx c).W_lo (chainOf idx c).X (chainOf idx c).Dcell)
    (hcaps : ∀ idx ∈ intervals, ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      ∀ R : ℚ, 0 ≤ R → R ≤ (capsOf idx).getD (j - 1) 0 → (capsOf idx).getD (j - 1) 0 ≠ 0 →
      ∀ s < j, RppAllOKWRat 2 n j s R M (W_hiOf idx))
    (hchk : ∀ idx ∈ intervals, ∀ c : Cell idx,
      checkWIntervalChainRat n tab Mn N_Q facs B_tgt B_prior (capsOf idx) (chainOf idx c) = true) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  have hdvd : D * N_Q ∣ speedProd v := hdvd_ce v hv hprim
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hDNQ_pos : 0 < D * N_Q := by
    refine Nat.mul_pos (by omega) ?_
    rw [← hNQ]; exact Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hB_tgt_le : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    hlog_ge.trans (Real.log_le_log (Nat.cast_pos.mpr hDNQ_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hsp_pos hdvd)))
  have hlt := log_lt_of_w_sliced_multirank_chains_rat hn hprev v hv hprim
    hD hQ hNQ hfacs hdvd htab hMn_bound (hB_prior v hv hprim)
    intervals W_loOf W_hiOf capsOf Cell chainOf hcover hW_match
    (hdispatch v hv hprim) hshape hcaps hchk
  linarith

end MultiRankDispatch

end LonelyRunner.FlagDispatch
