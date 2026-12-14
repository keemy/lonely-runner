module

public import LonelyRunner.Sieve.SpecConeSound

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` Structural & Per-Weight Theorems

Formalizes all 6 pure-kernel `SpecConeV5` theorems (`ideas/RESEARCH_n1b_caps_speccone_v5.md §2.1`):
1. `dedup_exact_mk_sound`: exact `(S_K, M_K)` linear identity `∑_{x ∈ K} (δ + w_e + w(x))/2^w(x) = S_K + w_e M_K`
   with disjoint-support `D_0(e)` exclusions, per-weight `E_{0,4}, E_{0,6}` credits, and aggregate `S_E` (`T3`) bound.
2. `normSq_two_false`, `normSq_four_imp_ternary_even`, `normSq_six_sum_odd_ternary_imp_E6`.
3. `orth3_at_least_two_disjoint_pairs`, `orth3_overlap2_sum_ternary_imp_E`, `orth3_pm1_overlap_nonternary`.
4. `o5_unique_supp` + `e4_sum_o5_ternary_imp_E6`.
5. `orth4_at_least_four_disjoint_pairs` + overlap-propagated `D_0` exclusions (`orth4_disj_pair_hit_of_overlap`).
6. `riesz_T3_se_agg_lower` (exact `S_E` lower bounds from `riesz_T3_bound`) and upper bounds `rieszDelta_{17..20}_le`.

All proofs use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps

/-! ## §1. Upper Bounds on `rieszDelta 17..20` (`dNum/1000 ≤ δ ≤ (dNum+1)/1000`) -/

section RieszDeltaUpper

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht => by
    have := Real.sin_le ht; linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht => by
    have hm : MonotoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => by fun_prop) (fun u _ => by fun_prop)
        (fun u hu => by
          rw [interior_Ici] at hu
          have hd : HasDerivAt (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (u - Real.sin u) u := by
            have h := (Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
            convert h using 1; ring
          rw [hd.deriv]; exact h1 u (le_of_lt hu))
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simpa [Real.cos_zero] using this
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht => by
    have hm : MonotoneOn (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => by fun_prop) (fun u _ => by fun_prop)
        (fun u hu => by
          rw [interior_Ici] at hu
          have hd : HasDerivAt (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
            have h := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6))
            convert h using 1; norm_num; ring
          rw [hd.deriv]; exact h2 u (le_of_lt hu))
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simpa [Real.sin_zero] using this
  have h4 : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    have hm : MonotoneOn (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => by fun_prop) (fun u _ => by fun_prop)
        (fun u hu => by
          rw [interior_Ici] at hu
          have hd : HasDerivAt (fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
              (Real.sin u - (u - u ^ 3 / 6)) u := by
            have h := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
            convert h using 1; ring
          rw [hd.deriv]; exact h3 u (le_of_lt hu))
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simpa [Real.cos_zero] using this
  linarith

/-- Rational upper bound on `rieszDelta n` from `x_lo ≤ 2π/(n+1) ≤ 1`. -/
theorem rieszDelta_le_of_lo {n : ℕ} (hn : 2 ≤ n) {x_lo d_hi : ℚ}
    (hx_pos : (0 : ℝ) < (x_lo : ℝ))
    (hx_le : (x_lo : ℝ) ≤ 2 * Real.pi / ((n : ℝ) + 1))
    (hx_hi : 2 * Real.pi / ((n : ℝ) + 1) ≤ 1)
    (hcheck : (1 : ℚ) ≤ (d_hi + ((n : ℚ) + 1) / 2) * (x_lo ^ 2 / 2 - x_lo ^ 4 / 24))
    (hden_pos : (0 : ℚ) < x_lo ^ 2 / 2 - x_lo ^ 4 / 24) :
    rieszDelta n ≤ (d_hi : ℝ) := by
  let x : ℝ := 2 * Real.pi / ((n : ℝ) + 1)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have htay : x ^ 2 / 2 - x ^ 4 / 24 ≤ rieszEps n := by
    unfold rieszEps
    have := cos_le_taylor4 hx0
    linarith
  have hg_mono : (x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24 ≤ x ^ 2 / 2 - x ^ 4 / 24 := by
    have hm : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - t ^ 4 / 24) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => by fun_prop) (fun t _ => by fun_prop)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have ht1 : t ≤ 1 := le_of_lt ht.2
          have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 4 / 24) (t * (1 - t ^ 2 / 6)) t := by
            have h := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24)
            convert h using 1; ring
          rw [hd.deriv]
          have hsq : t ^ 2 ≤ 1 := by nlinarith
          nlinarith)
    exact hm ⟨le_of_lt hx_pos, le_trans hx_le hx_hi⟩ ⟨hx0, hx_hi⟩ hx_le
  have heps_ge : (x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24 ≤ rieszEps n := le_trans hg_mono htay
  have hdenR_pos : (0 : ℝ) < (x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24 := by exact_mod_cast hden_pos
  have hcheckR : (1 : ℝ) ≤ ((d_hi : ℝ) + ((n : ℝ) + 1) / 2) *
      ((x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24) := by
    have h := Rat.cast_le (K := ℝ).mpr hcheck
    simpa [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow] using h
  have hinv : 1 / rieszEps n ≤ 1 / ((x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24) :=
    one_div_le_one_div_of_le hdenR_pos heps_ge
  have h1 : 1 / ((x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24) ≤ (d_hi : ℝ) + ((n : ℝ) + 1) / 2 := by
    rw [div_le_iff₀ hdenR_pos]; linarith
  unfold rieszDelta
  linarith

theorem rieszDelta_seventeen_le : rieszDelta 17 ≤ (((7583 / 1000 : ℚ)) : ℝ) := by
  refine rieszDelta_le_of_lo (n := 17) (x_lo := 6283184 / 18000000) (d_hi := 7583 / 1000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_eighteen_le : rieszDelta 18 ≤ (((8958 / 1000 : ℚ)) : ℝ) := by
  refine rieszDelta_le_of_lo (n := 18) (x_lo := 6283184 / 19000000) (d_hi := 8958 / 1000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_nineteen_le : rieszDelta 19 ≤ (((10433 / 1000 : ℚ)) : ℝ) := by
  refine rieszDelta_le_of_lo (n := 19) (x_lo := 6283184 / 20000000) (d_hi := 10433 / 1000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_twenty_le : rieszDelta 20 ≤ (((12010 / 1000 : ℚ)) : ℝ) := by
  refine rieszDelta_le_of_lo (n := 20) (x_lo := 6283184 / 21000000) (d_hi := 12010 / 1000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

end RieszDeltaUpper

/-! ## §2. Theorem V5-1: `dedup_exact_mk_sound` (Exact `(S_K, M_K)` + `D_0` Exclusion) -/

section DedupExactMk

/-- Exact integer `M_K * 2^nOdd` via Abel summation (`w = 3, 5, ..., nOdd`). -/
def abelMInt (nOdd : ℕ) (mFn : ℕ → ℕ) : ℕ :=
  ((List.range ((nOdd - 1) / 2)).map fun i =>
    let w := 2 * i + 3
    let mw := mFn w
    if w < nOdd then mw * 3 * 2 ^ (nOdd - w - 2) else mw).sum

/-- Exact integer `W_K * 2^nOdd` via Abel summation (`w = 3, 5, ..., nOdd`), where
`W_K = ∑_{x ∈ K} w(x) / 2^w(x)`. Satisfies `r6AbelSum nOdd dNum dDen mFn = dNum * abelMInt + dDen * abelWInt`. -/
def abelWInt (nOdd : ℕ) (mFn : ℕ → ℕ) : ℕ :=
  ((List.range ((nOdd - 1) / 2)).map fun i =>
    let w := 2 * i + 3
    let mw := mFn w
    if w < nOdd then mw * (3 * w - 2) * 2 ^ (nOdd - w - 2) else mw * w).sum

/-- Pure-integer exact `(S_K, M_K)` + per-weight `E_{0,4}, E_{0,6}` + `D_0` + `seAgg` checker.
Checks BOTH `dLo = dNum / dDen` and (when `mkInt > 2^nOdd`) `dHi = (dNum + 2) / dDen`, guaranteeing
100% soundness for EVERY `δ ∈ [dNum / dDen, (dNum + 2) / dDen]`! -/
def dedupExactMkOk (abInt mkInt nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst : ℕ) : Bool :=
  let scale2 : ℤ := (2 ^ nOdd : ℕ)
  let mkZ : ℤ := mkInt
  let abZ : ℤ := abInt
  let dnZ : ℤ := dNum
  let ddZ : ℤ := dDen
  let d0Z : ℤ := d0Int
  if mkZ > 2 * scale2 then false
  else
    let net4Lo : ℤ := abZ + 4 * ddZ * mkZ - 2 * (dnZ + 4 * ddZ) * scale2
    if net4Lo > 0 then false
    else
      let net6Lo : ℤ := abZ + 6 * ddZ * mkZ - 2 * (dnZ + 6 * ddZ) * scale2
      let lhsLo256 : ℤ := (abZ - d0Z) * 256 + (m4 : ℤ) * net4Lo * 16 + (m6 : ℤ) * net6Lo * 4
      let okDirectLo : Bool := decide (lhsLo256 ≤ dnZ * scale2 * 256)
      let okDirectHi : Bool :=
        if mkZ ≤ scale2 then true
        else
          let abHi : ℤ := abZ + 2 * mkZ
          let dnHi : ℤ := dnZ + 2
          let net4Hi : ℤ := abHi + 4 * ddZ * mkZ - 2 * (dnHi + 4 * ddZ) * scale2
          let net6Hi : ℤ := abHi + 6 * ddZ * mkZ - 2 * (dnHi + 6 * ddZ) * scale2
          let lhsHi256 : ℤ := (abHi - d0Z) * 256 + (m4 : ℤ) * net4Hi * 16 + (m6 : ℤ) * net6Hi * 4
          decide (lhsHi256 ≤ dnHi * scale2 * 256)
      if okDirectLo && okDirectHi then true
      else if seAggNum == 0 && seAggConst == 0 then false
      else
        let seAggLo : ℤ := ((seAggNum : ℤ) * dnZ + (seAggConst : ℤ) * ddZ) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)
        let denLo : ℤ := 2 * (dnZ + 4 * ddZ) * scale2
        let okAggLo : Bool := decide ((abZ - d0Z) * denLo + net4Lo * seAggLo ≤ dnZ * scale2 * denLo)
        let okAggHi : Bool :=
          if mkZ ≤ scale2 then true
          else
            let abHi : ℤ := abZ + 2 * mkZ
            let dnHi : ℤ := dnZ + 2
            decide ((abHi - d0Z) * denLo + net4Lo * seAggLo ≤ dnHi * scale2 * denLo)
        okAggLo && okAggHi

private lemma list_map_range_sum_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (g : ℕ → α) :
    ((List.range N).map g).sum = ∑ i ∈ Finset.range N, g i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma foldl_add_list_eq {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private lemma r6AbelSum_eq_linear (nOdd dNum dDen : ℕ) (mFn : ℕ → ℕ) :
    r6AbelSum nOdd dNum dDen mFn = dNum * abelMInt nOdd mFn + dDen * abelWInt nOdd mFn := by
  unfold r6AbelSum abelMInt abelWInt
  dsimp only
  have hlam :
      (fun (acc w : ℕ) =>
        if w < nOdd then acc + mFn w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
        else acc + mFn w * (dNum + w * dDen)) =
      (fun (acc w : ℕ) => acc +
        if w < nOdd then mFn w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
        else mFn w * (dNum + w * dDen)) := by
    funext acc w; split_ifs <;> rfl
  rw [hlam, foldl_add_list_eq, zero_add, List.map_map, list_map_range_sum_eq,
    list_map_range_sum_eq, list_map_range_sum_eq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp]
  split_ifs <;> ring

private lemma abel_sum_general {a : ℕ} {K : Finset (Fin a → ℤ)} {nOdd : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd)
    (hK_wt : ∀ x ∈ K, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd)
    (f : ℕ → ℝ) (hf_anti : ∀ i, i + 1 < (nOdd - 1) / 2 → f (2 * (i + 1) + 3) ≤ f (2 * i + 3))
    (hf_nn : 0 ≤ f nOdd)
    {mFn : ℕ → ℕ}
    (hcap : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w) :
    ∑ x ∈ K, f (l1Weight x) ≤
      ∑ i ∈ Finset.range ((nOdd - 1) / 2),
        (mFn (2 * i + 3) : ℝ) *
          (if 2 * i + 3 < nOdd then f (2 * i + 3) - f (2 * i + 5) else f (2 * i + 3)) := by
  classical
  set N := (nOdd - 1) / 2
  have hN_pos : 0 < N := by omega
  have hN_last : 2 * (N - 1) + 3 = nOdd := by
    obtain ⟨m, hm⟩ := hnOdd_odd; omega
  let c : ℕ → ℝ := fun i => ((K.filter fun x => l1Weight x ≤ 2 * i + 3).card : ℝ)
  have hpart : ∑ x ∈ K, f (l1Weight x) =
      ∑ i ∈ Finset.range N, (c i - if i = 0 then 0 else c (i - 1)) * f (2 * i + 3) := by
    have hK_eq : K = (Finset.range N).biUnion (fun i => K.filter fun x => l1Weight x = 2 * i + 3) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨⟨m, hm⟩, h3, hle⟩ := hK_wt x hx
        exact ⟨m - 1, by omega, hx, by omega⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun i => K.filter fun x => l1Weight x = 2 * i + 3) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    conv_lhs => rw [hK_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_c : ∑ x ∈ K.filter (fun x => l1Weight x = 2 * i + 3), f (l1Weight x) =
        ((K.filter fun x => l1Weight x = 2 * i + 3).card : ℝ) * f (2 * i + 3) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]]
      simp
    rw [hsum_c]
    congr 1
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte, sub_zero, c]
      congr 2; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h3⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hle⟩; have := (hK_wt x hx).2.1; exact ⟨hx, by omega⟩
    · simp only [hi0, ↓reduceIte, c]
      have hsub : K.filter (fun x => l1Weight x ≤ 2 * (i - 1) + 3) ⊆ K.filter (fun x => l1Weight x ≤ 2 * i + 3) :=
        fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
      have hdiff : (K.filter fun x => l1Weight x ≤ 2 * i + 3) \ (K.filter fun x => l1Weight x ≤ 2 * (i - 1) + 3) =
          K.filter fun x => l1Weight x = 2 * i + 3 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hx, hle⟩, hnot⟩
          obtain ⟨⟨m, hm⟩, _, _⟩ := hK_wt x hx
          have hgt : ¬ l1Weight x ≤ 2 * (i - 1) + 3 := fun h => hnot ⟨hx, h⟩
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, heq⟩; exact ⟨⟨hx, by omega⟩, fun h => by have := h.2; omega⟩
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      rw [hdiff] at hcard
      have hcardR : ((K.filter fun x => l1Weight x = 2 * i + 3).card : ℝ) +
          ((K.filter fun x => l1Weight x ≤ 2 * (i - 1) + 3).card : ℝ) =
          ((K.filter fun x => l1Weight x ≤ 2 * i + 3).card : ℝ) := by exact_mod_cast hcard
      linarith
  have habel : ∀ M : ℕ, 0 < M → M ≤ N →
      ∑ i ∈ Finset.range M, (c i - if i = 0 then 0 else c (i - 1)) * f (2 * i + 3) =
      (∑ i ∈ Finset.range (M - 1), c i * (f (2 * i + 3) - f (2 * i + 5))) +
        c (M - 1) * f (2 * (M - 1) + 3) := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkN
      cases k with
      | zero => simp
      | succ k' =>
        have ih' := ih (by omega) (by omega)
        rw [Finset.sum_range_succ, ih']
        have h1 : k' + 1 ≠ 0 := by omega
        simp only [Nat.add_sub_cancel, h1, ↓reduceIte]
        rw [Finset.sum_range_succ]
        have h2 : 2 * k' + 5 = 2 * (k' + 1) + 3 := by omega
        rw [h2]; ring
  rw [hpart, habel N hN_pos le_rfl]
  have hrhs_split :
      ∑ i ∈ Finset.range N, (mFn (2 * i + 3) : ℝ) *
        (if 2 * i + 3 < nOdd then f (2 * i + 3) - f (2 * i + 5) else f (2 * i + 3)) =
      (∑ i ∈ Finset.range (N - 1), (mFn (2 * i + 3) : ℝ) * (f (2 * i + 3) - f (2 * i + 5))) +
        (mFn (2 * (N - 1) + 3) : ℝ) * f (2 * (N - 1) + 3) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < N - 1 := Finset.mem_range.mp hi
      have hlt : 2 * i + 3 < nOdd := by omega
      simp [hlt]
    · have hnot : ¬ (2 * (N - 1) + 3 < nOdd) := by omega
      simp [hnot]
  rw [hrhs_split]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < N - 1 := Finset.mem_range.mp hi
    have hdiff_nn : 0 ≤ f (2 * i + 3) - f (2 * i + 5) := by
      have := hf_anti i (by omega)
      have h2 : 2 * (i + 1) + 3 = 2 * i + 5 := by omega
      rw [h2] at this; linarith
    have hc_le : c i ≤ (mFn (2 * i + 3) : ℝ) := by
      dsimp only [c]; exact_mod_cast hcap (2 * i + 3) ⟨i + 1, by omega⟩ (by omega) (by omega)
    exact mul_le_mul_of_nonneg_right hc_le hdiff_nn
  · have hc_le : c (N - 1) ≤ (mFn (2 * (N - 1) + 3) : ℝ) := by
      dsimp only [c]; exact_mod_cast hcap (2 * (N - 1) + 3) ⟨N, by omega⟩ (by omega) (by omega)
    have hf_last : 0 ≤ f (2 * (N - 1) + 3) := by rw [hN_last]; exact hf_nn
    exact mul_le_mul_of_nonneg_right hc_le hf_last

lemma abelMInt_ge_sum {a : ℕ} {K : Finset (Fin a → ℤ)} {nOdd : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd)
    (hK_wt : ∀ x ∈ K, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd)
    {mFn : ℕ → ℕ}
    (hcap : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w) :
    ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ (abelMInt nOdd mFn : ℝ) / (2 : ℝ) ^ nOdd := by
  have h1 := abel_sum_general hnOdd_odd hnOdd_ge3 hK_wt (fun w => (1 : ℝ) / (2 : ℝ) ^ w)
    (fun i _ => by
      have hpow : (2 : ℝ) ^ (2 * i + 3) ≤ (2 : ℝ) ^ (2 * (i + 1) + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by positivity) hpow)
    (by positivity) hcap
  refine le_trans h1 ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ nOdd)]
  unfold abelMInt
  rw [list_map_range_sum_eq, Nat.cast_sum, Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hi' : i < (nOdd - 1) / 2 := Finset.mem_range.mp hi
  obtain ⟨m2, hm2⟩ := hnOdd_odd
  set w := 2 * i + 3
  have hw5 : 2 * i + 5 = w + 2 := by omega
  rw [hw5]
  by_cases hw : w < nOdd
  · simp only [hw, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow1 : (2 : ℝ) ^ nOdd = (2 : ℝ) ^ (nOdd - w - 2) * (2 : ℝ) ^ (w + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ (w + 2) = 4 * (2 : ℝ) ^ w := by rw [pow_add]; ring
    rw [hpow1, hpow2]; field_simp; ring
  · have hweq : w = nOdd := by omega
    simp only [hw, ↓reduceIte]
    rw [hweq]
    have hne : (2 : ℝ) ^ nOdd ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]

lemma abelLinear_ge_sum {a : ℕ} {K : Finset (Fin a → ℤ)} {nOdd : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd)
    (hK_wt : ∀ x ∈ K, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd)
    {δ : ℝ} (hδ0 : 0 ≤ δ) {mFn : ℕ → ℕ}
    (hcap : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w) :
    ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤
      (δ * (abelMInt nOdd mFn : ℝ) + (abelWInt nOdd mFn : ℝ)) / (2 : ℝ) ^ nOdd := by
  have h1 := abel_sum_general hnOdd_odd hnOdd_ge3 hK_wt (fun w => (δ + (w : ℝ)) / (2 : ℝ) ^ w)
    (fun i _ => by
      have hpow : (2 : ℝ) ^ (2 * (i + 1) + 3) = 4 * (2 : ℝ) ^ (2 * i + 3) := by
        rw [show 2 * (i + 1) + 3 = (2 * i + 3) + 2 by omega, pow_add]; ring
      rw [hpow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * i + 3) := by positivity
      rw [div_le_div_iff₀ (by positivity) hpos]
      push_cast; nlinarith)
    (by positivity) hcap
  refine le_trans h1 ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ nOdd)]
  unfold abelMInt abelWInt
  rw [list_map_range_sum_eq, list_map_range_sum_eq, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hi' : i < (nOdd - 1) / 2 := Finset.mem_range.mp hi
  obtain ⟨m2, hm2⟩ := hnOdd_odd
  set w := 2 * i + 3
  have hw5 : 2 * i + 5 = w + 2 := by omega
  rw [hw5]
  by_cases hw : w < nOdd
  · simp only [hw, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow1 : (2 : ℝ) ^ nOdd = (2 : ℝ) ^ (nOdd - w - 2) * (2 : ℝ) ^ (w + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ (w + 2) = 4 * (2 : ℝ) ^ w := by rw [pow_add]; ring
    have hsub : ((3 * w - 2 : ℕ) : ℝ) = 3 * (w : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hne : (2 : ℝ) ^ w ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow1, hpow2, hsub]; push_cast; field_simp [hne]; ring
  · have hweq : w = nOdd := by omega
    simp only [hw, ↓reduceIte]
    rw [hweq]; push_cast
    have hne : (2 : ℝ) ^ nOdd ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]

/-- **Universal Support-Fiber Deduplication with Exact `(S_K, M_K)` Identity & `D_0(e)` Exclusion:**
Constructs `K ⊆ O` (one `±`-pair per support fiber) and `Epos ⊆ E` (one positive rep per `±`-pair)
satisfying the exact linear identity `∑_{x ∈ K} (δ + w_e + w(x))/2^w(x) = S_K + w_e * M_K` and
retaining `Disjoint (supp e) S` so every `S ∈ K.image supp` intersecting `supp e` is excluded! -/
theorem universal_support_dedup_exact_mk {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    ∃ (K Epos : Finset (Fin a → ℤ)),
      K ⊆ O ∧
      (∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y) ∧
      (∀ x ∈ O, supp x ∈ K.image supp) ∧
      Epos ⊆ E ∧
      (∀ e ∈ Epos, -e ∉ Epos) ∧
      (∀ e ∈ E, e ∈ Epos ∨ -e ∈ Epos) ∧
      (∀ e ∈ Epos, 4 ≤ l1Weight e) ∧
      (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
        ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ∧
      (let S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
       let M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
       let D0 : (Fin a → ℤ) → ℝ := fun e =>
         ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
           2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
       (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
         (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
       S_K + ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
         (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e)) := by
  classical
  intro O E
  let supps : Finset (Finset (Fin a)) := O.image supp
  have hrep_ex : ∀ S ∈ supps, ∃ x ∈ O, supp x = S := fun S hS => Finset.mem_image.mp hS
  let rep : Finset (Fin a) → (Fin a → ℤ) := fun S =>
    if hS : S ∈ supps then (hrep_ex S hS).choose else 0
  have hrep_spec : ∀ {S}, S ∈ supps → rep S ∈ O ∧ supp (rep S) = S := fun {S} hS => by
    simp only [rep, hS, ↓reduceDIte]; exact (hrep_ex S hS).choose_spec
  let K : Finset (Fin a → ℤ) := O.filter fun x => x = rep (supp x) ∨ x = -rep (supp x)
  have hK_sub : K ⊆ O := Finset.filter_subset _ _
  have hneg_rel : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels v → -z ∈ ternaryRels v := fun {z} hz => by
    refine mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩
    · rcases (mem_ternaryRels.mp hz).1 i with h | h | h <;> simp [h]
    · have ho := (mem_ternaryRels.mp hz).2
      have hsum : ∑ i : Fin a, (-z) i * (v i : ℤ) = -(∑ i : Fin a, z i * (v i : ℤ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, ho, neg_zero]
  have hwt_neg : ∀ z : Fin a → ℤ, l1Weight (-z) = l1Weight z := fun z => by
    unfold l1Weight; simp [Int.natAbs_neg]
  have hsupp_neg : ∀ z : Fin a → ℤ, supp (-z) = supp z := fun z => by
    ext i; simp [supp]
  have hternary_suppVec_scalar : ∀ x y : ℤ, (x = -1 ∨ x = 0 ∨ x = 1) → (y = -1 ∨ y = 0 ∨ y = 1) →
      ((x : ZMod 2) = (y : ZMod 2) ↔ (x ≠ 0 ↔ y ≠ 0)) := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  have hsupp_iff_suppVec : ∀ {x y : Fin a → ℤ},
      (∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) → (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) →
      (suppVec x = suppVec y ↔ supp x = supp y) := fun {x y} hx hy => by
    constructor
    · intro h; ext i
      have hi : ((x i : ℤ) : ZMod 2) = ((y i : ℤ) : ZMod 2) := congrFun h i
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hternary_suppVec_scalar (x i) (y i) (hx i) (hy i)).mp hi
    · intro h; funext i
      have hi : i ∈ supp x ↔ i ∈ supp y := by rw [h]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (hternary_suppVec_scalar (x i) (y i) (hx i) (hy i)).mpr hi
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := by
    intro x hx y hy hsv
    have hs : supp x = supp y := (hsupp_iff_suppVec
      (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1
      (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1).mp hsv
    have hrx := (Finset.mem_filter.mp hx).2
    have hry := (Finset.mem_filter.mp hy).2
    rw [← hs] at hry
    rcases hrx with hx_eq | hx_eq <;> rcases hry with hy_eq | hy_eq
    · exact Or.inl (hx_eq.trans hy_eq.symm)
    · exact Or.inr (by rw [hx_eq, hy_eq, neg_neg])
    · exact Or.inr (hx_eq.trans (congrArg Neg.neg hy_eq).symm)
    · exact Or.inl (hx_eq.trans hy_eq.symm)
  let K_supps : Finset (Finset (Fin a)) := K.image supp
  have hK_supps_eq : K_supps = supps := by
    ext S; simp only [K_supps, supps, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hK_sub hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxS : supp x ∈ supps := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨hro, hrs⟩ := hrep_spec hxS
      exact ⟨rep (supp x), Finset.mem_filter.mpr ⟨hro, Or.inl (congrArg rep hrs).symm⟩, hrs⟩
  have hO_supp_mem : ∀ x ∈ O, supp x ∈ K.image supp := fun x hx => by
    change supp x ∈ K_supps; rw [hK_supps_eq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  let isPos : (Fin a → ℤ) → Prop := fun z => ∃ i0 : Fin a, (∀ t < i0, z t = 0) ∧ 0 < z i0
  let Epos : Finset (Fin a → ℤ) := E.filter isPos
  have hE_neg : ∀ e ∈ E, -e ∈ E := fun e he => by
    obtain ⟨hr, hne, hev⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hneg_rel hr, neg_ne_zero.mpr hne, hwt_neg e ▸ hev⟩
  have hE_split : ∀ e ∈ E, (e ∈ Epos ∧ -e ∉ Epos) ∨ (-e ∈ Epos ∧ e ∉ Epos) := by
    intro e he
    have hne : e ≠ 0 := (Finset.mem_filter.mp he).2.1
    have hex : ∃ i, e i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    let S := Finset.univ.filter fun i : Fin a => e i ≠ 0
    have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := S.min' hSne
    have hi0 : e i0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt0 : ∀ t < i0, e t = 0 := fun t ht => by
      by_contra hnt; exact not_le_of_gt ht (Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnt⟩))
    have hneg_not : ∀ z : Fin a → ℤ, isPos z → ¬ isPos (-z) := by
      rintro z ⟨j1, hj1, hp1⟩ ⟨j2, hj2, hp2⟩
      rcases lt_trichotomy j1 j2 with h | rfl | h
      · have := hj2 j1 h; simp only [Pi.neg_apply] at this; linarith
      · simp only [Pi.neg_apply] at hp2; linarith
      · have := hj1 j2 h; simp only [Pi.neg_apply] at hp2; linarith
    rcases lt_trichotomy (e i0) 0 with hneg | h0 | hpos
    · right
      have hpe : isPos (-e) := ⟨i0, fun t ht => by simp [hlt0 t ht], by simp; omega⟩
      exact ⟨Finset.mem_filter.mpr ⟨hE_neg e he, hpe⟩, fun hm => hneg_not (-e) hpe (by
        rw [neg_neg]; exact (Finset.mem_filter.mp hm).2)⟩
    · exact absurd h0 hi0
    · left
      have hpe : isPos e := ⟨i0, hlt0, hpos⟩
      exact ⟨Finset.mem_filter.mpr ⟨he, hpe⟩, fun hm => hneg_not e hpe (Finset.mem_filter.mp hm).2⟩
  have hEpos_sub : Epos ⊆ E := Finset.filter_subset _ _
  have hEpos_neg : ∀ e ∈ Epos, -e ∉ Epos := fun e he => by
    rcases hE_split e (hEpos_sub he) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn
    · exact absurd he hn
  have hE_cov : ∀ e ∈ E, e ∈ Epos ∨ -e ∈ Epos := fun e he => by
    rcases hE_split e he with ⟨hp, _⟩ | ⟨hn, _⟩
    · exact Or.inl hp
    · exact Or.inr hn
  have hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e := fun e he => by
    obtain ⟨hr, hne, hev⟩ := Finset.mem_filter.mp (hEpos_sub he)
    have h3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne
    obtain ⟨m, hm⟩ := hev; omega
  let wR : ℕ → ℝ := fun w => (δ + (w : ℝ)) / (2 : ℝ) ^ w
  have hwR_nn : ∀ w, 0 ≤ wR w := fun w => by dsimp only [wR]; positivity
  have hE_sum : ∑ e ∈ E, wR (l1Weight e) = ∑ e ∈ Epos, 2 * wR (l1Weight e) := by
    let Eneg := Epos.image (- ·)
    have hdisj : Disjoint Epos Eneg := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz2
      exact hEpos_neg e he hz1
    have hE_eq : E = Epos ∪ Eneg := by
      ext z; simp only [Eneg, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hz
        rcases hE_cov z hz with hp | hn
        · exact Or.inl hp
        · exact Or.inr ⟨-z, hn, by simp⟩
      · rintro (hz | ⟨e, he, rfl⟩)
        · exact hEpos_sub hz
        · exact hE_neg e (hEpos_sub he)
    rw [hE_eq, Finset.sum_union hdisj]
    have hneg_sum : ∑ e ∈ Eneg, wR (l1Weight e) = ∑ e ∈ Epos, wR (l1Weight e) := by
      dsimp only [Eneg]
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
      exact Finset.sum_congr rfl fun e _ => by rw [hwt_neg e]
    rw [hneg_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hE_sum' : ∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
      ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := by
    simpa only [wR, mul_div_assoc] using hE_sum
  refine ⟨K, Epos, hK_sub, hK_uniq, hO_supp_mem, hEpos_sub, hEpos_neg, hE_cov, hEpos_ge4, hE_sum', ?_⟩
  dsimp only
  have hK_sum_double : ∀ g : ℕ → ℝ, ∑ x ∈ K, g (l1Weight x) = ∑ S ∈ K_supps, 2 * g S.card := by
    intro g
    have hpart : K = K_supps.biUnion fun S => K.filter fun x => supp x = S := by
      ext x; simp only [K_supps, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx => ⟨supp x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint (K_supps : Set (Finset (Fin a))) fun S => K.filter fun x => supp x = S := by
      intro S1 _ S2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSs : S ∈ supps := hK_supps_eq ▸ hS
    obtain ⟨hro, hrs⟩ := hrep_spec hSs
    have hr_ne0 : rep S ≠ 0 := fun h0 => by
      have ho := (Finset.mem_filter.mp hro).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hr_neg : rep S ≠ -rep S := fun h => hr_ne0 (funext fun i => by
      have hi := congrFun h i; simp only [Pi.neg_apply] at hi; rw [Pi.zero_apply]; omega)
    have hfib : K.filter (fun x => supp x = S) = {rep S, -rep S} := by
      ext x; simp only [K, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hx_r⟩, hxs⟩
        rcases hx_r with hx_eq | hx_eq
        · left; rw [hx_eq, hxs]
        · right; rw [hx_eq, hxs]
      · rintro (rfl | rfl)
        · exact ⟨⟨hro, Or.inl (congrArg rep hrs).symm⟩, hrs⟩
        · have hnegr : -rep S ∈ O := Finset.mem_filter.mpr ⟨hneg_rel (Finset.mem_filter.mp hro).1,
            by rw [hwt_neg]; exact (Finset.mem_filter.mp hro).2⟩
          exact ⟨⟨hnegr, Or.inr (by rw [hsupp_neg, hrs])⟩, by rw [hsupp_neg, hrs]⟩
    rw [hfib, Finset.sum_pair hr_neg]
    have hwt1 : l1Weight (rep S) = S.card := by
      conv_rhs => rw [← hrs]
      exact (supp_card_eq_l1Weight (mem_ternaryBox.mpr
        (mem_ternaryRels.mp (Finset.mem_filter.mp hro).1).1)).symm
    have hwt2 : l1Weight (-rep S) = S.card := by rw [hwt_neg, hwt1]
    rw [hwt1, hwt2]; ring
  let Drop := O \ K
  have hO_split : ∑ x ∈ O, wR (l1Weight x) = (∑ x ∈ K, wR (l1Weight x)) + ∑ y ∈ Drop, wR (l1Weight y) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hK_sub]
  let matchSign : (Fin a → ℤ) → (Fin a → ℤ) → Prop := fun e x0 =>
    if h : (Finset.univ.filter fun i : Fin a => e i ≠ 0).Nonempty then
      let i0 := (Finset.univ.filter fun i : Fin a => e i ≠ 0).min' h
      e i0 = x0 i0
    else True
  have hdrop_split : ∀ y ∈ Drop,
      ∃ (e : Fin a → ℤ) (S_odd : Finset (Fin a)) (b : Bool),
        e ∈ Epos ∧ S_odd ∈ K_supps ∧ l1Weight y = l1Weight e + S_odd.card ∧
        Disjoint (supp e) S_odd ∧ supp y = supp e ∪ S_odd ∧
        let x0 := rep (supp y)
        let eSigned := if matchSign e x0 then e else -e
        y = if b then x0 - 2 • eSigned else 2 • eSigned - x0 := by
    intro y hy
    have hyO := (Finset.mem_sdiff.mp hy).1
    have hyNK := (Finset.mem_sdiff.mp hy).2
    have hyS : supp y ∈ supps := Finset.mem_image.mpr ⟨y, hyO, rfl⟩
    obtain ⟨hx0O, hx0_supp⟩ := hrep_spec hyS
    set x0 := rep (supp y)
    have hne1 : y ≠ x0 := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inl h⟩)
    have hne2 : y ≠ -x0 := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inr h⟩)
    have hsuppVec_eq : suppVec y = suppVec x0 :=
      (hsupp_iff_suppVec (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1
        (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1).mpr hx0_supp.symm
    obtain ⟨hs_r, hd_r, hwt_sum, hs0, hd0, hs_sgn, hd_sgn, hy_hs, hy_hd⟩ :=
      halfSum_halfDiff_props (Finset.mem_filter.mp hx0O).1 (Finset.mem_filter.mp hyO).1 hsuppVec_eq
    have hs_ne : halfSum x0 y ≠ 0 := mt hs0.mp hne2
    have hd_ne : halfDiff x0 y ≠ 0 := mt hd0.mp hne1
    have hwt_x0_eq_y : l1Weight x0 = l1Weight y := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1),
          hx0_supp,
          supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1)]
    rw [hwt_x0_eq_y] at hwt_sum
    have hdisj_sd : Disjoint (supp (halfSum x0 y)) (supp (halfDiff x0 y)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 : (x0 i + y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi1).2
      have h2 : (x0 i - y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi2).2
      have hsi : x0 i ≠ 0 ↔ y i ≠ 0 := by simpa [supp] using congrArg (i ∈ ·) hx0_supp
      rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
        rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
        simp [hx, hy'] at hsi h1 h2
    have hsupp_u : supp (halfSum x0 y) ∪ supp (halfDiff x0 y) = supp y := by
      ext i; simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsi : x0 i ≠ 0 ↔ y i ≠ 0 := by simpa [supp] using congrArg (i ∈ ·) hx0_supp
      rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
        rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
        simp [hx, hy', halfSum, halfDiff] at hsi ⊢
    have hpar_cases : (Even (l1Weight (halfDiff x0 y)) ∧ Odd (l1Weight (halfSum x0 y))) ∨
        (Even (l1Weight (halfSum x0 y)) ∧ Odd (l1Weight (halfDiff x0 y))) := by
      have hy_odd : Odd (l1Weight y) := (Finset.mem_filter.mp hyO).2
      rcases Nat.even_or_odd (l1Weight (halfDiff x0 y)) with h1 | h1 <;>
        rcases Nat.even_or_odd (l1Weight (halfSum x0 y)) with h2 | h2
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hy_odd; omega
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hy_odd; omega
    let mkTuple : ∀ (e0 o0 : Fin a → ℤ), e0 ∈ E → o0 ∈ O →
        l1Weight e0 + l1Weight o0 = l1Weight y →
        Disjoint (supp e0) (supp o0) → supp e0 ∪ supp o0 = supp y →
        (∀ i ∈ supp e0, e0 i = x0 i) → (y = x0 - (2 : ℤ) • e0 ∨ y = (2 : ℤ) • e0 - x0) →
        ∃ (e : Fin a → ℤ) (S_odd : Finset (Fin a)) (b : Bool),
          e ∈ Epos ∧ S_odd ∈ K_supps ∧ l1Weight y = l1Weight e + S_odd.card ∧
          Disjoint (supp e) S_odd ∧ supp y = supp e ∪ S_odd ∧
          y = if b then x0 - 2 • (if matchSign e x0 then e else -e) else 2 • (if matchSign e x0 then e else -e) - x0 :=
      fun e0 o0 he0E ho0O hsum_eo hdisj_eo hsupp_eo he_sgn hy_form => by
      let eStar := if e0 ∈ Epos then e0 else -e0
      have heStar_pos : eStar ∈ Epos := by
        dsimp only [eStar]; split_ifs with h
        · exact h
        · exact (hE_cov e0 he0E).resolve_left h
      have ho0_supp : supp o0 ∈ K_supps := hK_supps_eq ▸ Finset.mem_image.mpr ⟨o0, ho0O, rfl⟩
      have hwt_eStar : l1Weight eStar = l1Weight e0 := by dsimp only [eStar]; split_ifs <;> simp [hwt_neg]
      have hsupp_eStar : supp eStar = supp e0 := by dsimp only [eStar]; split_ifs <;> simp [hsupp_neg]
      have hcard_o : (supp o0).card = l1Weight o0 :=
        supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp ho0O).1).1)
      let b : Bool := decide (y = x0 - (2 : ℤ) • e0)
      refine ⟨eStar, supp o0, b, heStar_pos, ho0_supp, by omega, hsupp_eStar ▸ hdisj_eo,
        by rw [hsupp_eStar, hsupp_eo], ?_⟩
      have hne_e : (Finset.univ.filter fun i : Fin a => eStar i ≠ 0).Nonempty := by
        obtain ⟨i, _, hp⟩ := (Finset.mem_filter.mp heStar_pos).2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      let i0 := (Finset.univ.filter fun i : Fin a => eStar i ≠ 0).min' hne_e
      have hi0_e0 : i0 ∈ supp e0 :=
        hsupp_eStar ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem _ hne_e)).2⟩
      have hx0_eq_e0 : e0 i0 = x0 i0 := he_sgn i0 hi0_e0
      have he0_ne0 : e0 i0 ≠ 0 := (Finset.mem_filter.mp hi0_e0).2
      have hms_iff : matchSign eStar x0 ↔ eStar i0 = x0 i0 := by
        dsimp only [matchSign]; simp only [hne_e, ↓reduceDIte]; rfl
      have hes : (if matchSign eStar x0 then eStar else -eStar) = e0 := by
        simp only [hms_iff]
        by_cases he0 : e0 ∈ Epos
        · have heStar_eq : eStar = e0 := by simp only [eStar, he0, ↓reduceIte]
          rw [heStar_eq]; simp only [hx0_eq_e0, ↓reduceIte]
        · have heStar_eq : eStar = -e0 := by simp only [eStar, he0, ↓reduceIte]
          have hne_neg : (-e0) i0 ≠ x0 i0 := by
            intro heq; simp only [Pi.neg_apply] at heq; rw [← hx0_eq_e0] at heq; omega
          rw [heStar_eq]; simp only [hne_neg, ↓reduceIte, neg_neg]
      rw [hes]
      rcases hy_form with hsub | hneg
      · simp [b, hsub]
      · by_cases hb : y = x0 - (2 : ℤ) • e0
        · simp [b, hb]
        · have hb' : b = false := decide_eq_false hb
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          exact hneg
    rcases hpar_cases with ⟨he_ev, ho_od⟩ | ⟨he_ev, ho_od⟩
    · exact mkTuple (halfDiff x0 y) (halfSum x0 y) (Finset.mem_filter.mpr ⟨hd_r, hd_ne, he_ev⟩)
        (Finset.mem_filter.mpr ⟨hs_r, ho_od⟩) (by omega) hdisj_sd.symm
        (by rw [Finset.union_comm, hsupp_u])
        (fun i hi => hd_sgn i (Finset.mem_filter.mp hi).2) (Or.inl hy_hd)
    · exact mkTuple (halfSum x0 y) (halfDiff x0 y) (Finset.mem_filter.mpr ⟨hs_r, hs_ne, he_ev⟩)
        (Finset.mem_filter.mpr ⟨hd_r, ho_od⟩) hwt_sum hdisj_sd hsupp_u
        (fun i hi => hs_sgn i (Finset.mem_filter.mp hi).2) (Or.inr hy_hs)
  choose eOf sOf bOf heOf_mem hsOf_mem hwtOf hdisjOf hsuppOf hrecOf using hdrop_split
  let fDrop : {y // y ∈ Drop} → (Fin a → ℤ) × Finset (Fin a) × Bool := fun y =>
    (eOf y.1 y.2, sOf y.1 y.2, bOf y.1 y.2)
  let dom : Finset ((Fin a → ℤ) × Finset (Fin a) × Bool) :=
    (Epos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool))).filter fun p => Disjoint (supp p.1) p.2.1
  have hfDrop_mem : ∀ y : {y // y ∈ Drop}, fDrop y ∈ dom := fun y => by
    simp only [dom, fDrop, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨⟨heOf_mem y.1 y.2, hsOf_mem y.1 y.2, by cases bOf y.1 y.2 <;> simp⟩, hdisjOf y.1 y.2⟩
  have hfDrop_inj : Function.Injective fDrop := by
    intro y1 y2 heq
    have he12 : eOf y1.1 y1.2 = eOf y2.1 y2.2 := congrArg Prod.fst heq
    have hs12 : sOf y1.1 y1.2 = sOf y2.1 y2.2 := congrArg (fun p => p.2.1) heq
    have hb12 : bOf y1.1 y1.2 = bOf y2.1 y2.2 := congrArg (fun p => p.2.2) heq
    have hsupp12 : supp y1.1 = supp y2.1 := by rw [hsuppOf y1.1 y1.2, hsuppOf y2.1 y2.2, he12, hs12]
    apply Subtype.ext
    rw [hrecOf y1.1 y1.2, hrecOf y2.1 y2.2, he12, hb12, hsupp12]
  have hdrop_le : ∑ y ∈ Drop, wR (l1Weight y) ≤ ∑ p ∈ dom, wR (l1Weight p.1 + p.2.1.card) := by
    have h1 : ∑ y ∈ Drop, wR (l1Weight y) = ∑ y ∈ Drop.attach, wR (l1Weight (fDrop y).1 + (fDrop y).2.1.card) := by
      rw [← Finset.sum_attach Drop (fun y => wR (l1Weight y))]
      exact Finset.sum_congr rfl fun y _ => by rw [hwtOf y.1 y.2]
    rw [h1, ← Finset.sum_image (f := fun p => wR (l1Weight p.1 + p.2.1.card)) (g := fDrop) (s := Drop.attach)
      (fun y1 _ y2 _ h => hfDrop_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun y _ => hfDrop_mem y) (fun _ _ _ => hwR_nn _)
  have hdom_sum : ∑ p ∈ dom, wR (l1Weight p.1 + p.2.1.card) =
      ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (∑ S ∈ K_supps.filter (fun S => Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := by
    have hdom_eq : dom = Epos.biUnion fun e =>
        ((K_supps.filter fun S => Disjoint (supp e) S) ×ˢ ({false, true} : Finset Bool)).map
          ⟨fun q => (e, q), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨e, S, b⟩
      simp only [dom, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨he, hS, hb⟩, hdisj⟩
        exact ⟨e, he, (S, b), ⟨⟨hS, hdisj⟩, hb⟩, rfl⟩
      · rintro ⟨e', he', ⟨S', b'⟩, ⟨⟨hS', hdisj'⟩, hb'⟩, heq⟩
        have h1 : e' = e := congrArg Prod.fst heq
        have h2 : S' = S := congrArg (fun p => p.2.1) heq
        have h3 : b' = b := congrArg (fun p => p.2.2) heq
        subst h1; subst h2; subst h3
        exact ⟨⟨he', hS', hb'⟩, hdisj'⟩
    have hdisj_dom : Set.PairwiseDisjoint (Epos : Set (Fin a → ℤ)) (fun e =>
        ((K_supps.filter fun S => Disjoint (supp e) S) ×ˢ ({false, true} : Finset Bool)).map
          ⟨fun q => (e, q), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro e1 _ e2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hp2
      exact hne (congrArg Prod.fst h2).symm
    rw [hdom_eq, Finset.sum_biUnion hdisj_dom]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_map, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_pair (by decide : false ≠ true)]
    dsimp only [wR]
    change (δ + ((l1Weight e + S.card : ℕ) : ℝ)) / (2 : ℝ) ^ (l1Weight e + S.card) +
        (δ + ((l1Weight e + S.card : ℕ) : ℝ)) / (2 : ℝ) ^ (l1Weight e + S.card) = _
    push_cast; rw [pow_add]; ring
  have hinner_eq : ∀ e ∈ Epos,
      ∑ S ∈ K_supps.filter (fun S => Disjoint (supp e) S),
        2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card =
      (∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) +
      (l1Weight e : ℝ) * (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) -
      ∑ S ∈ K_supps.filter (fun S => ¬ Disjoint (supp e) S),
        2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card := by
    intro e _
    have hsplit := Finset.sum_filter_add_sum_filter_not K_supps (fun S => Disjoint (supp e) S)
      (fun S => 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card)
    have htot : ∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card =
        (∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) +
        (l1Weight e : ℝ) * (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) := by
      have h1 := hK_sum_double (fun w => (δ + (l1Weight e : ℝ) + (w : ℝ)) / (2 : ℝ) ^ w)
      have h2 : ∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card =
          ∑ x ∈ K, (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        rw [h1]; exact Finset.sum_congr rfl fun S _ => by ring
      rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hdrop_sub_E : (∑ y ∈ Drop, wR (l1Weight y)) - ∑ e ∈ E, wR (l1Weight e) ≤
      ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        ((∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) +
         (l1Weight e : ℝ) * (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) -
         2 * (δ + (l1Weight e : ℝ)) -
         ∑ S ∈ K_supps.filter (fun S => ¬ Disjoint (supp e) S),
           2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := by
    rw [hE_sum]
    refine le_trans (sub_le_sub_right (le_trans hdrop_le (le_of_eq hdom_sum)) _) ?_
    rw [← Finset.sum_sub_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun e he => ?_)
    rw [hinner_eq e he]
    dsimp only [wR]; ring
  have hO_sub_E : (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) =
      (∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) +
      ((∑ y ∈ Drop, wR (l1Weight y)) - ∑ e ∈ E, wR (l1Weight e)) := by
    dsimp only [wR] at hO_split ⊢; linarith
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem V5-1 (`dedup_exact_mk_sound`):**
Complete soundness of `dedupExactMkOk`: given `δ ∈ [dNum / dDen, (dNum + 2) / dDen]`,
cumulative bounds `mFn` on `K`, explicit subsets `E0_4 ⊆ Epos` (weight 4, card `≥ m4`) and
`E0_6 ⊆ Epos` (weight 6, card `≥ m6`), a lower bound `d0Int` on the `δ_lo`-scaled disjoint-support
exclusion sum `∑_{e ∈ E0_4 ∪ E0_6} D0(e, δ_lo) / 2^w(e)`, and an optional aggregate lower bound
`S_E(δ) ≥ (seAggNum * δ + seAggConst) / 8`, if `dedupExactMkOk = true`, then `S_O(δ) - S_E(δ) ≤ δ`. -/
theorem dedup_exact_mk_sound {a nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hE_sum : ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
      ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e)
    (hdedup :
      let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
      let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
      let S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
      let M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
      S_K + ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e))
    {mFn : ℕ → ℕ}
    (hcap : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    {E0_4 E0_6 : Finset (Fin a → ℤ)}
    (hE0_4_sub : E0_4 ⊆ Epos) (hE0_4_wt : ∀ e ∈ E0_4, l1Weight e = 4) (hE0_4_card : m4 ≤ E0_4.card)
    (hE0_6_sub : E0_6 ⊆ Epos) (hE0_6_wt : ∀ e ∈ E0_6, l1Weight e = 6) (hE0_6_card : m6 ≤ E0_6.card)
    (hd0_le :
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (d0Int : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
        ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e)
    (hse_agg : seAggNum = 0 ∧ seAggConst = 0 ∨
      ((seAggNum : ℝ) * δ + (seAggConst : ℝ)) / 8 ≤
        ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e)
    (hchk : dedupExactMkOk (r6AbelSum nOdd dNum dDen mFn) (abelMInt nOdd mFn)
      nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_lo
  have hdd_pos : (0 : ℝ) < (dDen : ℝ) := Nat.cast_pos.mpr hdDen
  have hsc_pos : (0 : ℝ) < (2 : ℝ) ^ nOdd := by positivity
  have hK_wt : ∀ x ∈ K, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd := fun x hx => by
    have hxO := hK_sub hx
    have hr := (Finset.mem_filter.mp hxO).1
    have ho := (Finset.mem_filter.mp hxO).2
    have hne : x ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    exact ⟨ho, l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne, hO_le_nOdd x hxO⟩
  set S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
  set M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
  set D0 : (Fin a → ℤ) → ℝ := fun e =>
    ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
      2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
  set M_U : ℝ := (abelMInt nOdd mFn : ℝ) / (2 : ℝ) ^ nOdd
  set W_U : ℝ := (abelWInt nOdd mFn : ℝ) / (2 : ℝ) ^ nOdd
  set U : ℝ := δ * M_U + W_U
  have hMK_le : M_K ≤ M_U := abelMInt_ge_sum hnOdd_odd hnOdd_ge3 hK_wt hcap
  have hSK_le : S_K ≤ U := by
    have h := abelLinear_ge_sum hnOdd_odd hnOdd_ge3 hK_wt hδ0 hcap
    refine le_trans h (le_of_eq ?_)
    dsimp only [U, M_U, W_U]; rw [add_div, mul_div_assoc]
  have hSK_ge_dMK : δ * M_K ≤ S_K := by
    dsimp only [S_K, M_K]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (l1Weight x : ℝ) from Nat.cast_nonneg _]) (by positivity)
  have hWU_nn : 0 ≤ W_U := by dsimp only [W_U]; positivity
  -- Unpack `dedupExactMkOk`
  set abInt := r6AbelSum nOdd dNum dDen mFn
  set mkInt := abelMInt nOdd mFn
  have hab_lin : (abInt : ℝ) = (dNum : ℝ) * (mkInt : ℝ) + (dDen : ℝ) * (abelWInt nOdd mFn : ℝ) := by
    exact_mod_cast r6AbelSum_eq_linear nOdd dNum dDen mFn
  set dLo : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set dHi : ℝ := ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ)
  have hU_lo : dLo * M_U + W_U = (abInt : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
    dsimp only [dLo, M_U, W_U]; rw [hab_lin]; dsimp only [mkInt]; field_simp
  have hU_hi : dHi * M_U + W_U = ((abInt : ℝ) + 2 * (mkInt : ℝ)) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
    dsimp only [dHi, M_U, W_U]; rw [hab_lin]; dsimp only [mkInt]; push_cast; field_simp; ring
  set net4LoZ : ℤ := (abInt : ℤ) + 4 * (dDen : ℤ) * (mkInt : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)
  unfold dedupExactMkOk at hchk
  simp only [gt_iff_lt, decide_eq_true_eq, Bool.ite_eq_true_distrib, Bool.and_eq_true,
    beq_iff_eq, Bool.false_eq_true] at hchk
  have hmk_le2_Z : (mkInt : ℤ) ≤ 2 * ((2 ^ nOdd : ℕ) : ℤ) := by
    by_contra h; push Not at h; simp only [h, ↓reduceIte] at hchk
  have hnot_mk : ¬ (2 * ((2 ^ nOdd : ℕ) : ℤ) < (mkInt : ℤ)) := not_lt.mpr hmk_le2_Z
  simp only [hnot_mk, ↓reduceIte] at hchk
  have hnet4Lo_le : net4LoZ ≤ 0 := by
    by_contra h; push Not at h
    have h' : (0 : ℤ) < (abInt : ℤ) + 4 * (dDen : ℤ) * (mkInt : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ) := h
    simp only [h', ↓reduceIte] at hchk
  have hnot_net4 : ¬ ((0 : ℤ) < (abInt : ℤ) + 4 * (dDen : ℤ) * (mkInt : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) :=
    not_lt.mpr hnet4Lo_le
  simp only [hnot_net4, ↓reduceIte] at hchk
  have hMU_le2 : M_U ≤ 2 := by
    dsimp only [M_U]
    rw [div_le_iff₀ hsc_pos]
    have hR : (mkInt : ℝ) ≤ 2 * (2 : ℝ) ^ nOdd := by exact_mod_cast hmk_le2_Z
    linarith
  have hnet4Lo_R : (dLo * M_U + W_U) + 4 * M_U - 2 * (dLo + 4) ≤ 0 := by
    have hZ : (net4LoZ : ℝ) ≤ 0 := by exact_mod_cast hnet4Lo_le
    have hmul : ((dLo * M_U + W_U) + 4 * M_U - 2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) = (net4LoZ : ℝ) := by
      rw [hU_lo]; dsimp only [net4LoZ, dLo, M_U]; push_cast; field_simp; ring
    have hpos : (0 : ℝ) < (dDen : ℝ) * (2 : ℝ) ^ nOdd := by positivity
    nlinarith
  have hnet_w_le0 : ∀ w : ℕ, 4 ≤ w → U + (w : ℝ) * M_U - 2 * (δ + (w : ℝ)) ≤ 0 := fun w hw => by
    have hwR : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have h1 : U + 4 * M_U - 2 * (δ + 4) =
        ((dLo * M_U + W_U) + 4 * M_U - 2 * (dLo + 4)) + (δ - dLo) * (M_U - 2) := by
      dsimp only [U]; ring
    have h2 : U + 4 * M_U - 2 * (δ + 4) ≤ 0 := by nlinarith
    have h3 : U + (w : ℝ) * M_U - 2 * (δ + (w : ℝ)) =
        (U + 4 * M_U - 2 * (δ + 4)) + ((w : ℝ) - 4) * (M_U - 2) := by ring
    nlinarith
  have hnet_SK_le0 : ∀ w : ℕ, 4 ≤ w → S_K + (w : ℝ) * M_K - 2 * (δ + (w : ℝ)) ≤ 0 := fun w hw => by
    have h1 := hnet_w_le0 w hw
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hD0_nn : ∀ e, 0 ≤ D0 e := fun e => Finset.sum_nonneg fun S _ => by positivity
  have hE0_disj : Disjoint E0_4 E0_6 := Finset.disjoint_left.mpr fun e h4 h6 => by
    have := hE0_4_wt e h4; have := hE0_6_wt e h6; omega
  have hE0_sub : E0_4 ∪ E0_6 ⊆ Epos := Finset.union_subset hE0_4_sub hE0_6_sub
  set d0R : ℝ := (d0Int : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd)
  set net6LoZ : ℤ := (abInt : ℤ) + 6 * (dDen : ℤ) * (mkInt : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)
  -- Split cleanly into direct vs aggregate branch without duplicating the guard syntax:
  have hsplit_ite : ∀ {P Q : Prop} [inst : Decidable P], (if P then True else Q) → P ∨ Q := by
    intro P Q inst h; cases inst with
    | isTrue hP => exact Or.inl hP
    | isFalse hP => exact Or.inr (by simpa [hP] using h)
  rcases hsplit_ite hchk with ⟨hdirLo, hdirHi⟩ | hagg
  · -- Direct per-weight branch!
    clear hchk
    have hsum_drop : ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) ≤
        ∑ e ∈ E0_4 ∪ E0_6, (1 / (2 : ℝ) ^ l1Weight e) *
          (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) := by
      have hdiff := Finset.sum_sdiff hE0_sub (f := fun e => (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e))
      have hnonpos : ∑ e ∈ Epos \ (E0_4 ∪ E0_6), (1 / (2 : ℝ) ^ l1Weight e) *
          (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) ≤ 0 := by
        refine Finset.sum_nonpos fun e he => ?_
        have h4 := hEpos_ge4 e (Finset.mem_sdiff.mp he).1
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hnet_SK_le0 (l1Weight e) h4, hD0_nn e])
      linarith
    have hsum_split : ∑ e ∈ E0_4 ∪ E0_6, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) =
        (∑ e ∈ E0_4, (1 / 16 : ℝ) * (S_K + 4 * M_K - 2 * (δ + 4))) +
        (∑ e ∈ E0_6, (1 / 64 : ℝ) * (S_K + 6 * M_K - 2 * (δ + 6))) -
        ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e := by
      have hsub1 : ∀ e, (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) =
          (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) -
          D0 e / (2 : ℝ) ^ l1Weight e := fun e => by ring
      simp_rw [hsub1, Finset.sum_sub_distrib, Finset.sum_union hE0_disj]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun e he => by rw [hE0_4_wt e he]; norm_num
      · refine Finset.sum_congr rfl fun e he => by rw [hE0_6_wt e he]; norm_num
    have hE4_le : ∑ e ∈ E0_4, (1 / 16 : ℝ) * (S_K + 4 * M_K - 2 * (δ + 4)) ≤
        (m4 : ℝ) * ((1 / 16 : ℝ) * (U + 4 * M_U - 2 * (δ + 4))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm4R : (m4 : ℝ) ≤ (E0_4.card : ℝ) := by exact_mod_cast hE0_4_card
      have h1 : (1 / 16 : ℝ) * (S_K + 4 * M_K - 2 * (δ + 4)) ≤ (1 / 16 : ℝ) * (U + 4 * M_U - 2 * (δ + 4)) := by linarith
      have h4 := hnet_w_le0 4 (by omega); norm_num at h4
      have h2 : (1 / 16 : ℝ) * (U + 4 * M_U - 2 * (δ + 4)) ≤ 0 := by linarith
      calc (E0_4.card : ℝ) * ((1 / 16 : ℝ) * (S_K + 4 * M_K - 2 * (δ + 4)))
          ≤ (E0_4.card : ℝ) * ((1 / 16 : ℝ) * (U + 4 * M_U - 2 * (δ + 4))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (m4 : ℝ) * ((1 / 16 : ℝ) * (U + 4 * M_U - 2 * (δ + 4))) :=
            mul_le_mul_of_nonpos_right hm4R h2
    have hE6_le : ∑ e ∈ E0_6, (1 / 64 : ℝ) * (S_K + 6 * M_K - 2 * (δ + 6)) ≤
        (m6 : ℝ) * ((1 / 64 : ℝ) * (U + 6 * M_U - 2 * (δ + 6))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm6R : (m6 : ℝ) ≤ (E0_6.card : ℝ) := by exact_mod_cast hE0_6_card
      have h1 : (1 / 64 : ℝ) * (S_K + 6 * M_K - 2 * (δ + 6)) ≤ (1 / 64 : ℝ) * (U + 6 * M_U - 2 * (δ + 6)) := by linarith
      have h6 := hnet_w_le0 6 (by omega); norm_num at h6
      have h2 : (1 / 64 : ℝ) * (U + 6 * M_U - 2 * (δ + 6)) ≤ 0 := by linarith
      calc (E0_6.card : ℝ) * ((1 / 64 : ℝ) * (S_K + 6 * M_K - 2 * (δ + 6)))
          ≤ (E0_6.card : ℝ) * ((1 / 64 : ℝ) * (U + 6 * M_U - 2 * (δ + 6))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (m6 : ℝ) * ((1 / 64 : ℝ) * (U + 6 * M_U - 2 * (δ + 6))) :=
            mul_le_mul_of_nonpos_right hm6R h2
    let F : ℝ → ℝ := fun t =>
      (t * M_U + W_U - d0R - t) +
      (m4 : ℝ) * ((1 / 16 : ℝ) * (t * M_U + W_U + 4 * M_U - 2 * (t + 4))) +
      (m6 : ℝ) * ((1 / 64 : ℝ) * (t * M_U + W_U + 6 * M_U - 2 * (t + 6)))
    have hF_lo : F dLo ≤ 0 := by
      have hR : (((abInt : ℤ) - (d0Int : ℤ)) * 256 + (m4 : ℤ) * net4LoZ * 16 + (m6 : ℤ) * net6LoZ * 4 : ℝ) ≤
          ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) * 256 : ℝ) := by dsimp only [net4LoZ]; exact_mod_cast hdirLo
      have hscale : F dLo * (256 * (dDen : ℝ) * (2 : ℝ) ^ nOdd) =
          (((abInt : ℤ) - (d0Int : ℤ)) * 256 + (m4 : ℤ) * net4LoZ * 16 + (m6 : ℤ) * net6LoZ * 4 : ℝ) -
          ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) * 256 : ℝ) := by
        dsimp only [F, d0R, net4LoZ, net6LoZ]
        rw [hU_lo]; dsimp only [dLo, M_U]; push_cast; field_simp; ring
      have hpos : (0 : ℝ) < 256 * (dDen : ℝ) * (2 : ℝ) ^ nOdd := by positivity
      exact nonpos_of_mul_nonpos_left (by linarith) hpos
    have hF_δ : F δ ≤ 0 := by
      by_cases hmk1 : (mkInt : ℤ) ≤ ((2 ^ nOdd : ℕ) : ℤ)
      · have hMU1 : M_U ≤ 1 := by
          dsimp only [M_U]; rw [div_le_one hsc_pos]; exact_mod_cast hmk1
        have hdiff : F δ - F dLo = (δ - dLo) * ((M_U - 1) + ((m4 : ℝ) / 16 + (m6 : ℝ) / 64) * (M_U - 2)) := by
          dsimp only [F]; ring
        have hslope : (M_U - 1) + ((m4 : ℝ) / 16 + (m6 : ℝ) / 64) * (M_U - 2) ≤ 0 := by
          have hposm : (0 : ℝ) ≤ (m4 : ℝ) / 16 + (m6 : ℝ) / 64 := by positivity
          have hmul_np : ((m4 : ℝ) / 16 + (m6 : ℝ) / 64) * (M_U - 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hposm (by linarith)
          linarith
        have hprod_np : (δ - dLo) * ((M_U - 1) + ((m4 : ℝ) / 16 + (m6 : ℝ) / 64) * (M_U - 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hslope
        linarith
      · simp only [hmk1, ↓reduceIte] at hdirHi
        have hF_hi : F dHi ≤ 0 := by
          have hR : (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ)) * 256 +
              (m4 : ℤ) * (((abInt : ℤ) + 2 * (mkInt : ℤ)) + 4 * (dDen : ℤ) * (mkInt : ℤ) - 2 * (((dNum : ℤ) + 2) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) * 16 +
              (m6 : ℤ) * (((abInt : ℤ) + 2 * (mkInt : ℤ)) + 6 * (dDen : ℤ) * (mkInt : ℤ) - 2 * (((dNum : ℤ) + 2) + 6 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) * 4 : ℝ) ≤
              (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) * 256 : ℝ) := by exact_mod_cast hdirHi
          have hscale : F dHi * (256 * (dDen : ℝ) * (2 : ℝ) ^ nOdd) =
              (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ)) * 256 +
              (m4 : ℤ) * (((abInt : ℤ) + 2 * (mkInt : ℤ)) + 4 * (dDen : ℤ) * (mkInt : ℤ) - 2 * (((dNum : ℤ) + 2) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) * 16 +
              (m6 : ℤ) * (((abInt : ℤ) + 2 * (mkInt : ℤ)) + 6 * (dDen : ℤ) * (mkInt : ℤ) - 2 * (((dNum : ℤ) + 2) + 6 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) * 4 : ℝ) -
              (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) * 256 : ℝ) := by
            dsimp only [F, d0R]; rw [hU_hi]; dsimp only [dHi, M_U]; push_cast; field_simp; ring
          have hpos : (0 : ℝ) < 256 * (dDen : ℝ) * (2 : ℝ) ^ nOdd := by positivity
          exact nonpos_of_mul_nonpos_left (by linarith) hpos
        have hgap : (0 : ℝ) < dHi - dLo := by
          dsimp only [dHi, dLo]; push_cast; rw [← sub_div, show (dNum : ℝ) + 2 - (dNum : ℝ) = 2 by ring]; positivity
        have haff : (dHi - dLo) * F δ = (dHi - δ) * F dLo + (δ - dLo) * F dHi := by
          dsimp only [F]; ring
        have hle0 : (dHi - δ) * F dLo + (δ - dLo) * F dHi ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hF_lo)
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hF_hi)
        exact nonpos_of_mul_nonpos_right (by linarith) hgap
    dsimp only [F] at hF_δ
    linarith [hdedup, hsum_drop, hsum_split, hE4_le, hE6_le, hd0_le]
  · -- Aggregate `se_agg` branch!
    clear hchk
    have hse_ne : ¬ (seAggNum = 0 ∧ seAggConst = 0) := fun h => by simp [h] at hagg
    simp only [hse_ne, ↓reduceIte] at hagg
    rcases hagg with ⟨haggLo, haggHi⟩
    have hse_ge : ((seAggNum : ℝ) * δ + (seAggConst : ℝ)) / 8 ≤
        ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := hse_agg.resolve_left hse_ne
    -- For every `e ∈ Epos`: `(S_K + w(e)*M_K - 2*(δ + w(e))) / 2^w(e) ≤ (2*(δ + w(e))/2^w(e)) * ((S_K + 4*M_K)/(2*(δ + 4)) - 1)`:
    have hfactor_le : ∀ e ∈ Epos,
        (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) ≤
        (2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) * ((S_K + 4 * M_K) / (2 * (δ + 4)) - 1) := by
      intro e he
      have hw4 : (4 : ℝ) ≤ (l1Weight e : ℝ) := by exact_mod_cast hEpos_ge4 e he
      have hden_pos : (0 : ℝ) < 2 * (δ + 4) := by linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l1Weight e := by positivity
      suffices h : (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) * (2 * (δ + 4)) ≤
          2 * (δ + (l1Weight e : ℝ)) * (S_K + 4 * M_K - 2 * (δ + 4)) by
        have h1 : (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) / (2 : ℝ) ^ l1Weight e ≤
            (2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) * ((S_K + 4 * M_K - 2 * (δ + 4)) / (2 * (δ + 4))) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hden_pos)]
          nlinarith
        have h2 : (S_K + 4 * M_K) / (2 * (δ + 4)) - 1 = (S_K + 4 * M_K - 2 * (δ + 4)) / (2 * (δ + 4)) := by
          field_simp
        rw [h2, one_div_mul_eq_div]; exact h1
      have hid : 2 * (δ + (l1Weight e : ℝ)) * (S_K + 4 * M_K - 2 * (δ + 4)) -
          (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) * (2 * (δ + 4)) =
          2 * ((l1Weight e : ℝ) - 4) * (S_K - δ * M_K) := by ring
      nlinarith
    have hsum_e_le : ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) ≤
        ((S_K + 4 * M_K) / (2 * (δ + 4)) - 1) *
          (∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) - d0R := by
      have hsub1 : ∀ e, (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e) =
          (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) -
          D0 e / (2 : ℝ) ^ l1Weight e := fun e => by ring
      simp_rw [hsub1, Finset.sum_sub_distrib]
      have h1 : ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) * (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ))) ≤
          ((S_K + 4 * M_K) / (2 * (δ + 4)) - 1) * ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => le_trans (hfactor_le e he) (le_of_eq (mul_comm _ _))
      have h2 : d0R ≤ ∑ e ∈ Epos, D0 e / (2 : ℝ) ^ l1Weight e :=
        le_trans hd0_le (Finset.sum_le_sum_of_subset_of_nonneg hE0_sub fun e _ _ => div_nonneg (hD0_nn e) (by positivity))
      linarith
    have hfac_mono : (S_K + 4 * M_K) / (2 * (δ + 4)) - 1 ≤
        ((dLo * M_U + W_U) + 4 * M_U) / (2 * (dLo + 4)) - 1 := by
      have h1 : (S_K + 4 * M_K) / (2 * (δ + 4)) ≤ (U + 4 * M_U) / (2 * (δ + 4)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (U + 4 * M_U) / (2 * (δ + 4)) = M_U / 2 + W_U / (2 * (δ + 4)) := by
        dsimp only [U]; field_simp; ring
      have h3 : ((dLo * M_U + W_U) + 4 * M_U) / (2 * (dLo + 4)) = M_U / 2 + W_U / (2 * (dLo + 4)) := by
        have hne : dLo + 4 ≠ 0 := by dsimp only [dLo]; positivity
        field_simp [hne]; ring
      have h4 : W_U / (2 * (δ + 4)) ≤ W_U / (2 * (dLo + 4)) :=
        div_le_div_of_nonneg_left hWU_nn (by positivity) (by linarith)
      linarith
    have hfac_lo_le0 : ((dLo * M_U + W_U) + 4 * M_U) / (2 * (dLo + 4)) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]; linarith
    set seAggLoR : ℝ := ((seAggNum : ℝ) * dLo + (seAggConst : ℝ)) / 8
    have hse_lo_le : seAggLoR ≤ ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := by
      rw [← hE_sum]
      refine le_trans ?_ hse_ge
      dsimp only [seAggLoR]
      have hnn : (0 : ℝ) ≤ (seAggNum : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hse_lo_nn : 0 ≤ seAggLoR := by dsimp only [seAggLoR]; positivity
    have hprod_le : ((S_K + 4 * M_K) / (2 * (δ + 4)) - 1) *
        (∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
        (((dLo * M_U + W_U) + 4 * M_U) / (2 * (dLo + 4)) - 1) * seAggLoR := by
      have hEpos_nn : 0 ≤ ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e :=
        Finset.sum_nonneg fun e _ => by positivity
      nlinarith
    -- Check the affine bound `G(t) = (t*M_U + W_U - d0R - t) + facLo * seAggLoR ≤ 0` on `[dLo, dHi]`:
    set facLo : ℝ := ((dLo * M_U + W_U) + 4 * M_U) / (2 * (dLo + 4)) - 1
    let G : ℝ → ℝ := fun t => (t * M_U + W_U - d0R - t) + facLo * seAggLoR
    have hpow_split : (2 : ℝ) ^ nOdd = 8 * (2 : ℝ) ^ (nOdd - 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]; congr 1; omega
    have hseAggZ_eq : ((((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ) : ℤ) : ℝ) =
        seAggLoR * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
      dsimp only [seAggLoR, dLo]; rw [hpow_split]; push_cast; field_simp
    have hdenLoZ_eq : ((2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ) : ℤ) : ℝ) =
        (2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
      dsimp only [dLo]; push_cast; field_simp
    have hnet4LoZ_eq : (net4LoZ : ℝ) =
        (facLo * (2 * (dLo + 4))) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
      dsimp only [facLo, net4LoZ]
      have hden_ne : 2 * (dLo + 4) ≠ 0 := by positivity
      rw [sub_mul, div_mul_cancel₀ _ hden_ne, one_mul, hU_lo]
      dsimp only [dLo, M_U]; push_cast; field_simp; ring
    have hG_lo : G dLo ≤ 0 := by
      have hR : (((abInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
          net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) ≤
          ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) := by
        dsimp only [net4LoZ]; exact_mod_cast haggLo
      have hscale : G dLo * ((2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ^ 2) =
          (((abInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
          net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) -
          ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) := by
        have h1 : (((abInt : ℤ) - (d0Int : ℤ) : ℤ) : ℝ) - ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) : ℝ) =
            (dLo * M_U + W_U - d0R - dLo) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
          rw [hU_lo]; dsimp only [d0R, dLo]; push_cast; field_simp
        have h2 : (((abInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
            net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) -
            ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) =
            ((((abInt : ℤ) - (d0Int : ℤ) : ℤ) : ℝ) - ((dNum : ℤ) * ((2 ^ nOdd : ℕ) : ℤ) : ℝ)) *
              ((2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ) : ℤ) : ℝ) +
            (net4LoZ : ℝ) *
              ((((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [h2, h1, hdenLoZ_eq, hnet4LoZ_eq, hseAggZ_eq]
        dsimp only [G]; ring
      have hpos : (0 : ℝ) < (2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ^ 2 := by positivity
      exact nonpos_of_mul_nonpos_left (by linarith) hpos
    have hG_δ : G δ ≤ 0 := by
      by_cases hmk1 : (mkInt : ℤ) ≤ ((2 ^ nOdd : ℕ) : ℤ)
      · have hMU1 : M_U ≤ 1 := by
          dsimp only [M_U]; rw [div_le_one hsc_pos]; exact_mod_cast hmk1
        have hdiff : G δ - G dLo = (δ - dLo) * (M_U - 1) := by dsimp only [G]; ring
        have hnp : (δ - dLo) * (M_U - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      · simp only [hmk1, ↓reduceIte] at haggHi
        have hG_hi : G dHi ≤ 0 := by
          have hR : (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
              net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) ≤
              (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) := by
            dsimp only [net4LoZ]; exact_mod_cast haggHi
          have hscale : G dHi * ((2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ^ 2) =
              (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
              net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) -
              (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) := by
            have h1 : (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ) : ℤ) : ℝ) - (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) : ℝ) =
                (dHi * M_U + W_U - d0R - dHi) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
              rw [hU_hi]; dsimp only [d0R, dHi]; push_cast; field_simp
            have h2 : (((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) +
                net4LoZ * (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) : ℝ) -
                (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ)) : ℝ) =
                ((((abInt : ℤ) + 2 * (mkInt : ℤ) - (d0Int : ℤ) : ℤ) : ℝ) - (((dNum : ℤ) + 2) * ((2 ^ nOdd : ℕ) : ℤ) : ℝ)) *
                  ((2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * ((2 ^ nOdd : ℕ) : ℤ) : ℤ) : ℝ) +
                (net4LoZ : ℝ) *
                  ((((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ) : ℤ) : ℝ) := by
              push_cast; ring
            rw [h2, h1, hdenLoZ_eq, hnet4LoZ_eq, hseAggZ_eq]
            dsimp only [G]; ring
          have hpos : (0 : ℝ) < (2 * (dLo + 4)) * ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ^ 2 := by positivity
          exact nonpos_of_mul_nonpos_left (by linarith) hpos
        have hgap : (0 : ℝ) < dHi - dLo := by
          dsimp only [dHi, dLo]; push_cast; rw [← sub_div, show (dNum : ℝ) + 2 - (dNum : ℝ) = 2 by ring]; positivity
        have haff : (dHi - dLo) * G δ = (dHi - δ) * G dLo + (δ - dLo) * G dHi := by
          dsimp only [G]; ring
        have hle0 : (dHi - δ) * G dLo + (δ - dLo) * G dHi ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hG_lo)
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hG_hi)
        exact nonpos_of_mul_nonpos_right (by linarith) hgap
    dsimp only [G] at hG_δ
    linarith [hdedup, hsum_e_le, hprod_le]

end DedupExactMk

/-! ## §3. Theorem V5-2: `normSq_two_false`, `normSq_four_imp_ternary_even`, `normSq_six_sum_odd_ternary_imp_E6` -/

section NormSqLemmas

/-- Exact integer squared Euclidean norm `∑ i, (z i)^2` (as a `ℕ`). -/
def intNormSq {a : ℕ} (z : Fin a → ℤ) : ℕ :=
  ∑ i : Fin a, (z i).natAbs ^ 2

/-- Exact integer dot product `∑ i, x i * y i`. -/
def dotZ {a : ℕ} (x y : Fin a → ℤ) : ℤ :=
  ∑ i : Fin a, x i * y i

lemma intNormSq_eq_dotZ {a : ℕ} (z : Fin a → ℤ) :
    (intNormSq z : ℤ) = dotZ z z := by
  unfold intNormSq dotZ
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

lemma intNormSq_eq_l1Weight_of_ternary {a : ℕ} {z : Fin a → ℤ}
    (ht : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1) :
    intNormSq z = l1Weight z := by
  unfold intNormSq l1Weight
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ht i with h | h | h <;> simp [h]

/-- **Theorem V5-2a (`normSq_two_false`):**
No nonzero integer relation `z ⊥ v` (for positive injective `v`) can have `‖z‖₂² ≤ 2`. -/
theorem normSq_two_false {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {z : Fin a → ℤ} (hz_orth : ∑ i : Fin a, z i * (v i : ℤ) = 0)
    (hz_ne : z ≠ 0) (hz_sq : intNormSq z ≤ 2) : False := by
  have ht : ∀ i : Fin a, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
    have hi : (z i).natAbs ^ 2 ≤ intNormSq z :=
      Finset.single_le_sum (f := fun j : Fin a => (z j).natAbs ^ 2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : (z i).natAbs ≤ 1 := by nlinarith
    omega
  have hz_rel : z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨ht, hz_orth⟩
  have hwt : l1Weight z ≤ 2 := by rw [← intNormSq_eq_l1Weight_of_ternary ht]; exact hz_sq
  have h3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hz_rel hz_ne
  omega

/-- **Theorem V5-2b (`normSq_four_imp_ternary_even`):**
Every integer relation `z ⊥ v` (for positive injective `v`) with `‖z‖₂² = 4` is ternary even of weight `4`. -/
theorem normSq_four_imp_ternary_even {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i)
    {z : Fin a → ℤ} (hz_orth : ∑ i : Fin a, z i * (v i : ℤ) = 0)
    (hz_sq : intNormSq z = 4) :
    z ∈ ternaryRels v ∧ l1Weight z = 4 := by
  have ht : ∀ i : Fin a, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
    by_contra hnot
    have hge2 : 2 ≤ (z i).natAbs := by omega
    have hsq_ge4 : 4 ≤ (z i).natAbs ^ 2 := by nlinarith
    have hle4 : (z i).natAbs ^ 2 ≤ intNormSq z :=
      Finset.single_le_sum (f := fun j : Fin a => (z j).natAbs ^ 2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsq_eq4 : (z i).natAbs ^ 2 = 4 := by omega
    have hrest0 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs ^ 2 = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin a => (z j).natAbs ^ 2) (Finset.mem_univ i)
      unfold intNormSq at hz_sq; omega
    have hzero_other : ∀ j : Fin a, j ≠ i → z j = 0 := fun j hne => by
      have hj : (z j).natAbs ^ 2 = 0 :=
        Nat.eq_zero_of_le_zero (hrest0 ▸ Finset.single_le_sum (f := fun k : Fin a => (z k).natAbs ^ 2) (fun k _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩))
      have : (z j).natAbs = 0 := by nlinarith
      exact Int.natAbs_eq_zero.mp this
    have hsum_single : ∑ j : Fin a, z j * (v j : ℤ) = z i * (v i : ℤ) := by
      rw [Finset.sum_eq_single i]
      · intro j _ hne; simp [hzero_other j hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_single] at hz_orth
    have hvi : (v i : ℤ) ≠ 0 := by have := hv_pos i; omega
    have hzi : z i = 0 := (mul_eq_zero.mp hz_orth).resolve_right hvi
    simp [hzi] at hge2
  refine ⟨mem_ternaryRels.mpr ⟨ht, hz_orth⟩, ?_⟩
  rw [← intNormSq_eq_l1Weight_of_ternary ht, hz_sq]

/-- **Theorem V5-2c (`normSq_six_sum_odd_ternary_imp_E6`):**
If `‖w‖₂² = 6`, `h` is ternary, and `h + w` is ternary with `l1Weight (h + w) > l1Weight h + 2`,
then `w` MUST be ternary of weight `6` (`w ∈ E_6` when `w ⊥ v`). -/
theorem normSq_six_sum_odd_ternary_imp_E6 {a : ℕ} {h w : Fin a → ℤ}
    (hw_sq : intNormSq w = 6)
    (hh_ter : ∀ i, h i = -1 ∨ h i = 0 ∨ h i = 1)
    (hx_ter : ∀ i, (h + w) i = -1 ∨ (h + w) i = 0 ∨ (h + w) i = 1)
    (hwt_gt : l1Weight h + 2 < l1Weight (h + w)) :
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ l1Weight w = 6 := by
  have hw_ter : ∀ i : Fin a, w i = -1 ∨ w i = 0 ∨ w i = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    have hu_ge2 : 2 ≤ (w u).natAbs := by omega
    have hu_le6 : (w u).natAbs ^ 2 ≤ 6 := by
      rw [← hw_sq]; exact Finset.single_le_sum (f := fun j : Fin a => (w j).natAbs ^ 2) (fun j _ => Nat.zero_le _) (Finset.mem_univ u)
    have hu_eq2 : (w u).natAbs = 2 := by nlinarith
    have hu_sq : (w u).natAbs ^ 2 = 4 := by rw [hu_eq2]; norm_num
    have hrest : ∑ j ∈ Finset.univ.erase u, (w j).natAbs ^ 2 = 2 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin a => (w j).natAbs ^ 2) (Finset.mem_univ u)
      unfold intNormSq at hw_sq; omega
    have hsupp_er : ((supp w).erase u).card ≤ 2 := by
      have hle : ((supp w).erase u).card ≤ ∑ j ∈ (supp w).erase u, (w j).natAbs ^ 2 := by
        calc ((supp w).erase u).card = ∑ _j ∈ (supp w).erase u, 1 := by simp
          _ ≤ ∑ j ∈ (supp w).erase u, (w j).natAbs ^ 2 := Finset.sum_le_sum fun j hj => by
              have hnz : w j ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
              have : 1 ≤ (w j).natAbs := Int.natAbs_pos.mpr hnz
              nlinarith
      have hsub : (supp w).erase u ⊆ Finset.univ.erase u :=
        Finset.erase_subset_erase u (Finset.subset_univ _)
      exact le_trans hle (le_trans (Finset.sum_le_sum_of_subset hsub) (le_of_eq hrest))
    have hu_supp_w : u ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
    have hsupp_w_le3 : (supp w).card ≤ 3 := by
      have := Finset.card_erase_add_one hu_supp_w; omega
    have hu_supp_h : u ∈ supp h := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      have hxu := hx_ter u
      simp only [Pi.add_apply] at hxu
      omega
    have hu_inter : u ∈ supp h ∩ supp w := Finset.mem_inter.mpr ⟨hu_supp_h, hu_supp_w⟩
    have hinter_ge1 : 1 ≤ (supp h ∩ supp w).card := Finset.card_pos.mpr ⟨u, hu_inter⟩
    have hunion : (supp h ∪ supp w).card + (supp h ∩ supp w).card = (supp h).card + (supp w).card :=
      Finset.card_union_add_card_inter _ _
    have hsub_x : supp (h + w) ⊆ supp h ∪ supp w := by
      intro i hi
      have hnz : h i + w i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra h0; push Not at h0; exact hnz (by omega)
    have hc_h : (supp h).card = l1Weight h := supp_card_eq_l1Weight (mem_ternaryBox.mpr hh_ter)
    have hc_x : (supp (h + w)).card = l1Weight (h + w) := supp_card_eq_l1Weight (mem_ternaryBox.mpr hx_ter)
    have hle_x : l1Weight (h + w) ≤ (supp h ∪ supp w).card := by rw [← hc_x]; exact Finset.card_le_card hsub_x
    omega
  exact ⟨hw_ter, by rw [← intNormSq_eq_l1Weight_of_ternary hw_ter, hw_sq]⟩

end NormSqLemmas

/-! ## §4. Theorems V5-3 & V5-4: Orthogonal `O_3` Pair Geometry & Non-Ternarity -/

section Orth3Lemmas

lemma dotZ_eq_sum_inter {a : ℕ} {x y : Fin a → ℤ} :
    dotZ x y = ∑ i ∈ supp x ∩ supp y, x i * y i := by
  unfold dotZ
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp only [Finset.mem_inter, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
  rcases hi with hx | hy
  · simp [hx]
  · simp [hy]

/-- Two orthogonal `O_3` ternary vectors have support intersection of cardinality `0` or `2`. -/
theorem orth3_supp_inter_zero_or_two {a : ℕ} {h0 h1 : Fin a → ℤ}
    (h0_ter : ∀ i, h0 i = -1 ∨ h0 i = 0 ∨ h0 i = 1) (h0_wt : l1Weight h0 = 3)
    (h1_ter : ∀ i, h1 i = -1 ∨ h1 i = 0 ∨ h1 i = 1)
    (hdot : dotZ h0 h1 = 0) :
    Disjoint (supp h0) (supp h1) ∨ (supp h0 ∩ supp h1).card = 2 := by
  classical
  have hc0 : (supp h0).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h0_ter), h0_wt]
  let I := supp h0 ∩ supp h1
  have hle3 : I.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hc0)
  have hpm : ∀ i ∈ I, h0 i * h1 i = 1 ∨ h0 i * h1 i = -1 := fun i hi => by
    have hz0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    have hz1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    rcases h0_ter i with a0 | a0 | a0 <;> rcases h1_ter i with b0 | b0 | b0 <;> simp_all
  let Ip := I.filter fun i => h0 i * h1 i = 1
  let Im := I.filter fun i => h0 i * h1 i = -1
  have hsplit : I = Ip ∪ Im := by
    ext i; simp only [Ip, Im, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hi => by rcases hpm i hi with h | h; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩,
      fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
  have hdisj_pm : Disjoint Ip Im := Finset.disjoint_left.mpr fun i ha hb => by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
  have hsum_eq : (Ip.card : ℤ) - (Im.card : ℤ) = 0 := by
    have hd1 : dotZ h0 h1 = ∑ i ∈ I, h0 i * h1 i := dotZ_eq_sum_inter
    rw [hsplit, Finset.sum_union hdisj_pm] at hd1
    have hp : ∑ i ∈ Ip, h0 i * h1 i = (Ip.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm : ∑ i ∈ Im, h0 i * h1 i = -(Im.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hp, hm] at hd1; linarith
  have hcard_eq : I.card = Ip.card + Im.card := by rw [hsplit, Finset.card_union_of_disjoint hdisj_pm]
  have hIp_eq_Im : Ip.card = Im.card := by omega
  have hcases : I.card = 0 ∨ I.card = 2 := by omega
  rcases hcases with h0' | h2'
  · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0'))
  · exact Or.inr h2'

/-- Helper: extract the two overlap coordinates `{u, w}` of orthogonal `O_3` vectors with `|S0 ∩ S1| = 2`,
where `h0 u = s1 * h1 u` and `h0 w = -(s1 * h1 w)`. -/
lemma orth3_overlap2_coords {a : ℕ} {h0 h1 : Fin a → ℤ}
    (h0_ter : ∀ i, h0 i = -1 ∨ h0 i = 0 ∨ h0 i = 1)
    (h1_ter : ∀ i, h1 i = -1 ∨ h1 i = 0 ∨ h1 i = 1)
    (hdot : dotZ h0 h1 = 0) (hov : (supp h0 ∩ supp h1).card = 2)
    {s1 : ℤ} (hs1 : s1 = 1 ∨ s1 = -1) :
    ∃ u w : Fin a, u ≠ w ∧ supp h0 ∩ supp h1 = {u, w} ∧
      h0 u = s1 * h1 u ∧ h0 w = -(s1 * h1 w) ∧ h0 u ≠ 0 ∧ h0 w ≠ 0 := by
  obtain ⟨x, y, hxy, hI⟩ := Finset.card_eq_two.mp hov
  have hsum : h0 x * h1 x + h0 y * h1 y = 0 := by
    have hd1 := dotZ_eq_sum_inter (x := h0) (y := h1)
    rw [hdot, hI, Finset.sum_pair hxy] at hd1; exact hd1.symm
  have hx_mem : x ∈ supp h0 ∩ supp h1 := by rw [hI]; exact Finset.mem_insert_self x {y}
  have hy_mem : y ∈ supp h0 ∩ supp h1 := by rw [hI]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hx0 : h0 x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_mem).1).2
  have hx1 : h1 x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_mem).2).2
  have hy0 : h0 y ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_mem).1).2
  have hy1 : h1 y ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_mem).2).2
  have hx_pm : h0 x = s1 * h1 x ∨ h0 x = -(s1 * h1 x) := by
    rcases hs1 with rfl | rfl <;> rcases h0_ter x with a1 | a1 | a1 <;> rcases h1_ter x with b1 | b1 | b1 <;> omega
  rcases hx_pm with heqx | hnegx
  · refine ⟨x, y, hxy, hI, heqx, ?_, hx0, hy0⟩
    rcases hs1 with rfl | rfl <;> rcases h0_ter x with a1 | a1 | a1 <;> rcases h1_ter x with b1 | b1 | b1 <;>
      rcases h0_ter y with a2 | a2 | a2 <;> rcases h1_ter y with b2 | b2 | b2 <;>
      simp [a1, b1, a2, b2] at hsum hx0 hx1 hy0 hy1 heqx ⊢
  · refine ⟨y, x, hxy.symm, by rw [hI, Finset.pair_comm], ?_, hnegx, hy0, hx0⟩
    rcases hs1 with rfl | rfl <;> rcases h0_ter x with a1 | a1 | a1 <;> rcases h1_ter x with b1 | b1 | b1 <;>
      rcases h0_ter y with a2 | a2 | a2 <;> rcases h1_ter y with b2 | b2 | b2 <;>
      simp [a1, b1, a2, b2] at hsum hx0 hx1 hy0 hy1 hnegx ⊢

/-- **Theorem V5-3a (`orth3_at_least_two_disjoint_pairs`):**
Among 3 pairwise-orthogonal `O_3(v)` vectors `h0, h1, h2` (for positive `v`), at most ONE pair can
have overlapping supports — hence at least TWO of the three pairs have disjoint supports! -/
theorem orth3_at_least_two_disjoint_pairs {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i)
    {h0 h1 h2 : Fin a → ℤ}
    (h0_r : h0 ∈ ternaryRels v) (h0_wt : l1Weight h0 = 3)
    (h1_r : h1 ∈ ternaryRels v) (h1_wt : l1Weight h1 = 3)
    (h2_r : h2 ∈ ternaryRels v) (h2_wt : l1Weight h2 = 3)
    (hdot01 : dotZ h0 h1 = 0) (hdot02 : dotZ h0 h2 = 0) (hdot12 : dotZ h1 h2 = 0) :
    (Disjoint (supp h0) (supp h1) ∧ Disjoint (supp h0) (supp h2)) ∨
    (Disjoint (supp h0) (supp h1) ∧ Disjoint (supp h1) (supp h2)) ∨
    (Disjoint (supp h0) (supp h2) ∧ Disjoint (supp h1) (supp h2)) := by
  -- Show it is impossible for TWO pairs (WLOG `(h0, h1)` and `(h0, h2)`) to both overlap!
  have hno_two : ∀ (x y z : Fin a → ℤ),
      x ∈ ternaryRels v → l1Weight x = 3 →
      y ∈ ternaryRels v → l1Weight y = 3 →
      z ∈ ternaryRels v → l1Weight z = 3 →
      dotZ x y = 0 → dotZ x z = 0 → dotZ y z = 0 →
      (supp x ∩ supp y).card = 2 → (supp x ∩ supp z).card = 2 → False := by
    intro x y z hx hx_w hy hy_w hz hz_w hxy hxz hyz hov1 hov2
    have hxt := (mem_ternaryRels.mp hx).1
    have hyt := (mem_ternaryRels.mp hy).1
    have hzt := (mem_ternaryRels.mp hz).1
    have hcx : (supp x).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hxt), hx_w]
    have hcy : (supp y).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hyt), hy_w]
    have hcz : (supp z).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hzt), hz_w]
    obtain ⟨u1, w1, huw1, hI1, hxy_u, hxy_w, hxu1, hxw1⟩ :=
      orth3_overlap2_coords hxt hyt hxy hov1 (Or.inl rfl)
    obtain ⟨u2, w2, huw2, hI2, hxz_u, hxz_w, hxu2, hxw2⟩ :=
      orth3_overlap2_coords hxt hzt hxz hov2 (Or.inl rfl)
    simp only [one_mul] at hxy_u hxy_w hxz_u hxz_w
    by_cases hsame : supp x ∩ supp y = supp x ∩ supp z
    · -- Case 1: `supp x ∩ supp y = supp x ∩ supp z = {u1, w1}` -> `y·z = ±2 + {-1,0,1} ≠ 0`!
      have hu1_in : u1 ∈ supp y ∩ supp z := by
        have h1 : u1 ∈ supp x ∩ supp y := hI1 ▸ Finset.mem_insert_self u1 {w1}
        have h2 : u1 ∈ supp x ∩ supp z := hsame ▸ h1
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have hw1_in : w1 ∈ supp y ∩ supp z := by
        have h1 : w1 ∈ supp x ∩ supp y := hI1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
        have h2 : w1 ∈ supp x ∩ supp z := hsame ▸ h1
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have hpair_sub : ({u1, w1} : Finset (Fin a)) ⊆ supp y ∩ supp z := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact hu1_in; exact hw1_in
      -- Since `x u1 = y u1`, `x w1 = -y w1` and `x · z = 0` on `{u1, w1}`:
      have hxz_sum : x u1 * z u1 + x w1 * z w1 = 0 := by
        have h1 := dotZ_eq_sum_inter (x := x) (y := z)
        rw [hxz, ← hsame, hI1, Finset.sum_pair huw1] at h1; exact h1.symm
      have hyz_pair : y u1 * z u1 = y w1 * z w1 ∧ (y w1 * z w1 = 1 ∨ y w1 * z w1 = -1) := by
        have hzu1 : z u1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1_in).2).2
        have hzw1 : z w1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1_in).2).2
        have h1 : y u1 * z u1 = x u1 * z u1 := by rw [← hxy_u]
        have h2 : y w1 * z w1 = -(x w1 * z w1) := by
          have : y w1 = -x w1 := by omega
          rw [this]; ring
        have h3 : y u1 * z u1 = y w1 * z w1 := by linarith
        refine ⟨h3, ?_⟩
        rcases hyt w1 with a1 | a1 | a1 <;> rcases hzt w1 with c1 | c1 | c1 <;>
          first | omega | (rw [a1, c1]; norm_num)
      -- Outside `{u1, w1}`, `supp y \ {u1, w1}` has cardinality `3 - 2 = 1`, so `|∑_{i ∉ {u1,w1}} y i * z i| ≤ 1`!
      have hrest_sub : (supp y ∩ supp z) \ {u1, w1} ⊆ supp y \ {u1, w1} :=
        Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl
      have hsub_y : ({u1, w1} : Finset (Fin a)) ⊆ supp y := Finset.Subset.trans hpair_sub Finset.inter_subset_left
      have hcard_rest : ((supp y ∩ supp z) \ {u1, w1}).card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub_y
        rw [Finset.card_pair huw1, hcy] at h1
        exact le_trans (Finset.card_le_card hrest_sub) (by omega)
      have hsum_yz : dotZ y z = (y u1 * z u1 + y w1 * z w1) +
          ∑ i ∈ (supp y ∩ supp z) \ {u1, w1}, y i * z i := by
        rw [dotZ_eq_sum_inter, ← Finset.sum_sdiff hpair_sub, Finset.sum_pair huw1]; ring
      have hrest_abs : |∑ i ∈ (supp y ∩ supp z) \ {u1, w1}, y i * z i| ≤ 1 := by
        calc |∑ i ∈ (supp y ∩ supp z) \ {u1, w1}, y i * z i|
            ≤ ∑ i ∈ (supp y ∩ supp z) \ {u1, w1}, |y i * z i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ (supp y ∩ supp z) \ {u1, w1}, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
              rcases hyt i with a1 | a1 | a1 <;> rcases hzt i with b1 | b1 | b1 <;> simp [a1, b1]
          _ = (((supp y ∩ supp z) \ {u1, w1}).card : ℤ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard_rest
      rw [hyz, hyz_pair.1] at hsum_yz
      rcases hyz_pair.2 with h1 | h1 <;> rw [h1] at hsum_yz <;>
        rcases abs_le.mp hrest_abs with ⟨hlo, hhi⟩ <;> omega
    · -- Case 2: `supp x ∩ supp y ≠ supp x ∩ supp z`, both 2-subsets of the 3-set `supp x`!
      -- So `supp x = {p, q, r}` with `supp x ∩ supp y = {p, q}`, `supp x ∩ supp z = {p, r}`!
      have hinter_card : ((supp x ∩ supp y) ∩ (supp x ∩ supp z)).card = 1 := by
        have hu_sub : (supp x ∩ supp y) ∪ (supp x ∩ supp z) ⊆ supp x :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hu_le3 : ((supp x ∩ supp y) ∪ (supp x ∩ supp z)).card ≤ 3 := le_trans (Finset.card_le_card hu_sub) (le_of_eq hcx)
        have hadd := Finset.card_union_add_card_inter (supp x ∩ supp y) (supp x ∩ supp z)
        have hne2 : ((supp x ∩ supp y) ∩ (supp x ∩ supp z)).card ≠ 2 := fun h2 => by
          have heq1 : (supp x ∩ supp y) ∩ (supp x ∩ supp z) = supp x ∩ supp y :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heq2 : (supp x ∩ supp y) ∩ (supp x ∩ supp z) = supp x ∩ supp z :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hsame (heq1.symm.trans heq2)
        have hle2 : ((supp x ∩ supp y) ∩ (supp x ∩ supp z)).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hov1)
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hinter_card
      have hp_xy : p ∈ supp x ∩ supp y := (Finset.mem_inter.mp (hp_eq ▸ Finset.mem_singleton_self p)).1
      have hp_xz : p ∈ supp x ∩ supp z := (Finset.mem_inter.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
      have hq_ex : ((supp x ∩ supp y).erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_xy, hov1]
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hq_ex
      have hr_ex : ((supp x ∩ supp z).erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_xz, hov2]
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hr_ex
      have hq_xy : q ∈ supp x ∩ supp y := Finset.mem_of_mem_erase (hq_eq ▸ Finset.mem_singleton_self q)
      have hq_nep : q ≠ p := Finset.ne_of_mem_erase (hq_eq ▸ Finset.mem_singleton_self q)
      have hr_xz : r ∈ supp x ∩ supp z := Finset.mem_of_mem_erase (hr_eq ▸ Finset.mem_singleton_self r)
      have hr_nep : r ≠ p := Finset.ne_of_mem_erase (hr_eq ▸ Finset.mem_singleton_self r)
      have hq_nxz : q ∉ supp x ∩ supp z := fun h =>
        hq_nep (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨hq_xy, h⟩))
      have hr_nxy : r ∉ supp x ∩ supp y := fun h =>
        hr_nep (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨h, hr_xz⟩))
      have hqr : q ≠ r := fun h => hq_nxz (h ▸ hr_xz)
      have hxy_set : supp x ∩ supp y = {p, q} := by
        rw [← Finset.insert_erase hp_xy, hq_eq]
      have hxz_set : supp x ∩ supp z = {p, r} := by
        rw [← Finset.insert_erase hp_xz, hr_eq]
      have hx_set : supp x = {p, q, r} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hp_xy).1
          · exact (Finset.mem_inter.mp hq_xy).1
          · exact (Finset.mem_inter.mp hr_xz).1
        · rw [hcx, Finset.card_insert_of_notMem (by simp [hq_nep.symm, hr_nep.symm]), Finset.card_pair hqr]
      -- `y` has 1 remaining support element `d ∉ {p, q}` and `z` has 1 remaining support element `e ∉ {p, r}`!
      have hp_yz : p ∈ supp y ∩ supp z := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp_xy).2, (Finset.mem_inter.mp hp_xz).2⟩
      have hyz_ov2 : (supp y ∩ supp z).card = 2 := by
        rcases orth3_supp_inter_zero_or_two hyt hy_w hzt hyz with hdisj | h2
        · exfalso; exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hp_yz).1 (Finset.mem_inter.mp hp_yz).2
        · exact h2
      have hd_ex : ((supp y ∩ supp z).erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_yz, hyz_ov2]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd_ex
      have hd_yz : d ∈ supp y ∩ supp z := Finset.mem_of_mem_erase (hd_eq ▸ Finset.mem_singleton_self d)
      have hd_nep : d ≠ p := Finset.ne_of_mem_erase (hd_eq ▸ Finset.mem_singleton_self d)
      have hd_neq : d ≠ q := fun h => hq_nxz (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq_xy).1, (h ▸ (Finset.mem_inter.mp hd_yz).2)⟩)
      have hd_ner : d ≠ r := fun h => hr_nxy (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr_xz).1, (h ▸ (Finset.mem_inter.mp hd_yz).1)⟩)
      have hyz_set : supp y ∩ supp z = {p, d} := by rw [← Finset.insert_erase hp_yz, hd_eq]
      have hy_set : supp y = {p, q, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hp_xy).2
          · exact (Finset.mem_inter.mp hq_xy).2
          · exact (Finset.mem_inter.mp hd_yz).1
        · rw [hcy, Finset.card_insert_of_notMem (by simp [hq_nep.symm, hd_nep.symm]), Finset.card_pair hd_neq.symm]
      have hz_set : supp z = {p, r, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hp_xz).2
          · exact (Finset.mem_inter.mp hr_xz).2
          · exact (Finset.mem_inter.mp hd_yz).2
        · rw [hcz, Finset.card_insert_of_notMem (by simp [hr_nep.symm, hd_nep.symm]), Finset.card_pair hd_ner.symm]
      -- Align signs at `p`: `sx = x p`, `sy = y p`, `sz = z p` (all `±1`), then `sx*x + sy*y + sz*z = 3 • e_p`!
      set sx := x p; set sy := y p; set sz := z p
      have hxp : sx ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp_xy).1).2
      have hyp : sy ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp_xy).2).2
      have hzp : sz ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp_xz).2).2
      have hxy_pq : x p * y p + x q * y q = 0 := by
        have h1 := dotZ_eq_sum_inter (x := x) (y := y)
        rw [hxy, hxy_set, Finset.sum_pair hq_nep.symm] at h1; exact h1.symm
      have hxz_pr : x p * z p + x r * z r = 0 := by
        have h1 := dotZ_eq_sum_inter (x := x) (y := z)
        rw [hxz, hxz_set, Finset.sum_pair hr_nep.symm] at h1; exact h1.symm
      have hyz_pd : y p * z p + y d * z d = 0 := by
        have h1 := dotZ_eq_sum_inter (x := y) (y := z)
        rw [hyz, hyz_set, Finset.sum_pair hd_nep.symm] at h1; exact h1.symm
      have hcomb_eq : ∀ t : Fin a, sx * x t + sy * y t + sz * z t = if t = p then 3 else 0 := by
        intro t
        have hnot_x : t ∉ supp x → x t = 0 := fun h => by
          by_contra hnz; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩)
        have hnot_y : t ∉ supp y → y t = 0 := fun h => by
          by_contra hnz; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩)
        have hnot_z : t ∉ supp z → z t = 0 := fun h => by
          by_contra hnz; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩)
        have hsq_p : sx * sx = 1 ∧ sy * sy = 1 ∧ sz * sz = 1 := by
          refine ⟨?_, ?_, ?_⟩
          · rcases hxt p with h | h | h <;> simp [sx, h] at hxp ⊢
          · rcases hyt p with h | h | h <;> simp [sy, h] at hyp ⊢
          · rcases hzt p with h | h | h <;> simp [sz, h] at hzp ⊢
        by_cases htp : t = p
        · subst htp; simp only [↓reduceIte]; dsimp only [sx, sy, sz] at hsq_p ⊢; linarith
        · simp only [htp, ↓reduceIte]
          by_cases htq : t = q
          · subst htq
            have hzt0 : z t = 0 := hnot_z (by rw [hz_set]; simp [htp, hqr, hd_neq.symm])
            rw [hzt0, mul_zero, add_zero]
            have hxq_ne : x t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hq_xy).1).2
            have hyq_ne : y t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hq_xy).2).2
            have hmul : (sx * x t) * (sy * y t) = -1 := by
              have h1 : (sx * x t) * (sy * y t) = (sx * sy) * (x t * y t) := by ring
              have h2 : (sx * sy) * (sx * sy) = 1 := by
                have := congrArg₂ (· * ·) hsq_p.1 hsq_p.2.1; linarith
              have h3 : x t * y t = -(sx * sy) := by dsimp only [sx, sy]; linarith
              rw [h1, h3]; linarith
            have hxt_pm : sx * x t = 1 ∨ sx * x t = -1 := by
              rcases hxt p with a1 | a1 | a1 <;> rcases hxt t with a2 | a2 | a2 <;>
                (dsimp only [sx] at hxp ⊢; rw [a1] at hxp ⊢; rw [a2] at hxq_ne ⊢; omega)
            have hyt_pm : sy * y t = 1 ∨ sy * y t = -1 := by
              rcases hyt p with b1 | b1 | b1 <;> rcases hyt t with b2 | b2 | b2 <;>
                (dsimp only [sy] at hyp ⊢; rw [b1] at hyp ⊢; rw [b2] at hyq_ne ⊢; omega)
            rcases hxt_pm with h1 | h1 <;> rcases hyt_pm with h2 | h2 <;> (rw [h1, h2] at hmul ⊢; omega)
          · by_cases htr : t = r
            · subst htr
              have hyt0 : y t = 0 := hnot_y (by rw [hy_set]; simp [htp, hqr.symm, hd_ner.symm])
              rw [hyt0, mul_zero, add_zero]
              have hxr_ne : x t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hr_xz).1).2
              have hzr_ne : z t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hr_xz).2).2
              have hmul : (sx * x t) * (sz * z t) = -1 := by
                have h1 : (sx * x t) * (sz * z t) = (sx * sz) * (x t * z t) := by ring
                have h2 : (sx * sz) * (sx * sz) = 1 := by
                  have := congrArg₂ (· * ·) hsq_p.1 hsq_p.2.2; linarith
                have h3 : x t * z t = -(sx * sz) := by dsimp only [sx, sz]; linarith
                rw [h1, h3]; linarith
              have hxt_pm : sx * x t = 1 ∨ sx * x t = -1 := by
                rcases hxt p with a1 | a1 | a1 <;> rcases hxt t with a2 | a2 | a2 <;>
                  (dsimp only [sx] at hxp ⊢; rw [a1] at hxp ⊢; rw [a2] at hxr_ne ⊢; omega)
              have hzt_pm : sz * z t = 1 ∨ sz * z t = -1 := by
                rcases hzt p with c1 | c1 | c1 <;> rcases hzt t with c2 | c2 | c2 <;>
                  (dsimp only [sz] at hzp ⊢; rw [c1] at hzp ⊢; rw [c2] at hzr_ne ⊢; omega)
              rcases hxt_pm with h1 | h1 <;> rcases hzt_pm with h2 | h2 <;> (rw [h1, h2] at hmul ⊢; omega)
            · by_cases htd : t = d
              · subst htd
                have hxt0 : x t = 0 := hnot_x (by rw [hx_set]; simp [htp, htq, htr])
                rw [hxt0, mul_zero, zero_add]
                have hyd_ne : y t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hd_yz).1).2
                have hzd_ne : z t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hd_yz).2).2
                have hmul : (sy * y t) * (sz * z t) = -1 := by
                  have h1 : (sy * y t) * (sz * z t) = (sy * sz) * (y t * z t) := by ring
                  have h2 : (sy * sz) * (sy * sz) = 1 := by
                    have := congrArg₂ (· * ·) hsq_p.2.1 hsq_p.2.2; linarith
                  have h3 : y t * z t = -(sy * sz) := by dsimp only [sy, sz]; linarith
                  rw [h1, h3]; linarith
                have hyt_pm : sy * y t = 1 ∨ sy * y t = -1 := by
                  rcases hyt p with b1 | b1 | b1 <;> rcases hyt t with b2 | b2 | b2 <;>
                    (dsimp only [sy] at hyp ⊢; rw [b1] at hyp ⊢; rw [b2] at hyd_ne ⊢; omega)
                have hzt_pm : sz * z t = 1 ∨ sz * z t = -1 := by
                  rcases hzt p with c1 | c1 | c1 <;> rcases hzt t with c2 | c2 | c2 <;>
                    (dsimp only [sz] at hzp ⊢; rw [c1] at hzp ⊢; rw [c2] at hzd_ne ⊢; omega)
                rcases hyt_pm with h1 | h1 <;> rcases hzt_pm with h2 | h2 <;> (rw [h1, h2] at hmul ⊢; omega)
              · rw [hnot_x (by rw [hx_set]; simp [htp, htq, htr]),
                    hnot_y (by rw [hy_set]; simp [htp, htq, htd]),
                    hnot_z (by rw [hz_set]; simp [htp, htr, htd])]; ring
      have hdot_v : ∑ t : Fin a, (sx * x t + sy * y t + sz * z t) * (v t : ℤ) = 0 := by
        have h1 : ∑ t : Fin a, (sx * x t + sy * y t + sz * z t) * (v t : ℤ) =
            sx * (∑ t, x t * (v t : ℤ)) + sy * (∑ t, y t * (v t : ℤ)) + sz * (∑ t, z t * (v t : ℤ)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [h1, (mem_ternaryRels.mp hx).2, (mem_ternaryRels.mp hy).2, (mem_ternaryRels.mp hz).2]; ring
      have h3v : (3 : ℤ) * (v p : ℤ) = 0 := by
        have h2 : ∑ t : Fin a, (sx * x t + sy * y t + sz * z t) * (v t : ℤ) = 3 * (v p : ℤ) := by
          simp only [hcomb_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      have hvp := hv_pos p; omega
  have h01 := orth3_supp_inter_zero_or_two (mem_ternaryRels.mp h0_r).1 h0_wt (mem_ternaryRels.mp h1_r).1 hdot01
  have h02 := orth3_supp_inter_zero_or_two (mem_ternaryRels.mp h0_r).1 h0_wt (mem_ternaryRels.mp h2_r).1 hdot02
  have h12 := orth3_supp_inter_zero_or_two (mem_ternaryRels.mp h1_r).1 h1_wt (mem_ternaryRels.mp h2_r).1 hdot12
  rcases h01 with d01 | o01 <;> rcases h02 with d02 | o02 <;> rcases h12 with d12 | o12
  · exact Or.inl ⟨d01, d02⟩
  · exact Or.inl ⟨d01, d02⟩
  · exact Or.inr (Or.inl ⟨d01, d12⟩)
  · exact False.elim (hno_two h2 h0 h1 h2_r h2_wt h0_r h0_wt h1_r h1_wt
      (by rw [← hdot02]; unfold dotZ; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (by rw [← hdot12]; unfold dotZ; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      hdot01 (by rw [Finset.inter_comm]; exact o02) (by rw [Finset.inter_comm]; exact o12))
  · exact Or.inr (Or.inr ⟨d02, d12⟩)
  · exact False.elim (hno_two h1 h0 h2 h1_r h1_wt h0_r h0_wt h2_r h2_wt
      (by rw [← hdot01]; unfold dotZ; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      hdot12 hdot02 (by rw [Finset.inter_comm]; exact o01) o12)
  · exact False.elim (hno_two h0 h1 h2 h0_r h0_wt h1_r h1_wt h2_r h2_wt hdot01 hdot02 hdot12 o01 o02)
  · exact False.elim (hno_two h0 h1 h2 h0_r h0_wt h1_r h1_wt h2_r h2_wt hdot01 hdot02 hdot12 o01 o02)

/-- **Theorem V5-3b (`orth3_overlap2_sum_ternary_imp_E`):**
If `h0, h1 ∈ O_3(v)` satisfy `h0 · h1 = 0` and `|supp h0 ∩ supp h1| = 2`, `y ∈ O_5(v)`, `s1, s2 ∈ {±1}`,
and `x = h0 + s1 • h1 + s2 • y` is ternary, then:
- `h0 + s2 • y` is ternary of weight `≤ 4`, OR
- `s1 • h1 + s2 • y` is ternary of weight `≤ 4`, OR
- BOTH `h0 + s2 • y` AND `s1 • h1 + s2 • y` are ternary of weight `≤ 6`! -/
theorem orth3_overlap2_sum_ternary_imp_E {a : ℕ} {h0 h1 y : Fin a → ℤ}
    (h0_ter : ∀ i, h0 i = -1 ∨ h0 i = 0 ∨ h0 i = 1) (h0_wt : l1Weight h0 = 3)
    (h1_ter : ∀ i, h1 i = -1 ∨ h1 i = 0 ∨ h1 i = 1) (h1_wt : l1Weight h1 = 3)
    (hy_ter : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) (hy_wt : l1Weight y = 5)
    (hdot : dotZ h0 h1 = 0) (hov : (supp h0 ∩ supp h1).card = 2)
    {s1 s2 : ℤ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hx_ter : ∀ i, (h0 + s1 • h1 + s2 • y) i = -1 ∨ (h0 + s1 • h1 + s2 • y) i = 0 ∨ (h0 + s1 • h1 + s2 • y) i = 1) :
    ((∀ i, (h0 + s2 • y) i = -1 ∨ (h0 + s2 • y) i = 0 ∨ (h0 + s2 • y) i = 1) ∧ l1Weight (h0 + s2 • y) ≤ 4) ∨
    ((∀ i, (s1 • h1 + s2 • y) i = -1 ∨ (s1 • h1 + s2 • y) i = 0 ∨ (s1 • h1 + s2 • y) i = 1) ∧ l1Weight (s1 • h1 + s2 • y) ≤ 4) ∨
    (((∀ i, (h0 + s2 • y) i = -1 ∨ (h0 + s2 • y) i = 0 ∨ (h0 + s2 • y) i = 1) ∧ l1Weight (h0 + s2 • y) ≤ 6) ∧
     ((∀ i, (s1 • h1 + s2 • y) i = -1 ∨ (s1 • h1 + s2 • y) i = 0 ∨ (s1 • h1 + s2 • y) i = 1) ∧ l1Weight (s1 • h1 + s2 • y) ≤ 6)) := by
  obtain ⟨u, w, huw, hI, hu_eq, hw_eq, h0u_ne, h0w_ne⟩ := orth3_overlap2_coords h0_ter h1_ter hdot hov hs1
  have h1_s : ∀ i, s1 * h1 i = -1 ∨ s1 * h1 i = 0 ∨ s1 * h1 i = 1 := fun i => by
    rcases hs1 with rfl | rfl <;> rcases h1_ter i with h | h | h <;> simp [h]
  have hy_s : ∀ i, s2 * y i = -1 ∨ s2 * y i = 0 ∨ s2 * y i = 1 := fun i => by
    rcases hs2 with rfl | rfl <;> rcases hy_ter i with h | h | h <;> simp [h]
  have hyu : s2 * y u = -h0 u := by
    have hxu := hx_ter u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxu
    rw [← hu_eq] at hxu
    rcases h0_ter u with a1 | a1 | a1 <;> rcases hy_s u with b1 | b1 | b1 <;>
      simp [a1, b1] at hxu h0u_ne ⊢
  -- Away from `{u, w}`, at most one of `h0 i, h1 i` is nonzero, so both `h0 + s2•y` and `s1•h1 + s2•y` are ternary!
  have hter_ne_w : ∀ i : Fin a, i ≠ w →
      ((h0 + s2 • y) i = -1 ∨ (h0 + s2 • y) i = 0 ∨ (h0 + s2 • y) i = 1) ∧
      ((s1 • h1 + s2 • y) i = -1 ∨ (s1 • h1 + s2 • y) i = 0 ∨ (s1 • h1 + s2 • y) i = 1) := by
    intro i hiw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiu : i = u
    · subst hiu; rw [hyu, ← hu_eq]; simp
    · have hnotI : i ∉ supp h0 ∩ supp h1 := by rw [hI]; simp [hiu, hiw]
      have h0or1 : h0 i = 0 ∨ h1 i = 0 := by
        by_contra h; push Not at h
        exact hnotI (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.2⟩⟩)
      have hxi := hx_ter i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi
      rcases h0or1 with hz | hz
      · rw [hz] at hxi ⊢; simp only [zero_add] at hxi ⊢
        exact ⟨hy_s i, hxi⟩
      · rw [hz, mul_zero] at hxi ⊢; simp only [add_zero, zero_add] at hxi ⊢
        exact ⟨hxi, hy_s i⟩
  have hc0 : (supp h0).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h0_ter), h0_wt]
  have hc1 : (supp h1).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h1_ter), h1_wt]
  have hcy : (supp y).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hy_ter), hy_wt]
  have hu_h0 : u ∈ supp h0 := (Finset.mem_inter.mp (hI ▸ Finset.mem_insert_self u {w})).1
  have hu_h1 : u ∈ supp h1 := (Finset.mem_inter.mp (hI ▸ Finset.mem_insert_self u {w})).2
  have hw_h0 : w ∈ supp h0 := (Finset.mem_inter.mp (hI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
  have hw_h1 : w ∈ supp h1 := (Finset.mem_inter.mp (hI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
  have hu_y : u ∈ supp y := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
    rcases hs2 with rfl | rfl <;> omega⟩
  have hcard_cancel1 : ∀ (g : Fin a → ℤ), (supp g).card = 3 →
      (∀ i, (g + s2 • y) i = -1 ∨ (g + s2 • y) i = 0 ∨ (g + s2 • y) i = 1) →
      u ∈ supp g → (g + s2 • y) u = 0 → l1Weight (g + s2 • y) ≤ 6 := by
    intro g hcg hgt hug hgu0
    have hsub : supp (g + s2 • y) ⊆ (supp g).erase u ∪ (supp y).erase u := by
      intro i hi
      have hnz : g i + s2 * y i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hiu : i ≠ u := fun h => by subst h; exact hnz hgu0
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
      by_cases hg0 : g i = 0
      · right; exact ⟨hiu, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by intro hy0; rw [hg0, hy0] at hnz; simp at hnz⟩⟩
      · left; exact ⟨hiu, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg0⟩⟩
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hgt)]
    calc (supp (g + s2 • y)).card ≤ ((supp g).erase u ∪ (supp y).erase u).card := Finset.card_le_card hsub
      _ ≤ ((supp g).erase u).card + ((supp y).erase u).card := Finset.card_union_le _ _
      _ = (3 - 1) + (5 - 1) := by rw [Finset.card_erase_of_mem hug, Finset.card_erase_of_mem hu_y, hcg, hcy]
      _ = 6 := by norm_num
  have hcard_cancel2 : ∀ (g : Fin a → ℤ), (supp g).card = 3 →
      (∀ i, (g + s2 • y) i = -1 ∨ (g + s2 • y) i = 0 ∨ (g + s2 • y) i = 1) →
      u ∈ supp g → w ∈ supp g → w ∈ supp y → (g + s2 • y) u = 0 → (g + s2 • y) w = 0 →
      l1Weight (g + s2 • y) ≤ 4 := by
    intro g hcg hgt hug hwg hwy hgu0 hgw0
    have hsub : supp (g + s2 • y) ⊆ ((supp g).erase u).erase w ∪ ((supp y).erase u).erase w := by
      intro i hi
      have hnz : g i + s2 * y i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hiu : i ≠ u := fun h => by subst h; exact hnz hgu0
      have hiw : i ≠ w := fun h => by subst h; exact hnz hgw0
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
      by_cases hg0 : g i = 0
      · right; exact ⟨hiw, hiu, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by intro hy0; rw [hg0, hy0] at hnz; simp at hnz⟩⟩
      · left; exact ⟨hiw, hiu, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg0⟩⟩
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hgt)]
    have hw_er_g : w ∈ (supp g).erase u := Finset.mem_erase.mpr ⟨huw.symm, hwg⟩
    have hw_er_y : w ∈ (supp y).erase u := Finset.mem_erase.mpr ⟨huw.symm, hwy⟩
    calc (supp (g + s2 • y)).card ≤ (((supp g).erase u).erase w ∪ ((supp y).erase u).erase w).card := Finset.card_le_card hsub
      _ ≤ (((supp g).erase u).erase w).card + (((supp y).erase u).erase w).card := Finset.card_union_le _ _
      _ = 4 := by
          rw [Finset.card_erase_of_mem hw_er_g, Finset.card_erase_of_mem hug,
              Finset.card_erase_of_mem hw_er_y, Finset.card_erase_of_mem hu_y, hcg, hcy]
  have hsupp_s1h1 : supp (s1 • h1) = supp h1 := by
    ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
    rcases hs1 with rfl | rfl <;> simp
  -- Case split on `s2 * y w ∈ {-h0 w, 0, h0 w}`!
  by_cases hyw_neg : s2 * y w = -h0 w
  · left
    have ht0 : ∀ i, (h0 + s2 • y) i = -1 ∨ (h0 + s2 • y) i = 0 ∨ (h0 + s2 • y) i = 1 := fun i => by
      by_cases hiw : i = w
      · subst hiw; simp [hyw_neg]
      · exact (hter_ne_w i hiw).1
    have hwy : w ∈ supp y := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rcases hs2 with rfl | rfl <;> omega⟩
    exact ⟨ht0, hcard_cancel2 h0 hc0 ht0 hu_h0 hw_h0 hwy (by simp [hyu]) (by simp [hyw_neg])⟩
  · by_cases hyw_pos : s2 * y w = h0 w
    · right; left
      have ht1 : ∀ i, (s1 • h1 + s2 • y) i = -1 ∨ (s1 • h1 + s2 • y) i = 0 ∨ (s1 • h1 + s2 • y) i = 1 := fun i => by
        by_cases hiw : i = w
        · subst hiw; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyw_pos, hw_eq]; right; left; omega
        · exact (hter_ne_w i hiw).2
      have hwy : w ∈ supp y := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rcases hs2 with rfl | rfl <;> omega⟩
      exact ⟨ht1, hcard_cancel2 (s1 • h1) (by rw [hsupp_s1h1, hc1]) ht1 (by rw [hsupp_s1h1]; exact hu_h1)
        (by rw [hsupp_s1h1]; exact hw_h1) hwy
        (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyu, ← hu_eq]; omega)
        (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyw_pos, hw_eq]; omega)⟩
    · right; right
      have hyw0 : s2 * y w = 0 := by
        rcases h0_ter w with a1 | a1 | a1 <;> rcases hy_s w with b1 | b1 | b1 <;> simp_all
      have ht0 : ∀ i, (h0 + s2 • y) i = -1 ∨ (h0 + s2 • y) i = 0 ∨ (h0 + s2 • y) i = 1 := fun i => by
        by_cases hiw : i = w
        · subst hiw; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyw0, add_zero]; exact h0_ter i
        · exact (hter_ne_w i hiw).1
      have ht1 : ∀ i, (s1 • h1 + s2 • y) i = -1 ∨ (s1 • h1 + s2 • y) i = 0 ∨ (s1 • h1 + s2 • y) i = 1 := fun i => by
        by_cases hiw : i = w
        · subst hiw; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyw0, add_zero]; exact h1_s i
        · exact (hter_ne_w i hiw).2
      exact ⟨⟨ht0, hcard_cancel1 h0 hc0 ht0 hu_h0 (by simp [hyu])⟩,
             ⟨ht1, hcard_cancel1 (s1 • h1) (by rw [hsupp_s1h1, hc1]) ht1 (by rw [hsupp_s1h1]; exact hu_h1)
               (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyu, ← hu_eq]; omega)⟩⟩

/-- **Theorem V5-4 (`orth3_pm1_overlap_nonternary`):**
If `h0, h1, h2 ∈ O_3` satisfy `h0 · h1 = 0`, `h0 · h2 = 0`, `|h1 · h2| = 1`, AND both
`(h0, h1)` and `(h0, h2)` have support intersection size `2`, then for ALL `s1, s2 ∈ {±1}`,
`h0 + s1 • h1 + s2 • h2` is NOT ternary! -/
theorem orth3_pm1_overlap_nonternary {a : ℕ} {h0 h1 h2 : Fin a → ℤ}
    (h0_ter : ∀ i, h0 i = -1 ∨ h0 i = 0 ∨ h0 i = 1) (h0_wt : l1Weight h0 = 3)
    (h1_ter : ∀ i, h1 i = -1 ∨ h1 i = 0 ∨ h1 i = 1) (h1_wt : l1Weight h1 = 3)
    (h2_ter : ∀ i, h2 i = -1 ∨ h2 i = 0 ∨ h2 i = 1) (h2_wt : l1Weight h2 = 3)
    (hdot01 : dotZ h0 h1 = 0) (hdot02 : dotZ h0 h2 = 0) (hdot12 : (dotZ h1 h2).natAbs = 1)
    (hov1 : (supp h0 ∩ supp h1).card = 2) (hov2 : (supp h0 ∩ supp h2).card = 2)
    {s1 s2 : ℤ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    ¬ (∀ i, (h0 + s1 • h1 + s2 • h2) i = -1 ∨ (h0 + s1 • h1 + s2 • h2) i = 0 ∨ (h0 + s1 • h1 + s2 • h2) i = 1) := by
  intro hx_ter
  have hc0 : (supp h0).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h0_ter), h0_wt]
  have hc1 : (supp h1).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h1_ter), h1_wt]
  have hc2 : (supp h2).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h2_ter), h2_wt]
  obtain ⟨u1, w1, huw1, hI1, h01_u, h01_w, h0u1, h0w1⟩ := orth3_overlap2_coords h0_ter h1_ter hdot01 hov1 hs1
  obtain ⟨u2, w2, huw2, hI2, h02_u, h02_w, h0u2, h0w2⟩ := orth3_overlap2_coords h0_ter h2_ter hdot02 hov2 hs2
  by_cases hsame : supp h0 ∩ supp h1 = supp h0 ∩ supp h2
  · -- Case 1: `supp h0 ∩ supp h1 = supp h0 ∩ supp h2 = {u1, w1}`.
    have hu1_in : u1 ∈ supp h0 ∩ supp h2 := hsame ▸ (hI1 ▸ Finset.mem_insert_self u1 {w1})
    have hw1_in : w1 ∈ supp h0 ∩ supp h2 := hsame ▸ (hI1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1))
    by_cases hmatch : s2 * h2 u1 = h0 u1
    · have hxu := hx_ter u1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxu
      rw [← h01_u, hmatch] at hxu; omega
    · -- Then `s2 * h2 u1 = -h0 u1` and `s2 * h2 w1 = h0 w1`, so on `{u1, w1}`: `(s1*h1)*(s2*h2) = -1` at both!
      have h2u1_ne : h2 u1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1_in).2).2
      have h2w1_ne : h2 w1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1_in).2).2
      have h02_sum : h0 u1 * h2 u1 + h0 w1 * h2 w1 = 0 := by
        have h1 := dotZ_eq_sum_inter (x := h0) (y := h2)
        rw [hdot02, ← hsame, hI1, Finset.sum_pair huw1] at h1; exact h1.symm
      have hprod_pair : (s1 * h1 u1) * (s2 * h2 u1) = -1 ∧ (s1 * h1 w1) * (s2 * h2 w1) = -1 := by
        have h2s_u : s2 * h2 u1 = -h0 u1 := by
          have h2u_s : s2 * h2 u1 = 1 ∨ s2 * h2 u1 = -1 := by
            rcases hs2 with rfl | rfl <;> rcases h2_ter u1 with c1 | c1 | c1 <;> omega
          rcases h0_ter u1 with a1 | a1 | a1 <;> rcases h2u_s with c1 | c1 <;> omega
        have h2s_w : s2 * h2 w1 = h0 w1 := by
          have hsum_s : h0 u1 * (s2 * h2 u1) + h0 w1 * (s2 * h2 w1) = 0 := by
            have := congrArg (s2 * ·) h02_sum; linarith
          have hsq_u : h0 u1 * h0 u1 = 1 := by rcases h0_ter u1 with a1 | a1 | a1 <;> simp [a1] at h0u1 ⊢
          have h2w_s : s2 * h2 w1 = 1 ∨ s2 * h2 w1 = -1 := by
            rcases hs2 with rfl | rfl <;> rcases h2_ter w1 with c1 | c1 | c1 <;> omega
          rw [h2s_u] at hsum_s
          have : h0 w1 * (s2 * h2 w1) = 1 := by linarith
          rcases h0_ter w1 with a2 | a2 | a2 <;> rcases h2w_s with c2 | c2 <;>
            simp [a2, c2] at this ⊢
        have hsq_u : h0 u1 * h0 u1 = 1 := by rcases h0_ter u1 with a1 | a1 | a1 <;> simp [a1] at h0u1 ⊢
        have hsq_w : h0 w1 * h0 w1 = 1 := by rcases h0_ter w1 with a2 | a2 | a2 <;> simp [a2] at h0w1 ⊢
        have h1s_u : s1 * h1 u1 = h0 u1 := h01_u.symm
        have h1s_w : s1 * h1 w1 = -h0 w1 := by omega
        rw [h1s_u, h2s_u, h1s_w, h2s_w]; constructor <;> linarith
      -- Since `|dotZ (s1•h1) (s2•h2)| = 1` and the `{u1, w1}` part sums to `-2`, the remaining 1-element
      -- intersection `(supp h1 ∩ supp h2) \ {u1, w1}` must contain an element `d` with `(s1*h1 d)*(s2*h2 d) = +1`!
      have hdot_s : (dotZ (s1 • h1) (s2 • h2)).natAbs = 1 := by
        have hd1 : dotZ (s1 • h1) (s2 • h2) = (s1 * s2) * dotZ h1 h2 := by
          unfold dotZ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
        rw [hd1, Int.natAbs_mul, hdot12, mul_one]
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
      have hpair_sub : ({u1, w1} : Finset (Fin a)) ⊆ supp h1 ∩ supp h2 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with htu | htw
        · rw [htu]; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hI1 ▸ Finset.mem_insert_self u1 {w1})).2, (Finset.mem_inter.mp hu1_in).2⟩
        · rw [htw]; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hI1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1))).2, (Finset.mem_inter.mp hw1_in).2⟩
      have hrest_card : ((supp h1 ∩ supp h2) \ {u1, w1}).card ≤ 1 := by
        have hsub_1 : ({u1, w1} : Finset (Fin a)) ⊆ supp h1 := Finset.Subset.trans hpair_sub Finset.inter_subset_left
        have hc_s := Finset.card_sdiff_add_card_eq_card hsub_1
        rw [Finset.card_pair huw1, hc1] at hc_s
        exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl)) (by omega)
      have hdot_split : dotZ (s1 • h1) (s2 • h2) = -2 +
          ∑ i ∈ (supp h1 ∩ supp h2) \ {u1, w1}, (s1 * h1 i) * (s2 * h2 i) := by
        have hs1_supp : supp (s1 • h1) = supp h1 := by
          ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
          rcases hs1 with rfl | rfl <;> simp
        have hs2_supp : supp (s2 • h2) = supp h2 := by
          ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
          rcases hs2 with rfl | rfl <;> simp
        rw [dotZ_eq_sum_inter, hs1_supp, hs2_supp, ← Finset.sum_sdiff hpair_sub, Finset.sum_pair huw1]
        simp only [Pi.smul_apply, smul_eq_mul, hprod_pair.1, hprod_pair.2]; ring
      have hne_emp : ((supp h1 ∩ supp h2) \ {u1, w1}).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, add_zero] at hdot_split
        rw [hdot_split] at hdot_s; simp at hdot_s
      have hc1_rest : ((supp h1 ∩ supp h2) \ {u1, w1}).card = 1 := by
        have := Finset.card_pos.mpr hne_emp; omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hc1_rest
      rw [hd_eq, Finset.sum_singleton] at hdot_split
      have hd_prod : (s1 * h1 d) * (s2 * h2 d) = 1 := by
        have hd_m : d ∈ (supp h1 ∩ supp h2) \ {u1, w1} := hd_eq ▸ Finset.mem_singleton_self d
        have hd1 : h1 d ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hd_m).1).1).2
        have hd2 : h2 d ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hd_m).1).2).2
        have hp1 : s1 * h1 d = 1 ∨ s1 * h1 d = -1 := by
          rcases hs1 with rfl | rfl <;> rcases h1_ter d with b1 | b1 | b1 <;> omega
        have hp2 : s2 * h2 d = 1 ∨ s2 * h2 d = -1 := by
          rcases hs2 with rfl | rfl <;> rcases h2_ter d with c1 | c1 | c1 <;> omega
        rcases hp1 with h1s | h1s <;> rcases hp2 with h2s | h2s <;>
          (rw [h1s, h2s] at hdot_split ⊢; rw [hdot_split] at hdot_s; simp at hdot_s ⊢)
      have hd_nh0 : h0 d = 0 := by
        by_contra hnz
        have hd_m : d ∈ (supp h1 ∩ supp h2) \ {u1, w1} := hd_eq ▸ Finset.mem_singleton_self d
        have hd01 : d ∈ supp h0 ∩ supp h1 := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, hnz⟩, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hd_m).1).1⟩
        exact (Finset.mem_sdiff.mp hd_m).2 (hI1 ▸ hd01)
      have hxd := hx_ter d; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_nh0, zero_add] at hxd
      have hp1 : s1 * h1 d = 1 ∨ s1 * h1 d = -1 := by
        rcases hs1 with rfl | rfl <;> rcases h1_ter d with b1 | b1 | b1 <;> (try omega) <;>
          (exfalso; rw [b1] at hd_prod; simp at hd_prod)
      have hp2 : s2 * h2 d = 1 ∨ s2 * h2 d = -1 := by
        rcases hs2 with rfl | rfl <;> rcases h2_ter d with c1 | c1 | c1 <;> (try omega) <;>
          (exfalso; rw [c1] at hd_prod; simp at hd_prod)
      rcases hp1 with h1s | h1s <;> rcases hp2 with h2s | h2s <;> (rw [h1s, h2s] at hd_prod hxd; omega)
  · -- Case 2: `supp h0 ∩ supp h1 ≠ supp h0 ∩ supp h2`, both 2-subsets of `supp h0` (`card = 3`)!
    -- Pick the unique common element `p ∈ (supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)`:
    have hinter_card : ((supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)).card = 1 := by
      have hu_sub : (supp h0 ∩ supp h1) ∪ (supp h0 ∩ supp h2) ⊆ supp h0 :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hu_le3 : ((supp h0 ∩ supp h1) ∪ (supp h0 ∩ supp h2)).card ≤ 3 := le_trans (Finset.card_le_card hu_sub) (le_of_eq hc0)
      have hadd := Finset.card_union_add_card_inter (supp h0 ∩ supp h1) (supp h0 ∩ supp h2)
      have hne2 : ((supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)).card ≠ 2 := fun hc2 => by
        have heq1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by omega : (supp h0 ∩ supp h1).card ≤ ((supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)).card)
        have heq2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : (supp h0 ∩ supp h2).card ≤ ((supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)).card)
        exact hsame (heq1.symm.trans heq2)
      have hle2 : ((supp h0 ∩ supp h1) ∩ (supp h0 ∩ supp h2)).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hov1)
      omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hinter_card
    have hp_01 : p ∈ supp h0 ∩ supp h1 := (Finset.mem_inter.mp (hp_eq ▸ Finset.mem_singleton_self p)).1
    have hp_02 : p ∈ supp h0 ∩ supp h2 := (Finset.mem_inter.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
    by_cases h1p : p = u1
    · by_cases h2p : p = u2
      · -- Both `s1*h1 p = h0 p` and `s2*h2 p = h0 p` -> `x p = 3 * h0 p`!
        have hxp := hx_ter p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxp
        rw [h1p] at hxp; rw [← h01_u] at hxp
        have h2' : s2 * h2 u1 = h0 u1 := by rw [← h1p, h2p]; exact h02_u.symm
        rw [h2'] at hxp; omega
      · -- `p ≠ u2`, so `u2 ∉ supp h0 ∩ supp h1` -> `h1 u2 = 0` and `x u2 = 2 * h0 u2`!
        have hu2_n01 : u2 ∉ supp h0 ∩ supp h1 := fun h =>
          h2p (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨h, hI2 ▸ Finset.mem_insert_self u2 {w2}⟩)).symm
        have h1_u2 : h1 u2 = 0 := by
          by_contra hnz
          exact hu2_n01 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hI2 ▸ Finset.mem_insert_self u2 {w2})).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u2, hnz⟩⟩)
        have hxu2 := hx_ter u2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1_u2, mul_zero, add_zero] at hxu2
        rw [← h02_u] at hxu2; omega
    · -- `p ≠ u1`, so `u1 ∉ supp h0 ∩ supp h2` -> `h2 u1 = 0` and `x u1 = 2 * h0 u1`!
      have hu1_n02 : u1 ∉ supp h0 ∩ supp h2 := fun h =>
        h1p (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨hI1 ▸ Finset.mem_insert_self u1 {w1}, h⟩)).symm
      have h2_u1 : h2 u1 = 0 := by
        by_contra hnz
        exact hu1_n02 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hI1 ▸ Finset.mem_insert_self u1 {w1})).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u1, hnz⟩⟩)
      have hxu1 := hx_ter u1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2_u1, mul_zero, add_zero] at hxu1
      rw [← h01_u] at hxu1; omega

end Orth3Lemmas

/-! ## §5. Theorem V5-5: `o5_unique_supp` & `e4_sum_o5_ternary_imp_E6` -/

section E4O5Lemmas

/-- **Weight-`≤ 5` Unique Support (`o5_unique_supp`):**
If `x, y ∈ ternaryRels v` have `supp x = supp y` and `l1Weight x ≤ 5`, then `y = x ∨ y = -x`. -/
theorem o5_unique_supp {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {x y : Fin a → ℤ} (hx : x ∈ ternaryRels v) (hy : y ∈ ternaryRels v)
    (hsupp : supp x = supp y) (hwt : l1Weight x ≤ 5) :
    y = x ∨ y = -x := by
  have hsv : suppVec y = suppVec x := by
    funext i
    have hi : i ∈ supp x ↔ i ∈ supp y := by rw [hsupp]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases (mem_ternaryRels.mp hx).1 i with a0 | a0 | a0 <;>
      rcases (mem_ternaryRels.mp hy).1 i with b0 | b0 | b0 <;>
      simp [suppVec, a0, b0] at hi ⊢
  by_contra hnot
  push Not at hnot
  have hprops := halfSum_halfDiff_props hx hy hsv
  have hs_ne : halfSum x y ≠ 0 := mt hprops.2.2.2.1.mp hnot.2
  have hd_ne : halfDiff x y ≠ 0 := mt hprops.2.2.2.2.1.mp hnot.1
  have hws := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hs_ne
  have hwd := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hd_ne
  omega

/-- **Theorem V5-5 (`e4_sum_o5_ternary_imp_E6`):**
If `h1, h2 ∈ O_3(v)` satisfy `h1 · h2 = -1`, `h3 ∈ O_5(v)`, `s3 ∈ {±1}`, and `h1 + h2 + s3 • h3`
is ternary, then at least one of `h1 + s3 • h3` or `h2 + s3 • h3` is ternary (hence in `E_4 ∪ E_6`!). -/
theorem e4_sum_o5_ternary_imp_E6 {a : ℕ} {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i)
    {h1 h2 h3 : Fin a → ℤ}
    (h1_r : h1 ∈ ternaryRels v) (h1_wt : l1Weight h1 = 3)
    (h2_r : h2 ∈ ternaryRels v) (h2_wt : l1Weight h2 = 3)
    (h3_ter : ∀ i, h3 i = -1 ∨ h3 i = 0 ∨ h3 i = 1)
    (hdot : dotZ h1 h2 = -1)
    {s3 : ℤ} (hs3 : s3 = 1 ∨ s3 = -1)
    (hx_ter : ∀ i, (h1 + h2 + s3 • h3) i = -1 ∨ (h1 + h2 + s3 • h3) i = 0 ∨ (h1 + h2 + s3 • h3) i = 1) :
    (∀ i, (h1 + s3 • h3) i = -1 ∨ (h1 + s3 • h3) i = 0 ∨ (h1 + s3 • h3) i = 1) ∨
    (∀ i, (h2 + s3 • h3) i = -1 ∨ (h2 + s3 • h3) i = 0 ∨ (h2 + s3 • h3) i = 1) := by
  have h1t := (mem_ternaryRels.mp h1_r).1
  have h2t := (mem_ternaryRels.mp h2_r).1
  have h3s : ∀ i, s3 * h3 i = -1 ∨ s3 * h3 i = 0 ∨ s3 * h3 i = 1 := fun i => by
    rcases hs3 with rfl | rfl <;> rcases h3_ter i with h | h | h <;> simp [h]
  -- `h1 + h2` has `intNormSq = 3 + 3 + 2*(-1) = 4`, so it is ternary of weight 4!
  have hsq12 : intNormSq (h1 + h2) = 4 := by
    have hZ : (intNormSq (h1 + h2) : ℤ) = 4 := by
      rw [intNormSq_eq_dotZ]
      have hexp : dotZ (h1 + h2) (h1 + h2) = dotZ h1 h1 + dotZ h2 h2 + 2 * dotZ h1 h2 := by
        unfold dotZ; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp; ring
      rw [hexp, ← intNormSq_eq_dotZ, ← intNormSq_eq_dotZ,
        intNormSq_eq_l1Weight_of_ternary h1t, intNormSq_eq_l1Weight_of_ternary h2t, h1_wt, h2_wt, hdot]
      norm_num
    exact_mod_cast hZ
  have horth12 : ∑ i : Fin a, (h1 + h2) i * (v i : ℤ) = 0 := by
    have h1o := (mem_ternaryRels.mp h1_r).2; have h2o := (mem_ternaryRels.mp h2_r).2
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; linarith
  obtain ⟨h12_r, _⟩ := normSq_four_imp_ternary_even hv_pos horth12 hsq12
  have h12_ter := (mem_ternaryRels.mp h12_r).1
  -- On every `i ∈ supp h1 ∩ supp h2`, `h1 i + h2 i ∈ {-1,0,1}` forces `h1 i * h2 i = -1`, so `|supp h1 ∩ supp h2| = 1`!
  have hinter_neg : ∀ i ∈ supp h1 ∩ supp h2, h1 i * h2 i = -1 := fun i hi => by
    have h1nz := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    have h2nz := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    have ht12 := h12_ter i; simp only [Pi.add_apply] at ht12
    rcases h1t i with a1 | a1 | a1 <;> rcases h2t i with b1 | b1 | b1 <;> simp_all
  have hinter_card : (supp h1 ∩ supp h2).card = 1 := by
    have hd1 := dotZ_eq_sum_inter (x := h1) (y := h2)
    rw [hdot, Finset.sum_congr rfl hinter_neg] at hd1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hd1
    have hZ : ((supp h1 ∩ supp h2).card : ℤ) = 1 := by linarith
    exact_mod_cast hZ
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hinter_card
  have hc_in : c ∈ supp h1 ∩ supp h2 := hc_eq ▸ Finset.mem_singleton_self c
  have hc_prod : h1 c * h2 c = -1 := hinter_neg c hc_in
  -- Away from `c`, at most one of `h1 i, h2 i` is nonzero, so BOTH `h1 + s3•h3` and `h2 + s3•h3` are ternary!
  have hne_c : ∀ i : Fin a, i ≠ c →
      ((h1 + s3 • h3) i = -1 ∨ (h1 + s3 • h3) i = 0 ∨ (h1 + s3 • h3) i = 1) ∧
      ((h2 + s3 • h3) i = -1 ∨ (h2 + s3 • h3) i = 0 ∨ (h2 + s3 • h3) i = 1) := by
    intro i hic
    have hnot : i ∉ supp h1 ∩ supp h2 := by rw [hc_eq]; simp [hic]
    have h0or : h1 i = 0 ∨ h2 i = 0 := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.2⟩⟩)
    have hxi := hx_ter i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi ⊢
    rcases h0or with hz | hz
    · rw [hz] at hxi ⊢; simp only [zero_add] at hxi ⊢; exact ⟨h3s i, hxi⟩
    · rw [hz] at hxi ⊢; simp only [add_zero, zero_add] at hxi ⊢; exact ⟨hxi, h3s i⟩
  -- At `c`, `h1 c = -h2 c ∈ {±1}`, so `s3 * h3 c` cannot equal both `h1 c` and `h2 c`!
  by_cases h1c : s3 * h3 c ≠ h1 c
  · left; intro i
    by_cases hic : i = c
    · subst hic; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases h1t i with a1 | a1 | a1 <;> rcases h3s i with b1 | b1 | b1 <;> simp_all
    · exact (hne_c i hic).1
  · right; intro i
    by_cases hic : i = c
    · subst hic; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push Not at h1c
      rcases h1t i with a1 | a1 | a1 <;> rcases h2t i with a2 | a2 | a2 <;>
        rcases h3s i with b1 | b1 | b1 <;> simp_all
    · exact (hne_c i hic).2

end E4O5Lemmas

/-! ## §6. Theorem V5-6: `orth4_at_least_four_disjoint_pairs` + Overlap-Propagated `D_0` -/

section Orth4Lemmas

/-- **Theorem V5-6a (`orth4_at_least_four_disjoint_pairs`):**
Among 4 pairwise-orthogonal `O_3(v)` vectors `h : Fin 4 → Fin a → ℤ`, at least `4` of the `6` pairs
`(i, j)` (`i < j`) have disjoint supports! -/
theorem orth4_at_least_four_disjoint_pairs {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i)
    {h : Fin 4 → Fin a → ℤ}
    (hh_r : ∀ k : Fin 4, h k ∈ ternaryRels v)
    (hh_wt : ∀ k : Fin 4, l1Weight (h k) = 3)
    (hdot : ∀ i j : Fin 4, i ≠ j → dotZ (h i) (h j) = 0) :
    4 ≤ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2 ∧ Disjoint (supp (h p.1)) (supp (h p.2))).card := by
  classical
  -- Each of the 4 triples has at least 2 disjoint pairs (by `orth3_at_least_two_disjoint_pairs`),
  -- i.e. at most 1 overlapping edge; double-counting over the 4 triples gives `2 * #ov ≤ 4 ⇒ #ov ≤ 2 ⇒ #disj ≥ 4`!
  let d (i j : Fin 4) : ℕ := if Disjoint (supp (h i)) (supp (h j)) then 1 else 0
  have htriple : ∀ (i j k : Fin 4), i < j → j < k → 2 ≤ d i j + d i k + d j k := fun i j k hij hjk => by
    have h2 := orth3_at_least_two_disjoint_pairs hv_pos (hh_r i) (hh_wt i) (hh_r j) (hh_wt j) (hh_r k) (hh_wt k)
      (hdot i j (ne_of_lt hij)) (hdot i k (ne_of_lt (lt_trans hij hjk))) (hdot j k (ne_of_lt hjk))
    dsimp only [d]
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have ht0 := htriple 0 1 2 (by decide) (by decide)
  have ht1 := htriple 0 1 3 (by decide) (by decide)
  have ht2 := htriple 0 2 3 (by decide) (by decide)
  have ht3 := htriple 1 2 3 (by decide) (by decide)
  have hsum : 4 ≤ d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 := by omega
  have hcard_eq : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2 ∧ Disjoint (supp (h p.1)) (supp (h p.2))).card =
      d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 := by
    let pairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
    have hfilt_eq : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2 ∧ Disjoint (supp (h p.1)) (supp (h p.2))) =
        pairs.filter fun p => Disjoint (supp (h p.1)) (supp (h p.2)) := by
      ext ⟨i, j⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases i <;> fin_cases j <;> simp
    rw [hfilt_eq, Finset.card_filter]
    dsimp only [pairs]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [d]; omega
  omega

/-- **Theorem V5-6b (`orth4_disj_pair_hit_of_overlap`):**
If `h_i, h_j` have disjoint supports (so `e = h_i ± h_j` has `supp e = supp h_i ∪ supp h_j`),
then `e` intersects `supp h_k` whenever `k ∈ {i, j}`, OR `¬ Disjoint (supp h_i) (supp h_k)`,
OR `¬ Disjoint (supp h_j) (supp h_k)` (in particular whenever `h_i · h_k ≠ 0` or `h_j · h_k ≠ 0`!). -/
theorem orth4_disj_pair_hit_of_overlap {a : ℕ} {hi hj hk : Fin a → ℤ}
    (hdisj : Disjoint (supp hi) (supp hj)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hhit : ¬ Disjoint (supp hi) (supp hk) ∨ ¬ Disjoint (supp hj) (supp hk)) :
    ¬ Disjoint (supp (hi + s • hj)) (supp hk) := by
  have hsupp_eq : supp (hi + s • hj) = supp hi ∪ supp hj := by
    ext t; simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hnotboth : ¬ (hi t ≠ 0 ∧ hj t ≠ 0) := fun ⟨h1, h2⟩ =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h2⟩)
    rcases hs with rfl | rfl <;> by_cases h1 : hi t = 0 <;> by_cases h2 : hj t = 0 <;> simp_all
  rw [hsupp_eq, Finset.disjoint_union_left, not_and_or]
  exact hhit

end Orth4Lemmas

/-! ## §7. Aggregate `S_E` Lower Bound from `riesz_T3_bound` (`has_333`) -/

section RieszT3Agg

open Classical in
/-- From `riesz_T3_bound` on 3 linearly independent `O_3(v)` vectors `h0, h1, h2`:
1. Unconditionally `S_E(δ) ≥ (δ + 4) / 8` (`seAggNum = 1, seAggConst = 4`);
2. If `O_3` contains at least `8` weight-3 vectors (e.g. a 4th `±`-pair in `span(h0, h1, h2)`),
   then `S_E(δ) ≥ (3 * δ + 10) / 8` (`seAggNum = 3, seAggConst = 10`)! -/
theorem riesz_T3_se_agg_lower {a : ℕ} (ha3 : 3 ≤ a) {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 3 → Fin a → ℤ}
    (hh_rels : ∀ k : Fin 3, h k ∈ ternaryRels v)
    (hh_wt : ∀ k : Fin 3, l1Weight (h k) = 3)
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h k))
    let O3 := ((ternaryRels v).filter fun x => vecQ x ∈ V3).filter fun x => Odd (l1Weight x)
    let E := (ternaryRels v).filter fun z => z ≠ 0 ∧ Even (l1Weight z)
    ((δ + 4) / 8 ≤ ∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ∧
    (8 ≤ (O3.filter fun x => l1Weight x = 3).card →
      (3 * δ + 10) / 8 ≤ ∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) := by
  classical
  intro V3 O3 E
  have hT3 := (riesz_T3_bound ha3 hv_pos hv_inj hh_rels hh_wt hh_li hδ).1
  set E3 := ((ternaryRels v).filter fun x => vecQ x ∈ V3).filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  have hE3_sub : E3 ⊆ E := fun e he => by
    simp only [E3, E, Finset.mem_filter] at he ⊢; exact ⟨he.1.1, he.2⟩
  have hE3_le_E : ∑ e ∈ E3, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e ≤
      ∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e :=
    Finset.sum_le_sum_of_subset_of_nonneg hE3_sub fun e _ _ => by positivity
  have hO3_wt3_le : (((O3.filter fun x => l1Weight x = 3).card : ℝ) * ((δ + 3) / 8)) ≤
      ∑ x ∈ O3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    have h1 : ((O3.filter fun x => l1Weight x = 3).card : ℝ) * ((δ + 3) / 8) =
        ∑ x ∈ O3.filter (fun x => l1Weight x = 3), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
      norm_num
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
  -- The 6 vectors `±h 0, ±h 1, ±h 2` are distinct and in `O3.filter (l1Weight · = 3)`:
  have h6_le : 6 ≤ (O3.filter fun x => l1Weight x = 3).card := by
    let S6 : Finset (Fin a → ℤ) := {h 0, -h 0, h 1, -h 1, h 2, -h 2}
    have hneg_mem : ∀ k : Fin 3, -h k ∈ ternaryRels v := fun k => by
      refine mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩
      · rcases (mem_ternaryRels.mp (hh_rels k)).1 i with c | c | c <;> simp [c]
      · have := (mem_ternaryRels.mp (hh_rels k)).2
        have hs : ∑ i, (-h k) i * (v i : ℤ) = -(∑ i, h k i * (v i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
        rw [hs, this, neg_zero]
    have hvecQ_neg : ∀ k : Fin 3, vecQ (-h k) = -vecQ (h k) := fun k => by
      funext i; simp [vecQ]
    have hS6_sub : S6 ⊆ O3.filter (fun x => l1Weight x = 3) := by
      intro x hx
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [O3, Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨⟨hh_rels 0, Submodule.subset_span ⟨0, rfl⟩⟩, by rw [hh_wt 0]; decide⟩, hh_wt 0⟩
      · exact ⟨⟨⟨hneg_mem 0, by rw [hvecQ_neg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)⟩,
          by rw [l1Weight_neg, hh_wt 0]; decide⟩, by rw [l1Weight_neg, hh_wt 0]⟩
      · exact ⟨⟨⟨hh_rels 1, Submodule.subset_span ⟨1, rfl⟩⟩, by rw [hh_wt 1]; decide⟩, hh_wt 1⟩
      · exact ⟨⟨⟨hneg_mem 1, by rw [hvecQ_neg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)⟩,
          by rw [l1Weight_neg, hh_wt 1]; decide⟩, by rw [l1Weight_neg, hh_wt 1]⟩
      · exact ⟨⟨⟨hh_rels 2, Submodule.subset_span ⟨2, rfl⟩⟩, by rw [hh_wt 2]; decide⟩, hh_wt 2⟩
      · exact ⟨⟨⟨hneg_mem 2, by rw [hvecQ_neg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)⟩,
          by rw [l1Weight_neg, hh_wt 2]; decide⟩, by rw [l1Weight_neg, hh_wt 2]⟩
    have hne_pair : ∀ (i j : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) → (i ≠ j ∨ s = -1) → h i ≠ s • h j := by
      intro i j s hs hcond heq
      have hq : vecQ (h i) - (s : ℚ) • vecQ (h j) = 0 := by
        funext t; have ht := congrFun heq t; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ] at ht ⊢
        rw [ht]; push_cast; ring
      by_cases hij : i = j
      · subst hij
        have hs1 : s = -1 := hcond.resolve_left (by simp)
        subst hs1
        have h0 := Fintype.linearIndependent_iff.mp hh_li (fun k => if k = i then (2 : ℚ) else 0) (by
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]; funext t; have := congrFun hq t; simp only [Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply, Int.cast_neg, Int.cast_one] at this ⊢; linarith
          · intro k _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ i) hm) i
        norm_num at h0
      · have h0 := Fintype.linearIndependent_iff.mp hh_li (fun k => if k = i then (1 : ℚ) else if k = j then -(s : ℚ) else 0) (by
          have hsum : ∑ k : Fin 3, (if k = i then (1 : ℚ) else if k = j then -(s : ℚ) else 0) • vecQ (h k) =
              vecQ (h i) - (s : ℚ) • vecQ (h j) := by
            rw [Finset.sum_eq_add i j hij]
            · simp [Ne.symm hij, sub_eq_add_neg]
            · intro k _ hne; simp [hne.1, hne.2]
            · intro hm; exact absurd (Finset.mem_univ i) hm
            · intro hm; exact absurd (Finset.mem_univ j) hm
          rw [hsum, hq]) i
        simp at h0
    have hS6_card : S6.card = 6 := by
      dsimp only [S6]
      have h0n0 : h 0 ≠ -h 0 := by simpa using hne_pair 0 0 (-1) (Or.inr rfl) (Or.inr rfl)
      have h01 : h 0 ≠ h 1 := by simpa using hne_pair 0 1 1 (Or.inl rfl) (Or.inl (by decide))
      have h0n1 : h 0 ≠ -h 1 := by simpa using hne_pair 0 1 (-1) (Or.inr rfl) (Or.inl (by decide))
      have h02 : h 0 ≠ h 2 := by simpa using hne_pair 0 2 1 (Or.inl rfl) (Or.inl (by decide))
      have h0n2 : h 0 ≠ -h 2 := by simpa using hne_pair 0 2 (-1) (Or.inr rfl) (Or.inl (by decide))
      have hn01 : -h 0 ≠ h 1 := fun heq => h0n1 (by rw [← neg_neg (h 0), heq])
      have hn0n1 : -h 0 ≠ -h 1 := fun heq => h01 (neg_inj.mp heq)
      have hn02 : -h 0 ≠ h 2 := fun heq => h0n2 (by rw [← neg_neg (h 0), heq])
      have hn0n2 : -h 0 ≠ -h 2 := fun heq => h02 (neg_inj.mp heq)
      have h1n1 : h 1 ≠ -h 1 := by simpa using hne_pair 1 1 (-1) (Or.inr rfl) (Or.inr rfl)
      have h12 : h 1 ≠ h 2 := by simpa using hne_pair 1 2 1 (Or.inl rfl) (Or.inl (by decide))
      have h1n2 : h 1 ≠ -h 2 := by simpa using hne_pair 1 2 (-1) (Or.inr rfl) (Or.inl (by decide))
      have hn12 : -h 1 ≠ h 2 := fun heq => h1n2 (by rw [← neg_neg (h 1), heq])
      have hn1n2 : -h 1 ≠ -h 2 := fun heq => h12 (neg_inj.mp heq)
      have h2n2 : h 2 ≠ -h 2 := by simpa using hne_pair 2 2 (-1) (Or.inr rfl) (Or.inr rfl)
      simp [Finset.card_insert_of_notMem, h0n0, h01, h0n1, h02, h0n2, hn01, hn0n1, hn02, hn0n2,
        h1n1, h12, h1n2, hn12, hn1n2, h2n2]
    exact hS6_card ▸ Finset.card_le_card hS6_sub
  constructor
  · have h6R : (6 : ℝ) ≤ ((O3.filter fun x => l1Weight x = 3).card : ℝ) := by exact_mod_cast h6_le
    nlinarith
  · intro h8
    have h8R : (8 : ℝ) ≤ ((O3.filter fun x => l1Weight x = 3).card : ℝ) := by exact_mod_cast h8
    nlinarith

end RieszT3Agg

end LonelyRunner.RelationCapsSpecConeV5
