module

public import LonelyRunner.Sieve.SpecConeV5Shards.V3Bridge
public import LonelyRunner.Sieve.SpecConeV5Shards.Gram5
public import LonelyRunner.Sieve.SpecConeV5Shards.G5Refute

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` `3×3` Gram Checker (`exactGram3_v5`) & Shared `E_pos`/`D_0` Helpers

Formalizes:
1. Shared pure-kernel helpers (`intNormSq_three_imp_ternary`, `eVecs_to_Epos_bound`, `d0_basis_hits_le`)
   used uniformly across `exactGram3_v5`, `exactGram4_3333_v5`, and `exactGram4_v5`.
2. `exactGram3_v5` (exact `3×3` Gram matrix enumeration with `dedupExactMkOk`, `normSq_two_false`,
   `normSq_four_imp_ternary_even`, `orth3_at_least_two_disjoint_pairs`, `orth3_pm1_overlap_nonternary`,
   sound `orth3_overlap2_sum_ternary_imp_E` with `w0 == 6 && w1 == 6`, and `riesz_T3_se_agg_lower`).
3. Master refutation theorem `gram3_refuted` connecting `exactGram3_v5` to `ProfileRefuted`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2
open LonelyRunner.RelationCapsSpecConeV3

/-! ## §1. Shared Norm-3, `Epos`-Embedding & `D_0`-Bound Helpers -/

section SharedGramHelpers

/-- Every integer vector `z` with `intNormSq z = 3` is automatically ternary of `l1Weight 3`. -/
lemma intNormSq_three_imp_ternary {a : ℕ} {z : Fin a → ℤ} (hz : intNormSq z = 3) :
    (∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1) ∧ l1Weight z = 3 := by
  have hter : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
    have hle : (z i).natAbs ^ 2 ≤ 3 := by
      have h1 := Finset.single_le_sum (f := fun j => (z j).natAbs ^ 2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold intNormSq at hz; omega
    have ha : (z i).natAbs ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (z i).natAbs := by omega
      have : 4 ≤ (z i).natAbs ^ 2 := by nlinarith
      omega
    omega
  refine ⟨hter, ?_⟩
  rw [← intNormSq_eq_l1Weight_of_ternary hter, hz]

/-- Any `z ∈ ternaryRels v` with `l1Weight z = w_e` (`Even w_e`, `z ≠ 0`) has a unique canonical
representative `e ∈ Epos` with `e = z ∨ e = -z` (so `supp e = supp z` and `l1Weight e = w_e`). -/
lemma exists_Epos_rep {a : ℕ} {v : Fin a → ℕ} {Epos : Finset (Fin a → ℤ)}
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
      e ∈ Epos ∨ -e ∈ Epos)
    {z : Fin a → ℤ} (hz_r : z ∈ ternaryRels v) (hz_ne : z ≠ 0) (hz_ev : Even (l1Weight z)) :
    ∃ e ∈ Epos, (e = z ∨ e = -z) ∧ supp e = supp z ∧ l1Weight e = l1Weight z := by
  have hmem : z ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) :=
    Finset.mem_filter.mpr ⟨hz_r, hz_ne, hz_ev⟩
  rcases hEpos_cover z hmem with h1 | h2
  · exact ⟨z, h1, Or.inl rfl, rfl, rfl⟩
  · refine ⟨-z, h2, Or.inr rfl, ?_, ?_⟩
    · ext i; simp [supp]
    · unfold l1Weight; simp [Int.natAbs_neg]

/-- General `Epos` cardinality and `D_0` lower bound for any `Nodup` list `L` of `isLexPos`
coordinate vectors in `Fin k → ℤ` whose linear combinations lie in `ternaryRels v` with even weight
`w_e` (`w_e ≥ 4`). -/
theorem eVecs_to_Epos_bound {k a nOdd dNum dDen w_e : ℕ}
    (hdDen : 0 < dDen) (hwe_pos : 1 ≤ w_e) (hwe_ev : Even w_e)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ)
    {v : Fin a → ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    {K Epos : Finset (Fin a → ℤ)}
    (_hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
      e ∈ Epos ∨ -e ∈ Epos)
    {L : List (Fin k → ℤ)} (hL_nd : L.Nodup)
    (hL_ok : ∀ c ∈ L, isLexPos c ∧
      (∑ i : Fin k, c i • h i) ∈ ternaryRels v ∧ l1Weight (∑ i : Fin k, c i • h i) = w_e)
    (hitS : (Fin k → ℤ) → Finset (Finset (Fin a)))
    (hhit_ok : ∀ c ∈ L, ∀ S ∈ hitS c,
      S ∈ K.image supp ∧ ¬ Disjoint (supp (∑ i : Fin k, c i • h i)) S)
    (d0Fn : (Fin k → ℤ) → ℕ)
    (hd0Fn : ∀ c ∈ L, d0Fn c ≤ ∑ S ∈ hitS c, d0Unit nOdd dNum dDen w_e S.card) :
    let E0 := Epos.filter fun e => l1Weight e = w_e
    let D0 : (Fin a → ℤ) → ℝ := fun e =>
      ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
        2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
    L.length ≤ E0.card ∧
    ((L.map d0Fn).sum : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
      ∑ e ∈ E0, D0 e / (2 : ℝ) ^ w_e := by
  classical
  intro E0 D0
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_lo
  have hne_z : ∀ c ∈ L, (∑ i : Fin k, c i • h i) ≠ 0 := fun c hc h0 => by
    have hwt := (hL_ok c hc).2.2
    rw [h0, l1Weight_zero] at hwt; omega
  have hrep : ∀ c ∈ L, ∃ e ∈ Epos, (e = ∑ i : Fin k, c i • h i ∨ e = -(∑ i : Fin k, c i • h i)) ∧
      supp e = supp (∑ i : Fin k, c i • h i) ∧ l1Weight e = w_e := fun c hc => by
    obtain ⟨_, hr, hw⟩ := hL_ok c hc
    obtain ⟨e, he, hpm, hsu, hlw⟩ := exists_Epos_rep hEpos_cover hr (hne_z c hc) (hw ▸ hwe_ev)
    exact ⟨e, he, hpm, hsu, hlw.trans hw⟩
  let f : (Fin k → ℤ) → (Fin a → ℤ) := fun c =>
    if hc : c ∈ L then Classical.choose (hrep c hc) else 0
  have hf_mem : ∀ c ∈ L, f c ∈ E0 := fun c hc => by
    have hs := Classical.choose_spec (hrep c hc)
    simp only [f, hc, ↓reduceDIte, E0, Finset.mem_filter]
    exact ⟨hs.1, hs.2.2.2⟩
  have hf_inj : Set.InjOn f (L.toFinset : Set (Fin k → ℤ)) := by
    intro c1 hc1 c2 hc2 heq
    rw [Finset.mem_coe, List.mem_toFinset] at hc1 hc2
    have h1 := Classical.choose_spec (hrep c1 hc1)
    have h2 := Classical.choose_spec (hrep c2 hc2)
    simp only [f, hc1, hc2, ↓reduceDIte] at heq
    have hpm : (∑ i : Fin k, c1 i • h i) = (∑ i : Fin k, c2 i • h i) ∨
        (∑ i : Fin k, c1 i • h i) = -(∑ i : Fin k, c2 i • h i) := by
      rcases h1.2.1 with h1' | h1' <;> rcases h2.2.1 with h2' | h2'
      · left; rw [← h1', heq, h2']
      · right; rw [← h1', heq, h2']
      · right; have : -(∑ i : Fin k, c1 i • h i) = ∑ i : Fin k, c2 i • h i := by rw [← h1', heq, h2']
        rw [← neg_neg (∑ i : Fin k, c1 i • h i), this]
      · left; have : -(∑ i : Fin k, c1 i • h i) = -(∑ i : Fin k, c2 i • h i) := by rw [← h1', heq, h2']
        exact neg_injective this
    have hc_pm : c1 = c2 ∨ c1 = -c2 := by
      rcases hpm with hsum | hsum
      · left; funext j
        have hcomb : ∑ i : Fin k, ((c1 i : ℚ) - (c2 i : ℚ)) • vecQ (h i) = 0 := by
          funext t
          have ht := congrFun hsum t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
          have htQ : (∑ i : Fin k, (c1 i : ℚ) * (h i t : ℚ)) = ∑ i : Fin k, (c2 i : ℚ) * (h i t : ℚ) := by
            exact_mod_cast ht
          calc ∑ i : Fin k, ((c1 i : ℚ) - (c2 i : ℚ)) * (h i t : ℚ)
              = (∑ i : Fin k, (c1 i : ℚ) * (h i t : ℚ)) - (∑ i : Fin k, (c2 i : ℚ) * (h i t : ℚ)) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := sub_eq_zero.mpr htQ
        exact Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb j))
      · right; funext j
        have hcomb : ∑ i : Fin k, ((c1 i : ℚ) + (c2 i : ℚ)) • vecQ (h i) = 0 := by
          funext t
          have ht := congrFun hsum t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, vecQ, Pi.zero_apply] at ht ⊢
          have htQ : (∑ i : Fin k, (c1 i : ℚ) * (h i t : ℚ)) = -(∑ i : Fin k, (c2 i : ℚ) * (h i t : ℚ)) := by
            exact_mod_cast ht
          calc ∑ i : Fin k, ((c1 i : ℚ) + (c2 i : ℚ)) * (h i t : ℚ)
              = (∑ i : Fin k, (c1 i : ℚ) * (h i t : ℚ)) + (∑ i : Fin k, (c2 i : ℚ) * (h i t : ℚ)) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by linarith
        exact Int.cast_injective (eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.mp hh_li _ hcomb j))
    rcases hc_pm with rfl | hneg
    · rfl
    · exfalso; exact not_isLexPos_neg (hL_ok c2 hc2).1 (hneg ▸ (hL_ok c1 hc1).1)
  have hsub : L.toFinset.image f ⊆ E0 := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    exact hf_mem c (List.mem_toFinset.mp hc)
  have hcard : L.length ≤ E0.card := by
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL_nd).symm
      _ = (L.toFinset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ E0.card := Finset.card_le_card hsub
  refine ⟨hcard, ?_⟩
  have hsum_eq : (L.map d0Fn).sum = ∑ c ∈ L.toFinset, d0Fn c := by
    rw [List.sum_toFinset _ hL_nd]
  rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ c ∈ L.toFinset,
      (d0Fn c : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤ D0 (f c) / (2 : ℝ) ^ w_e := fun c hc => by
    have hcL : c ∈ L := List.mem_toFinset.mp hc
    have hsp := Classical.choose_spec (hrep c hcL)
    have hfc_supp : supp (f c) = supp (∑ i : Fin k, c i • h i) := by
      simp only [f, hcL, ↓reduceDIte]; exact hsp.2.2.1
    have hfc_wt : l1Weight (f c) = w_e := by
      simp only [f, hcL, ↓reduceDIte]; exact hsp.2.2.2
    have hle1 : (d0Fn c : ℝ) ≤ ((∑ S ∈ hitS c, d0Unit nOdd dNum dDen w_e S.card : ℕ) : ℝ) := by
      exact_mod_cast hd0Fn c hcL
    have hsub_hit : hitS c ⊆ (K.image supp).filter (fun S => ¬ Disjoint (supp (f c)) S) := fun S hS => by
      rw [Finset.mem_filter, hfc_supp]; exact hhit_ok c hcL S hS
    have hdd_pos : (0 : ℝ) < (dDen : ℝ) * (2 : ℝ) ^ nOdd := by positivity
    calc (d0Fn c : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd)
        ≤ ((∑ S ∈ hitS c, d0Unit nOdd dNum dDen w_e S.card : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) :=
          div_le_div_of_nonneg_right hle1 (le_of_lt hdd_pos)
      _ = ∑ S ∈ hitS c, (d0Unit nOdd dNum dDen w_e S.card : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ ∑ S ∈ hitS c, (2 * (δ + (w_e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ w_e := by
          refine Finset.sum_le_sum fun S _ => ?_
          have h1 := d0Unit_le_term (nOdd := nOdd) (dNum := dNum) (dDen := dDen)
            (w_e := w_e) (w_s := S.card) hdDen hwe_pos hδ_lo
          linarith
      _ ≤ ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp (f c)) S),
            (2 * (δ + (w_e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ w_e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hit (fun S _ _ =>
            div_nonneg (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg hδ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) (by positivity)) (by positivity))
      _ = D0 (f c) / (2 : ℝ) ^ w_e := by
          dsimp only [D0]; rw [hfc_wt, Finset.sum_div]
  calc ∑ c ∈ L.toFinset, (d0Fn c : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd)
      ≤ ∑ c ∈ L.toFinset, D0 (f c) / (2 : ℝ) ^ w_e := Finset.sum_le_sum hterm
    _ = ∑ e ∈ L.toFinset.image f, D0 e / (2 : ℝ) ^ w_e :=
        (Finset.sum_image (f := fun e => D0 e / (2 : ℝ) ^ w_e) hf_inj).symm
    _ ≤ ∑ e ∈ E0, D0 e / (2 : ℝ) ^ w_e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ =>
          div_nonneg (Finset.sum_nonneg fun S _ =>
            div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg hδ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) (by positivity)) (by positivity))

/-- Basis-hit `D_0` bound on `Fin k`: summing `d0Unit` over `safe_idx` basis indices `i` where
`¬ Disjoint (supp z) (supp (h i))` is bounded by `∑ S ∈ hitS, d0Unit ... S.card`. -/
lemma d0_safe_basis_le {k a nOdd dNum dDen w_e : ℕ}
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin k → Fin a → ℤ}
    (hh_O : ∀ i : Fin k, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    {K : Finset (Fin a → ℤ)}
    (hK_h : ∀ i : Fin k, ∃ y ∈ K, supp y = supp (h i))
    (safeB : Fin k → Bool)
    (hsafe : ∀ i : Fin k, safeB i = true →
      l1Weight (h i) ≤ 5 ∨ ∀ j : Fin k, j ≠ i → l1Weight (h j) ≠ l1Weight (h i))
    (hitB : Fin k → Bool) {z : Fin a → ℤ}
    (hhit : ∀ i : Fin k, safeB i = true → hitB i = true → ¬ Disjoint (supp z) (supp (h i))) :
    ∃ hitS : Finset (Finset (Fin a)),
      (∀ S ∈ hitS, S ∈ K.image supp ∧ ¬ Disjoint (supp z) S) ∧
      (∑ i : Fin k, if safeB i && hitB i then d0Unit nOdd dNum dDen w_e (l1Weight (h i)) else 0) ≤
        ∑ S ∈ hitS, d0Unit nOdd dNum dDen w_e S.card := by
  classical
  let idxSet : Finset (Fin k) := Finset.univ.filter fun i => safeB i && hitB i
  let hitS : Finset (Finset (Fin a)) := idxSet.image fun i => supp (h i)
  have hinj : Set.InjOn (fun i : Fin k => supp (h i)) (idxSet : Set (Fin k)) := by
    intro i hi j hj heq
    have hi_s : safeB i = true := (Bool.and_eq_true _ _ ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2).1
    have hj_s : safeB j = true := (Bool.and_eq_true _ _ ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2).1
    exact safe_idx_supp_inj hv_pos hv_inj (fun m => (Finset.mem_filter.mp (hh_O m)).1) hh_li
      ((hsafe i hi_s).imp_right fun h' t ht => by_contra fun hne => h' t hne ht) heq
  have hwt_card : ∀ i : Fin k, (supp (h i)).card = l1Weight (h i) := fun i =>
    supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1)
  refine ⟨hitS, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    have hi_ab := Bool.and_eq_true _ _ ▸ (Finset.mem_filter.mp hi).2
    obtain ⟨y, hyK, hys⟩ := hK_h i
    exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, hhit i hi_ab.1 hi_ab.2⟩
  · have h1 : (∑ i : Fin k, if safeB i && hitB i then d0Unit nOdd dNum dDen w_e (l1Weight (h i)) else 0) =
        ∑ i ∈ idxSet, d0Unit nOdd dNum dDen w_e (supp (h i)).card := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by rw [hwt_card i]
    rw [h1, Finset.sum_image hinj]

/-- `a - 1 + a % 2` is odd and bounds `l1Weight x` for all `x ∈ O`. -/
lemma nOdd_props {a : ℕ} {v : Fin a → ℕ} (ha3 : 3 ≤ a) :
    let nOdd := a - 1 + a % 2
    Odd nOdd ∧ 3 ≤ nOdd ∧
      ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd := by
  intro nOdd
  refine ⟨⟨nOdd / 2, by omega⟩, by omega, fun x hx => ?_⟩
  have hx_odd := (Finset.mem_filter.mp hx).2
  have hle_a : l1Weight x ≤ a := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1)]
    exact le_trans (Finset.card_le_univ _) (by simp)
  by_cases ha : a % 2 = 0
  · have hne : l1Weight x ≠ a := fun heq => by obtain ⟨m, hm⟩ := hx_odd; omega
    omega
  · omega

/-- Fischer lower bound on leading `k × k` Gram determinant from `det G_r > T` and `detMin = T / pTail + 1`. -/
lemma prefix_det_ge_of_div {r k a T : ℕ} (hkr : k ≤ r)
    {v : Fin a → ℕ} {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ j : Fin r, h j ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hdetT : (T : ℝ) < (gramMat (fun j => vecR (h j))).det) :
    let pTail := ((List.ofFn fun j : Fin r => l1Weight (h j)).drop k).prod
    ((T / pTail + 1 : ℕ) : ℤ) ≤ (gramMatZ (fun i : Fin k => h ⟨i.1, by omega⟩)).det := by
  intro pTail
  have hnorm : ∀ j : Fin r, normSq (vecR (h j)) = (l1Weight (h j) : ℝ) := fun j => by
    rw [normSq_vecR_eq_intNormSq,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O j)).1).1]
  have hfisch := gramMat_det_le_prefix_mul_suffix hkr (fun j => vecR (h j))
  simp only [hnorm] at hfisch
  have htail : (∏ j ∈ Finset.univ.filter (fun j : Fin r => k ≤ j.1), (l1Weight (h j) : ℝ)) =
      (pTail : ℝ) := by
    dsimp only [pTail]
    rw [← prod_filter_ge_eq_drop (fun j : Fin r => l1Weight (h j)) k, Nat.cast_prod]
  rw [htail, gramMat_det_eq_int_cast (fun i : Fin k => h ⟨i.1, by omega⟩)] at hfisch
  have hT_lt : (T : ℤ) < (gramMatZ (fun i : Fin k => h ⟨i.1, by omega⟩)).det * (pTail : ℤ) := by
    exact_mod_cast lt_of_lt_of_le hdetT hfisch
  have hpt_pos : 0 < pTail := by
    by_contra h0
    have hp0 : pTail = 0 := by omega
    rw [hp0, Nat.cast_zero, mul_zero] at hT_lt
    exact absurd hT_lt (not_lt.mpr (Int.natCast_nonneg _))
  have hdiv : (T / pTail : ℤ) * (pTail : ℤ) ≤ (T : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self T pTail
  by_contra hlt
  push Not at hlt
  have hle : (gramMatZ (fun i : Fin k => h ⟨i.1, by omega⟩)).det ≤ (T / pTail : ℤ) := by omega
  have hmul : (gramMatZ (fun i : Fin k => h ⟨i.1, by omega⟩)).det * (pTail : ℤ) ≤ (T / pTail : ℤ) * (pTail : ℤ) :=
    mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
  linarith

end SharedGramHelpers

/-! ## §2. `Vec3` Primitives & `exactGram3_v5` Checker -/

section ExactGram3

abbrev Vec3 := ℤ × ℤ × ℤ

@[inline] def isLexPos3 (v : Vec3) : Bool :=
  (v.1 > 0) || (v.1 == 0 && (v.2.1 > 0 || (v.2.1 == 0 && v.2.2 > 0)))

@[inline] def canon3 (v : Vec3) : Vec3 :=
  if isLexPos3 v then v else (-v.1, -v.2.1, -v.2.2)

@[inline] def parMask3 (v : Vec3) : ℕ :=
  (v.1.natAbs % 2) + 2 * (v.2.1.natAbs % 2) + 4 * (v.2.2.natAbs % 2)

@[inline] def vec3ToFn (v : Vec3) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

def linComb3 {a : ℕ} (h : Fin 3 → Fin a → ℤ) (v : Vec3) : Fin a → ℤ :=
  ∑ i : Fin 3, vec3ToFn v i • h i

@[inline] def quad3 (d0 d1 d2 : ℕ) (g01 g02 g12 : ℤ) (v : Vec3) : ℤ :=
  (d0 : ℤ) * v.1 * v.1 + (d1 : ℤ) * v.2.1 * v.2.1 + (d2 : ℤ) * v.2.2 * v.2.2 +
    2 * (g01 * v.1 * v.2.1 + g02 * v.1 * v.2.2 + g12 * v.2.1 * v.2.2)

@[inline] def dotRow3 (d0 d1 d2 : ℕ) (g01 g02 g12 : ℤ) (i : Fin 3) (v : Vec3) : ℤ :=
  match i with
  | ⟨0, _⟩ => (d0 : ℤ) * v.1 + g01 * v.2.1 + g02 * v.2.2
  | ⟨1, _⟩ => g01 * v.1 + (d1 : ℤ) * v.2.1 + g12 * v.2.2
  | ⟨2, _⟩ => g02 * v.1 + g12 * v.2.1 + (d2 : ℤ) * v.2.2

lemma isLexPos3_iff (v : Vec3) : isLexPos3 v = true ↔ isLexPos (vec3ToFn v) := by
  rcases v with ⟨x0, x1, x2⟩
  unfold isLexPos3 isLexPos vec3ToFn
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h0 | ⟨rfl, h1 | ⟨rfl, h2⟩⟩
    · exact ⟨0, fun j hj => by fin_cases j <;> simp at hj, by simpa using h0⟩
    · exact ⟨1, fun j hj => by fin_cases j <;> simp_all, by simpa using h1⟩
    · exact ⟨2, fun j hj => by fin_cases j <;> simp_all, by simpa using h2⟩
  · rintro ⟨i, hlt, hi⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    fin_cases i
    · left; exact hi
    · right; exact ⟨by simpa using hlt 0 (by decide), Or.inl hi⟩
    · right; exact ⟨by simpa using hlt 0 (by decide), Or.inr ⟨by simpa using hlt 1 (by decide), hi⟩⟩

lemma canon3_isLexPos3 {v : Vec3} (hv : v ≠ (0, 0, 0)) : isLexPos3 (canon3 v) = true := by
  rcases v with ⟨x0, x1, x2⟩
  unfold canon3 isLexPos3
  by_cases h : ((x0 > 0) || (x0 == 0 && (x1 > 0 || (x1 == 0 && x2 > 0)))) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    have hnot : ¬ (x0 > 0 ∨ (x0 = 0 ∧ (x1 > 0 ∨ (x1 = 0 ∧ x2 > 0)))) := by
      intro hp; exact h (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hp)
    by_cases hx0 : x0 = 0
    · subst hx0
      by_cases hx1 : x1 = 0
      · subst hx1
        have hne2 : x2 ≠ 0 := fun h' => hv (by simp [h'])
        right; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      · right; exact ⟨by omega, Or.inl (by omega)⟩
    · left; omega

lemma linComb3_neg {a : ℕ} (h : Fin 3 → Fin a → ℤ) (v : Vec3) :
    linComb3 h (-v.1, -v.2.1, -v.2.2) = -linComb3 h v := by
  ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]; ring

lemma linComb3_canon3 {a : ℕ} (h : Fin 3 → Fin a → ℤ) (v : Vec3) :
    linComb3 h (canon3 v) = linComb3 h v ∨ linComb3 h (canon3 v) = -linComb3 h v := by
  unfold canon3; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (linComb3_neg h v)

lemma parMask3_eq (v : Vec3) : parMask3 v = parMask (vec3ToFn v) := by
  unfold parMask3 parMask vec3ToFn
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  rcases Nat.mod_two_eq_zero_or_one v.1.natAbs with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one v.2.1.natAbs with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one v.2.2.natAbs with h2 | h2 <;>
  simp [h0, h1, h2]

lemma intNormSq_linComb3 {a d0 d1 d2 : ℕ} {g01 g02 g12 : ℤ} {h : Fin 3 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2)
    (ht : ∀ i : Fin 3, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 1) (h 2) = g12)
    (v : Vec3) :
    (intNormSq (linComb3 h v) : ℤ) = quad3 d0 d1 d2 g01 g02 g12 v := by
  unfold linComb3 quad3
  rw [intNormSq_linComb_eq h (vec3ToFn v), Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, vec3ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd0 : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1]
  have hd1 : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1]
  have hd2 : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2]
  have hsym : ∀ i j : Fin 3, dotZ (h j) (h i) = dotZ (h i) (h j) := fun i j => by
    unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [hd0, hd1, hd2, hsym 0 1, hsym 0 2, hsym 1 2, hg.1, hg.2.1, hg.2.2]
  ring

lemma dotZ_basis_linComb3 {a d0 d1 d2 : ℕ} {g01 g02 g12 : ℤ} {h : Fin 3 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2)
    (ht : ∀ i : Fin 3, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 1) (h 2) = g12)
    (i : Fin 3) (v : Vec3) :
    dotZ (h i) (linComb3 h v) = dotRow3 d0 d1 d2 g01 g02 g12 i v := by
  unfold linComb3
  rw [dotZ_basis_linComb h (vec3ToFn v) i, Fin.sum_univ_three]
  simp only [vec3ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd0 : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1]
  have hd1 : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1]
  have hd2 : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2]
  have hsym : ∀ u w : Fin 3, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
    unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  fin_cases i
  · change dotZ (h 0) (h 0) * v.1 + dotZ (h 0) (h 1) * v.2.1 + dotZ (h 0) (h 2) * v.2.2 = (d0 : ℤ) * v.1 + g01 * v.2.1 + g02 * v.2.2
    rw [hd0, hg.1, hg.2.1]
  · change dotZ (h 1) (h 0) * v.1 + dotZ (h 1) (h 1) * v.2.1 + dotZ (h 1) (h 2) * v.2.2 = g01 * v.1 + (d1 : ℤ) * v.2.1 + g12 * v.2.2
    rw [hsym 0 1, hd1, hg.1, hg.2.2]
  · change dotZ (h 2) (h 0) * v.1 + dotZ (h 2) (h 1) * v.2.1 + dotZ (h 2) (h 2) * v.2.2 = g02 * v.1 + g12 * v.2.1 + (d2 : ℤ) * v.2.2
    rw [hsym 0 2, hsym 1 2, hd2, hg.2.1, hg.2.2]

/-- Pure-kernel `3×3` Gram inner enumeration result: either `none` (matrix refuted by `normSq ≤ 2`
or greedy weight-3 violation), or `some (e4Vecs, oddVecs)` where `e4Vecs` is nodup and `oddVecs`
records every lex-positive odd-parity vector `(q, v)` with `q ≤ wEvalMax`. -/
def enumBox3 (d0 d1 d2 : ℕ) (g01 g02 g12 : ℤ) (wEvalMax b0 b1 b2 : ℕ) :
    Option (List Vec3 × List (ℕ × Vec3)) :=
  let rec go2 (x0 x1 x2 : ℤ) (n2 : ℕ) (e4 : List Vec3) (ov : List (ℕ × Vec3)) :
      Option (List Vec3 × List (ℕ × Vec3)) :=
    match n2 with
    | 0 => some (e4, ov)
    | n2' + 1 =>
      let v : Vec3 := (x0, x1, x2)
      if !isLexPos3 v then go2 x0 x1 (x2 + 1) n2' e4 ov
      else
        let qz := quad3 d0 d1 d2 g01 g02 g12 v
        if qz ≤ 2 then none
        else
          let q := qz.toNat
          if q == 4 then go2 x0 x1 (x2 + 1) n2' (v :: e4) ov
          else if (x0 + x1 + x2) % 2 == 0 || q > wEvalMax then go2 x0 x1 (x2 + 1) n2' e4 ov
          else if q == 3 && ((x2 != 0 && d2 > 3) || (x1 != 0 && d1 > 3) || d0 > 3) then none
          else go2 x0 x1 (x2 + 1) n2' e4 ((q, v) :: ov)
  let rec go1 (x0 x1 : ℤ) (n1 : ℕ) (e4 : List Vec3) (ov : List (ℕ × Vec3)) :
      Option (List Vec3 × List (ℕ × Vec3)) :=
    match n1 with
    | 0 => some (e4, ov)
    | n1' + 1 =>
      match go2 x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) e4 ov with
      | none => none
      | some (e4', ov') => go1 x0 (x1 + 1) n1' e4' ov'
  let rec go0 (x0 : ℤ) (n0 : ℕ) (e4 : List Vec3) (ov : List (ℕ × Vec3)) :
      Option (List Vec3 × List (ℕ × Vec3)) :=
    match n0 with
    | 0 => some (e4, ov)
    | n0' + 1 =>
      match go1 x0 (-(b1 : ℤ)) (2 * b1 + 1) e4 ov with
      | none => none
      | some (e4', ov') => go0 (x0 + 1) n0' e4' ov'
  go0 (-(b0 : ℤ)) (2 * b0 + 1) [] []

def safeIdx3 (d0 d1 d2 : ℕ) (i : Fin 3) : Bool :=
  match i with
  | ⟨0, _⟩ => decide (d0 ≤ 5) || decide (d0 ≠ d1 && d0 ≠ d2)
  | ⟨1, _⟩ => decide (d1 ≤ 5) || decide (d1 ≠ d0 && d1 ≠ d2)
  | ⟨2, _⟩ => decide (d2 ≤ 5) || decide (d2 ≠ d0 && d2 ≠ d1)

def d0For3 (nOdd dNum dDen w_e d0 d1 d2 : ℕ) (g01 g02 g12 : ℤ) (ev : Vec3) : ℕ :=
  (if safeIdx3 d0 d1 d2 0 && decide (dotRow3 d0 d1 d2 g01 g02 g12 0 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d0 else 0) +
  (if safeIdx3 d0 d1 d2 1 && decide (dotRow3 d0 d1 d2 g01 g02 g12 1 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d1 else 0) +
  (if safeIdx3 d0 d1 d2 2 && decide (dotRow3 d0 d1 d2 g01 g02 g12 2 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d2 else 0)

def minMask3 (oddVecs : List (ℕ × Vec3)) (fvecs : List Vec3) (jw k : ℕ) : ℕ :=
  oddVecs.foldl (fun best qv =>
    let (q, v) := qv
    if parMask3 v != k || v ∈ fvecs then best
    else if jw < 3 && v.2.2 != 0 then best
    else if jw < 2 && v.2.1 != 0 then best
    else if q < best then q else best) 999

def countMasks3 (oddVecs : List (ℕ × Vec3)) (fvecs : List Vec3) (jw w : ℕ) : ℕ :=
  let c1 := if minMask3 oddVecs fvecs jw 1 ≤ w then 1 else 0
  let c2 := if jw ≥ 2 && minMask3 oddVecs fvecs jw 2 ≤ w then 1 else 0
  let c4 := if jw ≥ 3 && minMask3 oddVecs fvecs jw 4 ≤ w then 1 else 0
  let c7 := if jw ≥ 3 && minMask3 oddVecs fvecs jw 7 ≤ w then 1 else 0
  c1 + c2 + c4 + c7

def evalSt3 (nOdd dNum dDen d0 d1 d2 wEvalMax : ℕ) (g01 g02 g12 : ℤ)
    (jwFn mBase : ℕ → ℕ) (m4 d0_4 : ℕ) (oddVecs : List (ℕ × Vec3))
    (fvecs : List Vec3) (e4x : ℕ) (e6s : List Vec3) : Bool :=
  let e6u := e6s.dedup
  let mA : ℕ → ℕ := fun w =>
    let jw := jwFn w
    if jw == 0 then 0
    else if jw ≤ 3 && w ≤ wEvalMax then min (mBase w) (2 * countMasks3 oddVecs fvecs jw w)
    else mBase w
  let ab := r6AbelSum nOdd dNum dDen mA
  let mk := abelMInt nOdd mA
  let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
  let (seN, seC) :=
    if !has333 then (0, 0)
    else if minMask3 oddVecs fvecs 3 7 ≤ 3 then (3, 10)
    else (1, 4)
  let d0_6 := (e6u.map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum
  dedupExactMkOk ab mk nOdd dNum dDen (max m4 e4x) e6u.length (d0_4 + d0_6) seN seC

/-- Sound `orth3_overlap2_sum_ternary_imp_E` rule list on `(3, 3, 5)` with `g01 = 0`:
uses the exact sound condition `c3 = (w0 == 6 && w1 == 6)`. -/
def sb3 (eval : List Vec3 → ℕ → List Vec3 → Bool) :
    List (Vec3 × Bool × Bool × List Vec3) → List Vec3 → ℕ → List Vec3 → Bool
  | [], fv, e4x, e6s => eval fv e4x e6s
  | (cv, he4, he6, ep) :: rest, fv, e4x, e6s =>
    if eval fv e4x e6s then true
    else
      sb3 eval rest (cv :: fv) e4x e6s &&
      (if he4 then sb3 eval rest fv (max e4x 1) e6s else true) &&
      (if he6 then sb3 eval rest fv e4x (ep ++ e6s) else true)

def checkMat3 (nOdd dNum dDen d0 d1 d2 detMin wEvalMax : ℕ)
    (jwFn mBase : ℕ → ℕ) (g01 g02 g12 : ℤ) : Bool :=
  let c22 := (d0 : ℤ) * d1 - g01 * g01
  let c11 := (d0 : ℤ) * d2 - g02 * g02
  let c00 := (d1 : ℤ) * d2 - g12 * g12
  if c22 ≤ 0 || c22 * (d2 : ℤ) < (detMin : ℤ) then true
  else if c11 ≤ 0 || c11 * (d1 : ℤ) < (detMin : ℤ) then true
  else if c00 ≤ 0 || c00 * (d0 : ℤ) < (detMin : ℤ) then true
  else
    let det := detSym3 d0 d1 d2 g01 g02 g12
    if det < (detMin : ℤ) then true
    else
      let b0 := Nat.sqrt (wEvalMax * c00.toNat / det.toNat)
      let b1 := Nat.sqrt (wEvalMax * c11.toNat / det.toNat)
      let b2 := Nat.sqrt (wEvalMax * c22.toNat / det.toNat)
      match enumBox3 d0 d1 d2 g01 g02 g12 wEvalMax b0 b1 b2 with
      | none => true
      | some (e4Vecs, oddVecs) =>
        let m4 := e4Vecs.length
        let d0_4 := (e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12)).sum
        let eval := evalSt3 nOdd dNum dDen d0 d1 d2 wEvalMax g01 g02 g12 jwFn mBase m4 d0_4 oddVecs
        let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
        if has333 && g01 == 0 && g02 == 0 && g12 == 0 &&
            eval [] 0 [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)] then true
        else if eval [] 0 [] then true
        else if has333 &&
            ((if g01 == 0 then 1 else 0) + (if g02 == 0 then 1 else 0) + (if g12 == 0 then 1 else 0) == 2) &&
            ((if g01.natAbs == 1 then 1 else 0) + (if g02.natAbs == 1 then 1 else 0) + (if g12.natAbs == 1 then 1 else 0) == 1) then
          let f7 := oddVecs.filterMap fun qv =>
            let v := qv.2
            if parMask3 v == 7 && v.1.natAbs == 1 && v.2.1.natAbs == 1 && v.2.2.natAbs == 1 then some v else none
          let pe01 : List Vec3 := [(1, 1, 0), (1, -1, 0)]
          let pe02 : List Vec3 := [(1, 0, 1), (1, 0, -1)]
          let pe12 : List Vec3 := [(0, 1, 1), (0, 1, -1)]
          let (e6A, e6B) :=
            if g01 != 0 then (pe02, pe12)
            else if g02 != 0 then (pe01, pe12)
            else (pe01, pe02)
          eval [] 0 e6A && eval [] 0 e6B && eval f7 0 []
        else if d0 == 3 && d1 == 3 && g01 == 0 && d2 == 5 then
          if !eval [] 0 [(1, 1, 0), (1, -1, 0)] then false
          else
            let signs : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
            let (fImp, bRules) := signs.foldl (fun (acc : List Vec3 × List (Vec3 × Bool × Bool × List Vec3)) ss =>
              let (s1, s2) := ss
              let cv := canon3 (1, s1, s2)
              if !oddVecs.any (fun qv => parMask3 qv.2 == 7 && qv.2 == cv) then acc
              else
                let w0 : ℤ := 8 + 2 * s2 * g02
                let w1 : ℤ := 8 + 2 * s1 * s2 * g12
                let c1 := (w0 == 4)
                let c2 := (w1 == 4)
                let c3 := (w0 == 6) && (w1 == 6)
                if !(c1 || c2 || c3) then (cv :: acc.1, acc.2)
                else (acc.1, (cv, c1 || c2, c3, [canon3 (1, 0, s2), canon3 (0, s1, s2)]) :: acc.2))
              ([], [])
            sb3 eval bRules fImp 0 []
        else false

/-- Pure-kernel `3×3` Gram certifier (`exactGram3_v5`). -/
def exactGram3_v5 (a T dNum dDen : ℕ) (s : List ℕ) (useBaseA : Bool := false) : Bool :=
  let p := s.foldl (· * ·) 1
  if decide (4 * T < p) || decide (s.length < 3) then false
  else
    let d0 := s.getD 0 0; let d1 := s.getD 1 0; let d2 := s.getD 2 0
    if decide (d2 > 7) || decide (d0 < 3) || decide (d0 > d1) || decide (d1 > d2) then false
    else
      let nOdd := a - 1 + a % 2
      if decide (nOdd < 7) || decide (nOdd > 21) then false
      else
        let pTail := (s.drop 3).prod
        if pTail == 0 then false
        else
          let detMin := T / pTail + 1
          if detMin > d0 * d1 * d2 then true
          else
            let jwFn : ℕ → ℕ := fun w => (s.filter (· ≤ w)).length
            let wEvalMax : ℕ :=
              if jwFn 11 == 3 && 11 ≤ nOdd then 11
              else if jwFn 9 == 3 && 9 ≤ nOdd then 9
              else if jwFn 7 == 3 && 7 ≤ nOdd then 7
              else if jwFn 5 == 3 && 5 ≤ nOdd then 5
              else if jwFn 3 == 3 then 3
              else 0
            if wEvalMax == 0 then false
            else
              let mBase : ℕ → ℕ :=
                if useBaseA then specConeKBoundSkip 3 a T s else cumKBound a s
              let b01 := bndOf d0 d1
              let b02 := bndOf d0 d2
              let b12 := bndOf d1 d2
              allNatRange 0 (b01 + 1) fun g01 =>
                allNatRange 0 (b02 + 1) fun g02 =>
                  let lo12 : ℤ := if g01 == 0 then 0 else -(b12 : ℤ)
                  let len12 : ℕ := if g01 == 0 then b12 + 1 else 2 * b12 + 1
                  allIntRange lo12 len12 fun g12 =>
                    checkMat3 nOdd dNum dDen d0 d1 d2 detMin wEvalMax jwFn mBase (g01 : ℤ) (g02 : ℤ) g12

/-! ### Soundness Proof for `exactGram3_v5` -/

/-- Exact specification of `enumBox3`: either `none` implies `False` (contradiction with `h`), or
`some (e4Vecs, oddVecs)` gives nodup `e4Vecs` of `E_4` vectors and complete `oddVecs` covering
every lex-positive `c` with `|c_i| ≤ b_i` and `linComb3 h c ∈ O` of weight `≤ wEvalMax`. -/
lemma enumBox3_spec {a d0 d1 d2 wEvalMax b0 b1 b2 : ℕ} {g01 g02 g12 : ℤ}
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 3 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 3, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 1) (h 2) = g12)
    (hgreedy3 : ∀ c : Vec3, linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb3 h c) = 3 → (c.2.2 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3) :
    match enumBox3 d0 d1 d2 g01 g02 g12 wEvalMax b0 b1 b2 with
    | none => False
    | some (e4Vecs, oddVecs) =>
      e4Vecs.Nodup ∧
      (∀ c ∈ e4Vecs, isLexPos3 c = true ∧
        linComb3 h c ∈ ternaryRels v ∧ l1Weight (linComb3 h c) = 4) ∧
      (∀ qv ∈ oddVecs, isLexPos3 qv.2 = true ∧
        (qv.1 : ℤ) = quad3 d0 d1 d2 g01 g02 g12 qv.2 ∧ qv.1 ≤ wEvalMax) ∧
      (∀ c : Vec3, isLexPos3 c = true →
        c.1.natAbs ≤ b0 → c.2.1.natAbs ≤ b1 → c.2.2.natAbs ≤ b2 →
        linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        l1Weight (linComb3 h c) ≤ wEvalMax →
        (l1Weight (linComb3 h c), c) ∈ oddVecs) := by
  have ht : ∀ i : Fin 3, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have horth_c : ∀ c : Vec3, ∑ t : Fin a, linComb3 h c t * (v t : ℤ) = 0 := fun c =>
    linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec3ToFn c)
  have hne_c : ∀ c : Vec3, isLexPos3 c = true → linComb3 h c ≠ 0 := fun c hc h0 => by
    have hlp := (isLexPos3_iff c).mp hc
    obtain ⟨i0, hi0, _⟩ := hlp
    have hcomb : ∑ i : Fin 3, (vec3ToFn c i : ℚ) • vecQ (h i) = 0 := by
      funext t; have ht0 := congrFun h0 t
      simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
      exact_mod_cast ht0
    have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb i0
    have : vec3ToFn c i0 = 0 := Int.cast_eq_zero.mp hz
    omega
  -- Prove by nested induction on go2, go1, go0 preserving invariant on `(e4, ov)`!
  let Inv (P : Vec3 → Prop) (e4 : List Vec3) (ov : List (ℕ × Vec3)) : Prop :=
    e4.Nodup ∧
    (∀ c ∈ e4, P c ∧ isLexPos3 c = true ∧ linComb3 h c ∈ ternaryRels v ∧ l1Weight (linComb3 h c) = 4) ∧
    (∀ qv ∈ ov, isLexPos3 qv.2 = true ∧ (qv.1 : ℤ) = quad3 d0 d1 d2 g01 g02 g12 qv.2 ∧ qv.1 ≤ wEvalMax)
  have hstep_pt : ∀ (c : Vec3) (P : Vec3 → Prop) (e4 : List Vec3) (ov : List (ℕ × Vec3)),
      Inv P e4 ov → ¬ P c →
      isLexPos3 c = true →
      let qz := quad3 d0 d1 d2 g01 g02 g12 c
      qz > 2 ∧
      (qz.toNat = 4 → Inv (fun u => P u ∨ u = c) (c :: e4) ov) ∧
      (qz.toNat = 3 → (c.1 + c.2.1 + c.2.2) % 2 ≠ 0 → qz.toNat ≤ wEvalMax →
        ¬ ((c.2.2 ≠ 0 ∧ d2 > 3) ∨ (c.2.1 ≠ 0 ∧ d1 > 3) ∨ d0 > 3)) := by
    intro c P e4 ov hInv hnP hlp
    have hq_eq : (intNormSq (linComb3 h c) : ℤ) = quad3 d0 d1 d2 g01 g02 g12 c :=
      intNormSq_linComb3 hd ht hg c
    have hgt2 : quad3 d0 d1 d2 g01 g02 g12 c > 2 := by
      by_contra hle
      exact normSq_two_false hv_pos hv_inj (horth_c c) (hne_c c hlp) (by omega)
    refine ⟨hgt2, ?_, ?_⟩
    · intro hq4
      have hsq4 : intNormSq (linComb3 h c) = 4 := by omega
      obtain ⟨hr, hw⟩ := normSq_four_imp_ternary_even hv_pos (horth_c c) hsq4
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hnP (hInv.2.1 c hmem).1, hInv.1⟩, ?_, hInv.2.2⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact ⟨Or.inr rfl, hlp, hr, hw⟩
      · have := hInv.2.1 u hmem; exact ⟨Or.inl this.1, this.2⟩
    · intro hq3 _ _ hbad
      have hsq3 : intNormSq (linComb3 h c) = 3 := by omega
      obtain ⟨hter, hwt⟩ := intNormSq_three_imp_ternary hsq3
      have hO : linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
        Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨hter, horth_c c⟩, by rw [hwt]; exact ⟨1, rfl⟩⟩
      have hg3 := hgreedy3 c hO hwt
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2 <;> omega
  have hgo2 : ∀ (x0 x1 x2 : ℤ) (n2 : ℕ) (P : Vec3 → Prop) (e4 : List Vec3) (ov : List (ℕ × Vec3)),
      Inv P e4 ov → (∀ u, P u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1) ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2 < x2)) →
      match enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 x2 n2 e4 ov with
      | none => False
      | some (e4', ov') =>
        Inv (fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ x2 ≤ u.2.2 ∧ u.2.2 < x2 + n2)) e4' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z2 : ℤ, x2 ≤ z2 → z2 < x2 + n2 →
          let c : Vec3 := (x0, x1, z2)
          isLexPos3 c = true →
          linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb3 h c) ≤ wEvalMax →
          (l1Weight (linComb3 h c), c) ∈ ov') := by
    intro x0 x1 x2 n2
    induction n2 generalizing x2 with
    | zero =>
      intro P e4 ov hInv _
      simp only [enumBox3.go2]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z2 h1 h2 => by omega⟩
    | succ n2' ih =>
      intro P e4 ov hInv hP_lt
      unfold enumBox3.go2
      set c : Vec3 := (x0, x1, x2)
      have hnPc : ¬ P c := fun hpc => by
        rcases hP_lt c hpc with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> simp [c] at *
      let P' : Vec3 → Prop := fun u => P u ∨ u = c
      have hP'_lt : ∀ u, P' u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1) ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2 < x2 + 1) := by
        intro u hu
        rcases hu with hp | rfl
        · rcases hP_lt u hp with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, by dsimp only [c]; omega⟩)
      have hP'_sub : ∀ u, (P' u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ x2 + 1 ≤ u.2.2 ∧ u.2.2 < x2 + 1 + n2')) →
          (P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ x2 ≤ u.2.2 ∧ u.2.2 < x2 + (n2' + 1 : ℕ))) := by
        intro u hu
        rcases hu with (hp | rfl) | ⟨h1, h2, h3, h4⟩
        · exact Or.inl hp
        · exact Or.inr ⟨rfl, rfl, le_rfl, by dsimp only [c]; omega⟩
        · exact Or.inr ⟨h1, h2, by omega, by omega⟩
      by_cases hlp : isLexPos3 c = true
      · simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hgt2, hq4_inv, hq3_ok⟩ := hstep_pt c P e4 ov hInv hnPc hlp
        have hnotle : ¬ (quad3 d0 d1 d2 g01 g02 g12 c ≤ 2) := by omega
        simp only [hnotle, ↓reduceIte]
        set q := (quad3 d0 d1 d2 g01 g02 g12 c).toNat
        have hq_cast : (q : ℤ) = quad3 d0 d1 d2 g01 g02 g12 c := by omega
        have hq_norm : q = intNormSq (linComb3 h c) := by
          have := intNormSq_linComb3 hd ht hg c; omega
        by_cases hq4 : q = 4
        · simp only [hq4, beq_self_eq_true, ↓reduceIte]
          have hrec := ih (x2 + 1) P' (c :: e4) ov (hq4_inv hq4) hP'_lt
          cases hm : enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' (c :: e4) ov with
          | none => rw [hm] at hrec; exact hrec
          | some res =>
            rw [hm] at hrec
            refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
              hrec.2.1, fun z2 hz1 hz2 hlpz hOz hwz => ?_⟩
            by_cases hz_eq : z2 = x2
            · subst hz_eq
              have hwt4 : l1Weight (linComb3 h c) = 4 := by
                rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm, hq4]
              obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hOz).2; rw [hwt4] at hm'; omega
            · exact hrec.2.2 z2 (by omega) (by omega) hlpz hOz hwz
        · simp only [hq4, beq_iff_eq, ↓reduceIte]
          by_cases hskip : ((x0 + x1 + x2) % 2 == 0 || decide (q > wEvalMax)) = true
          · simp only [hskip, ↓reduceIte]
            have hInv' : Inv P' e4 ov := ⟨hInv.1, fun u hu => ⟨Or.inl (hInv.2.1 u hu).1, (hInv.2.1 u hu).2⟩, hInv.2.2⟩
            have hrec := ih (x2 + 1) P' e4 ov hInv' hP'_lt
            cases hm : enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ov with
            | none => rw [hm] at hrec; exact hrec
            | some res =>
              rw [hm] at hrec
              refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                hrec.2.1, fun z2 hz1 hz2 hlpz hOz hwz => ?_⟩
              by_cases hz_eq : z2 = x2
              · subst hz_eq
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip
                have hwt_eq : l1Weight (linComb3 h c) = q := by
                  rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm]
                rcases hskip with hev | hbig
                · have hodd_s := linComb_odd_coords (c := vec3ToFn c) ht (fun i => (Finset.mem_filter.mp (hh_O i)).2)
                    (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1 (Finset.mem_filter.mp hOz).2
                  rw [Fin.sum_univ_three] at hodd_s
                  simp only [vec3ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c] at hodd_s
                  omega
                · dsimp only [c] at hwt_eq; omega
              · exact hrec.2.2 z2 (by omega) (by omega) hlpz hOz hwz
          · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
            have hskip' : (x0 + x1 + x2) % 2 ≠ 0 ∧ ¬ (q > wEvalMax) := by
              have hf := Bool.eq_false_iff.mpr hskip
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hf; exact hf
            have hnotbad : (decide (q = 3) &&
                ((decide (x2 ≠ 0) && decide (d2 > 3)) || (decide (x1 ≠ 0) && decide (d1 > 3)) || decide (d0 > 3))) = false := by
              by_contra htrue
              have ht' : (decide (q = 3) &&
                  ((decide (x2 ≠ 0) && decide (d2 > 3)) || (decide (x1 ≠ 0) && decide (d1 > 3)) || decide (d0 > 3))) = true :=
                Bool.eq_true_of_not_eq_false htrue
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht'
              exact hq3_ok ht'.1 (by dsimp only [c]; exact hskip'.1) (by omega)
                (by dsimp only [c]; rcases ht'.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h2
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr (Or.inl ⟨h1, h2⟩)
                    · exact Or.inr (Or.inr h2))
            have hnotbad' : ¬ (q = 3 ∧ ((x2 ≠ 0 ∧ d2 > 3) ∨ (x1 ≠ 0 ∧ d1 > 3) ∨ d0 > 3)) := by
              rintro ⟨h1, h2⟩
              have ht : (decide (q = 3) &&
                  ((decide (x2 ≠ 0) && decide (d2 > 3)) || (decide (x1 ≠ 0) && decide (d1 > 3)) || decide (d0 > 3))) = true := by
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a2
                · exact ⟨h1, Or.inl (Or.inl ⟨a1, a2⟩)⟩
                · exact ⟨h1, Or.inl (Or.inr ⟨a1, a2⟩)⟩
                · exact ⟨h1, Or.inr a2⟩
              rw [ht] at hnotbad; cases hnotbad
            have hite : (if (q == 3) && ((x2 != 0 && decide (d2 > 3)) || (x1 != 0 && decide (d1 > 3)) || decide (d0 > 3))
                then none else enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ((q, c) :: ov)) =
                enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ((q, c) :: ov) := by
              split_ifs with hb
              · exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hb
                exact hnotbad' (by rcases hb.2 with (h1 | h1) | h1; exact ⟨hb.1, Or.inl h1⟩; exact ⟨hb.1, Or.inr (Or.inl h1)⟩; exact ⟨hb.1, Or.inr (Or.inr h1)⟩)
              · rfl
            rw [show (if (q == 3) && ((x2 != 0 && d2 > 3) || (x1 != 0 && d1 > 3) || d0 > 3) then none
                else enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ((q, c) :: ov)) =
                enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ((q, c) :: ov) from hite]
            have hInv' : Inv P' e4 ((q, c) :: ov) :=
              ⟨hInv.1, fun u hu => ⟨Or.inl (hInv.2.1 u hu).1, (hInv.2.1 u hu).2⟩,
                fun qv hqv => by
                  rcases List.mem_cons.mp hqv with rfl | hmem
                  · exact ⟨hlp, hq_cast, by omega⟩
                  · exact hInv.2.2 qv hmem⟩
            have hrec := ih (x2 + 1) P' e4 ((q, c) :: ov) hInv' hP'_lt
            cases hm : enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ((q, c) :: ov) with
            | none => rw [hm] at hrec; exact hrec
            | some res =>
              rw [hm] at hrec
              refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                fun qv hqv => hrec.2.1 qv (List.mem_cons_of_mem _ hqv), fun z2 hz1 hz2 hlpz hOz hwz => ?_⟩
              by_cases hz_eq : z2 = x2
              · subst hz_eq
                have hwt_eq : l1Weight (linComb3 h c) = q := by
                  rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm]
                rw [hwt_eq]
                exact hrec.2.1 (q, c) (List.mem_cons_self ..)
              · exact hrec.2.2 z2 (by omega) (by omega) hlpz hOz hwz
      · have hlpf : isLexPos3 c = false := Bool.eq_false_iff.mpr hlp
        simp only [hlpf, Bool.not_false, ↓reduceIte]
        have hInv' : Inv P' e4 ov := ⟨hInv.1, fun u hu => ⟨Or.inl (hInv.2.1 u hu).1, (hInv.2.1 u hu).2⟩, hInv.2.2⟩
        have hrec := ih (x2 + 1) P' e4 ov hInv' hP'_lt
        cases hm : enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (x2 + 1) n2' e4 ov with
        | none => rw [hm] at hrec; exact hrec
        | some res =>
          rw [hm] at hrec
          refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
            hrec.2.1, fun z2 hz1 hz2 hlpz hOz hwz => ?_⟩
          by_cases hz_eq : z2 = x2
          · subst hz_eq; exact absurd hlpz hlp
          · exact hrec.2.2 z2 (by omega) (by omega) hlpz hOz hwz
  have hgo1 : ∀ (x0 x1 : ℤ) (n1 : ℕ) (P : Vec3 → Prop) (e4 : List Vec3) (ov : List (ℕ × Vec3)),
      Inv P e4 ov → (∀ u, P u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1)) →
      match enumBox3.go1 d0 d1 d2 g01 g02 g12 wEvalMax b2 x0 x1 n1 e4 ov with
      | none => False
      | some (e4', ov') =>
        Inv (fun u => P u ∨ (u.1 = x0 ∧ x1 ≤ u.2.1 ∧ u.2.1 < x1 + n1 ∧ -(b2 : ℤ) ≤ u.2.2 ∧ u.2.2 < -(b2 : ℤ) + (2 * b2 + 1 : ℕ))) e4' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z1 z2 : ℤ, x1 ≤ z1 → z1 < x1 + n1 → z2.natAbs ≤ b2 →
          let c : Vec3 := (x0, z1, z2)
          isLexPos3 c = true →
          linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb3 h c) ≤ wEvalMax →
          (l1Weight (linComb3 h c), c) ∈ ov') := by
    intro x0 x1 n1
    induction n1 generalizing x1 with
    | zero =>
      intro P e4 ov hInv _
      simp only [enumBox3.go1]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z1 _ h1 h2 => by omega⟩
    | succ n1' ih =>
      intro P e4 ov hInv hP_lt
      unfold enumBox3.go1
      have h2 := hgo2 x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) P e4 ov hInv
        (fun u hu => by rcases hP_lt u hu with h1 | h1; exact Or.inl h1; exact Or.inr (Or.inl h1))
      cases hm2 : enumBox3.go2 d0 d1 d2 g01 g02 g12 wEvalMax x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) e4 ov with
      | none => rw [hm2] at h2; exact h2
      | some res2 =>
        rw [hm2] at h2; dsimp only at h2 ⊢
        rcases res2 with ⟨e4_2, ov_2⟩
        let P' : Vec3 → Prop := fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ -(b2 : ℤ) ≤ u.2.2 ∧ u.2.2 < -(b2 : ℤ) + (2 * b2 + 1 : ℕ))
        have hrec := ih (x1 + 1) P' e4_2 ov_2 h2.1 (fun u hu => by
          rcases hu with hp | ⟨h1, h2', _, _⟩
          · rcases hP_lt u hp with ha | ⟨ha, hb⟩; exact Or.inl ha; exact Or.inr ⟨ha, by omega⟩
          · exact Or.inr ⟨h1, by omega⟩)
        cases hm1 : enumBox3.go1 d0 d1 d2 g01 g02 g12 wEvalMax b2 x0 (x1 + 1) n1' e4_2 ov_2 with
        | none => rw [hm1] at hrec; exact hrec
        | some res1 =>
          rw [hm1] at hrec; dsimp only at hrec ⊢
          refine ⟨⟨hrec.1.1, fun u hu => ?_, hrec.1.2.2⟩,
            fun qv hqv => hrec.2.1 qv (h2.2.1 qv hqv), fun z1 z2 hz1 hz2 hz2b hlpz hOz hwz => ?_⟩
          · refine ⟨?_, (hrec.1.2.1 u hu).2⟩
            rcases (hrec.1.2.1 u hu).1 with (hp | ⟨a1, a2, a3, a4⟩) | ⟨a1, a2, a3, a4, a5⟩
            · exact Or.inl hp
            · exact Or.inr ⟨a1, by omega, by omega, a3, a4⟩
            · exact Or.inr ⟨a1, by omega, by omega, a4, a5⟩
          · by_cases hz_eq : z1 = x1
            · subst hz_eq
              exact hrec.2.1 _ (h2.2.2 z2 (by omega) (by omega) hlpz hOz hwz)
            · exact hrec.2.2 z1 z2 (by omega) (by omega) hz2b hlpz hOz hwz
  have hgo0 : ∀ (x0 : ℤ) (n0 : ℕ) (P : Vec3 → Prop) (e4 : List Vec3) (ov : List (ℕ × Vec3)),
      Inv P e4 ov → (∀ u, P u → u.1 < x0) →
      match enumBox3.go0 d0 d1 d2 g01 g02 g12 wEvalMax b1 b2 x0 n0 e4 ov with
      | none => False
      | some (e4', ov') =>
        Inv (fun u => P u ∨ (x0 ≤ u.1 ∧ u.1 < x0 + n0)) e4' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z0 z1 z2 : ℤ, x0 ≤ z0 → z0 < x0 + n0 → z1.natAbs ≤ b1 → z2.natAbs ≤ b2 →
          let c : Vec3 := (z0, z1, z2)
          isLexPos3 c = true →
          linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb3 h c) ≤ wEvalMax →
          (l1Weight (linComb3 h c), c) ∈ ov') := by
    intro x0 n0
    induction n0 generalizing x0 with
    | zero =>
      intro P e4 ov hInv _
      simp only [enumBox3.go0]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z0 _ _ h1 h2 => by omega⟩
    | succ n0' ih =>
      intro P e4 ov hInv hP_lt
      unfold enumBox3.go0
      have h1 := hgo1 x0 (-(b1 : ℤ)) (2 * b1 + 1) P e4 ov hInv (fun u hu => Or.inl (hP_lt u hu))
      cases hm1 : enumBox3.go1 d0 d1 d2 g01 g02 g12 wEvalMax b2 x0 (-(b1 : ℤ)) (2 * b1 + 1) e4 ov with
      | none => rw [hm1] at h1; exact h1
      | some res1 =>
        rw [hm1] at h1; dsimp only at h1 ⊢
        rcases res1 with ⟨e4_1, ov_1⟩
        let P' : Vec3 → Prop := fun u => P u ∨ (u.1 = x0 ∧ -(b1 : ℤ) ≤ u.2.1 ∧ u.2.1 < -(b1 : ℤ) + (2 * b1 + 1 : ℕ) ∧ -(b2 : ℤ) ≤ u.2.2 ∧ u.2.2 < -(b2 : ℤ) + (2 * b2 + 1 : ℕ))
        have hrec := ih (x0 + 1) P' e4_1 ov_1 h1.1 (fun u hu => by
          rcases hu with hp | ⟨a1, _, _, _, _⟩
          · have := hP_lt u hp; omega
          · omega)
        cases hm0 : enumBox3.go0 d0 d1 d2 g01 g02 g12 wEvalMax b1 b2 (x0 + 1) n0' e4_1 ov_1 with
        | none => rw [hm0] at hrec; exact hrec
        | some res0 =>
          rw [hm0] at hrec; dsimp only at hrec ⊢
          refine ⟨⟨hrec.1.1, fun u hu => ?_, hrec.1.2.2⟩,
            fun qv hqv => hrec.2.1 qv (h1.2.1 qv hqv), fun z0 z1 z2 hz0 hz1 hz1b hz2b hlpz hOz hwz => ?_⟩
          · refine ⟨?_, (hrec.1.2.1 u hu).2⟩
            rcases (hrec.1.2.1 u hu).1 with (hp | ⟨a1, _, _, _, _⟩) | ⟨a1, a2⟩
            · exact Or.inl hp
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
          · by_cases hz_eq : z0 = x0
            · subst hz_eq
              exact hrec.2.1 _ (h1.2.2 z1 z2 (by omega) (by omega) hz2b hlpz hOz hwz)
            · exact hrec.2.2 z0 z1 z2 (by omega) (by omega) hz1b hz2b hlpz hOz hwz
  unfold enumBox3
  have h0 := hgo0 (-(b0 : ℤ)) (2 * b0 + 1) (fun _ => False) [] []
    ⟨List.nodup_nil, by simp, by simp⟩ (fun _ h => False.elim h)
  cases hm : enumBox3.go0 d0 d1 d2 g01 g02 g12 wEvalMax b1 b2 (-(b0 : ℤ)) (2 * b0 + 1) [] [] with
  | none => rw [hm] at h0; exact h0
  | some res =>
    rw [hm] at h0
    refine ⟨h0.1.1, fun c hc => (h0.1.2.1 c hc).2, h0.1.2.2, fun c hlp hb0 hb1 hb2 hOc hwc => ?_⟩
    exact h0.2.2 c.1 c.2.1 c.2.2 (by omega) (by omega) hb1 hb2 hlp hOc hwc

lemma minMask3_le {oddVecs : List (ℕ × Vec3)} {fvecs : List Vec3} {jw k q : ℕ} {v : Vec3}
    (hmem : (q, v) ∈ oddVecs) (hmk : parMask3 v = k) (hnf : v ∉ fvecs)
    (hjw2 : jw < 3 → v.2.2 = 0) (hjw1 : jw < 2 → v.2.1 = 0) :
    minMask3 oddVecs fvecs jw k ≤ q := by
  unfold minMask3
  let stepFn : ℕ → ℕ × Vec3 → ℕ := fun best qv =>
    if parMask3 qv.2 != k || qv.2 ∈ fvecs then best
    else if jw < 3 && qv.2.2.2 != 0 then best
    else if jw < 2 && qv.2.2.1 != 0 then best
    else if qv.1 < best then qv.1 else best
  have hfold : ∀ (l : List (ℕ × Vec3)) (init : ℕ),
      l.foldl stepFn init ≤ init ∧
      ∀ qv ∈ l, parMask3 qv.2 = k → qv.2 ∉ fvecs → (jw < 3 → qv.2.2.2 = 0) → (jw < 2 → qv.2.2.1 = 0) →
        l.foldl stepFn init ≤ qv.1 := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons hd tl ih =>
      intro init
      rw [List.foldl_cons]
      have hstep_le : stepFn init hd ≤ init := by dsimp only [stepFn]; split_ifs <;> omega
      have hrec := ih (stepFn init hd)
      refine ⟨le_trans hrec.1 hstep_le, fun qv hqv hm' hn' h3' h2' => ?_⟩
      rcases List.mem_cons.mp hqv with rfl | htl
      · refine le_trans hrec.1 ?_
        dsimp only [stepFn]
        have h1 : (parMask3 qv.2 != k || decide (qv.2 ∈ fvecs)) = false := by simp [hm', hn']
        have h2 : (decide (jw < 3) && (qv.2.2.2 != 0)) = false := by
          by_cases hlt : jw < 3
          · simp [hlt, h3' hlt]
          · simp [hlt]
        have h3 : (decide (jw < 2) && (qv.2.2.1 != 0)) = false := by
          by_cases hlt : jw < 2
          · simp [hlt, h2' hlt]
          · simp [hlt]
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · exact hrec.2 qv htl hm' hn' h3' h2'
  exact (hfold oddVecs 999).2 (q, v) hmem hmk hnf hjw2 hjw1

lemma exists_mem_of_minMask3_le {oddVecs : List (ℕ × Vec3)} {fvecs : List Vec3} {jw k bound : ℕ}
    (hb : bound < 999) (hle : minMask3 oddVecs fvecs jw k ≤ bound) :
    ∃ qv ∈ oddVecs, qv.1 ≤ bound ∧ parMask3 qv.2 = k ∧ qv.2 ∉ fvecs ∧
      (jw < 3 → qv.2.2.2 = 0) ∧ (jw < 2 → qv.2.2.1 = 0) := by
  unfold minMask3 at hle
  let stepFn : ℕ → ℕ × Vec3 → ℕ := fun best qv =>
    if parMask3 qv.2 != k || qv.2 ∈ fvecs then best
    else if jw < 3 && qv.2.2.2 != 0 then best
    else if jw < 2 && qv.2.2.1 != 0 then best
    else if qv.1 < best then qv.1 else best
  have hfold : ∀ (l : List (ℕ × Vec3)) (init : ℕ),
      l.foldl stepFn init < init →
      ∃ qv ∈ l, qv.1 ≤ l.foldl stepFn init ∧ parMask3 qv.2 = k ∧ qv.2 ∉ fvecs ∧
        (jw < 3 → qv.2.2.2 = 0) ∧ (jw < 2 → qv.2.2.1 = 0) := by
    intro l
    induction l with
    | nil => intro init hlt; rw [List.foldl_nil] at hlt; omega
    | cons hd tl ih =>
      intro init hlt
      rw [List.foldl_cons] at hlt ⊢
      by_cases hlt_tl : tl.foldl stepFn (stepFn init hd) < stepFn init hd
      · obtain ⟨qv, hmem, hrest⟩ := ih (stepFn init hd) hlt_tl
        exact ⟨qv, List.mem_cons_of_mem _ hmem, hrest⟩
      · have hstep_lt : stepFn init hd < init := by omega
        have hstep_eq : stepFn init hd = hd.1 ∧ parMask3 hd.2 = k ∧ hd.2 ∉ fvecs ∧
            (jw < 3 → hd.2.2.2 = 0) ∧ (jw < 2 → hd.2.2.1 = 0) := by
          dsimp only [stepFn] at hstep_lt ⊢
          split_ifs at hstep_lt ⊢ with h1 h2 h3 h4
          · omega
          · omega
          · omega
          · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1; push Not at h1; exact h1.1
            · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1; push Not at h1; exact h1.2
            · intro hlt3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2; push Not at h2; exact h2 hlt3
            · intro hlt2; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h3; push Not at h3; exact h3 hlt2
          · omega
        exact ⟨hd, List.mem_cons_self .., by omega, hstep_eq.2⟩
  obtain ⟨qv, hm, hq, hrest⟩ := hfold oddVecs 999 (by exact lt_of_le_of_lt hle hb)
  exact ⟨qv, hm, le_trans hq hle, hrest⟩

/-- Semantic state invariant for `evalSt3` and all `3×3` branching rules. -/
def StateValid3 {a : ℕ} (v : Fin a → ℕ) (h : Fin 3 → Fin a → ℤ)
    (Epos : Finset (Fin a → ℤ)) (fvecs : List Vec3) (e4x : ℕ) (e6s : List Vec3) : Prop :=
  (∀ c ∈ fvecs, linComb3 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) ∧
  (e4x ≤ (Epos.filter fun e => l1Weight e = 4).card) ∧
  (∀ c ∈ e6s, isLexPos3 c = true ∧ linComb3 h c ∈ ternaryRels v ∧ l1Weight (linComb3 h c) = 6)

set_option maxHeartbeats 800000 in
/-- Master soundness of `evalSt3`: any valid state returning `true` yields a contradiction. -/
lemma evalSt3_sound {a nOdd dNum dDen d0 d1 d2 wEvalMax : ℕ} {g01 g02 g12 : ℤ}
    {jwFn mBase : ℕ → ℕ} {e4Vecs : List Vec3} {oddVecs : List (ℕ × Vec3)}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    (hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 3 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 3, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 1) (h 2) = g12)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    (hK_h : ∀ i : Fin 3, ∃ y ∈ K, supp y = supp (h i))
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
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
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mBase w)
    (hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0)
    (hspan_jw : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 3 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec3, isLexPos3 c = true ∧ (x = linComb3 h c ∨ x = -linComb3 h c) ∧
          (l1Weight x, c) ∈ oddVecs ∧ (jwFn w < 3 → c.2.2 = 0) ∧ (jwFn w < 2 → c.2.1 = 0))
    (he4_nd : e4Vecs.Nodup)
    (he4_ok : ∀ c ∈ e4Vecs, isLexPos3 c = true ∧ linComb3 h c ∈ ternaryRels v ∧ l1Weight (linComb3 h c) = 4)
    (hov_ok : ∀ qv ∈ oddVecs, isLexPos3 qv.2 = true ∧ (qv.1 : ℤ) = quad3 d0 d1 d2 g01 g02 g12 qv.2 ∧ qv.1 ≤ wEvalMax)
    {fvecs : List Vec3} {e4x : ℕ} {e6s : List Vec3}
    (hst : StateValid3 v h Epos fvecs e4x e6s)
    (heval : evalSt3 nOdd dNum dDen d0 d1 d2 wEvalMax g01 g02 g12 jwFn mBase
      e4Vecs.length (e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12)).sum oddVecs fvecs e4x e6s = true) :
    False := by
  classical
  have ht : ∀ i : Fin 3, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  unfold evalSt3 at heval
  dsimp only at heval
  set e6u := e6s.dedup
  set mA : ℕ → ℕ := fun w =>
    let jw := jwFn w
    if jw == 0 then 0
    else if jw ≤ 3 && w ≤ wEvalMax then min (mBase w) (2 * countMasks3 oddVecs fvecs jw w)
    else mBase w
  have hcap_mA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mA w := by
    intro w hw1 hw2 hw3
    dsimp only [mA]
    by_cases hj0 : jwFn w = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte]; rw [hjw_zero w hj0]
    simp only [hj0, beq_iff_eq, ↓reduceIte]
    by_cases hjw_ev : jwFn w ≤ 3 ∧ w ≤ wEvalMax
    · simp only [hjw_ev.1, hjw_ev.2, decide_true, Bool.and_self, ↓reduceIte]
      refine le_min (hcap_base w hw1 hw2 hw3) ?_
      -- Build the parity-mask set `S ⊆ {1, 2, 4, 7}` of size `≤ countMasks3`
      let S : Finset ℕ := (Finset.filter (fun k =>
          (k = 1 ∧ minMask3 oddVecs fvecs (jwFn w) 1 ≤ w) ∨
          (k = 2 ∧ jwFn w ≥ 2 ∧ minMask3 oddVecs fvecs (jwFn w) 2 ≤ w) ∨
          (k = 4 ∧ jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 4 ≤ w) ∨
          (k = 7 ∧ jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 7 ≤ w)) ({1, 2, 4, 7} : Finset ℕ))
      have hS_card : S.card ≤ countMasks3 oddVecs fvecs (jwFn w) w := by
        unfold countMasks3; dsimp only
        have h1247 : ({1, 2, 4, 7} : Finset ℕ) = insert 1 (insert 2 (insert 4 {7})) := rfl
        have hsum : S.card = ∑ k ∈ ({1, 2, 4, 7} : Finset ℕ),
            if (k = 1 ∧ minMask3 oddVecs fvecs (jwFn w) 1 ≤ w) ∨
               (k = 2 ∧ jwFn w ≥ 2 ∧ minMask3 oddVecs fvecs (jwFn w) 2 ≤ w) ∨
               (k = 4 ∧ jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 4 ≤ w) ∨
               (k = 7 ∧ jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 7 ≤ w) then 1 else 0 := by
          rw [Finset.card_filter]
        rw [hsum]
        simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 7} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 7} : Finset ℕ)),
          Finset.sum_insert (by decide : (4 : ℕ) ∉ ({7} : Finset ℕ)),
          Finset.sum_singleton,
          show (1 : ℕ) = 2 ↔ False by decide, show (1 : ℕ) = 4 ↔ False by decide, show (1 : ℕ) = 7 ↔ False by decide,
          show (2 : ℕ) = 1 ↔ False by decide, show (2 : ℕ) = 4 ↔ False by decide, show (2 : ℕ) = 7 ↔ False by decide,
          show (4 : ℕ) = 1 ↔ False by decide, show (4 : ℕ) = 2 ↔ False by decide, show (4 : ℕ) = 7 ↔ False by decide,
          show (7 : ℕ) = 1 ↔ False by decide, show (7 : ℕ) = 2 ↔ False by decide, show (7 : ℕ) = 4 ↔ False by decide,
          true_and, false_and, or_false, false_or, Bool.and_eq_true, decide_eq_true_eq]
        have h1 : (if minMask3 oddVecs fvecs (jwFn w) 1 ≤ w then 1 else 0) ≤
            (if minMask3 oddVecs fvecs (jwFn w) 1 ≤ w then 1 else 0) := le_rfl
        have h2 : (if jwFn w ≥ 2 ∧ minMask3 oddVecs fvecs (jwFn w) 2 ≤ w then 1 else 0) =
            (if (decide (jwFn w ≥ 2) && decide (minMask3 oddVecs fvecs (jwFn w) 2 ≤ w)) = true then 1 else 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h4 : (if jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 4 ≤ w then 1 else 0) =
            (if (decide (jwFn w ≥ 3) && decide (minMask3 oddVecs fvecs (jwFn w) 4 ≤ w)) = true then 1 else 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h7 : (if jwFn w ≥ 3 ∧ minMask3 oddVecs fvecs (jwFn w) 7 ≤ w then 1 else 0) =
            (if (decide (jwFn w ≥ 3) && decide (minMask3 oddVecs fvecs (jwFn w) 7 ≤ w)) = true then 1 else 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [h2, h4, h7]; omega
      have hK_le := card_K_le_two_mul_masks hh_li (S := K.filter fun x => l1Weight x ≤ w)
        (fun x hx y hy hsv => by
          apply hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          ext t
          have ht' := congrFun hsv t
          have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1).1 t
          have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hy).1)).1).1 t
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [suppVec] at ht'
          rcases hxt with a|a|a <;> rcases hyt with b|b|b <;> simp_all)
        (Mset := S) (by
        intro x hxF
        have hxK := (Finset.mem_filter.mp hxF).1
        have hxw := (Finset.mem_filter.mp hxF).2
        obtain ⟨c, hlp, hpm, hmem, hc2, hc1⟩ := hspan_jw w (by omega) hjw_ev.1 hjw_ev.2 x hxK hxw
        have hcf : c ∉ fvecs := fun hcf => by
          have hxO : x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := hK_sub hxK
          have hlcO : linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
            rcases hpm with rfl | rfl
            · exact hxO
            · have hneg : ∀ y : Fin a → ℤ, y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
                  -y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun y hy => by
                rw [Finset.mem_filter] at hy ⊢
                refine ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp hy.1).1 i with h'|h'|h' <;> simp [h'], ?_⟩, ?_⟩
                · have : ∑ i : Fin a, (-y) i * (v i : ℤ) = -(∑ i : Fin a, y i * (v i : ℤ)) := by
                    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
                  rw [this, (mem_ternaryRels.mp hy.1).2, neg_zero]
                · simpa [l1Weight, Int.natAbs_neg] using hy.2
              have := hneg (-linComb3 h c) hxO; simpa using this
          exact hst.1 c hcf hlcO
        have hle_m := minMask3_le hmem rfl hcf hc2 hc1
        refine ⟨if x = linComb3 h c then vec3ToFn c else -vec3ToFn c, ?_, ?_⟩
        · by_cases h1' : x = linComb3 h c
          · simp only [h1', ↓reduceIte]; rfl
          · simp only [h1', ↓reduceIte]
            have hneg_x : x = -linComb3 h c := hpm.resolve_left h1'
            rw [hneg_x]; ext t; simp [linComb3, Fin.sum_univ_three]
        · have hpm_eq : parMask (if x = linComb3 h c then vec3ToFn c else -vec3ToFn c) = parMask3 c := by
            split_ifs
            · exact (parMask3_eq c).symm
            · rw [parMask_neg]; exact (parMask3_eq c).symm
          rw [hpm_eq]
          have hodd_c : (∑ i : Fin 3, (vec3ToFn c i).natAbs) % 2 = 1 := by
            have hxO := hK_sub hxK
            have hlcO : linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
              rcases hpm with rfl | rfl
              · exact hxO
              · rw [Finset.mem_filter] at hxO ⊢
                refine ⟨mem_ternaryRels.mpr ⟨fun i => by
                  have := (mem_ternaryRels.mp hxO.1).1 i; simp only [Pi.neg_apply] at this; omega, ?_⟩, ?_⟩
                · have ho := (mem_ternaryRels.mp hxO.1).2
                  have : ∑ i : Fin a, (-linComb3 h c) i * (v i : ℤ) = -(∑ i : Fin a, linComb3 h c i * (v i : ℤ)) := by
                    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
                  linarith
                · simpa [l1Weight, Int.natAbs_neg] using hxO.2
            exact linComb_odd_coords (c := vec3ToFn c) ht (fun i => (Finset.mem_filter.mp (hh_O i)).2)
              (mem_ternaryRels.mp (Finset.mem_filter.mp hlcO).1).1 (Finset.mem_filter.mp hlcO).2
          rw [Fin.sum_univ_three] at hodd_c
          simp only [vec3ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hodd_c
          have hm_cases : parMask3 c = 1 ∨ parMask3 c = 2 ∨ parMask3 c = 4 ∨ parMask3 c = 7 := by
            unfold parMask3; omega
          simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          rcases hm_cases with hm | hm | hm | hm
          · exact ⟨Or.inl hm, Or.inl ⟨hm, hm ▸ le_trans hle_m hxw⟩⟩
          · have hge2 : jwFn w ≥ 2 := by
              by_contra hlt2; have := hc1 (by omega); unfold parMask3 at hm; simp [this] at hm; omega
            exact ⟨Or.inr (Or.inl hm), Or.inr (Or.inl ⟨hm, hge2, hm ▸ le_trans hle_m hxw⟩)⟩
          · have hge3 : jwFn w ≥ 3 := by
              by_contra hlt3; have := hc2 (by omega); unfold parMask3 at hm; simp [this] at hm; omega
            exact ⟨Or.inr (Or.inr (Or.inl hm)), Or.inr (Or.inr (Or.inl ⟨hm, hge3, hm ▸ le_trans hle_m hxw⟩))⟩
          · have hge3 : jwFn w ≥ 3 := by
              by_contra hlt3; have := hc2 (by omega); unfold parMask3 at hm; simp [this] at hm; omega
            exact ⟨Or.inr (Or.inr (Or.inr hm)), Or.inr (Or.inr (Or.inr ⟨hm, hge3, hm ▸ le_trans hle_m hxw⟩))⟩)
      exact le_trans hK_le (Nat.mul_le_mul_left 2 hS_card)
    · have hfalse : (decide (jwFn w ≤ 3) && decide (w ≤ wEvalMax)) = false := by
        by_cases h1 : jwFn w ≤ 3
        · simp [h1] at hjw_ev ⊢; omega
        · simp [h1]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact hcap_base w hw1 hw2 hw3
  -- Build E0_4, E0_6 and D0 bounds via `eVecs_to_Epos_bound`!
  have hsafe3 : ∀ i : Fin 3, safeIdx3 d0 d1 d2 i = true →
      l1Weight (h i) ≤ 5 ∨ ∀ j : Fin 3, j ≠ i → l1Weight (h j) ≠ l1Weight (h i) := fun i hi => by
    fin_cases i <;> simp only [safeIdx3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    · rcases hi with h1 | ⟨h1, h2⟩
      · left; exact hd.1 ▸ h1
      · right; intro j hj; fin_cases j
        · exact absurd rfl hj
        · change l1Weight (h 1) ≠ l1Weight (h 0); rw [hd.2.1, hd.1]; exact Ne.symm h1
        · change l1Weight (h 2) ≠ l1Weight (h 0); rw [hd.2.2, hd.1]; exact Ne.symm h2
    · rcases hi with h1 | ⟨h1, h2⟩
      · left; exact hd.2.1 ▸ h1
      · right; intro j hj; fin_cases j
        · change l1Weight (h 0) ≠ l1Weight (h 1); rw [hd.1, hd.2.1]; exact Ne.symm h1
        · exact absurd rfl hj
        · change l1Weight (h 2) ≠ l1Weight (h 1); rw [hd.2.2, hd.2.1]; exact Ne.symm h2
    · rcases hi with h1 | ⟨h1, h2⟩
      · left; exact hd.2.2 ▸ h1
      · right; intro j hj; fin_cases j
        · change l1Weight (h 0) ≠ l1Weight (h 2); rw [hd.1, hd.2.2]; exact Ne.symm h1
        · change l1Weight (h 1) ≠ l1Weight (h 2); rw [hd.2.1, hd.2.2]; exact Ne.symm h2
        · exact absurd rfl hj
  have hvec3_inj : Function.Injective vec3ToFn := fun u w h => by
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    rcases u with ⟨u0, u1, u2⟩; rcases w with ⟨w0, w1, w2⟩
    simp [vec3ToFn] at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2)
  have hd0_hit_aux : ∀ (w_e : ℕ) (c : Vec3),
      ∃ hitS : Finset (Finset (Fin a)),
        (∀ S ∈ hitS, S ∈ K.image supp ∧ ¬ Disjoint (supp (linComb3 h c)) S) ∧
        d0For3 nOdd dNum dDen w_e d0 d1 d2 g01 g02 g12 c ≤
          ∑ S ∈ hitS, d0Unit nOdd dNum dDen w_e S.card := fun w_e c => by
    have hres := d0_safe_basis_le (nOdd := nOdd) (dNum := dNum) (dDen := dDen) (w_e := w_e)
      hv_pos hv_inj hh_O hh_li hK_h (safeIdx3 d0 d1 d2) hsafe3
      (fun i => decide (dotRow3 d0 d1 d2 g01 g02 g12 i c ≠ 0))
      (fun i _ hhit => by
        simp only [decide_eq_true_eq] at hhit
        rw [← dotZ_basis_linComb3 hd ht hg i c] at hhit
        exact fun hd' => dotZ_ne_zero_imp_not_disjoint hhit hd'.symm)
    obtain ⟨hitS, hok, hle⟩ := hres
    refine ⟨hitS, hok, ?_⟩
    unfold d0For3
    rw [Fin.sum_univ_three] at hle
    simpa only [hd.1, hd.2.1, hd.2.2, add_assoc] using hle
  -- Apply `eVecs_to_Epos_bound` to `e4Vecs` (weight 4) and `e6u` (weight 6)
  have hE4 : e4Vecs.length ≤ (Epos.filter fun e => l1Weight e = 4).card ∧
      ((e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12)).sum : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
        ∑ e ∈ Epos.filter (fun e => l1Weight e = 4),
          (∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
            2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ 4 := by
    let hit4 : (Fin 3 → ℤ) → Finset (Finset (Fin a)) := fun cf =>
      Classical.choose (hd0_hit_aux 4 (cf 0, cf 1, cf 2))
    have h4 := eVecs_to_Epos_bound (k := 3) (w_e := 4) hdDen (by omega) ⟨2, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
      (L := e4Vecs.map vec3ToFn) (he4_nd.map hvec3_inj)
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        obtain ⟨hlp, hr, hw⟩ := he4_ok c hc
        exact ⟨(isLexPos3_iff c).mp hlp, hr, hw⟩)
      hit4
      (fun cf hcf S hS => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        have hspec := (Classical.choose_spec (hd0_hit_aux 4 c)).1 S (by simpa [hit4, vec3ToFn] using hS)
        exact hspec)
      (fun cf => d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12 (cf 0, cf 1, cf 2))
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        simpa [hit4, vec3ToFn] using (Classical.choose_spec (hd0_hit_aux 4 c)).2)
    have hmap4 : ((e4Vecs.map vec3ToFn).map fun cf => d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12 (cf 0, cf 1, cf 2)) =
        e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12) := by
      rw [List.map_map]; exact List.map_congr_left fun ⟨a0, a1, a2⟩ _ => rfl
    rw [List.length_map, hmap4] at h4; exact h4
  have hE6 : e6u.length ≤ (Epos.filter fun e => l1Weight e = 6).card ∧
      ((e6u.map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
        ∑ e ∈ Epos.filter (fun e => l1Weight e = 6),
          (∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
            2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ 6 := by
    let hit6 : (Fin 3 → ℤ) → Finset (Finset (Fin a)) := fun cf =>
      Classical.choose (hd0_hit_aux 6 (cf 0, cf 1, cf 2))
    have h6 := eVecs_to_Epos_bound (k := 3) (w_e := 6) hdDen (by omega) ⟨3, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
      (L := e6u.map vec3ToFn) ((List.nodup_dedup e6s).map hvec3_inj)
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        obtain ⟨hlp, hr, hw⟩ := hst.2.2 c (List.mem_dedup.mp hc)
        exact ⟨(isLexPos3_iff c).mp hlp, hr, hw⟩)
      hit6
      (fun cf hcf S hS => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        exact (Classical.choose_spec (hd0_hit_aux 6 c)).1 S (by simpa [hit6, vec3ToFn] using hS))
      (fun cf => d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12 (cf 0, cf 1, cf 2))
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        simpa [hit6, vec3ToFn] using (Classical.choose_spec (hd0_hit_aux 6 c)).2)
    have hmap6 : ((e6u.map vec3ToFn).map fun cf => d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12 (cf 0, cf 1, cf 2)) =
        e6u.map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12) := by
      rw [List.map_map]; exact List.map_congr_left fun ⟨a0, a1, a2⟩ _ => rfl
    rw [List.length_map, hmap6] at h6; exact h6
  -- Combine `d0_4 + d0_6` over disjoint `E0_4 ∪ E0_6`
  let E0_4 := Epos.filter fun e => l1Weight e = 4
  let E0_6 := Epos.filter fun e => l1Weight e = 6
  have hdisj46 : Disjoint E0_4 E0_6 := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd0_comb :
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (((e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12)).sum +
        (e6u.map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
        ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e := by
    intro D0
    rw [Nat.cast_add, add_div, Finset.sum_union hdisj46]
    have hs4 : ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ 4 :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    have hs6 : ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ 6 :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    rw [hs4, hs6]; linarith [hE4.2, hE6.2]
  -- Aggregate `S_E` (`riesz_T3_se_agg_lower`) when `has333`
  set se : ℕ × ℕ := if !((d0 == 3) && (d1 == 3) && (d2 == 3)) then (0, 0)
    else if minMask3 oddVecs fvecs 3 7 ≤ 3 then (3, 10) else (1, 4)
  have hse_agg :
      se.1 = 0 ∧ se.2 = 0 ∨
        ((se.1 : ℝ) * δ + (se.2 : ℝ)) / 8 ≤
          ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := by
    dsimp only [se]
    by_cases h333 : d0 = 3 ∧ d1 = 3 ∧ d2 = 3
    · have ht333 : ((d0 == 3) && (d1 == 3) && (d2 == 3)) = true := by simp [h333]
      simp only [ht333, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ha3 : 3 ≤ a := by
        have h3 : (supp (h 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht 0)), hd.1, h333.1]
        exact le_trans (by omega) (h3 ▸ Finset.card_le_univ (supp (h 0))) |>.trans (by simp)
      have hh_wt3 : ∀ k : Fin 3, l1Weight (h k) = 3 := fun k => by fin_cases k <;> simp [hd.1, hd.2.1, hd.2.2, h333.1, h333.2.1, h333.2.2]
      have hT3 := riesz_T3_se_agg_lower ha3 hv_pos hv_inj (fun k => (Finset.mem_filter.mp (hh_O k)).1)
        hh_wt3 hh_li (le_trans (by positivity) hδ_lo)
      by_cases hm7 : minMask3 oddVecs fvecs 3 7 ≤ 3
      · simp only [hm7, ↓reduceIte]; right
        obtain ⟨qv, hmem, hq3, hpm7, _, _, _⟩ := exists_mem_of_minMask3_le (by omega) hm7
        obtain ⟨hlp, hq_eq, _⟩ := hov_ok qv hmem
        have hsq_eq : (intNormSq (linComb3 h qv.2) : ℤ) = (qv.1 : ℤ) := by
          rw [intNormSq_linComb3 hd ht hg qv.2, ← hq_eq]
        have hsq_gt2 : 2 < intNormSq (linComb3 h qv.2) := by
          by_contra hle
          have horth : ∑ t : Fin a, linComb3 h qv.2 t * (v t : ℤ) = 0 :=
            linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec3ToFn qv.2)
          have hne : linComb3 h qv.2 ≠ 0 := fun h0 => by
            obtain ⟨i0, _, hi0⟩ := (isLexPos3_iff qv.2).mp hlp
            have hcomb : ∑ i : Fin 3, (vec3ToFn qv.2 i : ℚ) • vecQ (h i) = 0 := by
              funext t; have ht0 := congrFun h0 t
              simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
              exact_mod_cast ht0
            have hz : vec3ToFn qv.2 i0 = 0 := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0)
            omega
          exact normSq_two_false hv_pos hv_inj horth hne (by omega)
        have hsq3 : intNormSq (linComb3 h qv.2) = 3 := by omega
        obtain ⟨hter, hwt3⟩ := intNormSq_three_imp_ternary hsq3
        have horth : ∑ t : Fin a, linComb3 h qv.2 t * (v t : ℤ) = 0 :=
          linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec3ToFn qv.2)
        have hz_r : linComb3 h qv.2 ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hter, horth⟩
        -- Build 8 distinct elements `{±h 0, ±h 1, ±h 2, ±z}` in `O3.filter (l1Weight · = 3)`!
        let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h k))
        let O3 := ((ternaryRels v).filter fun x => vecQ x ∈ V3).filter fun x => Odd (l1Weight x)
        have hmem_O3 : ∀ c : Vec3, linComb3 h c ∈ ternaryRels v → l1Weight (linComb3 h c) = 3 →
            linComb3 h c ∈ O3.filter (fun x => l1Weight x = 3) := fun c hr hw => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, ?_⟩, by rw [hw]; exact ⟨1, rfl⟩⟩, hw⟩
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun i => (vec3ToFn c i : ℚ), by funext t; simp [linComb3, vecQ, Finset.sum_apply]⟩
        let cs : Finset Vec3 := {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), qv.2, (-qv.2.1, -qv.2.2.1, -qv.2.2.2)}
        have hcs_card : cs.card = 8 := by
          have hpm_ne : ∀ u : Vec3, parMask3 u ≠ 7 → u ≠ qv.2 ∧ u ≠ (-qv.2.1, -qv.2.2.1, -qv.2.2.2) := fun u hu =>
            ⟨fun heq => hu (heq ▸ hpm7), fun heq => hu (by
              rw [heq]; unfold parMask3; simp [Int.natAbs_neg]; exact hpm7)⟩
          have hqne : qv.2 ≠ (-qv.2.1, -qv.2.2.1, -qv.2.2.2) := fun heq => by
            rcases qv with ⟨_, ⟨v0, v1, v2⟩⟩
            simp only [Prod.mk.injEq] at heq
            have h0 : v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := by omega
            unfold parMask3 at hpm7; simp [h0.1, h0.2.1, h0.2.2] at hpm7
          have h0 := hpm_ne (1,0,0) (by decide); have h1 := hpm_ne (-1,0,0) (by decide)
          have h2 := hpm_ne (0,1,0) (by decide); have h3 := hpm_ne (0,-1,0) (by decide)
          have h4 := hpm_ne (0,0,1) (by decide); have h5 := hpm_ne (0,0,-1) (by decide)
          simp [cs, Finset.card_insert_of_notMem, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, hqne]
        have hlc_inj : Set.InjOn (linComb3 h) (cs : Set Vec3) := fun c1 _ c2 _ heq => by
          have hcomb : ∑ i : Fin 3, ((vec3ToFn c1 i : ℚ) - (vec3ToFn c2 i : ℚ)) • vecQ (h i) = 0 := by
            funext t; have ht0 := congrFun heq t
            simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
            have htQ : (∑ i : Fin 3, (vec3ToFn c1 i : ℚ) * (h i t : ℚ)) = ∑ i : Fin 3, (vec3ToFn c2 i : ℚ) * (h i t : ℚ) := by
              exact_mod_cast ht0
            calc ∑ i : Fin 3, ((vec3ToFn c1 i : ℚ) - (vec3ToFn c2 i : ℚ)) * (h i t : ℚ)
                = (∑ i : Fin 3, (vec3ToFn c1 i : ℚ) * (h i t : ℚ)) - (∑ i : Fin 3, (vec3ToFn c2 i : ℚ) * (h i t : ℚ)) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = 0 := sub_eq_zero.mpr htQ
          have hfn : vec3ToFn c1 = vec3ToFn c2 := funext fun i =>
            Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i))
          exact hvec3_inj hfn
        have hneg_r : ∀ y : Fin a → ℤ, y ∈ ternaryRels v → -y ∈ ternaryRels v ∧ l1Weight (-y) = l1Weight y := fun y hy =>
          ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp hy).1 i with h'|h'|h' <;> simp [h'], by
            have : ∑ i : Fin a, (-y) i * (v i : ℤ) = -(∑ i : Fin a, y i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            rw [this, (mem_ternaryRels.mp hy).2, neg_zero]⟩, by unfold l1Weight; simp [Int.natAbs_neg]⟩
        have hcs_sub : cs.image (linComb3 h) ⊆ O3.filter (fun x => l1Weight x = 3) := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          simp only [cs, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 0)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh_wt3 0)
          · have hnr := hneg_r (h 0) (Finset.mem_filter.mp (hh_O 0)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three, hh_wt3 0] using hnr.2)
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 1)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh_wt3 1)
          · have hnr := hneg_r (h 1) (Finset.mem_filter.mp (hh_O 1)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three, hh_wt3 1] using hnr.2)
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 2)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh_wt3 2)
          · have hnr := hneg_r (h 2) (Finset.mem_filter.mp (hh_O 2)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three, hh_wt3 2] using hnr.2)
          · exact hmem_O3 _ hz_r hwt3
          · have hnr := hneg_r (linComb3 h qv.2) hz_r
            exact hmem_O3 (-qv.2.1, -qv.2.2.1, -qv.2.2.2) (by rw [linComb3_neg]; exact hnr.1) (by rw [linComb3_neg, hnr.2, hwt3])
        have h8 : 8 ≤ (O3.filter fun x => l1Weight x = 3).card := by
          calc 8 = cs.card := hcs_card.symm
            _ = (cs.image (linComb3 h)).card := (Finset.card_image_of_injOn hlc_inj).symm
            _ ≤ (O3.filter fun x => l1Weight x = 3).card := Finset.card_le_card hcs_sub
        simpa using hT3.2 h8
      · simp only [hm7, ↓reduceIte]; right; simpa using hT3.1
    · have hf333 : ((d0 == 3) && (d1 == 3) && (d2 == 3)) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
      simp [hf333]
  have hsound := dedup_exact_mk_sound (seAggNum := se.1) (seAggConst := se.2) hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi hv_pos hv_inj hO_le
    hK_sub hEpos_ge4 hE_sum hdedup hcap_mA
    (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) (max_le hE4.1 hst.2.1)
    (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) hE6.1
    hd0_comb hse_agg heval
  linarith

/-- Helper: disjoint weight-3 orthogonal basis vectors `h i, h j` yield two `E_6` vectors `h i ± h j`. -/
lemma disj_orth3_e6_pair {a : ℕ} {v : Fin a → ℕ} {h : Fin 3 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 3, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    {i j : Fin 3} (hi_wt : l1Weight (h i) = 3) (hj_wt : l1Weight (h j) = 3)
    (hdisj : Disjoint (supp (h i)) (supp (h j))) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (h i + s • h j) ∈ ternaryRels v ∧ l1Weight (h i + s • h j) = 6 := by
  have hi_r := (Finset.mem_filter.mp (hh_O i)).1
  have hj_r := (Finset.mem_filter.mp (hh_O j)).1
  have hter : ∀ t, (h i + s • h j) t = -1 ∨ (h i + s • h j) t = 0 ∨ (h i + s • h j) t = 1 := fun t => by
    have h1 := (mem_ternaryRels.mp hi_r).1 t
    have h2 := (mem_ternaryRels.mp hj_r).1 t
    by_cases hti : h i t = 0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hti, zero_add]
      rcases hs with rfl | rfl <;> rcases h2 with h2'|h2'|h2' <;> simp [h2']
    · have htj : h j t = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htj, mul_zero, add_zero]; exact h1
  have horth : ∑ t : Fin a, (h i + s • h j) t * (v t : ℤ) = 0 := by
    calc ∑ t : Fin a, (h i + s • h j) t * (v t : ℤ)
        = (∑ t : Fin a, h i t * (v t : ℤ)) + s * (∑ t : Fin a, h j t * (v t : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by simp [Pi.add_apply]; ring
      _ = 0 + s * 0 := by rw [(mem_ternaryRels.mp hi_r).2, (mem_ternaryRels.mp hj_r).2]
      _ = 0 := by ring
  have hsupp_eq : supp (h i + s • h j) = supp (h i) ∪ supp (h j) := by
    ext t; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro hne; by_contra hboth; push Not at hboth; simp [hboth.1, hboth.2] at hne
    · rintro (hti | htj)
      · have htj0 : h j t = 0 := by
          by_contra hne; exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simpa [htj0] using hti
      · have hti0 : h i t = 0 := by
          by_contra hne; exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩)
        rcases hs with rfl | rfl <;> simpa [hti0] using htj
  have hwt : l1Weight (h i + s • h j) = 6 := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hter), hsupp_eq, Finset.card_union_of_disjoint hdisj,
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hi_r).1),
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hj_r).1), hi_wt, hj_wt]
  exact ⟨mem_ternaryRels.mpr ⟨hter, horth⟩, hwt⟩

set_option maxHeartbeats 800000 in
/-- Soundness of `checkMat3`: if the normalized `3×3` Gram matrix `(d0..d2, g01, g02, g12)` passes
`checkMat3 = true` and `det ≥ detMin`, contradiction! -/
lemma checkMat3_sound {a nOdd dNum dDen d0 d1 d2 detMin wEvalMax : ℕ} {g01 g02 g12 : ℤ}
    {jwFn mBase : ℕ → ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    (hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 3 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 3, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 1) (h 2) = g12)
    (hdet_ge : (detMin : ℤ) ≤ (gramMatZ h).det)
    (hdet_pos : 0 < detMin)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    (hK_h : ∀ i : Fin 3, ∃ y ∈ K, supp y = supp (h i))
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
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
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mBase w)
    (hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0)
    (hspan_jw3 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 3 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec3, x = linComb3 h c ∧ (jwFn w < 3 → c.2.2 = 0) ∧ (jwFn w < 2 → c.2.1 = 0))
    (hgreedy3 : ∀ c : Vec3, linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb3 h c) = 3 → (c.2.2 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3)
    (hchk : checkMat3 nOdd dNum dDen d0 d1 d2 detMin wEvalMax jwFn mBase g01 g02 g12 = true) :
    False := by
  classical
  have ht : ∀ i : Fin 3, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have hdot_d : dotZ (h 0) (h 0) = (d0 : ℤ) ∧ dotZ (h 1) (h 1) = (d1 : ℤ) ∧ dotZ (h 2) (h 2) = (d2 : ℤ) :=
    ⟨by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2]⟩
  have hdet_eq : (gramMatZ h).det = detSym3 d0 d1 d2 g01 g02 g12 := by
    rw [gramMatZ_det_fin3, hdot_d.1, hdot_d.2.1, hdot_d.2.2, hg.1, hg.2.1, hg.2.2]
  have hdet_ge' : (detMin : ℤ) ≤ detSym3 d0 d1 d2 g01 g02 g12 := hdet_eq ▸ hdet_ge
  -- Cofactor bounds `c00, c11, c22 > 0` and `c_ii * d_i ≥ det ≥ detMin`
  have hcof_eq : ∀ i : Fin 3,
      ((gramMatZ (fun j : Fin 2 => h (skipFin i j))).det : ℤ) =
        match i with
        | ⟨0, _⟩ => (d1 : ℤ) * d2 - g12 * g12
        | ⟨1, _⟩ => (d0 : ℤ) * d2 - g02 * g02
        | ⟨2, _⟩ => (d0 : ℤ) * d1 - g01 * g01 := fun i => by
    have hsym : ∀ u w : Fin 3, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
      unfold dotZ; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    fin_cases i
    · rw [Matrix.det_fin_two]; simp [gramMatZ, skipFin, hdot_d.2.1, hdot_d.2.2, hg.2.2, hsym]
    · rw [Matrix.det_fin_two]; simp [gramMatZ, skipFin, hdot_d.1, hdot_d.2.2, hg.2.1, hsym]
    · rw [Matrix.det_fin_two]; simp [gramMatZ, skipFin, hdot_d.1, hdot_d.2.1, hg.1, hsym 0 1]
  have hcof_prop : ∀ i : Fin 3,
      let ci := match i with
        | ⟨0, _⟩ => (d1 : ℤ) * d2 - g12 * g12
        | ⟨1, _⟩ => (d0 : ℤ) * d2 - g02 * g02
        | ⟨2, _⟩ => (d0 : ℤ) * d1 - g01 * g01
      0 < ci ∧ (detMin : ℤ) ≤ ci * (l1Weight (h i) : ℤ) := fun i => by
    have h1 := gramMat_det_le_cofactor_mul_diag h i
    have h2 : (gramMat (fun k : Fin 3 => vecR (h k))).det = ((gramMatZ h).det : ℝ) := gramMat_det_eq_int_cast h
    have h3 : (gramMat (fun j : Fin 2 => vecR (h (skipFin i j)))).det =
        ((gramMatZ (fun j : Fin 2 => h (skipFin i j))).det : ℝ) := gramMat_det_eq_int_cast _
    have h4 : intNormSq (h i) = l1Weight (h i) := intNormSq_eq_l1Weight_of_ternary (ht i)
    rw [h2, h3, h4] at h1
    have h1Z : (gramMatZ h).det ≤ (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) := by
      exact_mod_cast h1
    rw [hcof_eq i] at h1Z
    have hpos : 0 < (match i with
        | ⟨0, _⟩ => (d1 : ℤ) * d2 - g12 * g12
        | ⟨1, _⟩ => (d0 : ℤ) * d2 - g02 * g02
        | ⟨2, _⟩ => (d0 : ℤ) * d1 - g01 * g01) := by
      have hd_pos : 0 < (l1Weight (h i) : ℤ) := by
        have := (Finset.mem_filter.mp (hh_O i)).2; obtain ⟨m, hm⟩ := this; omega
      nlinarith
    exact ⟨hpos, le_trans hdet_ge h1Z⟩
  have hc00 : 0 < (d1 : ℤ) * d2 - g12 * g12 ∧ (detMin : ℤ) ≤ ((d1 : ℤ) * d2 - g12 * g12) * d0 := by
    have := hcof_prop 0; rw [hd.1] at this; exact this
  have hc11 : 0 < (d0 : ℤ) * d2 - g02 * g02 ∧ (detMin : ℤ) ≤ ((d0 : ℤ) * d2 - g02 * g02) * d1 := by
    have := hcof_prop 1; rw [hd.2.1] at this; exact this
  have hc22 : 0 < (d0 : ℤ) * d1 - g01 * g01 ∧ (detMin : ℤ) ≤ ((d0 : ℤ) * d1 - g01 * g01) * d2 := by
    have := hcof_prop 2; rw [hd.2.2] at this; exact this
  unfold checkMat3 at hchk
  dsimp only at hchk
  have hf22 : (decide ((d0 : ℤ) * d1 - g01 * g01 ≤ 0) || decide (((d0 : ℤ) * d1 - g01 * g01) * d2 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf11 : (decide ((d0 : ℤ) * d2 - g02 * g02 ≤ 0) || decide (((d0 : ℤ) * d2 - g02 * g02) * d1 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf00 : (decide ((d1 : ℤ) * d2 - g12 * g12 ≤ 0) || decide (((d1 : ℤ) * d2 - g12 * g12) * d0 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hfdet : ¬ (detSym3 d0 d1 d2 g01 g02 g12 < (detMin : ℤ)) := by omega
  simp only [hf22, hf11, hf00, hfdet, Bool.false_eq_true, ↓reduceIte] at hchk
  set det := detSym3 d0 d1 d2 g01 g02 g12
  set b0 := Nat.sqrt (wEvalMax * ((d1 : ℤ) * d2 - g12 * g12).toNat / det.toNat)
  set b1 := Nat.sqrt (wEvalMax * ((d0 : ℤ) * d2 - g02 * g02).toNat / det.toNat)
  set b2 := Nat.sqrt (wEvalMax * ((d0 : ℤ) * d1 - g01 * g01).toNat / det.toNat)
  have henum := enumBox3_spec (wEvalMax := wEvalMax) (b0 := b0) (b1 := b1) (b2 := b2)
    hv_pos hv_inj hh_O hh_li hd hg hgreedy3
  cases hm : enumBox3 d0 d1 d2 g01 g02 g12 wEvalMax b0 b1 b2 with
  | none => rw [hm] at henum; exact henum
  | some res =>
    rw [hm] at henum hchk
    rcases res with ⟨e4Vecs, oddVecs⟩
    obtain ⟨he4_nd, he4_ok, hov_ok, hov_cov⟩ := henum
    -- Cramer box bound for every `c : Vec3` with `intNormSq (linComb3 h c) ≤ wEvalMax`
    have hcramer : ∀ (c : Vec3), intNormSq (linComb3 h c) ≤ wEvalMax →
        c.1.natAbs ≤ b0 ∧ c.2.1.natAbs ≤ b1 ∧ c.2.2.natAbs ≤ b2 := fun c hle => by
      have hbd : ∀ i : Fin 3, (vec3ToFn c i).natAbs ≤
          Nat.sqrt (wEvalMax * (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det.toNat / det.toNat) := fun i => by
        have hcr := gramMat_cramer_cofactor_bound h (vec3ToFn c) i
        rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast, hdet_eq] at hcr
        have hcrZ : det * (vec3ToFn c i : ℤ) ^ 2 ≤
            (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det * (intNormSq (linComb3 h c) : ℤ) := by
          exact_mod_cast hcr
        have hcof_nn : 0 ≤ (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det := by
          rw [hcof_eq i]; fin_cases i <;> dsimp only <;> omega
        have hsqN : det.toNat * (vec3ToFn c i).natAbs ^ 2 ≤
            (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det.toNat * wEvalMax := by
          have h1 : det * ((vec3ToFn c i).natAbs : ℤ) ^ 2 ≤
              (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det * (wEvalMax : ℤ) := by
            rw [Int.natAbs_sq]
            exact le_trans hcrZ (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hcof_nn)
          have h2 : (det.toNat : ℤ) = det := Int.toNat_of_nonneg (by omega)
          have h3 : ((gramMatZ (fun j : Fin 2 => h (skipFin i j))).det.toNat : ℤ) =
              (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det := Int.toNat_of_nonneg hcof_nn
          have h4 : (((det.toNat * (vec3ToFn c i).natAbs ^ 2 : ℕ) : ℤ)) ≤
              (((gramMatZ (fun j : Fin 2 => h (skipFin i j))).det.toNat * wEvalMax : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, h2, h3]; exact h1
          exact_mod_cast h4
        exact natAbs_le_sqrt_of_sq_mul_le (by omega) hsqN
      exact ⟨by simpa [b0, vec3ToFn, hcof_eq 0] using hbd 0,
             by simpa [b1, vec3ToFn, hcof_eq 1] using hbd 1,
             by simpa [b2, vec3ToFn, hcof_eq 2] using hbd 2⟩
    have hspan_jw : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 3 → w ≤ wEvalMax →
        ∀ x ∈ K, l1Weight x ≤ w →
          ∃ c : Vec3, isLexPos3 c = true ∧ (x = linComb3 h c ∨ x = -linComb3 h c) ∧
            (l1Weight x, c) ∈ oddVecs ∧ (jwFn w < 3 → c.2.2 = 0) ∧ (jwFn w < 2 → c.2.1 = 0) := by
      intro w hj1 hj3 hw x hxK hxw
      obtain ⟨c0, hx_eq, h2, h1⟩ := hspan_jw3 w hj1 hj3 hw x hxK hxw
      have hxO : x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := hK_sub hxK
      have hc0_ne : c0 ≠ (0, 0, 0) := fun heq => by
        subst heq
        have hx0 : x = 0 := by rw [hx_eq]; ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
        have ho := (Finset.mem_filter.mp hxO).2; rw [hx0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      let c := canon3 c0
      have hlp : isLexPos3 c = true := canon3_isLexPos3 hc0_ne
      have hpm : x = linComb3 h c ∨ x = -linComb3 h c := by
        rcases linComb3_canon3 h c0 with h' | h'
        · left; rw [hx_eq, h']
        · right; rw [hx_eq, h', neg_neg]
      have hlcO : linComb3 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
        rcases hpm with h' | h'
        · exact h' ▸ hxO
        · have : linComb3 h c = -x := by rw [h', neg_neg]
          rw [this, Finset.mem_filter]
          refine ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1 i with a|a|a <;> simp [a], ?_⟩, ?_⟩
          · have : ∑ i : Fin a, (-x) i * (v i : ℤ) = -(∑ i : Fin a, x i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            rw [this, (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).2, neg_zero]
          · simpa [l1Weight, Int.natAbs_neg] using (Finset.mem_filter.mp hxO).2
      have hwt_eq : l1Weight (linComb3 h c) = l1Weight x := by
        rcases hpm with h' | h'
        · rw [h']
        · rw [h']; unfold l1Weight; simp [Int.natAbs_neg]
      have hns_le : intNormSq (linComb3 h c) ≤ wEvalMax := by
        rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hlcO).1).1, hwt_eq]; omega
      obtain ⟨hb0, hb1, hb2⟩ := hcramer c hns_le
      have hmem := hov_cov c hlp hb0 hb1 hb2 hlcO (by omega)
      rw [hwt_eq] at hmem
      have hc2' : jwFn w < 3 → c.2.2 = 0 := fun hlt => by
        dsimp only [c, canon3]; split_ifs <;> simp [h2 hlt]
      have hc1' : jwFn w < 2 → c.2.1 = 0 := fun hlt => by
        dsimp only [c, canon3]; split_ifs <;> simp [h1 hlt]
      exact ⟨c, hlp, hpm, hmem, hc2', hc1'⟩
    -- Shorthand for `evalSt3_sound`
    let eval := evalSt3 nOdd dNum dDen d0 d1 d2 wEvalMax g01 g02 g12 jwFn mBase
      e4Vecs.length (e4Vecs.map (d0For3 nOdd dNum dDen 4 d0 d1 d2 g01 g02 g12)).sum oddVecs
    have heval_s : ∀ fv e4x e6s, StateValid3 v h Epos fv e4x e6s → eval fv e4x e6s = true → False :=
      fun fv e4x e6s hst he =>
        evalSt3_sound hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi hv_pos hv_inj hriesz hO_le hh_O hh_li hd hg
          hK_sub hK_uniq hK_h hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup hcap_base hjw_zero hspan_jw
          he4_nd he4_ok hov_ok hst he
    have hbase_st : StateValid3 v h Epos [] 0 [] := ⟨by simp, Nat.zero_le _, by simp⟩
    -- Helper: `StateValid3` from disjoint orthogonal pair `(i, j)` of weight 3
    have hpair_e6_valid : ∀ (i j : Fin 3) (v1 v2 : Vec3),
        l1Weight (h i) = 3 → l1Weight (h j) = 3 → Disjoint (supp (h i)) (supp (h j)) →
        isLexPos3 v1 = true → isLexPos3 v2 = true →
        linComb3 h v1 = h i + (1 : ℤ) • h j → linComb3 h v2 = h i + (-1 : ℤ) • h j →
        ∀ c ∈ ([v1, v2] : List Vec3), isLexPos3 c = true ∧ linComb3 h c ∈ ternaryRels v ∧ l1Weight (linComb3 h c) = 6 := by
      intro i j v1 v2 hi hj hdisj hp1 hp2 hv1 hv2 c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hp1, hv1 ▸ disj_orth3_e6_pair hh_O hi hj hdisj (Or.inl rfl)⟩
      · rcases List.mem_singleton.mp hc' with rfl
        exact ⟨hp2, hv2 ▸ disj_orth3_e6_pair hh_O hi hj hdisj (Or.inr rfl)⟩
    -- Dispatch branches of `checkMat3`!
    dsimp only at hchk
    by_cases hbr1 : (((d0 == 3) && (d1 == 3) && (d2 == 3)) && (g01 == 0) && (g02 == 0) && (g12 == 0) &&
        eval [] 0 [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)]) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbr1
      obtain ⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hg01⟩, hg02⟩, hg12⟩, hev⟩ := hbr1
      -- All 3 basis vectors have weight 3 and are pairwise orthogonal; by `orth3_at_least_two_disjoint_pairs`,
      -- at least 2 pairs are disjoint! Notice `d0For3` on `(3,3,3,0,0,0)` is identical (`2 * d0Unit ... 3`)
      -- for EVERY pair `(i, j)` of `{0,1,2}`, so the 4 `E_6` vectors from the 2 actual disjoint pairs
      -- produce the EXACT same `eval` result (`m6 = 4`, `d0_6 = 8 * d0Unit`)!
      have h2d := orth3_at_least_two_disjoint_pairs hv_pos
        (Finset.mem_filter.mp (hh_O 0)).1 (by omega)
        (Finset.mem_filter.mp (hh_O 1)).1 (by omega)
        (Finset.mem_filter.mp (hh_O 2)).1 (by omega)
        (by omega) (by omega) (by omega)
      have hev_eq : ∀ e6L : List Vec3, e6L.Nodup → e6L.length = 4 →
          (e6L.map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum =
            (([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)] : List Vec3).map
              (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum →
          eval [] 0 e6L = true := fun e6L hnd hlen hsum => by
        have hnd0 : ([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)] : List Vec3).Nodup := by decide
        unfold eval evalSt3 at hev ⊢
        rw [List.Nodup.dedup hnd]
        rw [List.Nodup.dedup hnd0] at hev
        dsimp only at hev ⊢
        rw [hlen, hsum]
        exact hev
      have hd0_2 : ∀ ev ∈ ([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)] : List Vec3),
          d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12 ev = 2 * d0Unit nOdd dNum dDen 6 3 := by
        intro ev hev_m; subst hd0 hd1 hd2 hg01 hg02 hg12
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_m
        rcases hev_m with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · unfold d0For3 safeIdx3 dotRow3; simp; omega
      have hmk4 : ∀ (i1 j1 i2 j2 : Fin 3) (v1 v2 v3 v4 : Vec3),
          Disjoint (supp (h i1)) (supp (h j1)) → Disjoint (supp (h i2)) (supp (h j2)) →
          ([v1, v2, v3, v4] : List Vec3).Nodup →
          isLexPos3 v1 = true → isLexPos3 v2 = true → isLexPos3 v3 = true → isLexPos3 v4 = true →
          linComb3 h v1 = h i1 + (1 : ℤ) • h j1 → linComb3 h v2 = h i1 + (-1 : ℤ) • h j1 →
          linComb3 h v3 = h i2 + (1 : ℤ) • h j2 → linComb3 h v4 = h i2 + (-1 : ℤ) • h j2 →
          (∀ u ∈ ([v1, v2, v3, v4] : List Vec3), u ∈ ([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)] : List Vec3)) →
          False := fun i1 j1 i2 j2 v1 v2 v3 v4 hd1' hd2' hnd hp1 hp2 hp3 hp4 hv1 hv2 hv3 hv4 hsub => by
        have hw3 : ∀ k : Fin 3, l1Weight (h k) = 3 := fun k => by fin_cases k <;> simp [hd.1, hd.2.1, hd.2.2, hd0, hd1, hd2]
        have hst' : StateValid3 v h Epos [] 0 [v1, v2, v3, v4] :=
          ⟨by simp, Nat.zero_le _, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact ⟨hp1, hv1 ▸ disj_orth3_e6_pair hh_O (hw3 i1) (hw3 j1) hd1' (Or.inl rfl)⟩
            · exact ⟨hp2, hv2 ▸ disj_orth3_e6_pair hh_O (hw3 i1) (hw3 j1) hd1' (Or.inr rfl)⟩
            · exact ⟨hp3, hv3 ▸ disj_orth3_e6_pair hh_O (hw3 i2) (hw3 j2) hd2' (Or.inl rfl)⟩
            · exact ⟨hp4, hv4 ▸ disj_orth3_e6_pair hh_O (hw3 i2) (hw3 j2) hd2' (Or.inr rfl)⟩⟩
        have hsum_eq : (([v1, v2, v3, v4] : List Vec3).map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum =
            (([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)] : List Vec3).map (d0For3 nOdd dNum dDen 6 d0 d1 d2 g01 g02 g12)).sum := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hd0_2 v1 (hsub v1 (by simp)), hd0_2 v2 (hsub v2 (by simp)),
              hd0_2 v3 (hsub v3 (by simp)), hd0_2 v4 (hsub v4 (by simp)),
              hd0_2 (1,1,0) (by simp), hd0_2 (1,-1,0) (by simp), hd0_2 (1,0,1) (by simp), hd0_2 (1,0,-1) (by simp)]
        exact heval_s [] 0 [v1, v2, v3, v4] hst' (hev_eq [v1, v2, v3, v4] hnd rfl hsum_eq)
      rcases h2d with ⟨h01, h02⟩ | ⟨h01, h12⟩ | ⟨h02, h12⟩
      · exact hmk4 0 1 0 2 (1,1,0) (1,-1,0) (1,0,1) (1,0,-1) h01 h02 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]) (by decide)
      · exact hmk4 0 1 1 2 (1,1,0) (1,-1,0) (0,1,1) (0,1,-1) h01 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]) (by decide)
      · exact hmk4 0 2 1 2 (1,0,1) (1,0,-1) (0,1,1) (0,1,-1) h02 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
          (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]) (by decide)
    have hbr1F : (((d0 == 3) && (d1 == 3) && (d2 == 3)) && (g01 == 0) && (g02 == 0) && (g12 == 0) &&
        eval [] 0 [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)]) = false := Bool.eq_false_iff.mpr hbr1
    rw [ite_eq_right (by rw [hbr1F]; decide)] at hchk
    by_cases hbr2 : eval [] 0 [] = true
    · exact heval_s [] 0 [] hbase_st hbr2
    rw [ite_eq_right hbr2] at hchk
    -- Branch 3: `has333` with two `0`s and one `±1` (`orth3_pm1_overlap_nonternary`)
    by_cases hbr3 : (((d0 == 3) && (d1 == 3) && (d2 == 3)) &&
        ((if g01 == 0 then 1 else 0) + (if g02 == 0 then 1 else 0) + (if g12 == 0 then 1 else 0) == 2) &&
        ((if g01.natAbs == 1 then 1 else 0) + (if g02.natAbs == 1 then 1 else 0) + (if g12.natAbs == 1 then 1 else 0) == 1)) = true
    · simp only [hbr3, ↓reduceIte, Bool.and_eq_true] at hchk
      obtain ⟨⟨hevA, hevB⟩, hevF7⟩ := hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hbr3
      obtain ⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hz2⟩, hp1⟩ := hbr3
      have hsym : ∀ u w : Fin 3, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
        unfold dotZ; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hw3 : ∀ k : Fin 3, l1Weight (h k) = 3 := fun k => by fin_cases k <;> simp [hd.1, hd.2.1, hd.2.2, hd0, hd1, hd2]
      -- Dispatch on which of `g01, g02, g12` is nonzero (±1)
      have hpm_kill : ∀ (p0 p1 p2 : Fin 3) (e6A e6B : List Vec3),
          p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
          dotZ (h p0) (h p1) = 0 → dotZ (h p0) (h p2) = 0 → (dotZ (h p1) (h p2)).natAbs = 1 →
          (Disjoint (supp (h p0)) (supp (h p1)) → StateValid3 v h Epos [] 0 e6A) →
          (Disjoint (supp (h p0)) (supp (h p2)) → StateValid3 v h Epos [] 0 e6B) →
          eval [] 0 e6A = true → eval [] 0 e6B = true → False := by
        intro p0 p1 p2 e6A e6B h01n h02n h12n hd01 hd02 hpm12 hstA hstB hA hB
        rcases orth3_supp_inter_zero_or_two (ht p0) (hw3 p0) (ht p1) hd01 with hdj1 | hov1
        · exact heval_s [] 0 e6A (hstA hdj1) hA
        rcases orth3_supp_inter_zero_or_two (ht p0) (hw3 p0) (ht p2) hd02 with hdj2 | hov2
        · exact heval_s [] 0 e6B (hstB hdj2) hB
        -- Both orthogonal pairs have overlap 2 → every `(±1, ±1, ±1)` is NOT ternary!
        refine heval_s _ 0 [] ⟨?_, Nat.zero_le _, by simp⟩ hevF7
        intro c hc hcO
        obtain ⟨qv, _, hsome⟩ := List.mem_filterMap.mp hc
        split_ifs at hsome with hcond
        injection hsome with hqv_eq; subst hqv_eq
        simp only [beq_iff_eq] at hcond
        obtain ⟨⟨⟨_, ha0⟩, ha1⟩, ha2⟩ := hcond
        have hpm_val : ∀ z : ℤ, z.natAbs = 1 → z = 1 ∨ z = -1 := fun z hz => by omega
        have hcv : ∀ i : Fin 3, vec3ToFn qv.2 i = 1 ∨ vec3ToFn qv.2 i = -1 := fun i => by
          fin_cases i
          · exact hpm_val _ ha0
          · exact hpm_val _ ha1
          · exact hpm_val _ ha2
        have hs0 := hcv p0; have hs1 := hcv p1; have hs2 := hcv p2
        have hter_c := (mem_ternaryRels.mp (Finset.mem_filter.mp hcO).1).1
        -- Scale by `vec3ToFn qv.2 p0 ∈ {±1}` so coefficient of `h p0` is `1`!
        have hter_s : ∀ t, (h p0 + (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p1) • h p1 +
            (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p2) • h p2) t = -1 ∨
            (h p0 + (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p1) • h p1 +
            (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p2) • h p2) t = 0 ∨
            (h p0 + (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p1) • h p1 +
            (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p2) • h p2) t = 1 := fun t => by
          have hlin : (h p0 + (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p1) • h p1 +
              (vec3ToFn qv.2 p0 * vec3ToFn qv.2 p2) • h p2) t = vec3ToFn qv.2 p0 * linComb3 h qv.2 t := by
            have huniv : ({p0, p1, p2} : Finset (Fin 3)) = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_insert_of_notMem (by simp [h01n, h02n]),
                  Finset.card_insert_of_notMem (by simp [h12n]), Finset.card_singleton]; rfl
            unfold linComb3; rw [← huniv]
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_insert (by simp [h01n, h02n] : p0 ∉ ({p1, p2} : Finset (Fin 3))),
              Finset.sum_insert (by simp [h12n] : p1 ∉ ({p2} : Finset (Fin 3))),
              Finset.sum_singleton]
            rcases hs0 with h0' | h0' <;> rw [h0'] <;> ring
          rw [hlin]
          rcases hs0 with h0' | h0' <;> rcases hter_c t with ht'|ht'|ht' <;> simp [h0', ht']
        exact orth3_pm1_overlap_nonternary (ht p0) (hw3 p0) (ht p1) (hw3 p1) (ht p2) (hw3 p2)
          hd01 hd02 hpm12 hov1 hov2
          (by rcases hs0 with h0'|h0' <;> rcases hs1 with h1'|h1' <;> simp [h0', h1'])
          (by rcases hs0 with h0'|h0' <;> rcases hs2 with h2'|h2' <;> simp [h0', h2']) hter_s
      by_cases hg01 : g01 ≠ 0
      · have hcond1 : (g01 != 0) = true := by simp [hg01]
        simp only [hcond1, ↓reduceIte] at hevA hevB
        have hg02 : g02 = 0 := by split_ifs at hz2 <;> omega
        have hg12 : g12 = 0 := by split_ifs at hz2 <;> omega
        have ha01 : g01.natAbs = 1 := by split_ifs at hp1 <;> omega
        exact hpm_kill 2 0 1 [(1, 0, 1), (1, 0, -1)] [(0, 1, 1), (0, 1, -1)] (by decide) (by decide) (by decide)
          (by rw [hsym, hg.2.1, hg02]) (by rw [hsym, hg.2.2, hg12]) (by rw [hg.1, ha01])
          (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 2 (1,0,1) (1,0,-1) (hw3 0) (hw3 2) hd'.symm
            (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
            (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩)
          (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 1 2 (0,1,1) (0,1,-1) (hw3 1) (hw3 2) hd'.symm
            (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
            (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩) hevA hevB
      · push Not at hg01
        have hcond1 : (g01 != 0) = false := by simp [hg01]
        simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hevA hevB
        by_cases hg02 : g02 ≠ 0
        · have hcond2 : (g02 != 0) = true := by simp [hg02]
          simp only [hcond2, ↓reduceIte] at hevA hevB
          have hg12 : g12 = 0 := by split_ifs at hz2 <;> omega
          have ha02 : g02.natAbs = 1 := by split_ifs at hp1 <;> omega
          exact hpm_kill 1 0 2 [(1, 1, 0), (1, -1, 0)] [(0, 1, 1), (0, 1, -1)] (by decide) (by decide) (by decide)
            (by rw [hsym, hg.1, hg01]) (by rw [hg.2.2, hg12]) (by rw [hg.2.1, ha02])
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 1 (1,1,0) (1,-1,0) (hw3 0) (hw3 1) hd'.symm
              (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
              (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩)
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 1 2 (0,1,1) (0,1,-1) (hw3 1) (hw3 2) hd'
              (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
              (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩) hevA hevB
        · push Not at hg02
          have hcond2 : (g02 != 0) = false := by simp [hg02]
          simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hevA hevB
          have ha12 : g12.natAbs = 1 := by split_ifs at hp1 <;> omega
          exact hpm_kill 0 1 2 [(1, 1, 0), (1, -1, 0)] [(1, 0, 1), (1, 0, -1)] (by decide) (by decide) (by decide)
            (by rw [hg.1, hg01]) (by rw [hg.2.1, hg02]) (by rw [hg.2.2, ha12])
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 1 (1,1,0) (1,-1,0) (hw3 0) (hw3 1) hd'
              (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
              (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩)
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 2 (1,0,1) (1,0,-1) (hw3 0) (hw3 2) hd'
              (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
              (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩) hevA hevB
    simp only [hbr3, Bool.false_eq_true, ↓reduceIte] at hchk
    -- Branch 4: `d0 = 3, d1 = 3, g01 = 0, d2 = 5` (`orth3_overlap2_sum_ternary_imp_E`)
    by_cases hbr4 : ((d0 == 3) && (d1 == 3) && (g01 == 0) && (d2 == 5)) = true
    · simp only [hbr4, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hbr4
      obtain ⟨⟨⟨hd0, hd1⟩, hg01⟩, hd2⟩ := hbr4
      split_ifs at hchk with hneA
      have hevA : eval [] 0 [(1, 1, 0), (1, -1, 0)] = true := by
        simpa [eval] using hneA
      rcases orth3_supp_inter_zero_or_two (ht 0) (by omega) (ht 1) (by omega) with hdisj | hov
      · exact heval_s [] 0 [(1, 1, 0), (1, -1, 0)]
          ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 1 (1,1,0) (1,-1,0) (by omega) (by omega) hdisj
            (by decide) (by decide) (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])
            (by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three])⟩ hevA
      · -- Overlap 2: verify every sign `(s1, s2)` rule via `orth3_overlap2_sum_ternary_imp_E`!
        have hrule_ok : ∀ s1 s2 : ℤ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
            let cv := canon3 (1, s1, s2)
            let w0 : ℤ := 8 + 2 * s2 * g02
            let w1 : ℤ := 8 + 2 * s1 * s2 * g12
            let c1 := (w0 == 4); let c2 := (w1 == 4); let c3 := (w0 == 6) && (w1 == 6)
            linComb3 h cv ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
            ((c1 || c2) = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
            (c3 = true ∧ ∀ ev ∈ ([canon3 (1, 0, s2), canon3 (0, s1, s2)] : List Vec3),
              isLexPos3 ev = true ∧ linComb3 h ev ∈ ternaryRels v ∧ l1Weight (linComb3 h ev) = 6) := by
          intro s1 s2 hs1 hs2 cv w0 w1 c1 c2 c3 hcvO
          have hcv_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hcvO).1).1
          have hsum_ter : ∀ t, (h 0 + s1 • h 1 + s2 • h 2) t = -1 ∨ (h 0 + s1 • h 1 + s2 • h 2) t = 0 ∨
              (h 0 + s1 • h 1 + s2 • h 2) t = 1 := fun t => by
            have heq : linComb3 h (1, s1, s2) = h 0 + s1 • h 1 + s2 • h 2 := by
              ext u; simp [linComb3, vec3ToFn, Fin.sum_univ_three, add_assoc]
            rcases linComb3_canon3 h (1, s1, s2) with h' | h'
            · rw [← heq, ← h']; exact hcv_ter t
            · have h'' : (h 0 + s1 • h 1 + s2 • h 2) t = -(linComb3 h cv t) := by
                rw [← heq]; have h't := congrFun h' t; simp only [Pi.neg_apply] at h't; dsimp only [cv]; omega
              rw [h'']; rcases hcv_ter t with a|a|a <;> simp [a]
          have horth3 := orth3_overlap2_sum_ternary_imp_E (ht 0) (by omega) (ht 1) (by omega) (ht 2) (by omega)
            (by omega) hov hs1 hs2 hsum_ter
          have horth_e : ∀ z : Vec3, ∑ t : Fin a, linComb3 h z t * (v t : ℤ) = 0 := fun z =>
            linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec3ToFn z)
          have hne_e : ∀ z : Vec3, z ≠ (0, 0, 0) → linComb3 h z ≠ 0 := fun z hz h0 => by
            have hlp := (isLexPos3_iff (canon3 z)).mp (canon3_isLexPos3 hz)
            obtain ⟨i0, hi0, _⟩ := hlp
            have h0' : linComb3 h (canon3 z) = 0 := by rcases linComb3_canon3 h z with h'|h' <;> simp [h', h0]
            have hcomb : ∑ i : Fin 3, (vec3ToFn (canon3 z) i : ℚ) • vecQ (h i) = 0 := by
              funext t; have ht0 := congrFun h0' t
              simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
              exact_mod_cast ht0
            have hz0 : vec3ToFn (canon3 z) i0 = 0 := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0)
            omega
          have hns_e0 : (intNormSq (h 0 + s2 • h 2) : ℤ) = w0 := by
            have heq : linComb3 h (1, 0, s2) = h 0 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            rw [← heq, intNormSq_linComb3 hd ht hg (1, 0, s2)]
            unfold quad3; dsimp only [w0]; rcases hs2 with rfl | rfl <;> subst hd0 hd1 hd2 hg01 <;> ring
          have hns_e1 : (intNormSq (s1 • h 1 + s2 • h 2) : ℤ) = w1 := by
            have heq : linComb3 h (0, s1, s2) = s1 • h 1 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            rw [← heq, intNormSq_linComb3 hd ht hg (0, s1, s2)]
            unfold quad3; dsimp only [w1]; rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> subst hd0 hd1 hd2 hg01 <;> ring
          have hne10 : ((1 : ℤ), (0 : ℤ), s2) ≠ (0, 0, 0) := by simp
          have hne01 : ((0 : ℤ), s1, s2) ≠ (0, 0, 0) := by rcases hs1 with rfl | rfl <;> simp
          have hgt2_e0 : 2 < intNormSq (h 0 + s2 • h 2) := by
            by_contra hle
            have heq : linComb3 h (1, 0, s2) = h 0 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            exact normSq_two_false hv_pos hv_inj (heq ▸ horth_e (1, 0, s2)) (heq ▸ hne_e (1, 0, s2) hne10) (by omega)
          have hgt2_e1 : 2 < intNormSq (s1 • h 1 + s2 • h 2) := by
            by_contra hle
            have heq : linComb3 h (0, s1, s2) = s1 • h 1 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            exact normSq_two_false hv_pos hv_inj (heq ▸ horth_e (0, s1, s2)) (heq ▸ hne_e (0, s1, s2) hne01) (by omega)
          have hcard_e4 : ∀ z : Vec3, z ≠ (0, 0, 0) → intNormSq (linComb3 h z) = 4 →
              1 ≤ (Epos.filter fun e => l1Weight e = 4).card := fun z hz hsq4 => by
            obtain ⟨hr, hw⟩ := normSq_four_imp_ternary_even hv_pos (horth_e z) hsq4
            obtain ⟨e, he, _, _, hlw⟩ := exists_Epos_rep hEpos_cover hr (hne_e z hz) (hw ▸ ⟨2, rfl⟩)
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hlw.trans hw⟩⟩
          have hev0 : Even (intNormSq (h 0 + s2 • h 2)) := by
            have : (intNormSq (h 0 + s2 • h 2) : ℤ) = 2 * (4 + s2 * g02) := by rw [hns_e0]; dsimp only [w0]; ring
            have h2 : (2 : ℤ) ∣ (intNormSq (h 0 + s2 • h 2) : ℤ) := ⟨4 + s2 * g02, this⟩
            exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp h2)
          have hev1 : Even (intNormSq (s1 • h 1 + s2 • h 2)) := by
            have : (intNormSq (s1 • h 1 + s2 • h 2) : ℤ) = 2 * (4 + s1 * s2 * g12) := by rw [hns_e1]; dsimp only [w1]; ring
            have h2 : (2 : ℤ) ∣ (intNormSq (s1 • h 1 + s2 • h 2) : ℤ) := ⟨4 + s1 * s2 * g12, this⟩
            exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp h2)
          rcases horth3 with ⟨ht0, hw0⟩ | ⟨ht1, hw1⟩ | ⟨⟨ht0, hw0⟩, ⟨ht1, hw1⟩⟩
          · rw [← intNormSq_eq_l1Weight_of_ternary ht0] at hw0
            have hw0_eq : intNormSq (h 0 + s2 • h 2) = 4 := by obtain ⟨m, hm⟩ := hev0; omega
            left; refine ⟨by simp [c1, show w0 = 4 by omega], hcard_e4 (1, 0, s2) hne10 ?_⟩
            have heq : linComb3 h (1, 0, s2) = h 0 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            rw [heq]; exact hw0_eq
          · rw [← intNormSq_eq_l1Weight_of_ternary ht1] at hw1
            have hw1_eq : intNormSq (s1 • h 1 + s2 • h 2) = 4 := by obtain ⟨m, hm⟩ := hev1; omega
            left; refine ⟨by simp [c2, show w1 = 4 by omega], hcard_e4 (0, s1, s2) hne01 ?_⟩
            have heq : linComb3 h (0, s1, s2) = s1 • h 1 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
            rw [heq]; exact hw1_eq
          · rw [← intNormSq_eq_l1Weight_of_ternary ht0] at hw0
            rw [← intNormSq_eq_l1Weight_of_ternary ht1] at hw1
            by_cases h40 : intNormSq (h 0 + s2 • h 2) = 4
            · left; refine ⟨by simp [c1, show w0 = 4 by omega], hcard_e4 (1, 0, s2) hne10 ?_⟩
              have heq : linComb3 h (1, 0, s2) = h 0 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
              rw [heq]; exact h40
            by_cases h41 : intNormSq (s1 • h 1 + s2 • h 2) = 4
            · left; refine ⟨by simp [c2, show w1 = 4 by omega], hcard_e4 (0, s1, s2) hne01 ?_⟩
              have heq : linComb3 h (0, s1, s2) = s1 • h 1 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
              rw [heq]; exact h41
            have h60 : intNormSq (h 0 + s2 • h 2) = 6 := by obtain ⟨m, hm⟩ := hev0; omega
            have h61 : intNormSq (s1 • h 1 + s2 • h 2) = 6 := by obtain ⟨m, hm⟩ := hev1; omega
            right
            refine ⟨by simp [c3, show w0 = 6 by omega, show w1 = 6 by omega], fun ev hev_m => ?_⟩
            have hmk_e6 : ∀ z : Vec3, z ≠ (0, 0, 0) →
                (∀ t, linComb3 h z t = -1 ∨ linComb3 h z t = 0 ∨ linComb3 h z t = 1) →
                intNormSq (linComb3 h z) = 6 →
                isLexPos3 (canon3 z) = true ∧ linComb3 h (canon3 z) ∈ ternaryRels v ∧ l1Weight (linComb3 h (canon3 z)) = 6 := by
              intro z hz htz hsq6
              have hwt6 : l1Weight (linComb3 h z) = 6 := by rw [← intNormSq_eq_l1Weight_of_ternary htz, hsq6]
              have hrz : linComb3 h z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨htz, horth_e z⟩
              refine ⟨canon3_isLexPos3 hz, ?_⟩
              rcases linComb3_canon3 h z with h' | h'
              · rw [h']; exact ⟨hrz, hwt6⟩
              · rw [h']
                refine ⟨mem_ternaryRels.mpr ⟨fun i => by rcases htz i with a|a|a <;> simp [a], ?_⟩, ?_⟩
                · have : ∑ i : Fin a, (-linComb3 h z) i * (v i : ℤ) = -(∑ i : Fin a, linComb3 h z i * (v i : ℤ)) := by
                    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
                  rw [this, horth_e z, neg_zero]
                · simpa [l1Weight, Int.natAbs_neg] using hwt6
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_m
            rcases hev_m with rfl | rfl
            · have heq : linComb3 h (1, 0, s2) = h 0 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
              exact hmk_e6 (1, 0, s2) hne10 (heq ▸ ht0) (heq ▸ h60)
            · have heq : linComb3 h (0, s1, s2) = s1 • h 1 + s2 • h 2 := by ext t; simp [linComb3, vec3ToFn, Fin.sum_univ_three]
              exact hmk_e6 (0, s1, s2) hne01 (heq ▸ ht1) (heq ▸ h61)
        -- Now prove `sb3` induction over any rule list where every rule satisfies the `hrule_ok` disjunction!
        have hsb3 : ∀ (rules : List (Vec3 × Bool × Bool × List Vec3)),
            (∀ r ∈ rules, linComb3 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
              (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
              (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos3 ev = true ∧ linComb3 h ev ∈ ternaryRels v ∧ l1Weight (linComb3 h ev) = 6)) →
            ∀ fv e4x e6s, StateValid3 v h Epos fv e4x e6s → sb3 eval rules fv e4x e6s = true → False := by
          intro rules
          induction rules with
          | nil => intro _ fv e4x e6s hst hev; exact heval_s fv e4x e6s hst hev
          | cons r rest ih =>
            intro hr fv e4x e6s hst hsb
            rcases r with ⟨cv, he4, he6, ep⟩
            unfold sb3 at hsb
            by_cases he : eval fv e4x e6s = true
            · exact heval_s fv e4x e6s hst he
            simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsb
            obtain ⟨⟨hmiss, hbe4⟩, hbe6⟩ := hsb
            have hrest := fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')
            by_cases hcvO : linComb3 h cv ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))
            · rcases hr (cv, he4, he6, ep) (List.mem_cons_self ..) hcvO with ⟨h4t, hcard1⟩ | ⟨h6t, hep_ok⟩
              · dsimp only at h4t; simp only [h4t, ↓reduceIte] at hbe4
                exact ih hrest fv (max e4x 1) e6s ⟨hst.1, max_le hst.2.1 hcard1, hst.2.2⟩ hbe4
              · dsimp only at h6t; simp only [h6t, ↓reduceIte] at hbe6
                exact ih hrest fv e4x (ep ++ e6s)
                  ⟨hst.1, hst.2.1, fun c hc => (List.mem_append.mp hc).elim (hep_ok c) (hst.2.2 c)⟩ hbe6
            · exact ih hrest (cv :: fv) e4x e6s
                ⟨fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ hcvO) (hst.1 c), hst.2⟩ hmiss
        -- Verify the fold producing `(fImp, bRules)` satisfies both invariants!
        have hfold_ok : ∀ (ssL : List (ℤ × ℤ)) (acc : List Vec3 × List (Vec3 × Bool × Bool × List Vec3)),
            (∀ ss ∈ ssL, (ss.1 = 1 ∨ ss.1 = -1) ∧ (ss.2 = 1 ∨ ss.2 = -1)) →
            (∀ c ∈ acc.1, linComb3 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
            (∀ r ∈ acc.2, linComb3 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
              (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
              (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos3 ev = true ∧ linComb3 h ev ∈ ternaryRels v ∧ l1Weight (linComb3 h ev) = 6)) →
            let res := ssL.foldl (fun (acc : List Vec3 × List (Vec3 × Bool × Bool × List Vec3)) ss =>
              let (s1, s2) := ss
              let cv := canon3 (1, s1, s2)
              if !oddVecs.any (fun qv => parMask3 qv.2 == 7 && qv.2 == cv) then acc
              else
                let w0 : ℤ := 8 + 2 * s2 * g02
                let w1 : ℤ := 8 + 2 * s1 * s2 * g12
                let c1 := (w0 == 4); let c2 := (w1 == 4); let c3 := (w0 == 6) && (w1 == 6)
                if !(c1 || c2 || c3) then (cv :: acc.1, acc.2)
                else (acc.1, (cv, c1 || c2, c3, [canon3 (1, 0, s2), canon3 (0, s1, s2)]) :: acc.2)) acc
            (∀ c ∈ res.1, linComb3 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) ∧
            (∀ r ∈ res.2, linComb3 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
              (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
              (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos3 ev = true ∧ linComb3 h ev ∈ ternaryRels v ∧ l1Weight (linComb3 h ev) = 6)) := by
          intro ssL
          induction ssL with
          | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
          | cons ss tl ih =>
            intro acc hss h1 h2
            simp only [List.foldl_cons]
            have ⟨hs1, hs2⟩ := hss ss (List.mem_cons_self ..)
            have htl := fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')
            split_ifs with hno hfim
            · exact ih acc htl h1 h2
            · refine ih _ htl (fun c hc => (List.mem_cons.mp hc).elim ?_ (h1 c)) h2
              rintro rfl hcvO
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hfim
              rcases hrule_ok ss.1 ss.2 hs1 hs2 hcvO with ⟨h12, _⟩ | ⟨h3, _⟩
              · rw [hfim.1.1, hfim.1.2] at h12; cases h12
              · rw [hfim.2] at h3; cases h3
            · refine ih _ htl h1 (fun r hr => (List.mem_cons.mp hr).elim ?_ (h2 r))
              rintro rfl hcvO
              exact hrule_ok ss.1 ss.2 hs1 hs2 hcvO
        have hfb := hfold_ok [(1, 1), (1, -1), (-1, 1), (-1, -1)] ([], [])
          (by intro ss hss; simp only [List.mem_cons, List.not_mem_nil, or_false] at hss
              rcases hss with rfl | rfl | rfl | rfl <;> simp)
          (by simp) (by simp)
        exact hsb3 _ hfb.2 _ 0 [] ⟨hfb.1, Nat.zero_le _, by simp⟩ hchk
    · simp [hbr4] at hchk

set_option maxHeartbeats 800000 in
/-- Master `ProfileRefuted` bridge for `exactGram3_v5`. -/
theorem gram3_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {s : List ℕ} {useBaseA : Bool}
    (hs : exactGram3_v5 a T dNum dDen s useBaseA = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold exactGram3_v5 at hs
  dsimp only at hs
  have hprod_eq : s.foldl (· * ·) 1 = s.prod := by
    have : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [List.foldl_cons, ih, mul_assoc]
    simpa using this s 1
  by_cases h4T : (decide (4 * T < s.foldl (· * ·) 1) || decide (s.length < 3)) = true
  · simp [h4T] at hs
  simp only [h4T, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4T; push Not at h4T
  obtain ⟨hp4', hlen3⟩ := h4T
  rw [hprod_eq] at hp4'
  refine ⟨hp4', ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT hcap_sc
  classical
  set d0 := s.getD 0 0; set d1 := s.getD 1 0; set d2 := s.getD 2 0
  by_cases hdchk : (decide (d2 > 7) || decide (d0 < 3) || decide (d0 > d1) || decide (d1 > d2)) = true
  · simp [hdchk] at hs
  simp only [hdchk, Bool.false_eq_true, ↓reduceIte] at hs
  set nOdd := a - 1 + a % 2
  by_cases hnchk : (decide (nOdd < 7) || decide (nOdd > 21)) = true
  · simp [hnchk] at hs
  simp only [hnchk, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hnchk; push Not at hnchk
  set pTail := (s.drop 3).prod
  by_cases hpt0 : pTail = 0
  · simp [hpt0] at hs
  simp only [hpt0, beq_iff_eq, ↓reduceIte] at hs
  set detMin := T / pTail + 1
  subst hs_eq
  have hlenr : 3 ≤ r := by simpa using hlen3
  let h3 : Fin 3 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh3_O : ∀ i : Fin 3, h3 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh3_li : LinearIndependent ℚ (fun i => vecQ (h3 i)) :=
    hh_li.comp (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hh3_wt : l1Weight (h3 0) = d0 ∧ l1Weight (h3 1) = d1 ∧ l1Weight (h3 2) = d2 :=
    ⟨by show l1Weight (h ⟨0, by omega⟩) = d0; dsimp only [d0]; rw [ofFn_getD_eq _ 0 0 (by omega)],
     by show l1Weight (h ⟨1, by omega⟩) = d1; dsimp only [d1]; rw [ofFn_getD_eq _ 1 0 (by omega)],
     by show l1Weight (h ⟨2, by omega⟩) = d2; dsimp only [d2]; rw [ofFn_getD_eq _ 2 0 (by omega)]⟩
  have hdet_ge : (detMin : ℤ) ≤ (gramMatZ h3).det :=
    prefix_det_ge_of_div hlenr hh_O hdetT
  by_cases hdet_big : detMin > d0 * d1 * d2
  · -- Hadamard contradiction: `det G_3 ≤ d0 * d1 * d2 < detMin`!
    have hhad := gramMat_det_le_prod_normSq (fun i : Fin 3 => vecR (h3 i))
    rw [gramMat_det_eq_int_cast h3, Fin.prod_univ_three] at hhad
    have hn : ∀ i : Fin 3, normSq (vecR (h3 i)) = (l1Weight (h3 i) : ℝ) := fun i => by
      rw [normSq_vecR_eq_intNormSq,
        intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh3_O i)).1).1]
    simp only [hn, hh3_wt.1, hh3_wt.2.1, hh3_wt.2.2] at hhad
    have hhadZ : (gramMatZ h3).det ≤ (d0 : ℤ) * d1 * d2 := by exact_mod_cast hhad
    have : (detMin : ℤ) > (d0 : ℤ) * d1 * d2 := by exact_mod_cast hdet_big
    omega
  simp only [hdet_big, ↓reduceIte] at hs
  set jwFn : ℕ → ℕ := fun w => ((List.ofFn fun k : Fin r => l1Weight (h k)).filter (· ≤ w)).length
  set wEvalMax : ℕ :=
    if jwFn 11 == 3 && 11 ≤ nOdd then 11
    else if jwFn 9 == 3 && 9 ≤ nOdd then 9
    else if jwFn 7 == 3 && 7 ≤ nOdd then 7
    else if jwFn 5 == 3 && 5 ≤ nOdd then 5
    else if jwFn 3 == 3 then 3
    else 0
  have hwf : (if wEvalMax = 0 then false else
      allNatRange 0 (bndOf d0 d1 + 1) fun g01 =>
        allNatRange 0 (bndOf d0 d2 + 1) fun g02 =>
          allIntRange (if g01 = 0 then 0 else -(bndOf d1 d2 : ℤ))
            (if g01 = 0 then bndOf d1 d2 + 1 else 2 * bndOf d1 d2 + 1) fun g12 =>
            checkMat3 nOdd dNum dDen d0 d1 d2 detMin wEvalMax jwFn
              (if useBaseA then specConeKBoundSkip 3 a T (List.ofFn fun k : Fin r => l1Weight (h k))
                else cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k))) (g01 : ℤ) (g02 : ℤ) g12) = true := by
    simpa only [jwFn, wEvalMax, beq_iff_eq] using hs
  by_cases hw0 : wEvalMax = 0
  · simp [hw0] at hwf
  simp only [hw0, ↓reduceIte] at hwf
  have hs := hwf
  -- Sign-normalize `h3` via `exists_norm_signs_fin3`!
  obtain ⟨sg, hsg, hg01, hg02, hg12_0⟩ := exists_norm_signs_fin3 h3
  let h' : Fin 3 → Fin a → ℤ := signPermBasis h3 sg (Equiv.refl _)
  obtain ⟨hh'_O, hh'_wt, hh'_li, hh'_det, _, _⟩ :=
    signPermBasis_props hh3_O hh3_li sg hsg (Equiv.refl _) (fun _ => rfl)
  have hh'_wt3 : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 :=
    ⟨(hh'_wt 0).trans hh3_wt.1, (hh'_wt 1).trans hh3_wt.2.1, (hh'_wt 2).trans hh3_wt.2.2⟩
  have hg_eq : ∀ i j : Fin 3, dotZ (h' i) (h' j) = sg i * sg j * dotZ (h3 i) (h3 j) := fun i j => by
    unfold dotZ h' signPermBasis; dsimp only [Equiv.refl_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  set g01 := dotZ (h' 0) (h' 1); set g02 := dotZ (h' 0) (h' 2); set g12 := dotZ (h' 1) (h' 2)
  have hg01_nn : 0 ≤ g01 := hg01
  have hg02_nn : 0 ≤ g02 := hg02
  have hg12_nn : g01 = 0 → 0 ≤ g12 := hg12_0
  have hbnd : ∀ i j : Fin 3, i ≠ j → (dotZ (h' i) (h' j)).natAbs ≤ bndOf (l1Weight (h' i)) (l1Weight (h' j)) := fun i j hij => by
    have hb := offdiag_dotZ_bound hv_pos hv_inj
      (Finset.mem_filter.mp (hh'_O i)).1 (Finset.mem_filter.mp (hh'_O i)).2
      (Finset.mem_filter.mp (hh'_O j)).1 (Finset.mem_filter.mp (hh'_O j)).2 (fun heq => by
      have hcomb : ∑ k : Fin 3, ((if k = i then (1 : ℚ) else 0) + if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        have hht : h' i t + h' j t = 0 := congrFun heq t
        exact_mod_cast hht
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i
      simp [hij] at hi0) (fun heq => by
      have hcomb : ∑ k : Fin 3, ((if k = i then (1 : ℚ) else 0) - if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        have hht : h' i t - h' j t = 0 := congrFun heq t
        exact_mod_cast hht
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i
      simp [hij] at hi0)
    unfold bndOf; omega
  have hb01 : g01.natAbs ≤ bndOf d0 d1 := by simpa [g01, hh'_wt3.1, hh'_wt3.2.1] using hbnd 0 1 (by decide)
  have hb02 : g02.natAbs ≤ bndOf d0 d2 := by simpa [g02, hh'_wt3.1, hh'_wt3.2.2] using hbnd 0 2 (by decide)
  have hb12 : g12.natAbs ≤ bndOf d1 d2 := by simpa [g12, hh'_wt3.2.1, hh'_wt3.2.2] using hbnd 1 2 (by decide)
  have h1 := allNatRange_spec hs g01.toNat (Nat.zero_le _) (by omega)
  have h2 := allNatRange_spec h1 g02.toNat (Nat.zero_le _) (by omega)
  have h3_chk : checkMat3 nOdd dNum dDen d0 d1 d2 detMin wEvalMax jwFn
      (if useBaseA then specConeKBoundSkip 3 a T (List.ofFn fun k : Fin r => l1Weight (h k))
        else cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k))) g01 g02 g12 = true := by
    have hg01_eq : (g01.toNat : ℤ) = g01 := Int.toNat_of_nonneg hg01_nn
    have hg02_eq : (g02.toNat : ℤ) = g02 := Int.toNat_of_nonneg hg02_nn
    have h12_spec := allIntRange_spec h2 g12
      (by by_cases h0 : g01.toNat = 0
          · simp only [h0, ↓reduceIte]; exact hg12_nn (by omega)
          · simp only [h0, ↓reduceIte]; omega)
      (by by_cases h0 : g01.toNat = 0 <;> simp only [h0, ↓reduceIte] <;> omega)
    rw [hg01_eq, hg02_eq] at h12_spec
    exact h12_spec
  -- Universal support dedup + `checkMat3_sound`
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniqV, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have hK_h' : ∀ i : Fin 3, ∃ y ∈ K, supp y = supp (h' i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := Finset.mem_image.mp (hO_supp (h' i) (hh'_O i)); exact ⟨y, hyK, hys⟩
  have ⟨hnOdd_odd, hnOdd_ge3, hO_le⟩ := nOdd_props (v := v) (by omega : 3 ≤ a)
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y := fun x hx y hy hsp => by
    apply hK_uniqV x hx y hy
    funext t
    have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1 t
    have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1 t
    have ht : x t ≠ 0 ↔ y t ≠ 0 := by
      have := Finset.ext_iff.mp hsp t; simpa [supp] using this
    unfold suppVec
    rcases hxt with h'|h'|h' <;> rcases hyt with h''|h''|h'' <;> simp_all
  have hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤
      (if useBaseA then specConeKBoundSkip 3 a T (List.ofFn fun k : Fin r => l1Weight (h k))
        else cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k))) w := fun w _ hw3 _ => by
    cases useBaseA
    · simpa using card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
    · simpa using hcap_sc 3 K w hw3 hK_sub hK_uniqV
  have hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0 := fun w hj0 => by
    have hcu := card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
    have h0 : cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w = 0 := by
      unfold cumKBound; change (if jwFn w == 0 then 0 else _) = 0; simp [hj0]
    omega
  have hspan_jw3 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 3 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec3, x = linComb3 h' c ∧ (jwFn w < 3 → c.2.2 = 0) ∧ (jwFn w < 2 → c.2.1 = 0) := by
    intro w hj1 hj3 _ x hxK hxw
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ x (hK_sub hxK)
    -- Every `k ≥ jwFn w` has `w < l1Weight (h k)` (since `hh_mono` and `jwFn w = #{k | l1Weight (h k) ≤ w}`)
    have hk_gt : ∀ k : Fin r, jwFn w ≤ k.1 → w < l1Weight (h k) := fun k hk => by
      by_contra hle; push Not at hle
      have hcnt : k.1 + 1 ≤ jwFn w := by
        dsimp only [jwFn]
        have hsub : (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) ⊆
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w) := fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, le_trans (hh_mono j k (Fin.mk_le_mk.mpr hj.2)) hle⟩
        have hlen_f : ((List.ofFn fun j : Fin r => l1Weight (h j)).filter (· ≤ w)).length =
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := by
          rw [← List.countP_eq_length_filter, List.countP_ofFn]
          rw [Finset.card_filter]; simp [decide_eq_true_eq]
        rw [hlen_f]
        calc k.1 + 1 = (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1).card := by
              rw [show (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) = Finset.Iic k from Finset.ext fun j => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def], Fin.card_Iic]
          _ ≤ (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := Finset.card_le_card hsub
      omega
    have hcr_zero : ∀ k : Fin r, jwFn w ≤ k.1 → cr k = 0 := fun k hk => hcr0 k (by have := hk_gt k hk; omega)
    let c : Vec3 := (sg 0 * cr ⟨0, by omega⟩, sg 1 * cr ⟨1, by omega⟩, sg 2 * cr ⟨2, by omega⟩)
    refine ⟨c, ?_, fun hlt3 => by have h2 := hcr_zero ⟨2, by omega⟩ (show jwFn w ≤ 2 by omega); simp [c, h2],
      fun hlt2 => by have h1 := hcr_zero ⟨1, by omega⟩ (show jwFn w ≤ 1 by omega); simp [c, h1]⟩
    rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 3)]
    have htail0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 3), cr k • h k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hcr_zero k (by have := (Finset.mem_filter.mp hk).2; omega), zero_smul]
    rw [htail0, add_zero]
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 3), cr k • h k =
        ∑ i : Fin 3, cr ⟨i.1, by omega⟩ • h3 i :=
      Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 3))
        (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    ext t; simp only [linComb3, vec3ToFn, h', signPermBasis, Equiv.refl_apply, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : ∀ i : Fin 3, sg i * sg i = 1 := fun i => by rcases hsg i with h'|h' <;> simp [h']
    have s0 := hsq 0; have s1 := hsq 1; have s2 := hsq 2
    linear_combination -(cr ⟨0, by omega⟩ * h3 0 t * s0) - cr ⟨1, by omega⟩ * h3 1 t * s1 - cr ⟨2, by omega⟩ * h3 2 t * s2
  have hgreedy3 : ∀ c : Vec3, linComb3 h' c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb3 h' c) = 3 → (c.2.2 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3 := by
    intro c hcO hwt3
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ (linComb3 h' c) hcO
    have hcomb : ∑ k : Fin r, ((cr k : ℚ) - if hk : k.1 < 3 then (vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ : ℚ) else 0) • vecQ (h k) = 0 := by
      funext t; have ht := congrFun hcr t
      have hlc : linComb3 h' c t = ∑ k : Fin r, (if hk : k.1 < 3 then vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ else 0) * h k t := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 3)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 3),
            (if hk : k.1 < 3 then vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ else 0) * h k t = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        have hbij2 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 3),
            (if hk : k.1 < 3 then vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ else 0) * h k t =
            ∑ i : Fin 3, (vec3ToFn c i * sg i) * h3 i t :=
          Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 3))
            (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2, h3])
        rw [hbij2]
        simp [linComb3, h', signPermBasis, Fin.sum_univ_three, mul_assoc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
      have htQ : (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) =
          ∑ k : Fin r, (if hk : k.1 < 3 then (vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ : ℚ) else 0) * (h k t : ℚ) := by
        have h1 : (∑ k : Fin r, cr k * h k t) = ∑ k : Fin r, (if hk : k.1 < 3 then vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ else 0) * h k t :=
          ht.symm.trans hlc
        have h2 : ((∑ k : Fin r, cr k * h k t : ℤ) : ℚ) =
            ((∑ k : Fin r, (if hk : k.1 < 3 then vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ else 0) * h k t : ℤ) : ℚ) := by
          exact_mod_cast h1
        push_cast at h2
        convert h2 using 2 with k
        split_ifs <;> push_cast <;> rfl
      calc ∑ k : Fin r, ((cr k : ℚ) - if hk : k.1 < 3 then (vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ : ℚ) else 0) * (h k t : ℚ)
          = (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) -
            (∑ k : Fin r, (if hk : k.1 < 3 then (vec3ToFn c ⟨k.1, hk⟩ * sg ⟨k.1, hk⟩ : ℚ) else 0) * (h k t : ℚ)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := sub_eq_zero.mpr htQ
    have hceq : ∀ i : Fin 3, cr ⟨i.1, by omega⟩ = vec3ToFn c i * sg i := fun i => by
      have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb ⟨i.1, by omega⟩
      simp only [i.2, ↓reduceDIte] at hz
      have hq : (cr ⟨i.1, by omega⟩ : ℚ) = ((vec3ToFn c i * sg i : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective hq
    have hd0_le : d0 ≤ 3 := by
      have hg0 := hh_greedy ⟨0, by omega⟩ (linComb3 h' c) hcO (by
        simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
        intro h0
        have : linComb3 h' c = 0 := funext fun t => Int.cast_eq_zero.mp (congrFun h0 t)
        rw [this, l1Weight_zero] at hwt3; omega)
      have hg0' : l1Weight (h ⟨0, by omega⟩) ≤ 3 := by simpa [hwt3] using hg0
      have : l1Weight (h ⟨0, by omega⟩) = d0 := hh3_wt.1
      omega
    refine ⟨fun hc2 => ?_, fun hc1 => ?_, hd0_le⟩
    · by_contra hgt; push Not at hgt
      have h0 := hcr0 ⟨2, by omega⟩ (by rw [hwt3]; exact hh3_wt.2.2 ▸ hgt)
      have h2 : cr ⟨2, by omega⟩ = vec3ToFn c 2 * sg 2 := hceq 2
      rw [h2] at h0; simp only [vec3ToFn, Matrix.cons_val] at h0
      rcases hsg 2 with h'|h' <;> simp [h'] at h0 <;> exact hc2 h0
    · by_contra hgt; push Not at hgt
      have h0 := hcr0 ⟨1, by omega⟩ (by rw [hwt3]; exact hh3_wt.2.1 ▸ hgt)
      have h1 : cr ⟨1, by omega⟩ = vec3ToFn c 1 * sg 1 := hceq 1
      rw [h1] at h0; simp only [vec3ToFn, Matrix.cons_val_one] at h0
      rcases hsg 1 with h'|h' <;> simp [h'] at h0 <;> exact hc1 h0
  exact checkMat3_sound hnOdd_odd hnOdd_ge3 hdDen hδ hδhi hv_pos hv_inj hriesz hO_le
    hh'_O hh'_li hh'_wt3 ⟨rfl, rfl, rfl⟩ (hh'_det ▸ hdet_ge) (Nat.succ_pos _)
    hK_sub hK_uniq hK_h' hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup
    hcap_base hjw_zero hspan_jw3 hgreedy3 h3_chk

end ExactGram3

end LonelyRunner.RelationCapsSpecConeV5
