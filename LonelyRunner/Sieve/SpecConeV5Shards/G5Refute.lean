module

public import LonelyRunner.Sieve.SpecConeV5Shards.V3Bridge
public import LonelyRunner.Sieve.SpecConeV5Shards.Gram5

@[expose] public section

/-!
# `G_5` Anchor Refutations for the `SpecConeV5` Profile Bridge

A `G5Anchor` records the parameters of one kernel-verified `exactGram5Core` instance.
`g5Dom a T dNum dDen A s` is an `O(1)` check that anchor `A` dominates profile `s` of cell
`(a, T)`: same leading weights `d0..d4`, `s[5] > 7` (so every odd relation of weight `≤ 7` lies in
the span of the first five basis vectors), `detMin · ∏ s[5:] ≤ T + 1` (Fischer), and the
cumulative `K`-count caps `cumKBound a s` dominated by the anchor's `b3, b5, b7, abTail, mkTail`.

`g5Dom_refuted` proves that every dominated profile satisfies the `ProfileRefuted` contract of
`rankR_profile_det_le_of_checkConeV5`, via `exactGram5Core_sound`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3

/-- Parameters of one kernel-verified `exactGram5Core` instance. -/
structure G5Anchor where
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  d4 : ℕ
  detMin : ℕ
  b3 : ℕ
  b5 : ℕ
  b7 : ℕ
  abTail : ℕ
  mkTail : ℕ

/-- Validity of an anchor: its `exactGram5Core` instance evaluates to `true`. -/
def G5Anchor.ok (dNum dDen : ℕ) (A : G5Anchor) : Bool :=
  exactGram5Core dNum dDen A.d0 A.d1 A.d2 A.d3 A.d4 A.detMin A.b3 A.b5 A.b7 A.abTail A.mkTail

/-- `O(1)` domination of profile `s` of cell `(a, T)` by anchor `A`. -/
def g5Dom (a T dNum dDen : ℕ) (A : G5Anchor) (s : List ℕ) : Bool :=
  decide (5 ≤ s.length) &&
  (s.getD 0 0 == A.d0) && (s.getD 1 0 == A.d1) && (s.getD 2 0 == A.d2) &&
  (s.getD 3 0 == A.d3) && (s.getD 4 0 == A.d4) &&
  decide (7 < s.getD 5 99) &&
  decide (7 ≤ a - 1 + a % 2) && decide (a - 1 + a % 2 ≤ 21) &&
  decide (s.prod ≤ 4 * T) &&
  decide (A.detMin * (s.drop 5).prod ≤ T + 1) &&
  decide (cumKBound a s 3 ≤ A.b3) && decide (cumKBound a s 5 ≤ A.b5) && decide (cumKBound a s 7 ≤ A.b7) &&
  decide (abTail21Of (a - 1 + a % 2) dNum dDen (cumKBound a s) ≤ A.abTail) &&
  decide (mkTail21Of (a - 1 + a % 2) (cumKBound a s) ≤ A.mkTail)

/-- Profile `s` is dominated by some anchor in `anchors`. -/
def g5Any (a T dNum dDen : ℕ) (anchors : List G5Anchor) (s : List ℕ) : Bool :=
  anchors.any fun A => g5Dom a T dNum dDen A s

lemma prod_filter_ge_eq_drop {r : ℕ} (f : Fin r → ℕ) (j : ℕ) :
    ∏ k ∈ Finset.univ.filter (fun k : Fin r => j ≤ k.1), f k = ((List.ofFn f).drop j).prod := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    cases j with
    | zero =>
      have hfil : Finset.univ.filter (fun k : Fin (r + 1) => 0 ≤ k.1) = Finset.univ :=
        Finset.filter_true_of_mem fun k _ => Nat.zero_le _
      rw [hfil, List.drop_zero, List.prod_ofFn]
    | succ j =>
      rw [List.ofFn_succ, List.drop_succ_cons, ← ih (fun i => f i.succ) j, Finset.prod_filter,
        Finset.prod_filter, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_le_succ_iff, show ¬ (j + 1 ≤ 0) from by omega,
        ↓reduceIte, one_mul]

lemma ofFn_getD_eq {r : ℕ} (f : Fin r → ℕ) (i d : ℕ) (hi : i < r) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

set_option maxHeartbeats 800000 in
/-- **`G_5` anchor refutation:** every profile dominated by a valid anchor is refuted. -/
theorem g5Dom_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {A : G5Anchor}
    (hA : A.ok dNum dDen = true) {s : List ℕ} (hs : g5Dom a T dNum dDen A s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold g5Dom at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hs5⟩, hn7⟩, hn21⟩, hp4⟩, hdetm⟩, hb3⟩, hb5⟩, hb7⟩,
    hab⟩, hmk⟩ := hs
  refine ⟨hp4, ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT _
  classical
  subst hs_eq
  have hlenr : 5 ≤ r := by simpa using hlen
  let h5 : Fin 5 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh5_O : ∀ i : Fin 5, h5 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh5_li : LinearIndependent ℚ (fun i => vecQ (h5 i)) :=
    hh_li.comp (fun i : Fin 5 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hgw : ∀ (i : ℕ) (hi : i < r) (d : ℕ),
      (List.ofFn fun k : Fin r => l1Weight (h k)).getD i d = l1Weight (h ⟨i, hi⟩) :=
    fun i hi d => ofFn_getD_eq _ i d hi
  have hh5_wt : l1Weight (h5 0) = A.d0 ∧ l1Weight (h5 1) = A.d1 ∧ l1Weight (h5 2) = A.d2 ∧
      l1Weight (h5 3) = A.d3 ∧ l1Weight (h5 4) = A.d4 :=
    ⟨by show l1Weight (h ⟨0, by omega⟩) = A.d0; rw [← h0, hgw 0 (by omega)],
     by show l1Weight (h ⟨1, by omega⟩) = A.d1; rw [← h1, hgw 1 (by omega)],
     by show l1Weight (h ⟨2, by omega⟩) = A.d2; rw [← h2, hgw 2 (by omega)],
     by show l1Weight (h ⟨3, by omega⟩) = A.d3; rw [← h3, hgw 3 (by omega)],
     by show l1Weight (h ⟨4, by omega⟩) = A.d4; rw [← h4, hgw 4 (by omega)]⟩
  -- Fischer: `det G_r ≤ det G_5 · ∏_{k ≥ 5} s_k`, and `det G_r > T`.
  have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (l1Weight (h k) : ℝ) := fun k => by
    rw [normSq_vecR_eq_intNormSq,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1]
  have hfisch := gramMat_det_le_prefix_mul_suffix hlenr (fun k => vecR (h k))
  simp only [hnorm] at hfisch
  have htail : (∏ k ∈ Finset.univ.filter (fun k : Fin r => 5 ≤ k.1), (l1Weight (h k) : ℝ)) =
      ((((List.ofFn fun k : Fin r => l1Weight (h k)).drop 5).prod : ℕ) : ℝ) := by
    rw [← prod_filter_ge_eq_drop (fun k : Fin r => l1Weight (h k)) 5, Nat.cast_prod]
  rw [htail] at hfisch
  have hpre : (gramMat (fun k : Fin 5 => vecR (h ⟨k.1, by omega⟩))).det = ((gramMatZ h5).det : ℝ) :=
    gramMat_det_eq_int_cast h5
  rw [hpre] at hfisch
  set ptail := ((List.ofFn fun k : Fin r => l1Weight (h k)).drop 5).prod with hptail
  have hT_lt : (T : ℤ) < (gramMatZ h5).det * (ptail : ℤ) := by
    have hR : (T : ℝ) < ((gramMatZ h5).det : ℝ) * (ptail : ℝ) := lt_of_lt_of_le hdetT hfisch
    exact_mod_cast hR
  have hdet_ge : (A.detMin : ℤ) ≤ (gramMatZ h5).det := by
    have hdm : (A.detMin : ℤ) * (ptail : ℤ) ≤ (T : ℤ) + 1 := by exact_mod_cast hdetm
    have hpt_pos : (0 : ℤ) < (ptail : ℤ) := by
      by_contra hle
      have h0' : (ptail : ℤ) = 0 := le_antisymm (not_lt.mp hle) (Int.natCast_nonneg _)
      rw [h0', mul_zero] at hT_lt; exact absurd hT_lt (not_lt.mpr (Int.natCast_nonneg _))
    by_contra hlt
    push Not at hlt
    have : (gramMatZ h5).det * (ptail : ℤ) + (ptail : ℤ) ≤ (A.detMin : ℤ) * (ptail : ℤ) := by
      have := mul_le_mul_of_nonneg_right (show (gramMatZ h5).det + 1 ≤ (A.detMin : ℤ) by omega)
        (le_of_lt hpt_pos)
      linarith
    linarith
  -- Integral spans of weight-`≤ 7` odd relations in `h5`:
  have hspan5 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h5 i ∧
        (∀ i : Fin 5, l1Weight x < l1Weight (h5 i) → c i = 0) := by
    intro x hxO hx7
    obtain ⟨c, hcx, hc0⟩ := hcoefZ x hxO
    have hbig : ∀ k : Fin r, 5 ≤ k.1 → c k = 0 := fun k hk => hc0 k (by
      have hm := hh_mono ⟨5, by omega⟩ k (Fin.mk_le_mk.mpr hk)
      have h5w : 7 < l1Weight (h ⟨5, by omega⟩) := by rw [← hgw 5 (by omega) 99]; exact hs5
      omega)
    refine ⟨fun i => c ⟨i.1, by omega⟩, ?_, fun i hi => hc0 _ hi⟩
    rw [hcx, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 5)]
    have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 5), c k • h k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hbig k (by have := (Finset.mem_filter.mp hk).2; omega), zero_smul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 5))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Support-fiber deduplication with exact `(S_K, M_K)` identity:
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniq, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have hK_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h5 i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := Finset.mem_image.mp (hO_supp (h5 i) (hh5_O i)); exact ⟨y, hyK, hys⟩
  have hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ a - 1 + a % 2 :=
    fun x hx => by
      have hx_odd := (Finset.mem_filter.mp hx).2
      have hle_a : l1Weight x ≤ a := by
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1)]
        exact le_trans (Finset.card_le_univ _) (by simp)
      have hne : a % 2 = 0 → l1Weight x ≠ a := fun ha heq => by obtain ⟨m, hm⟩ := hx_odd; omega
      by_cases ha : a % 2 = 0
      · have := hne ha; omega
      · omega
  have hnOdd_odd : Odd (a - 1 + a % 2) := ⟨(a - 1 + a % 2) / 2, by omega⟩
  have hcap : ∀ w, Odd w → 3 ≤ w → w ≤ a - 1 + a % 2 →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w :=
    fun w _ _ _ => card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq w
  have hsound := exactGram5Core_sound hnOdd_odd hn7 hn21 hdDen hδ hδhi hv_pos hv_inj hO_le hh5_O hh5_li hh5_wt
    hdet_ge hK_sub hK_uniq hK_h hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup hspan5 hcap
    (le_trans (hcap 3 ⟨1, rfl⟩ le_rfl (by omega)) hb3)
    (le_trans (hcap 5 ⟨2, rfl⟩ (by omega) (by omega)) hb5)
    (le_trans (hcap 7 ⟨3, rfl⟩ (by omega) hn7) hb7) hab hmk hA
  linarith

/-- Refutation for `g5Any`: some anchor dominates the profile. -/
theorem g5Any_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {anchors : List G5Anchor}
    (hA : ∀ A ∈ anchors, A.ok dNum dDen = true) {s : List ℕ} (hs : g5Any a T dNum dDen anchors s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  obtain ⟨A, hAmem, hdom⟩ := List.any_eq_true.mp hs
  exact g5Dom_refuted hdDen (hA A hAmem) hdom

end LonelyRunner.RelationCapsSpecConeV5
