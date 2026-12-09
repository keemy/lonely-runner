module

public import FastGenum
public import LonelyRunner.Sieve.FastGenumCore
public import LonelyRunner.Sieve.GenumCaps

@[expose] public section

/-!
# Soundness of `FastGenum` §2–§3: Simultaneous Canonicalization & Exact Integer Bareiss Gram-Schmidt

This module proves:
- **§2 (`exists_canonical_basis_for_dfs`, `liftBasisBack`):** Every greedy odd-ternary basis
  `h : Fin r → Fin n → ℤ` with support size `a` (`1 ≤ r ≤ 7`, `r < a ≤ 20`) admits a signed
  coordinate embedding `(S, sg)` and canonicalized `BitRow` basis `brows : Fin r → BitRow`
  simultaneously satisfying row-0 canonical form, row-1 canonical form, first-nonzero `+1` on
  `[0, u_t)`, indistinguishable-block descending order (`blocksOk`), AND strict descending
  lexicographic order within every equal-weight zero-new-coordinate run starting at `t ≥ 2`
  (covering both `searchRec`'s `enforceLex` and `searchEqTail`), while preserving greediness,
  Riesz mass, Gram determinant, and lifting back any integral basis `bS` of `span_ℝ H` to `Fin n`.
- **§3 (`computeR_spec`, `pushOrthRow_spec`, `bareiss_step_rVal`, `gramMat_det_mul_pow_le_prod_rVal`,
  `insertTopK_spec`, `prodTopNat_spec`, `powNat_eq`):** Exact integer Bareiss Gram-Schmidt
  correctness (zero `Int64` wraparound via `GRAM_LIM = 50_000_000`) and Hadamard/Fischer suffix
  product bounds used throughout `searchRec` and `searchEqTail`.

All theorems in this module use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.FastGenumSound

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.FastGenum LonelyRunner.FastGenumCore LonelyRunner.FastGenumSOS LonelyRunner.WeightedRounding

/-! ## §2A. Lexicographic Order on `Fin a → ℤ` & Permutation Helpers -/

/-- Strict lexicographic order on `Fin a → ℤ` comparing smallest index `c` first.
Matches `BitRow.gt` (`r1.gt r2 = true ↔ vecLexLt a (r2.vecFin a) (r1.vecFin a)`). -/
def vecLexLt (a : ℕ) (x y : Fin a → ℤ) : Prop :=
  ∃ c : Fin a, (∀ j : Fin a, j.1 < c.1 → x j = y j) ∧ x c < y c

lemma vecLexLt_irrefl {a : ℕ} (x : Fin a → ℤ) : ¬ vecLexLt a x x := by
  rintro ⟨c, _, hlt⟩; exact lt_irrefl _ hlt

lemma vecLexLt_asymm {a : ℕ} {x y : Fin a → ℤ} (h : vecLexLt a x y) : ¬ vecLexLt a y x := by
  rcases h with ⟨c1, ha1, h1⟩
  rintro ⟨c2, ha2, h2⟩
  rcases lt_trichotomy c1.1 c2.1 with hlt | heq | hgt
  · have := ha2 c1 hlt; omega
  · have : c1 = c2 := Fin.ext heq; subst this; omega
  · have := ha1 c2 hgt; omega

lemma vecLexLt_trans {a : ℕ} {x y z : Fin a → ℤ}
    (h1 : vecLexLt a x y) (h2 : vecLexLt a y z) : vecLexLt a x z := by
  rcases h1 with ⟨c1, ha1, hlt1⟩
  rcases h2 with ⟨c2, ha2, hlt2⟩
  rcases lt_trichotomy c1.1 c2.1 with hlt | heq | hgt
  · refine ⟨c1, fun j hj => (ha1 j hj).trans (ha2 j (by omega)), ?_⟩
    rw [← ha2 c1 hlt]; exact hlt1
  · have : c1 = c2 := Fin.ext heq; subst this
    exact ⟨c1, fun j hj => (ha1 j hj).trans (ha2 j hj), lt_trans hlt1 hlt2⟩
  · refine ⟨c2, fun j hj => (ha1 j (by omega)).trans (ha2 j hj), ?_⟩
    rw [ha1 c2 hgt]; exact hlt2

lemma vecLexLt_total {a : ℕ} {x y : Fin a → ℤ} (hne : x ≠ y) :
    vecLexLt a x y ∨ vecLexLt a y x := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < a, x ⟨i, hi⟩ ≠ y ⟨i, hi⟩ := by
    by_contra hall; push Not at hall
    apply hne; funext c; exact hall c.1 c.2
  let i0 := Nat.find hex
  obtain ⟨hi0, hne0⟩ := Nat.find_spec hex
  have hagree : ∀ j : Fin a, j.1 < i0 → x j = y j := fun j hj => by
    by_contra hne_j
    exact Nat.find_min hex hj ⟨j.2, hne_j⟩
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact Or.inl ⟨⟨i0, hi0⟩, hagree, hlt⟩
  · exact Or.inr ⟨⟨i0, hi0⟩, fun j hj => (hagree j hj).symm, hgt⟩

lemma vecLexLt_iff_bitRow_gt {a : ℕ} {r1 r2 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2) :
    r1.gt r2 = true ↔ vecLexLt a (r2.vecFin a) (r1.vecFin a) := by
  rw [BitRow.gt_iff h1 h2]
  constructor
  · rintro ⟨c, hca, hag, hlt⟩
    exact ⟨⟨c, hca⟩, fun j hj => (hag j.1 hj).symm, hlt⟩
  · rintro ⟨c, hag, hlt⟩
    exact ⟨c.1, c.2, fun j hj => (hag ⟨j, by omega⟩ hj).symm, hlt⟩

/-- Any nonempty finite family of vectors in `Fin a → ℤ` attains a lexicographic maximum. -/
lemma exists_vecLex_max {a : ℕ} {α : Type*} [Fintype α] [Nonempty α] (f : α → Fin a → ℤ) :
    ∃ x0 : α, ∀ x : α, ¬ vecLexLt a (f x0) (f x) := by
  classical
  have hlist : ∀ (l : List α), l ≠ [] → ∃ x0 ∈ l, ∀ x ∈ l, ¬ vecLexLt a (f x0) (f x) := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons hd tl ih =>
      intro _
      cases tl with
      | nil => exact ⟨hd, List.mem_cons_self .., fun x hx => by
          rw [List.mem_singleton.mp hx]; exact vecLexLt_irrefl _⟩
      | cons hd2 tl2 =>
        obtain ⟨x0, hx0_mem, hx0_max⟩ := ih (List.cons_ne_nil hd2 tl2)
        by_cases hlt : vecLexLt a (f x0) (f hd)
        · refine ⟨hd, List.mem_cons_self .., fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact vecLexLt_irrefl _
          · intro hhd_lt
            exact hx0_max x hx_tl (vecLexLt_trans hlt hhd_lt)
        · refine ⟨x0, List.mem_cons_of_mem _ hx0_mem, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact hlt
          · exact hx0_max x hx_tl
  obtain ⟨x0, _, hmax⟩ := hlist (Finset.univ.toList) (by
    intro heq
    have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
    rcases hne with ⟨y, hy⟩
    have : y ∈ (Finset.univ : Finset α).toList := Finset.mem_toList.mpr hy
    rw [heq] at this; simp at this)
  exact ⟨x0, fun x => hmax x (Finset.mem_toList.mpr (Finset.mem_univ x))⟩

/-- Given a predicate `P` on `Fin a` and a sub-interval `[lo, hi)` (`lo ≤ hi ≤ a`), there exists a
permutation `π : Equiv.Perm (Fin a)` fixing everything outside `[lo, hi)` such that `π` maps
`[lo, lo + k)` onto `{c ∈ [lo, hi) | P c}`, where `k = |{c ∈ [lo, hi) | P c}|`. -/
lemma exists_perm_interval_partition {a lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ a)
    (P : Fin a → Prop) [DecidablePred P] :
    let T := Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi ∧ P c
    ∃ π : Equiv.Perm (Fin a),
      (∀ c : Fin a, c.1 < lo ∨ hi ≤ c.1 → π c = c) ∧
      (∀ c : Fin a, lo ≤ c.1 → c.1 < lo + T.card → P (π c)) ∧
      (∀ c : Fin a, lo + T.card ≤ c.1 → c.1 < hi → ¬ P (π c)) ∧
      (∀ c : Fin a, lo ≤ c.1 → c.1 < hi → lo ≤ (π c).1 ∧ (π c).1 < hi) := by
  classical
  intro T
  let U := Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi ∧ ¬ P c
  have hdisj : Disjoint T U := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2.2 h1.2.2
  have hunion : T ∪ U = Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi := by
    ext c; simp only [T, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hcard_int : (Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi).card = hi - lo := by
    have hc : (Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi).card =
        (Finset.univ : Finset (Fin (hi - lo))).card := by
      refine Finset.card_bij
        (fun c hc => ⟨c.1 - lo, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun c1 hc1 c2 hc2 heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
          have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨lo + i.1, by omega⟩, by simp; omega, Fin.ext (by dsimp only; omega)⟩)
    simpa using hc
  have hcard_sum : T.card + U.card = hi - lo := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_int]
  let eT := T.orderEmbOfFin rfl
  let eU := U.orderEmbOfFin rfl
  let f : Fin a → Fin a := fun c =>
    if h1 : lo ≤ c.1 ∧ c.1 < lo + T.card then eT ⟨c.1 - lo, by omega⟩
    else if h2 : lo + T.card ≤ c.1 ∧ c.1 < hi then eU ⟨c.1 - (lo + T.card), by omega⟩
    else c
  have hf_memT : ∀ c : Fin a, (h1 : lo ≤ c.1 ∧ c.1 < lo + T.card) → f c ∈ T := fun c h1 => by
    dsimp only [f]; simp only [h1]; exact Finset.orderEmbOfFin_mem T rfl _
  have hf_memU : ∀ c : Fin a, (h2 : lo + T.card ≤ c.1 ∧ c.1 < hi) → f c ∈ U := fun c h2 => by
    dsimp only [f]
    have hnot1 : ¬(lo ≤ c.1 ∧ c.1 < lo + T.card) := by omega
    simp only [hnot1, h2, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem U rfl _
  have hf_out : ∀ c : Fin a, c.1 < lo ∨ hi ≤ c.1 → f c = c := fun c hc => by
    dsimp only [f]
    have h1 : ¬(lo ≤ c.1 ∧ c.1 < lo + T.card) := by omega
    have h2 : ¬(lo + T.card ≤ c.1 ∧ c.1 < hi) := by omega
    simp [h1, h2]
  have hf_inj : Function.Injective f := by
    intro c1 c2 heq
    by_cases h11 : lo ≤ c1.1 ∧ c1.1 < lo + T.card
    · by_cases h21 : lo ≤ c2.1 ∧ c2.1 < lo + T.card
      · dsimp only [f] at heq; simp only [h11, h21] at heq
        have hidx := congrArg Fin.val (eT.injective heq); dsimp only at hidx
        exact Fin.ext (by omega)
      · exfalso
        have hm1 : f c1 ∈ T := hf_memT c1 h11
        by_cases h22 : lo + T.card ≤ c2.1 ∧ c2.1 < hi
        · exact Finset.disjoint_left.mp hdisj hm1 (heq ▸ hf_memU c2 h22)
        · have hout := hf_out c2 (by omega)
          rw [heq, hout] at hm1
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm1; omega
    · by_cases h12 : lo + T.card ≤ c1.1 ∧ c1.1 < hi
      · by_cases h21 : lo ≤ c2.1 ∧ c2.1 < lo + T.card
        · exfalso; exact Finset.disjoint_left.mp hdisj (heq ▸ hf_memT c2 h21) (hf_memU c1 h12)
        · by_cases h22 : lo + T.card ≤ c2.1 ∧ c2.1 < hi
          · dsimp only [f] at heq; simp only [h11, h12, h21, h22, ↓reduceDIte] at heq
            have hidx := congrArg Fin.val (eU.injective heq); dsimp only at hidx
            exact Fin.ext (by omega)
          · exfalso
            have hm1 : f c1 ∈ U := hf_memU c1 h12
            rw [heq, hf_out c2 (by omega)] at hm1
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm1; omega
      · have ho1 := hf_out c1 (by omega)
        by_cases h21 : lo ≤ c2.1 ∧ c2.1 < lo + T.card
        · exfalso
          have hm2 : f c2 ∈ T := hf_memT c2 h21
          rw [← heq, ho1] at hm2
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm2; omega
        · by_cases h22 : lo + T.card ≤ c2.1 ∧ c2.1 < hi
          · exfalso
            have hm2 : f c2 ∈ U := hf_memU c2 h22
            rw [← heq, ho1] at hm2
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm2; omega
          · rw [ho1, hf_out c2 (by omega)] at heq; exact heq
  let π : Equiv.Perm (Fin a) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, hf_out, ?_, ?_, ?_⟩
  · intro c h1 h2
    have hm := hf_memT c ⟨h1, h2⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm.2.2
  · intro c h1 h2
    have hm := hf_memU c ⟨h1, h2⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm.2.2
  · intro c h1 h2
    by_cases hlt : c.1 < lo + T.card
    · have hm := hf_memT c ⟨h1, hlt⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨hm.1, hm.2.1⟩
    · have hm := hf_memU c ⟨by omega, h2⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨hm.1, hm.2.1⟩

/-- Helper: `l1Weight` is invariant under coordinate permutation and sign flips. -/
lemma l1Weight_signed_perm {a : ℕ} (π : Equiv.Perm (Fin a)) (sg : Fin a → ℤ)
    (hsg : ∀ c, sg c = 1 ∨ sg c = -1) (x : Fin a → ℤ) :
    l1Weight (fun c => sg c * x (π c)) = l1Weight x := by
  unfold l1Weight
  have h1 : ∀ c : Fin a, (sg c * x (π c)).natAbs = (x (π c)).natAbs := fun c => by
    rcases hsg c with h | h <;> simp [h]
  simp_rw [h1]
  exact Equiv.sum_comp π (fun c => (x c).natAbs)

lemma l1Weight_neg_vec {a : ℕ} (x : Fin a → ℤ) : l1Weight (fun c => -x c) = l1Weight x := by
  unfold l1Weight; simp

lemma l1Weight_smul_sign {a : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (x : Fin a → ℤ) :
    l1Weight (fun c => s * x c) = l1Weight x := by
  rcases hs with rfl | rfl <;> simp [l1Weight]

/-- Coordinate permutation `π` preserves `ternaryRels`, `Odd`, `LinearIndependent`, `span`, greediness,
and the Riesz sum `O - E`! -/
lemma ternaryRels_comp_perm {a : ℕ} (v : Fin a → ℕ) (π : Equiv.Perm (Fin a)) (x : Fin a → ℤ) :
    (fun c => x (π c)) ∈ ternaryRels (fun c => v (π c)) ↔ x ∈ ternaryRels v := by
  simp only [mem_ternaryRels]
  constructor
  · rintro ⟨hbox, hdot⟩
    refine ⟨fun c => by simpa using hbox (π.symm c), ?_⟩
    have := Equiv.sum_comp π (fun c => x c * (v c : ℤ))
    rwa [this] at hdot
  · rintro ⟨hbox, hdot⟩
    refine ⟨fun c => hbox (π c), ?_⟩
    rw [Equiv.sum_comp π (fun c => x c * (v c : ℤ))]; exact hdot

lemma riesz_sum_comp_perm {a : ℕ} (δ : ℝ) (v : Fin a → ℕ) (π : Equiv.Perm (Fin a)) :
    ((∑ x ∈ (ternaryRels (fun c => v (π c))).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
     (∑ x ∈ (ternaryRels (fun c => v (π c))).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) =
    ((∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
     (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) := by
  have hwt : ∀ x : Fin a → ℤ, l1Weight (fun c => x (π c)) = l1Weight x := fun x => by
    simpa using l1Weight_signed_perm π (fun _ => 1) (fun _ => Or.inl rfl) x
  have hO : (∑ x ∈ (ternaryRels (fun c => v (π c))).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
    symm
    refine Finset.sum_bij (fun x _ => fun c => x (π c))
      (fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨(ternaryRels_comp_perm v π x).mpr hx.1, by rw [hwt x]; exact hx.2⟩)
      (fun x1 _ x2 _ heq => by
        funext c; have := congrFun heq (π.symm c); simpa using this)
      (fun y hy => by
        refine ⟨fun c => y (π.symm c), ?_, by funext c; simp⟩
        simp only [Finset.mem_filter] at hy ⊢
        have hrel : (fun c => y (π.symm c)) ∈ ternaryRels v := by
          rw [← ternaryRels_comp_perm v π]; simpa using hy.1
        have hw : l1Weight (fun c => y (π.symm c)) = l1Weight y := by
          simpa using (hwt (fun c => y (π.symm c))).symm
        exact ⟨hrel, by rw [hw]; exact hy.2⟩)
      (fun x _ => by rw [hwt x])
  have hE : (∑ x ∈ (ternaryRels (fun c => v (π c))).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
    symm
    refine Finset.sum_bij (fun x _ => fun c => x (π c))
      (fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        refine ⟨(ternaryRels_comp_perm v π x).mpr hx.1, ?_, by rw [hwt x]; exact hx.2.2⟩
        intro h0; apply hx.2.1; funext c; have := congrFun h0 (π.symm c); simpa using this)
      (fun x1 _ x2 _ heq => by
        funext c; have := congrFun heq (π.symm c); simpa using this)
      (fun y hy => by
        refine ⟨fun c => y (π.symm c), ?_, by funext c; simp⟩
        simp only [Finset.mem_filter] at hy ⊢
        have hrel : (fun c => y (π.symm c)) ∈ ternaryRels v := by
          rw [← ternaryRels_comp_perm v π]; simpa using hy.1
        have hw : l1Weight (fun c => y (π.symm c)) = l1Weight y := by
          simpa using (hwt (fun c => y (π.symm c))).symm
        refine ⟨hrel, ?_, by rw [hw]; exact hy.2.2⟩
        intro h0; apply hy.2.1; funext c; have := congrFun h0 (π c); simpa using this)
      (fun x _ => by rw [hwt x])
  rw [hO, hE]

/-! ## §2B. Simultaneous Canonicalization for DFS (`exists_canonical_basis_for_dfs`) -/

/-- Complete canonicalized DFS basis package for a greedy odd-ternary basis `(v, h)` in cell `(r, a)`. -/
structure CanonicalDFSBasis {n r a : ℕ} (v : Fin n → ℕ) (h : Fin r → Fin n → ℤ) where
  S : Fin a ↪ Fin n
  sg : Fin a → ℤ
  hsg : ∀ c : Fin a, sg c = 1 ∨ sg c = -1
  brows : Fin r → BitRow
  uSeq : Fin (r + 1) → ℕ
  kNews : Fin r → ℕ
  hvalid : ∀ k : Fin r, ValidBitRow a (brows k) ∧ (brows k).wt.toNat = l1Weight (h k)
  hwt_ge3 : ∀ k : Fin r, 3 ≤ l1Weight (h k) ∧ l1Weight (h k) ≤ a ∧ Odd (l1Weight (h k))
  hmono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2)
  hliQ : LinearIndependent ℚ (fun k : Fin r => vecQ ((brows k).vecFin a))
  hliR : LinearIndependent ℝ (fun k : Fin r => vecR ((brows k).vecFin a))
  horth : ∀ k : Fin r, ∑ c : Fin a, (brows k).vec c.1 * (sg c * (v (S c) : ℤ)) = 0
  hspan_orig : ∀ k : Fin r,
    vecQ (fun j : Fin n => if hj : j ∈ Set.range S then sg (Classical.choose hj) * (brows k).vec (Classical.choose hj).1 else 0)
      ∈ Submodule.span ℚ (Set.range fun m : Fin r => vecQ (h m))
  hodd_transfer : ∀ z ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
    (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
    (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range fun k : Fin r => vecQ ((brows k).vecFin a))
  hgreedy_unsign :
    let vS : Fin a → ℕ := fun c => v (S c)
    let hU : Fin r → Fin a → ℤ := fun k c => sg c * (brows k).vec c.1
    (∀ k : Fin r, hU k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z))) ∧
    LinearIndependent ℚ (fun k : Fin r => vecQ (hU k)) ∧
    (∀ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (hU k))) ∧
    (∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (hU ⟨k.1, by omega⟩)) →
      l1Weight (hU j) ≤ l1Weight x)
  hriesz_vS :
    let vS : Fin a → ℕ := fun c => v (S c)
    rieszDelta n <
      (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)
  hu0 : uSeq ⟨0, Nat.zero_lt_succ r⟩ = 0
  hur : uSeq ⟨r, Nat.lt_succ_self r⟩ = a
  hu_step : ∀ k : Fin r, uSeq ⟨k.1 + 1, by omega⟩ = uSeq ⟨k.1, by omega⟩ + kNews k
  hk_le : ∀ k : Fin r, kNews k ≤ l1Weight (h k) ∧ uSeq ⟨k.1, by omega⟩ + kNews k ≤ a
  hrow_new : ∀ k : Fin r, ∀ c, uSeq ⟨k.1, by omega⟩ ≤ c → c < uSeq ⟨k.1 + 1, by omega⟩ → (brows k).vec c = 1
  hrow_hi : ∀ k : Fin r, ∀ c, uSeq ⟨k.1 + 1, by omega⟩ ≤ c → (brows k).vec c = 0
  hrow0 : ∀ (hr : 0 < r),
    uSeq ⟨1, by omega⟩ = l1Weight (h ⟨0, hr⟩) ∧
    brows ⟨0, hr⟩ = { pos := ((1 : UInt32) <<< UInt32.ofNat (l1Weight (h ⟨0, hr⟩))) - 1,
                      neg := 0, wt := UInt32.ofNat (l1Weight (h ⟨0, hr⟩)) }
  hrow1 : ∀ (hr1 : 1 < r),
    ∃ p m, p + m = l1Weight (h ⟨1, hr1⟩) - kNews ⟨1, hr1⟩ ∧ m ≤ p ∧ p + m ≤ uSeq ⟨1, by omega⟩ ∧
      (∀ c < p, (brows ⟨1, hr1⟩).vec c = 1) ∧
      (∀ c, p ≤ c → c < p + m → (brows ⟨1, hr1⟩).vec c = -1) ∧
      (∀ c, p + m ≤ c → c < uSeq ⟨1, by omega⟩ → (brows ⟨1, hr1⟩).vec c = 0)
  hrow_firstNz : ∀ k : Fin r, 2 ≤ k.1 → l1Weight (h k) - kNews k > 0 →
    ∃ c < uSeq ⟨k.1, by omega⟩, (∀ j < c, (brows k).vec j = 0) ∧ (brows k).vec c = 1
  hrow_blocks : ∀ k : Fin r, 2 ≤ k.1 → ∀ c1 c2, c1 < c2 → c2 < uSeq ⟨k.1, by omega⟩ →
    (∀ j : Fin r, j.1 < k.1 → (brows j).vec c1 = (brows j).vec c2) →
    (brows k).vec c2 ≤ (brows k).vec c1
  hrow_lex : ∀ k1 k2 : Fin r, 2 ≤ k1.1 → k1.1 < k2.1 →
    (∀ j : Fin r, k1.1 ≤ j.1 → j.1 ≤ k2.1 → l1Weight (h j) = l1Weight (h k1) ∧ kNews j = 0) →
    (brows k1).gt (brows k2) = true

/-- Lift any integral basis `bS : Fin r → Fin a → ℤ` of `span_ℝ (vecR ∘ brows)` back to `Fin n` via
`(C.S, C.sg)`, preserving `LinearIndependent ℝ`, orthogonality to `v`, `span_ℝ = span_ℝ h`,
and exact Gram determinant `(gramMat (vecR ∘ b)).det = (gramMat (vecR ∘ bS)).det`. -/
theorem CanonicalDFSBasis.liftBasisBack {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h)
    {bS : Fin r → Fin a → ℤ}
    (hb_li : LinearIndependent ℝ (fun k : Fin r => vecR (bS k)))
    (hb_span : Submodule.span ℝ (Set.range fun k : Fin r => vecR (bS k)) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR ((C.brows k).vecFin a))) :
    ∃ b : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (fun k : Fin r => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) ∧
      (gramMat (fun k : Fin r => vecR (b k))).det =
        (gramMat (fun k : Fin r => vecR (bS k))).det := by
  classical
  let liftZ : (Fin a → ℤ) → (Fin n → ℤ) := fun x j =>
    if hj : j ∈ Set.range C.S then C.sg (Classical.choose hj) * x (Classical.choose hj) else 0
  let L : (Fin a → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j =>
        if hj : j ∈ Set.range C.S then (C.sg (Classical.choose hj) : ℝ) * x (Classical.choose hj) else 0
      map_add' := fun x y => by
        funext j; simp only [Pi.add_apply]; split_ifs with hj
        · ring
        · simp
      map_smul' := fun c x => by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with hj
        · ring
        · simp }
  have hL_vecR : ∀ x : Fin a → ℤ, L (vecR x) = vecR (liftZ x) := fun x => by
    funext j; dsimp only [L, liftZ, vecR, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  have hL_dot : ∀ x y : Fin a → ℝ, dotVec (L x) (L y) = dotVec x y := fun x y => by
    unfold dotVec
    let Sset : Finset (Fin n) := Finset.univ.image C.S
    rw [← Finset.sum_add_sum_compl Sset]
    have hcomp0 : ∑ j ∈ Ssetᶜ, L x j * L y j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : j ∉ Set.range C.S := by
        simp only [Sset, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
        rintro ⟨c, hc⟩; exact hj c hc
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hnot]
    rw [hcomp0, add_zero]
    dsimp only [Sset]
    rw [Finset.sum_image (fun c1 _ c2 _ hEq => C.S.injective hEq)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmem : C.S c ∈ Set.range C.S := ⟨c, rfl⟩
    have hch : Classical.choose hmem = c := C.S.injective (Classical.choose_spec hmem)
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hmem, ↓reduceDIte, hch]
    rcases C.hsg c with hs | hs <;> simp [hs]
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hns : dotVec (x - y) (x - y) = 0 := by
      rw [← hL_dot, h0]; simp [dotVec]
    funext c
    have hsq0 : (x c - y c) * (x c - y c) = 0 := by
      have hle : ∀ i : Fin a, 0 ≤ (x i - y i) * (x i - y i) := fun i => mul_self_nonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hle i)).mp hns c (Finset.mem_univ c)
      exact this
    have : x c - y c = 0 := mul_self_eq_zero.mp hsq0
    linarith
  let b : Fin r → Fin n → ℤ := fun k => liftZ (bS k)
  have hb_eqL : (fun k : Fin r => vecR (b k)) = fun k => L (vecR (bS k)) :=
    funext fun k => (hL_vecR (bS k)).symm
  have hb_li_n : LinearIndependent ℝ (fun k : Fin r => vecR (b k)) := by
    rw [hb_eqL]
    exact hb_li.map' L (LinearMap.ker_eq_bot.mpr hL_inj)
  have hgram_eq : gramMat (fun k : Fin r => vecR (b k)) = gramMat (fun k : Fin r => vecR (bS k)) := by
    ext i j; simp only [gramMat, Matrix.of_apply]
    rw [congrFun hb_eqL i, congrFun hb_eqL j, hL_dot]
  have hspan_H_sub : Submodule.span ℝ (Set.range fun k : Fin r => L (vecR ((C.brows k).vecFin a))) ≤
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmemQ := C.hspan_orig k
    change _ ∈ Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k))
    rw [Submodule.mem_span_range_iff_exists_fun] at hmemQ ⊢
    rcases hmemQ with ⟨c, hc⟩
    refine ⟨fun m => (c m : ℝ), ?_⟩
    funext j
    have hqj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at hqj
    dsimp only
    rw [hL_vecR]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR, liftZ, BitRow.vecFin]
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hqj
    push_cast at hcast
    exact hcast
  have hli_LH : LinearIndependent ℝ (fun k : Fin r => L (vecR ((C.brows k).vecFin a))) :=
    C.hliR.map' L (LinearMap.ker_eq_bot.mpr hL_inj)
  have hspan_H_eq : Submodule.span ℝ (Set.range fun k : Fin r => L (vecR ((C.brows k).vecFin a))) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_H_sub
    have h1 := finrank_span_eq_card hli_LH
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k))) ≤ r := by
      have hcard := finrank_span_le_card (R := ℝ) (Set.range fun k : Fin r => vecR (h k))
      have hto : (Set.range fun k : Fin r => vecR (h k)).toFinset = Finset.univ.image (fun k : Fin r => vecR (h k)) :=
        Set.toFinset_range (fun k : Fin r => vecR (h k))
      have hle : (Set.range fun k : Fin r => vecR (h k)).toFinset.card ≤ r := by
        rw [hto]; exact Finset.card_image_le.trans (by simp)
      exact hcard.trans hle
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin r => L (vecR ((C.brows k).vecFin a)))) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k))) :=
      Submodule.finrank_mono hspan_H_sub
    simp at h1; omega
  have hspan_b_eq : Submodule.span ℝ (Set.range fun k : Fin r => vecR (b k)) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) := by
    have hr1 : (Set.range fun k : Fin r => L (vecR (bS k))) = L '' Set.range fun k : Fin r => vecR (bS k) :=
      Set.range_comp L (fun k : Fin r => vecR (bS k))
    have hr2 : (Set.range fun k : Fin r => L (vecR ((C.brows k).vecFin a))) =
        L '' Set.range fun k : Fin r => vecR ((C.brows k).vecFin a) :=
      Set.range_comp L (fun k : Fin r => vecR ((C.brows k).vecFin a))
    rw [hb_eqL, hr1, ← Submodule.map_span, hb_span, Submodule.map_span, ← hr2, hspan_H_eq]
  have hb_orth : ∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0 := by
    intro k
    have hmem : vecR (b k) ∈ Submodule.span ℝ (Set.range fun m : Fin r => L (vecR ((C.brows m).vecFin a))) := by
      rw [hspan_H_eq, ← hspan_b_eq]; exact Submodule.subset_span ⟨k, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    have hdotR : ∑ i : Fin n, (b k i : ℝ) * (v i : ℝ) = 0 := by
      have heq : ∀ i : Fin n, (b k i : ℝ) = c.sum (fun m α => α * L (vecR ((C.brows m).vecFin a)) i) := fun i => by
        have hi := congrFun hc i
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR] at hi
        exact hi.symm
      simp_rw [heq, Finsupp.sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hterm : ∑ i : Fin n, c m * L (vecR ((C.brows m).vecFin a)) i * (v i : ℝ) =
          c m * ∑ i : Fin n, L (vecR ((C.brows m).vecFin a)) i * (v i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hterm]
      have hLorth : ∑ i : Fin n, L (vecR ((C.brows m).vecFin a)) i * (v i : ℝ) = 0 := by
        let Sset : Finset (Fin n) := Finset.univ.image C.S
        rw [← Finset.sum_add_sum_compl Sset]
        have hcomp0 : ∑ i ∈ Ssetᶜ, L (vecR ((C.brows m).vecFin a)) i * (v i : ℝ) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnot : i ∉ Set.range C.S := by simpa [Sset, Set.mem_range] using hi
            dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
            simp [hnot]
        rw [hcomp0, add_zero]
        dsimp only [Sset]
        rw [Finset.sum_image (fun c1 _ c2 _ hEq => C.S.injective hEq)]
        have horthR : (∑ c : Fin a, ((C.brows m).vec c.1 : ℝ) * ((C.sg c : ℝ) * (v (C.S c) : ℝ))) = 0 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) (C.horth m)
          push_cast at this; exact this
        rw [← horthR]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmemS : C.S x ∈ Set.range C.S := ⟨x, rfl⟩
        have hch : Classical.choose hmemS = x := C.S.injective (Classical.choose_spec hmemS)
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, vecR, BitRow.vecFin]
        simp only [hmemS, ↓reduceDIte, hch]
        ring
      rw [hLorth, mul_zero]
    exact_mod_cast hdotR
  exact ⟨b, hb_li_n, hb_orth, hspan_b_eq, by rw [hgram_eq]⟩

/-- Helper: `LinearIndependent ℚ (vecQ ∘ f)` implies `LinearIndependent ℝ (vecR ∘ f)`. -/
lemma linearIndependent_vecR_of_vecQ {r a : ℕ} {f : Fin r → Fin a → ℤ}
    (hli : LinearIndependent ℚ (fun k : Fin r => vecQ (f k))) :
    LinearIndependent ℝ (fun k : Fin r => vecR (f k)) := by
  classical
  -- Over a field, `r` linearly independent vectors in `ℚ^a` have an `r × r` submatrix with nonzero
  -- determinant in `ℚ`, hence nonzero in `ℝ`, hence linearly independent over `ℝ`!
  -- Even simpler: `gramMat (vecR ∘ f)` is positive definite! Wait: use `LinearIndependent.of_comp`?
  -- No, `ℚ`→`ℝ` is a field embedding: `LinearIndependent ℚ (vecQ ∘ f)` means `Matrix.of (vecQ ∘ f)` has
  -- `rank = r`, or directly `Fintype.linearIndependent_iff` via `gramMat`?
  -- Wait: if `∑ c_k • vecR (f k) = 0`, then `gramMat (vecR ∘ f) *ᵥ c = 0`. So it suffices that
  -- `det (gramMat (vecQ ∘ f)) ≠ 0` (since `det (gramMat (vecR ∘ f)) = (det (gramMat (vecQ ∘ f)) : ℝ)`!).
  let GQ : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => dotVec (vecQ (f i)) (vecQ (f j))
  have hGQ_det_ne : GQ.det ≠ 0 := by
    -- If `GQ.det = 0`, there is `c ≠ 0` in `Fin r → ℚ` with `GQ *ᵥ c = 0`, so `∑_i c_i (GQ *ᵥ c)_i = 0`,
    -- i.e. `∑_t (∑_i c_i * f i t)^2 = 0` in `ℚ`, so `∑_i c_i • vecQ (f i) = 0`, contradicting `hli`!
    intro hdet0
    obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hnorm0 : ∑ t : Fin a, (∑ i : Fin r, c i * vecQ (f i) t) ^ 2 = 0 := by
      have h1 : ∑ i : Fin r, c i * (GQ.mulVec c) i = 0 := by
        simp [hmul0]
      have h2 : ∑ i : Fin r, c i * (GQ.mulVec c) i =
          ∑ t : Fin a, (∑ i : Fin r, c i * vecQ (f i) t) ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, GQ, Matrix.of_apply, dotVec, sq]
        calc ∑ i : Fin r, c i * ∑ j : Fin r, (∑ t : Fin a, vecQ (f i) t * vecQ (f j) t) * c j
            = ∑ i : Fin r, ∑ j : Fin r, c i * ((∑ t : Fin a, vecQ (f i) t * vecQ (f j) t) * c j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
          _ = ∑ i : Fin r, ∑ j : Fin r, ∑ t : Fin a, (c i * vecQ (f i) t) * (c j * vecQ (f j) t) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ i : Fin r, ∑ t : Fin a, ∑ j : Fin r, (c i * vecQ (f i) t) * (c j * vecQ (f j) t) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ t : Fin a, ∑ i : Fin r, ∑ j : Fin r, (c i * vecQ (f i) t) * (c j * vecQ (f j) t) :=
              Finset.sum_comm
          _ = ∑ t : Fin a, (∑ i : Fin r, c i * vecQ (f i) t) * (∑ j : Fin r, c j * vecQ (f j) t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      rw [← h2, h1]
    have hlin0 : ∑ i : Fin r, c i • vecQ (f i) = 0 := by
      funext t
      have hsq : (∑ i : Fin r, c i * vecQ (f i) t) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hnorm0 t (Finset.mem_univ t)
      have hsum := sq_eq_zero_iff.mp hsq
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum
    have hc0 : ∀ i : Fin r, c i = 0 := Fintype.linearIndependent_iff.mp hli c hlin0
    exact hc_ne (funext hc0)
  have hGR_eq : gramMat (fun k : Fin r => vecR (f k)) = GQ.map (Rat.castHom ℝ) := by
    ext i j
    simp only [gramMat, Matrix.of_apply, Matrix.map_apply, GQ, dotVec, vecR, vecQ,
      Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  have hGR_det_ne : (gramMat (fun k : Fin r => vecR (f k))).det ≠ 0 := by
    rw [hGR_eq]
    change ((Rat.castHom ℝ).mapMatrix GQ).det ≠ 0
    rw [← RingHom.map_det]
    simpa [Rat.coe_castHom] using hGQ_det_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul0 : (gramMat (fun k : Fin r => vecR (f k))).mulVec c = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
    have hdot : ∑ j : Fin r, dotVec (vecR (f i)) (vecR (f j)) * c j =
        dotVec (vecR (f i)) (∑ j : Fin r, c j • vecR (f j)) := by
      rw [dotVec_sum_right]
      refine Finset.sum_congr rfl fun j _ => by rw [dotVec_smul_right]; ring
    rw [hdot, hc, dotVec_zero_right]
  have hinj : Function.Injective (gramMat (fun k : Fin r => vecR (f k))).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hGR_det_ne))
  have hc0 : c = 0 := hinj (by rw [hmul0, Matrix.mulVec_zero])
  intro i; exact congrFun hc0 i

/-- Helper: applying a coordinate permutation and coordinate sign-flips preserves `LinearIndependent ℚ`. -/
private lemma linearIndependent_signed_perm {r a : ℕ} (f : Fin r → Fin a → ℤ)
    (π : Equiv.Perm (Fin a)) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (hli : LinearIndependent ℚ (fun k : Fin r => vecQ (f k))) :
    LinearIndependent ℚ (fun k : Fin r => vecQ (fun c => sg c * f k (π c))) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext j
  have hcj := congrFun hc (π.symm j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply,
    Equiv.apply_symm_apply, Int.cast_mul] at hcj ⊢
  have hmul : (sg (π.symm j) : ℚ) * ∑ i : Fin r, c i * (f i j : ℚ) = 0 := by
    rw [Finset.mul_sum]
    convert hcj using 2 with i _
    ring
  have hsg_ne : (sg (π.symm j) : ℚ) ≠ 0 := by
    rcases hsg (π.symm j) with h | h <;> simp [h]
  exact (mul_eq_zero.mp hmul).resolve_left hsg_ne

/-- Helper: coordinate stabilizer of rows `0..t-1` of `f`. -/
private def rowStab {r a : ℕ} (t : ℕ) (f : Fin r → Fin a → ℤ) : Set (Equiv.Perm (Fin a)) :=
  { π | ∀ j : Fin r, j.1 < t → ∀ c : Fin a, f j (π c) = f j c }

private lemma rowStab_one {r a : ℕ} (t : ℕ) (f : Fin r → Fin a → ℤ) :
    (1 : Equiv.Perm (Fin a)) ∈ rowStab t f := fun _ _ _ => rfl

private lemma rowStab_mul {r a : ℕ} {t : ℕ} {f : Fin r → Fin a → ℤ} {π1 π2 : Equiv.Perm (Fin a)}
    (h1 : π1 ∈ rowStab t f) (h2 : π2 ∈ rowStab t f) : π1 * π2 ∈ rowStab t f :=
  fun j hj c => (h1 j hj (π2 c)).trans (h2 j hj c)

private lemma rowStab_mono {r a : ℕ} {t1 t2 : ℕ} (hle : t1 ≤ t2) {f : Fin r → Fin a → ℤ}
    {π : Equiv.Perm (Fin a)} (h : π ∈ rowStab t2 f) : π ∈ rowStab t1 f :=
  fun j hj c => h j (by omega) c

set_option maxHeartbeats 800000 in
/-- **Simultaneous DFS Canonicalization (`exists_canonical_basis_for_dfs`):**
Given any injective positive counterexample `v : Fin n → ℕ` and greedy odd-ternary basis
`h : Fin r → Fin n → ℤ` in cell `(r, a)` (`1 ≤ r ≤ 7`, `r < a ≤ 20`), constructs a
`CanonicalDFSBasis v h` satisfying EVERY row/column/block/lex symmetry condition assumed by
`FastGenum.checkProfile` and `FastGenum.searchEqTail`. -/
theorem exists_canonical_basis_for_dfs {n r a : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (hδ_nn : 0 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (hh : GenumCaps.IsGreedyOddBasis v h)
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a) :
    Nonempty (CanonicalDFSBasis (a := a) v h) := by
  classical
  rcases hh with ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩
  have hres := restrict_to_odd_supp hn hδ_nn hv_pos hv_inj hce
    hh_O hh_li hh_mono hh_span hh_greedy hsupp
  dsimp only at hres
  set Sset := suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
  set eS := Sset.orderEmbOfFin hsupp
  set v0 : Fin a → ℕ := fun j => v (eS j)
  set h0 : Fin r → Fin a → ℤ := fun k j => h k (eS j)
  rcases hres with ⟨hv0_pos, hv0_inj, hh_van, hh0_wt, hh0_O, hh0_li, hh0_mono, hh0_span, hh0_greedy, hriesz0⟩
  -- Full support of `h0`: every `c : Fin a` has some `k : Fin r` with `h0 k c ≠ 0`!
  have hh0_full : ∀ c : Fin a, ∃ k : Fin r, h0 k c ≠ 0 := by
    intro c
    have hc_mem : eS c ∈ Sset := Finset.orderEmbOfFin_mem Sset hsupp c
    -- `eS c ∈ suppSub U` means ∃ x ∈ U, x (eS c) ≠ 0, so some generator `vecQ (h k)` is nonzero at `eS c`!
    by_contra hall; push Not at hall
    have hzero_U : ∀ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)), x (eS c) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩; simp [vecQ, show h k (eS c) = 0 from hall k]
      · simp
      · intro x y _ _ hx0 hy0; simp [hx0, hy0]
      · intro q x _ hx0; simp [hx0]
    exact (Finset.mem_filter.mp hc_mem).2.elim fun x ⟨hxU, hne⟩ => hne (hzero_U x hxU)
  -- Basic weight bounds for `h`
  have hwt_ge3 : ∀ k : Fin r, 3 ≤ l1Weight (h k) ∧ l1Weight (h k) ≤ a ∧ Odd (l1Weight (h k)) := by
    intro k
    have hkO := hh0_O k
    rw [Finset.mem_filter] at hkO
    have hne : h0 k ≠ 0 := by
      intro h0z
      have h0z' : ∀ x, h k (eS x) = 0 := fun x => congrFun h0z x
      have hodd := hkO.2
      simp [h0z', l1Weight] at hodd
    have hge3 : 3 ≤ l1Weight (h0 k) := l1Weight_ge_three_of_ne_zero hv0_inj hv0_pos hkO.1 hne
    have hle_a : l1Weight (h0 k) ≤ a := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hkO.1).1)
    rw [← hh0_wt k]
    exact ⟨hge3, hle_a, hkO.2⟩
  -- Induction invariant at step `t ≤ r`:
  -- We maintain `(π, sg, f, uSeq, kNews)` where:
  --   `vCur c = v0 (π c)`, `fU k c = sg c * f k c`
  --   `f` is related to `h0` by a row permutation/sign-flip + col perm `π` + col signs `sg`,
  --   preserving `l1Weight`, `span_ℚ`, `LinearIndependent ℚ`, `IsGreedyOddBasis` on `vCur`!
  let Inv (t : ℕ) : Prop :=
    ∃ (π : Equiv.Perm (Fin a)) (sg : Fin a → ℤ) (f : Fin r → Fin a → ℤ)
      (uSeq : Fin (r + 1) → ℕ) (kNews : Fin r → ℕ),
      (∀ c : Fin a, sg c = 1 ∨ sg c = -1) ∧
      (∀ k : Fin r, l1Weight (f k) = l1Weight (h k)) ∧
      (∀ k : Fin r, ∀ c : Fin a, f k c = 1 ∨ f k c = -1 ∨ f k c = 0) ∧
      -- `fU k c = sg c * f k c` spans the EXACT same subspace as `h0 ∘ π` and is greedy odd basis of `v0 ∘ π`
      (let vCur : Fin a → ℕ := fun c => v0 (π c)
       let fU : Fin r → Fin a → ℤ := fun k c => sg c * f k c
       (∀ k : Fin r, fU k ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z))) ∧
       LinearIndependent ℚ (fun k : Fin r => vecQ (fU k)) ∧
       Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k)) =
         Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => h0 k (π c))) ∧
       (∀ x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)),
         vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k))) ∧
       (∀ (j : Fin r) (x : Fin a → ℤ),
         x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)) →
         vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU ⟨k.1, by omega⟩)) →
         l1Weight (fU j) ≤ l1Weight x)) ∧
      -- Active prefix invariants for `k < t`:
      uSeq ⟨0, Nat.zero_lt_succ r⟩ = 0 ∧
      (∀ ht : t ≤ r, uSeq ⟨t, by omega⟩ ≤ a) ∧
      (∀ k : Fin r, k.1 < t → uSeq ⟨k.1 + 1, by omega⟩ = uSeq ⟨k.1, by omega⟩ + kNews k) ∧
      (∀ k : Fin r, k.1 < t → kNews k ≤ l1Weight (h k) ∧ uSeq ⟨k.1, by omega⟩ + kNews k ≤ a) ∧
      (∀ k : Fin r, k.1 < t → ∀ c : Fin a, uSeq ⟨k.1, by omega⟩ ≤ c.1 → c.1 < uSeq ⟨k.1 + 1, by omega⟩ → f k c = 1) ∧
      (∀ k : Fin r, k.1 < t → ∀ c : Fin a, uSeq ⟨k.1 + 1, by omega⟩ ≤ c.1 → f k c = 0) ∧
      (∀ ht : t ≤ r, ∀ c : Fin a, c.1 < uSeq ⟨t, by omega⟩ → ∃ j : Fin r, j.1 < t ∧ f j c ≠ 0) ∧
      -- Row 0 canonical (once `1 ≤ t`)
      (∀ (ht1 : 1 ≤ t) (hr0 : 0 < r),
        uSeq ⟨1, by omega⟩ = l1Weight (h ⟨0, hr0⟩) ∧
        (∀ c : Fin a, c.1 < l1Weight (h ⟨0, hr0⟩) → f ⟨0, hr0⟩ c = 1) ∧
        (∀ c : Fin a, l1Weight (h ⟨0, hr0⟩) ≤ c.1 → f ⟨0, hr0⟩ c = 0)) ∧
      -- Row 1 canonical (once `2 ≤ t`)
      (∀ (ht2 : 2 ≤ t) (hr1' : 1 < r),
        ∃ p m, p + m = l1Weight (h ⟨1, hr1'⟩) - kNews ⟨1, hr1'⟩ ∧ m ≤ p ∧ p + m ≤ uSeq ⟨1, by omega⟩ ∧
          (∀ c : Fin a, c.1 < p → f ⟨1, hr1'⟩ c = 1) ∧
          (∀ c : Fin a, p ≤ c.1 → c.1 < p + m → f ⟨1, hr1'⟩ c = -1) ∧
          (∀ c : Fin a, p + m ≤ c.1 → c.1 < uSeq ⟨1, by omega⟩ → f ⟨1, hr1'⟩ c = 0)) ∧
      -- Rows `2 ≤ k < t`: firstNz, blocks, AND InRun maximality!
      (∀ k : Fin r, 2 ≤ k.1 → k.1 < t → l1Weight (h k) - kNews k > 0 →
        ∃ c : Fin a, c.1 < uSeq ⟨k.1, by omega⟩ ∧ (∀ j : Fin a, j.1 < c.1 → f k j = 0) ∧ f k c = 1) ∧
      (∀ k : Fin r, 2 ≤ k.1 → k.1 < t → ∀ c1 c2 : Fin a, c1.1 < c2.1 → c2.1 < uSeq ⟨k.1, by omega⟩ →
        (∀ j : Fin r, j.1 < k.1 → f j c1 = f j c2) → f k c2 ≤ f k c1) ∧
      (∀ k : Fin r, 2 ≤ k.1 → k.1 < t → kNews k = 0 →
        ∀ q : Fin r, k.1 ≤ q.1 →
          (∀ j : Fin r, k.1 ≤ j.1 → j.1 ≤ q.1 →
            l1Weight (f j) = l1Weight (f k) ∧ ∀ c : Fin a, uSeq ⟨k.1, by omega⟩ ≤ c.1 → f j c = 0) →
          ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ ρ ∈ rowStab k.1 f,
            ¬ vecLexLt a (f k) (fun c => s * f q (ρ c)))
  -- Helper: applying a col perm `ρ` + col sign flip `ε` preserves the core greedy-basis properties!
  have hcol_pres : ∀ (π ρ : Equiv.Perm (Fin a)) (sg ε : Fin a → ℤ) (f : Fin r → Fin a → ℤ),
      (∀ c, sg c = 1 ∨ sg c = -1) → (∀ c, ε c = 1 ∨ ε c = -1) →
      (∀ k c, f k c = 1 ∨ f k c = -1 ∨ f k c = 0) →
      (let vCur := fun c => v0 (π c)
       let fU := fun k c => sg c * f k c
       (∀ k, fU k ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z))) ∧
       LinearIndependent ℚ (fun k => vecQ (fU k)) ∧
       Submodule.span ℚ (Set.range fun k => vecQ (fU k)) =
         Submodule.span ℚ (Set.range fun k => vecQ (fun c => h0 k (π c))) ∧
       (∀ x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)),
         vecQ x ∈ Submodule.span ℚ (Set.range fun k => vecQ (fU k))) ∧
       (∀ (j : Fin r) (x : Fin a → ℤ),
         x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)) →
         vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU ⟨k.1, by omega⟩)) →
         l1Weight (fU j) ≤ l1Weight x)) →
      let π' := π * ρ
      let sg' := fun c => sg (ρ c) * ε c
      let f' := fun k c => ε c * f k (ρ c)
      (∀ c, sg' c = 1 ∨ sg' c = -1) ∧
      (∀ k, l1Weight (f' k) = l1Weight (f k)) ∧
      (∀ k c, f' k c = 1 ∨ f' k c = -1 ∨ f' k c = 0) ∧
      (let vCur' := fun c => v0 (π' c)
       let fU' := fun k c => sg' c * f' k c
       (∀ k, fU' k ∈ (ternaryRels vCur').filter (fun z => Odd (l1Weight z))) ∧
       LinearIndependent ℚ (fun k => vecQ (fU' k)) ∧
       Submodule.span ℚ (Set.range fun k => vecQ (fU' k)) =
         Submodule.span ℚ (Set.range fun k => vecQ (fun c => h0 k (π' c))) ∧
       (∀ x ∈ (ternaryRels vCur').filter (fun z => Odd (l1Weight z)),
         vecQ x ∈ Submodule.span ℚ (Set.range fun k => vecQ (fU' k))) ∧
       (∀ (j : Fin r) (x : Fin a → ℤ),
         x ∈ (ternaryRels vCur').filter (fun z => Odd (l1Weight z)) →
         vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU' ⟨k.1, by omega⟩)) →
         l1Weight (fU' j) ≤ l1Weight x)) := by
    intro π ρ sg ε f hsg hε htern ⟨hfO, hfli, hfsp, hfspO, hfgr⟩
    dsimp only
    have hsg' : ∀ c, sg (ρ c) * ε c = 1 ∨ sg (ρ c) * ε c = -1 := fun c => by
      rcases hsg (ρ c) with h1 | h1 <;> rcases hε c with h2 | h2 <;> simp [h1, h2]
    have hwt' : ∀ k, l1Weight (fun c => ε c * f k (ρ c)) = l1Weight (f k) :=
      fun k => l1Weight_signed_perm ρ ε hε (f k)
    have htern' : ∀ k c, ε c * f k (ρ c) = 1 ∨ ε c * f k (ρ c) = -1 ∨ ε c * f k (ρ c) = 0 := fun k c => by
      rcases hε c with h1 | h1 <;> rcases htern k (ρ c) with h2 | h2 | h2 <;> simp [h1, h2]
    have hfU'_eq : ∀ k c, (sg (ρ c) * ε c) * (ε c * f k (ρ c)) = sg (ρ c) * f k (ρ c) := fun k c => by
      rcases hε c with h1 | h1 <;> simp [h1]
    have hfU'_fun : ∀ k, (fun c => (sg (ρ c) * ε c) * (ε c * f k (ρ c))) = fun c => (sg (ρ c) * f k (ρ c)) :=
      fun k => funext (hfU'_eq k)
    have hcomp_span : ∀ {m : ℕ} (g : Fin m → Fin a → ℤ) (y : Fin a → ℤ),
        vecQ (fun c => y (ρ c)) ∈ Submodule.span ℚ (Set.range fun k : Fin m => vecQ (fun c => g k (ρ c))) ↔
        vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin m => vecQ (g k)) := by
      intro m g y
      simp only [Finsupp.mem_span_range_iff_exists_finsupp]
      constructor <;> (rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext j)
      · have h := congrFun hc (ρ.symm j)
        simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] using h
      · have h := congrFun hc (ρ j)
        simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] using h
    refine ⟨hsg', hwt', htern', ?_, ?_, ?_, ?_, ?_⟩
    · intro k; rw [hfU'_fun k]
      have hk := hfO k; rw [Finset.mem_filter] at hk ⊢
      refine ⟨(ternaryRels_comp_perm (fun c => v0 (π c)) ρ _).mpr hk.1, ?_⟩
      have hwl : l1Weight (fun c => sg (ρ c) * f k (ρ c)) = l1Weight (fun c => sg c * f k c) := by
        simpa using l1Weight_signed_perm ρ (fun _ => 1) (fun _ => Or.inl rfl) (fun c => sg c * f k c)
      exact hwl.symm ▸ hk.2
    · have := linearIndependent_signed_perm (fun k c => sg c * f k c) ρ (fun _ => 1) (fun _ => Or.inl rfl) hfli
      convert this using 1; funext k; rw [hfU'_fun k]; funext c; simp [vecQ]
    · have heq_fU : (fun k : Fin r => vecQ (fun c => (sg (ρ c) * ε c) * (ε c * f k (ρ c)))) =
          fun k => vecQ (fun c => sg (ρ c) * f k (ρ c)) := funext fun k => by rw [hfU'_fun k]
      rw [heq_fU]
      let P : (Fin a → ℚ) ≃ₗ[ℚ] (Fin a → ℚ) :=
        { toFun := fun z c => z (ρ c)
          invFun := fun z c => z (ρ.symm c)
          left_inv := fun z => by funext c; simp
          right_inv := fun z => by funext c; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h1 : (Set.range fun k : Fin r => vecQ (fun c => sg (ρ c) * f k (ρ c))) =
          P.toLinearMap '' (Set.range fun k : Fin r => vecQ (fun c => sg c * f k c)) := by
        ext z; simp only [Set.mem_range, Set.mem_image]
        exact ⟨fun ⟨k, hk⟩ => ⟨vecQ (fun c => sg c * f k c), ⟨k, rfl⟩, hk⟩,
               fun ⟨_, ⟨k, rfl⟩, hk⟩ => ⟨k, hk⟩⟩
      have h2 : (Set.range fun k : Fin r => vecQ (fun c => h0 k ((π * ρ) c))) =
          P.toLinearMap '' (Set.range fun k : Fin r => vecQ (fun c => h0 k (π c))) := by
        ext z; simp only [Set.mem_range, Set.mem_image]
        exact ⟨fun ⟨k, hk⟩ => ⟨vecQ (fun c => h0 k (π c)), ⟨k, rfl⟩, hk⟩,
               fun ⟨_, ⟨k, rfl⟩, hk⟩ => ⟨k, hk⟩⟩
      rw [h1, h2, ← Submodule.map_span, ← Submodule.map_span, hfsp]
    · intro x hx
      rw [Finset.mem_filter] at hx
      let x' : Fin a → ℤ := fun c => x (ρ.symm c)
      have hx'_eq : x = fun c => x' (ρ c) := by funext c; simp [x']
      have hx'_mem : x' ∈ (ternaryRels (fun c => v0 (π c))).filter (fun z => Odd (l1Weight z)) := by
        rw [Finset.mem_filter]
        have h1 : x' ∈ ternaryRels (fun c => v0 (π c)) := by
          have hx1 : (fun c => x' (ρ c)) ∈ ternaryRels (fun c => v0 ((π * ρ) c)) := by
            simpa [← hx'_eq, Equiv.Perm.mul_apply] using hx.1
          exact (ternaryRels_comp_perm (fun c => v0 (π c)) ρ x').mp hx1
        have hwl : l1Weight x = l1Weight x' := by
          rw [hx'_eq]; simpa using l1Weight_signed_perm ρ (fun _ => 1) (fun _ => Or.inl rfl) x'
        exact ⟨h1, hwl ▸ hx.2⟩
      have hmem := hfspO x' hx'_mem
      have hconv : (fun k : Fin r => vecQ (fun c => (sg (ρ c) * ε c) * (ε c * f k (ρ c)))) =
          fun k => vecQ (fun c => sg (ρ c) * f k (ρ c)) := funext fun k => by rw [hfU'_fun k]
      rw [hconv, hx'_eq]
      exact (hcomp_span (fun k c => sg c * f k c) x').mpr hmem
    · intro j x hx hnot
      rw [Finset.mem_filter] at hx
      let x' : Fin a → ℤ := fun c => x (ρ.symm c)
      have hx'_eq : x = fun c => x' (ρ c) := by funext c; simp [x']
      have hwl : l1Weight x = l1Weight x' := by
        rw [hx'_eq]; simpa using l1Weight_signed_perm ρ (fun _ => 1) (fun _ => Or.inl rfl) x'
      have hx'_mem : x' ∈ (ternaryRels (fun c => v0 (π c))).filter (fun z => Odd (l1Weight z)) := by
        rw [Finset.mem_filter]
        exact ⟨(ternaryRels_comp_perm (fun c => v0 (π c)) ρ x').mp (hx'_eq ▸ hx.1), hwl ▸ hx.2⟩
      have hnot' : vecQ x' ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) := by
        intro hmem; apply hnot
        have hconv : (fun k : Fin j.1 => vecQ (fun c => (sg (ρ c) * ε c) * (ε c * f ⟨k.1, by omega⟩ (ρ c)))) =
            fun k => vecQ (fun c => sg (ρ c) * f ⟨k.1, by omega⟩ (ρ c)) :=
          funext fun k => by rw [hfU'_fun ⟨k.1, by omega⟩]
        rw [hconv, hx'_eq]
        exact (hcomp_span (fun k : Fin j.1 => fun c => sg c * f ⟨k.1, by omega⟩ c) x').mpr hmem
      have hle := hfgr j x' hx'_mem hnot'
      rw [hfU'_fun j, hwl]
      have hwfj : l1Weight (fun c => sg (ρ c) * f j (ρ c)) = l1Weight (fun c => sg c * f j c) := by
        simpa using l1Weight_signed_perm ρ (fun _ => 1) (fun _ => Or.inl rfl) (fun c => sg c * f j c)
      rwa [hwfj]
  -- Prove `Inv t` by induction on `t` (`0 ≤ t ≤ r`)!
  have hInv : ∀ t : ℕ, t ≤ r → Inv t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨1, fun _ => 1, h0, fun _ => 0, fun _ => 0, fun _ => Or.inl rfl, hh0_wt,
        fun k c => by rcases (mem_ternaryRels.mp (Finset.mem_filter.mp (hh0_O k)).1).1 c with h' | h' | h' <;> tauto,
        ⟨fun k => by simpa using hh0_O k, by simpa using hh0_li, by simp,
         fun x hx => by simpa using hh0_span x hx,
         fun j x hx hn => by simpa using hh0_greedy j x hx (by simpa using hn)⟩,
        rfl, fun _ => Nat.zero_le a, fun _ hk => by omega, fun _ hk => by omega,
        fun _ hk => by omega, fun _ hk => by omega, fun _ _ hc => by dsimp at hc; omega,
        fun ht1 => by omega, fun ht2 => by omega, fun _ _ hk => by omega,
        fun _ _ hk => by omega, fun _ _ hk => by omega⟩
    | succ t ih =>
      intro ht1_le
      obtain ⟨π, sg, f, uSeq, kNews, hsg, hf_wt, hf_tern, hf_core,
        hu0, hut_le, hu_step, hk_le, hrow_new, hrow_hi, hact_nz,
        hrow0_old, hrow1_old, hfnz_old, hblk_old, hmax_old⟩ := ih (by omega)
      have htr : t < r := by omega
      let tFin : Fin r := ⟨t, htr⟩
      have htFin_val : tFin.1 = t := rfl
      let ut := uSeq ⟨t, by omega⟩
      have hut_le' : ut ≤ a := hut_le (by omega)
      have hmono_u : ∀ d1 d2 : ℕ, (h12 : d1 ≤ d2) → (hd2 : d2 ≤ t) →
          uSeq ⟨d1, by omega⟩ ≤ uSeq ⟨d2, by omega⟩ := by
        intro d1 d2
        induction d2 with
        | zero =>
          intro h12 _
          have hd10 : d1 = 0 := by omega
          subst hd10; exact le_rfl
        | succ d ihd =>
          intro h12 hd2
          by_cases h1 : d1 ≤ d
          · have hst := hu_step ⟨d, by omega⟩ (by dsimp; omega)
            have hih := ihd h1 (by omega)
            dsimp only at hst hih; omega
          · have hd1s : d1 = d + 1 := by omega
            subst hd1s; exact le_rfl
      by_cases ht0 : t = 0
      · -- STEP `t = 0`: permute `supp(f 0)` to `[0, w0)` and sign-flip so `f 0 = (+1^{w0}, 0)`!
        subst ht0
        have hu0_eq : ut = 0 := hu0
        obtain ⟨ρ, hρ_out, hρ_in, hρ_notin, _⟩ :=
          exists_perm_interval_partition (Nat.zero_le a) le_rfl (fun c : Fin a => f tFin c ≠ 0)
        set T0 := Finset.univ.filter fun c : Fin a => 0 ≤ c.1 ∧ c.1 < a ∧ f tFin c ≠ 0
        have hT0_card : T0.card = l1Weight (h tFin) := by
          rw [← hf_wt tFin]
          unfold l1Weight
          have h1 : ∀ c : Fin a, (f tFin c).natAbs = if f tFin c ≠ 0 then 1 else 0 := fun c => by
            rcases hf_tern tFin c with h1 | h1 | h1 <;> simp [h1]
          simp_rw [h1, ← Finset.card_filter]
          congr 1; ext c; simp [T0]
        let ε : Fin a → ℤ := fun c => if f tFin (ρ c) = -1 then -1 else 1
        have hε : ∀ c, ε c = 1 ∨ ε c = -1 := fun c => by dsimp only [ε]; split_ifs <;> simp
        obtain ⟨hsg', hwt_f', htern', hcore'⟩ := hcol_pres π ρ sg ε f hsg hε hf_tern hf_core
        let f' : Fin r → Fin a → ℤ := fun k c => ε c * f k (ρ c)
        let uSeq' : Fin (r + 1) → ℕ := fun i => if i.1 = 1 then l1Weight (h tFin) else uSeq i
        let kNews' : Fin r → ℕ := fun k => if k.1 = 0 then l1Weight (h tFin) else kNews k
        have hw0_le : l1Weight (h tFin) ≤ a := (hwt_ge3 tFin).2.1
        have hf'0_pos : ∀ c : Fin a, c.1 < l1Weight (h tFin) → f' tFin c = 1 := fun c hc => by
          have hnz : f tFin (ρ c) ≠ 0 := hρ_in c (Nat.zero_le _) (by omega)
          dsimp only [f', ε]
          rcases hf_tern tFin (ρ c) with h1 | h1 | h1 <;> simp [h1] at hnz ⊢
        have hf'0_zero : ∀ c : Fin a, l1Weight (h tFin) ≤ c.1 → f' tFin c = 0 := fun c hc => by
          have hz : f tFin (ρ c) = 0 := by
            by_contra hnz; exact hρ_notin c (by omega) c.2 hnz
          simp [f', hz]
        refine ⟨π * ρ, fun c => sg (ρ c) * ε c, f', uSeq', kNews', hsg',
          fun k => (hwt_f' k).trans (hf_wt k), htern', hcore',
          by dsimp only [uSeq']; simpa using hu0, fun _ => by simp [uSeq', hw0_le],
          fun k hk => by
            have hk0 : k = tFin := Fin.ext (by omega)
            subst hk0; dsimp only [uSeq', kNews']; simp only [htFin_val, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]
            have h0u : uSeq ⟨0, by omega⟩ = 0 := hu0
            rw [h0u, zero_add],
          fun k hk => by
            have hk0 : k = tFin := Fin.ext (by omega)
            subst hk0; dsimp only [uSeq', kNews']; simp only [htFin_val, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]
            have h0u : uSeq ⟨0, by omega⟩ = 0 := hu0
            rw [h0u]; exact ⟨le_rfl, by omega⟩,
          fun k hk c hlo hhi => by
            have hk0 : k = tFin := Fin.ext (by omega)
            subst hk0; dsimp only [uSeq'] at hhi; simp only [htFin_val, ↓reduceIte] at hhi; exact hf'0_pos c hhi,
          fun k hk c hlo => by
            have hk0 : k = tFin := Fin.ext (by omega)
            subst hk0; dsimp only [uSeq'] at hlo; simp only [htFin_val, ↓reduceIte] at hlo; exact hf'0_zero c hlo,
          fun _ c hc => by
            simp only [uSeq', ↓reduceIte] at hc
            exact ⟨tFin, by rw [htFin_val]; exact Nat.zero_lt_one, by rw [hf'0_pos c hc]; omega⟩,
          fun _ hr0 => by
            have : (⟨0, hr0⟩ : Fin r) = tFin := rfl
            rw [this]; exact ⟨by simp [uSeq'], hf'0_pos, hf'0_zero⟩,
          fun ht2 => by omega, fun _ h2 hk => by omega, fun _ h2 hk => by omega, fun _ h2 hk => by omega⟩
      · by_cases ht1 : t = 1
        · -- STEP `t = 1`: canonicalize row 1!
          subst ht1
          have hr0 : 0 < r := by omega
          obtain ⟨hu1_eq, hf0_pos, hf0_zero⟩ := hrow0_old le_rfl hr0
          -- Count `+1` and `-1` of `f 1` on `[0, u1)`
          set u1 := uSeq ⟨1, by omega⟩
          have hu1_le : u1 ≤ a := hut_le'
          let posSet := Finset.univ.filter fun c : Fin a => c.1 < u1 ∧ f tFin c = 1
          let negSet := Finset.univ.filter fun c : Fin a => c.1 < u1 ∧ f tFin c = -1
          -- If `negSet.card > posSet.card`, negate row 1!
          let s1 : ℤ := if posSet.card < negSet.card then -1 else 1
          have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp only [s1]; split_ifs <;> simp
          let f1 : Fin r → Fin a → ℤ := fun k c => if k = tFin then s1 * f k c else f k c
          have hf1_0 : f1 ⟨0, hr0⟩ = f ⟨0, hr0⟩ := by funext c; simp [f1, tFin]
          -- Helper: row sign-flip of row `tFin` preserves `hf_core`!
          have hf1_core :
              let vCur : Fin a → ℕ := fun c => v0 (π c)
              let fU : Fin r → Fin a → ℤ := fun k c => sg c * f1 k c
              (∀ k : Fin r, fU k ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z))) ∧
              LinearIndependent ℚ (fun k : Fin r => vecQ (fU k)) ∧
              Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k)) =
                Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => h0 k (π c))) ∧
              (∀ x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)),
                vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k))) ∧
              (∀ (j : Fin r) (x : Fin a → ℤ),
                x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)) →
                vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU ⟨k.1, by omega⟩)) →
                l1Weight (fU j) ≤ l1Weight x) := by
            rcases hf_core with ⟨h1, h2, h3, h4, h5⟩
            have hspan_sub : ∀ m : ℕ, (hm : m ≤ r) →
                Submodule.span ℚ (Set.range fun k : Fin m => vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c)) =
                Submodule.span ℚ (Set.range fun k : Fin m => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) := by
              intro m hm
              apply le_antisymm <;> (rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩)
              · by_cases hk : (⟨k.1, by omega⟩ : Fin r) = tFin
                · have hv : vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) =
                      (s1 : ℚ) • vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) := by
                    funext c; simp [vecQ, f1, hk]; ring
                  change vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) ∈ _
                  rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
                · have hv : vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) =
                      vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) := by funext c; simp [vecQ, f1, hk]
                  change vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) ∈ _
                  rw [hv]; exact Submodule.subset_span ⟨k, rfl⟩
              · by_cases hk : (⟨k.1, by omega⟩ : Fin r) = tFin
                · have hv : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                      (s1 : ℚ) • vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) := by
                    funext c; simp [vecQ, f1, hk]
                    rcases hs1 with h | h <;> simp [h]
                  change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                  rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
                · have hv : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                      vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) := by funext c; simp [vecQ, f1, hk]
                  change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                  rw [hv]; exact Submodule.subset_span ⟨k, rfl⟩
            have hspan_full : Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => sg c * f1 k c)) =
                Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => sg c * f k c)) := hspan_sub r le_rfl
            refine ⟨?_, ?_, hspan_full.trans h3, fun x hx => hspan_full ▸ h4 x hx, ?_⟩
            · intro k
              by_cases hk : k = tFin
              · have heq : (fun c => sg c * f1 k c) = fun c => s1 * (sg c * f k c) := by
                  funext c; simp [f1, hk]; ring
                dsimp only; rw [heq]
                have hkO := h1 k; rw [Finset.mem_filter] at hkO ⊢
                refine ⟨?_, by rw [l1Weight_smul_sign hs1]; exact hkO.2⟩
                rw [mem_ternaryRels] at hkO ⊢
                refine ⟨fun c => ?_, ?_⟩
                · rcases hs1 with hs | hs <;> rcases hkO.1.1 c with h' | h' | h' <;> simp [hs, h']
                · calc ∑ c : Fin a, s1 * (sg c * f k c) * (v0 (π c) : ℤ)
                      = s1 * ∑ c : Fin a, sg c * f k c * (v0 (π c) : ℤ) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                    _ = 0 := by rw [hkO.1.2, mul_zero]
              · simpa [f1, hk] using h1 k
            · rw [Fintype.linearIndependent_iff] at h2 ⊢
              intro c hc
              let c' : Fin r → ℚ := fun k => if k = tFin then c k * (s1 : ℚ) else c k
              have hc' : ∑ k : Fin r, c' k • vecQ (fun i => sg i * f k i) = 0 := by
                rw [← hc]; refine Finset.sum_congr rfl fun k _ => ?_
                funext i; by_cases hk : k = tFin <;> simp [c', f1, vecQ, hk]; ring
              have h0c := h2 c' hc'
              intro k
              have hk0 := h0c k
              by_cases hk : k = tFin
              · subst hk; simp only [c', ↓reduceIte] at hk0
                rcases hs1 with hs | hs
                · rw [hs, Int.cast_one, mul_one] at hk0; exact hk0
                · rw [hs, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_eq_zero] at hk0; exact hk0
              · simpa [c', hk] using hk0
            · intro j x hx hnot
              rw [hspan_sub j.1 (by omega)] at hnot
              have hle := h5 j x hx hnot
              by_cases hj : j = tFin
              · have heq : (fun c => sg c * f1 j c) = fun c => s1 * (sg c * f j c) := by
                  funext c; simp [f1, hj]; ring
                dsimp only; rwa [heq, l1Weight_smul_sign hs1]
              · simpa [f1, hj] using hle
          -- Now `f1 1` has `m ≤ p` on `[0, u1)`!
          set P1 := Finset.univ.filter fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1 ∧ f1 tFin c = 1
          set M1 := Finset.univ.filter fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1 ∧ f1 tFin c = -1
          have hm_le_p : M1.card ≤ P1.card := by
            have hP : P1.card = if posSet.card < negSet.card then negSet.card else posSet.card := by
              by_cases hlt : posSet.card < negSet.card
              · simp only [hlt, ↓reduceIte]; congr 1; ext c
                simp only [P1, negSet, f1, s1, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                  true_and, Nat.zero_le, true_and]
                omega
              · simp only [hlt, ↓reduceIte]; congr 1; ext c
                simp only [P1, posSet, f1, s1, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                  true_and, Nat.zero_le, true_and, one_mul]
            have hM : M1.card = if posSet.card < negSet.card then posSet.card else negSet.card := by
              by_cases hlt : posSet.card < negSet.card
              · simp only [hlt, ↓reduceIte]; congr 1; ext c
                simp only [M1, posSet, f1, s1, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                  true_and, Nat.zero_le, true_and]
                omega
              · simp only [hlt, ↓reduceIte]; congr 1; ext c
                simp only [M1, negSet, f1, s1, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                  true_and, Nat.zero_le, true_and, one_mul]
            rw [hP, hM]; split_ifs <;> omega
          -- Permute `[0, u1)` in two stages: first put `f1 1 = 1` on `[0, p)`, then put `f1 1 = -1` on `[p, p+m)`!
          obtain ⟨ρ1, hρ1_out, hρ1_in, hρ1_notin, hρ1_int⟩ :=
            exists_perm_interval_partition (Nat.zero_le u1) hu1_le (fun c : Fin a => f1 tFin c = 1)
          set p := P1.card
          have hp_le_u1 : p ≤ u1 := by
            have hsub : P1 ⊆ Finset.univ.filter (fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1) := fun c hc => by
              simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
            calc p ≤ (Finset.univ.filter (fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1)).card := Finset.card_le_card hsub
              _ = u1 := by simpa using finset_filter_interval_card a 0 u1 (Nat.zero_le _) hu1_le
          obtain ⟨ρ2, hρ2_out, hρ2_in, hρ2_notin, hρ2_int⟩ :=
            exists_perm_interval_partition hp_le_u1 hu1_le (fun c : Fin a => f1 tFin (ρ1 c) = -1)
          set M1' := Finset.univ.filter fun c : Fin a => p ≤ c.1 ∧ c.1 < u1 ∧ f1 tFin (ρ1 c) = -1
          have hM1'_card : M1'.card = M1.card := by
            refine Finset.card_bij (fun c _ => ρ1 c) ?_ (fun _ _ _ _ h => ρ1.injective h) ?_
            · intro c hc
              simp only [M1', Finset.mem_filter, Finset.mem_univ, true_and] at hc
              have hint := hρ1_int c (Nat.zero_le _) hc.2.1
              simp only [M1, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Nat.zero_le _, hint.2, hc.2.2⟩
            · intro y hy
              simp only [M1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨ρ1.symm y, ?_, by simp⟩
              have hlt_u1 : (ρ1.symm y).1 < u1 := by
                by_contra hge
                have := hρ1_out (ρ1.symm y) (Or.inr (by omega))
                simp at this; omega
              have hge_p : p ≤ (ρ1.symm y).1 := by
                by_contra hlt
                have h1 := hρ1_in (ρ1.symm y) (Nat.zero_le _) (by omega)
                simp [hy.2.2] at h1
              simp only [M1', Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hge_p, hlt_u1, by simpa using hy.2.2⟩
          -- Third permutation `ρ3` on `[u1, a)`: put `supp(f1 1) ∩ [u1, a)` on `[u1, u1 + kNew1)`!
          obtain ⟨ρ3, hρ3_out, hρ3_in, hρ3_notin, hρ3_int⟩ :=
            exists_perm_interval_partition hu1_le le_rfl (fun c : Fin a => f1 tFin c ≠ 0)
          set New1 := Finset.univ.filter fun c : Fin a => u1 ≤ c.1 ∧ c.1 < a ∧ f1 tFin c ≠ 0
          set m := M1.card
          set kNew1 := New1.card
          have hpm_le_u1 : p + m ≤ u1 := by
            have hdisj : Disjoint P1 M1 := by
              rw [Finset.disjoint_left]; intro c h1 h2
              simp only [P1, M1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            have hsub : P1 ∪ M1 ⊆ Finset.univ.filter (fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1) := by
              intro c hc; simp only [Finset.mem_union, P1, M1, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              rcases hc with h | h <;> exact ⟨h.1, h.2.1⟩
            calc p + m = (P1 ∪ M1).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (Finset.univ.filter (fun c : Fin a => 0 ≤ c.1 ∧ c.1 < u1)).card := Finset.card_le_card hsub
              _ = u1 := by simpa using finset_filter_interval_card a 0 u1 (Nat.zero_le _) hu1_le
          have huk_le : u1 + kNew1 ≤ a := by
            have hsub : New1 ⊆ Finset.univ.filter (fun c : Fin a => u1 ≤ c.1 ∧ c.1 < a) := fun c hc => by
              simp only [New1, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
            have hc := finset_filter_interval_card a u1 a hu1_le le_rfl
            have : kNew1 ≤ a - u1 := (Finset.card_le_card hsub).trans (le_of_eq hc)
            omega
          have hwt1_eq : p + m + kNew1 = l1Weight (h tFin) := by
            have hf1_wt : l1Weight (f1 tFin) = l1Weight (h tFin) := by
              rw [← hf_wt tFin]
              simpa [f1] using l1Weight_smul_sign hs1 (f tFin)
            rw [← hf1_wt]; unfold l1Weight
            have htern1 : ∀ c : Fin a, f1 tFin c = 1 ∨ f1 tFin c = -1 ∨ f1 tFin c = 0 := fun c => by
              dsimp only [f1]; simp only [↓reduceIte]
              rcases hs1 with hs | hs <;> rcases hf_tern tFin c with h' | h' | h' <;> simp [hs, h']
            have hdisj1 : Disjoint P1 M1 := by
              rw [Finset.disjoint_left]; intro c h1 h2
              simp only [P1, M1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            have hdisj2 : Disjoint (P1 ∪ M1) New1 := by
              rw [Finset.disjoint_left]; intro c h1 h2
              simp only [Finset.mem_union, P1, M1, New1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with h1 | h1 <;> omega
            have hun : (P1 ∪ M1) ∪ New1 = Finset.univ.filter (fun c : Fin a => f1 tFin c ≠ 0) := by
              ext c
              simp only [Finset.mem_union, P1, M1, New1, Finset.mem_filter, Finset.mem_univ, true_and,
                Nat.zero_le, c.2, true_and]
              rcases htern1 c with h' | h' | h' <;> by_cases hcu : c.1 < u1 <;>
                simp [h', hcu, show u1 ≤ c.1 ↔ ¬c.1 < u1 by omega]
            have hsum_card : ∑ c : Fin a, (f1 tFin c).natAbs =
                (Finset.univ.filter (fun c : Fin a => f1 tFin c ≠ 0)).card := by
              have h1 : ∀ c : Fin a, (f1 tFin c).natAbs = if f1 tFin c ≠ 0 then 1 else 0 := fun c => by
                rcases htern1 c with h' | h' | h' <;> simp [h']
              simp_rw [h1, ← Finset.card_filter]
            rw [hsum_card, ← hun, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
          let ρ : Equiv.Perm (Fin a) := ρ1 * ρ2 * ρ3
          let ε : Fin a → ℤ := fun c => if u1 ≤ c.1 ∧ f1 tFin (ρ c) = -1 then -1 else 1
          have hε : ∀ c, ε c = 1 ∨ ε c = -1 := fun c => by dsimp only [ε]; split_ifs <;> simp
          have htern_f1 : ∀ k c, f1 k c = 1 ∨ f1 k c = -1 ∨ f1 k c = 0 := fun k c => by
            dsimp only [f1]; split_ifs
            · rcases hs1 with hs | hs <;> rcases hf_tern k c with h' | h' | h' <;> simp [hs, h']
            · exact hf_tern k c
          obtain ⟨hsg', hwt_f', htern', hcore'⟩ := hcol_pres π ρ sg ε f1 hsg hε htern_f1 hf1_core
          let f' : Fin r → Fin a → ℤ := fun k c => ε c * f1 k (ρ c)
          let uSeq' : Fin (r + 1) → ℕ := fun i => if i.1 = 2 then u1 + kNew1 else uSeq i
          let kNews' : Fin r → ℕ := fun k => if k.1 = 1 then kNew1 else kNews k
          -- Evaluate `ρ c` on each sub-interval!
          have hρ_lt_u1 : ∀ c : Fin a, c.1 < u1 → ρ c = ρ1 (ρ2 c) ∧ (ρ c).1 < u1 := fun c hc => by
            have h3 : ρ3 c = c := hρ3_out c (Or.inl hc)
            have h2_lt : (ρ2 c).1 < u1 := by
              by_cases hp' : c.1 < p
              · rw [hρ2_out c (Or.inl hp')]; omega
              · exact (hρ2_int c (by omega) hc).2
            have h1_lt : (ρ1 (ρ2 c)).1 < u1 := (hρ1_int (ρ2 c) (Nat.zero_le _) h2_lt).2
            exact ⟨by simp [ρ, h3], by simp [ρ, h3, h1_lt]⟩
          have hρ_ge_u1 : ∀ c : Fin a, u1 ≤ c.1 → ρ c = ρ3 c ∧ u1 ≤ (ρ c).1 := fun c hc => by
            have h3_ge : u1 ≤ (ρ3 c).1 := (hρ3_int c hc c.2).1
            have h2 : ρ2 (ρ3 c) = ρ3 c := hρ2_out (ρ3 c) (Or.inr h3_ge)
            have h1 : ρ1 (ρ3 c) = ρ3 c := hρ1_out (ρ3 c) (Or.inr h3_ge)
            exact ⟨by simp [ρ, h2, h1], by simp [ρ, h2, h1, h3_ge]⟩
          -- Row 0 is COMPLETELY UNCHANGED!
          have hf'0 : ∀ c : Fin a, f' ⟨0, hr0⟩ c = f ⟨0, hr0⟩ c := fun c => by
            dsimp only [f']
            by_cases hcu : c.1 < u1
            · have hε1 : ε c = 1 := by simp [ε, show ¬(u1 ≤ c.1) by omega]
              rw [hε1, one_mul, hf1_0, hf0_pos (ρ c) (by rw [← hu1_eq]; exact (hρ_lt_u1 c hcu).2),
                hf0_pos c (by rw [← hu1_eq]; exact hcu)]
            · have hge := (hρ_ge_u1 c (by omega)).2
              rw [hf1_0, hf0_zero (ρ c) (by rw [← hu1_eq]; exact hge), mul_zero,
                hf0_zero c (by rw [← hu1_eq]; omega)]
          -- Row 1 entries on all 5 intervals!
          have hf'1_p : ∀ c : Fin a, c.1 < p → f' tFin c = 1 := fun c hc => by
            have hcu : c.1 < u1 := by omega
            have hε1 : ε c = 1 := by simp [ε, show ¬(u1 ≤ c.1) by omega]
            have h2 : ρ2 c = c := hρ2_out c (Or.inl hc)
            rw [show f' tFin c = ε c * f1 tFin (ρ c) from rfl, hε1, one_mul, (hρ_lt_u1 c hcu).1, h2]
            exact hρ1_in c (Nat.zero_le _) (by omega)
          have hf'1_m : ∀ c : Fin a, p ≤ c.1 → c.1 < p + m → f' tFin c = -1 := fun c h1 h2 => by
            have hcu : c.1 < u1 := by omega
            have hε1 : ε c = 1 := by simp [ε, show ¬(u1 ≤ c.1) by omega]
            rw [show f' tFin c = ε c * f1 tFin (ρ c) from rfl, hε1, one_mul, (hρ_lt_u1 c hcu).1]
            exact hρ2_in c h1 (by rw [hM1'_card]; exact h2)
          have hf'1_z : ∀ c : Fin a, p + m ≤ c.1 → c.1 < u1 → f' tFin c = 0 := fun c h1 h2 => by
            have hε1 : ε c = 1 := by simp [ε, show ¬(u1 ≤ c.1) by omega]
            rw [show f' tFin c = ε c * f1 tFin (ρ c) from rfl, hε1, one_mul, (hρ_lt_u1 c h2).1]
            have hne_m1 : f1 tFin (ρ1 (ρ2 c)) ≠ -1 := hρ2_notin c (by rw [hM1'_card]; exact h1) h2
            have hge_p : p ≤ (ρ2 c).1 := (hρ2_int c (by omega) h2).1
            have hlt_u1 : (ρ2 c).1 < u1 := (hρ2_int c (by omega) h2).2
            have hne_1 : f1 tFin (ρ1 (ρ2 c)) ≠ 1 := hρ1_notin (ρ2 c) (by omega) hlt_u1
            rcases htern_f1 tFin (ρ1 (ρ2 c)) with h' | h' | h' <;> tauto
          have hf'1_new : ∀ c : Fin a, u1 ≤ c.1 → c.1 < u1 + kNew1 → f' tFin c = 1 := fun c h1 h2 => by
            have hnz : f1 tFin (ρ c) ≠ 0 := by rw [(hρ_ge_u1 c h1).1]; exact hρ3_in c h1 h2
            dsimp only [f', ε]
            rcases htern_f1 tFin (ρ c) with h' | h' | h' <;> simp [h1, h'] at hnz ⊢
          have hf'1_hi : ∀ c : Fin a, u1 + kNew1 ≤ c.1 → f' tFin c = 0 := fun c h1 => by
            have hz : f1 tFin (ρ c) = 0 := by
              rw [(hρ_ge_u1 c (by omega)).1]
              by_contra hnz; exact hρ3_notin c h1 c.2 hnz
            simp [f', hz]
          refine ⟨π * ρ, fun c => sg (ρ c) * ε c, f', uSeq', kNews', hsg',
            fun k => by
              rw [hwt_f' k]
              by_cases hk : k = tFin
              · rw [← hf_wt k]; simpa [f1, hk] using l1Weight_smul_sign hs1 (f k)
              · simpa [f1, hk] using hf_wt k,
            htern', hcore',
            by dsimp only [uSeq']; simpa using hu0, fun _ => by simp [uSeq', huk_le],
            fun k hk => by
              by_cases hk0 : k.1 = 0
              · have := hu_step k (by omega)
                dsimp only [uSeq', kNews']; simp only [hk0, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
                  show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
                simpa [hk0] using this
              · have hk1 : k.1 = 1 := by omega
                have hkf : k = tFin := Fin.ext hk1
                subst hkf; dsimp only [uSeq', kNews']; simp only [htFin_val, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl,
            fun k hk => by
              by_cases hk0 : k.1 = 0
              · have := hk_le k (by omega)
                dsimp only [uSeq', kNews']; simp only [hk0, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
                simpa [hk0] using this
              · have hk1 : k.1 = 1 := by omega
                have hkf : k = tFin := Fin.ext hk1
                subst hkf; dsimp only [uSeq', kNews']; simp only [htFin_val, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
                exact ⟨by omega, huk_le⟩,
            fun k hk c hlo hhi => by
              by_cases hk0 : k.1 = 0
              · have hke : k = ⟨0, hr0⟩ := Fin.ext hk0
                subst hke; rw [hf'0 c]; simp only [uSeq', show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlo hhi
                exact hrow_new ⟨0, hr0⟩ (by omega) c hlo hhi
              · have hk1 : k = tFin := Fin.ext (by omega)
                subst hk1; dsimp only [uSeq'] at hlo hhi; simp only [htFin_val, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlo hhi
                exact hf'1_new c hlo hhi,
            fun k hk c hlo => by
              by_cases hk0 : k.1 = 0
              · have hke : k = ⟨0, hr0⟩ := Fin.ext hk0
                subst hke; rw [hf'0 c]; simp only [uSeq', show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlo
                exact hrow_hi ⟨0, hr0⟩ (by omega) c hlo
              · have hk1 : k = tFin := Fin.ext (by omega)
                subst hk1; dsimp only [uSeq'] at hlo; simp only [htFin_val, ↓reduceIte] at hlo
                exact hf'1_hi c hlo,
            fun _ c hc => by
              simp only [uSeq', ↓reduceIte] at hc
              by_cases hcu : c.1 < u1
              · exact ⟨⟨0, hr0⟩, Nat.zero_lt_two, by rw [hf'0 c, hf0_pos c (by rw [← hu1_eq]; exact hcu)]; omega⟩
              · exact ⟨tFin, by rw [htFin_val]; omega, by rw [hf'1_new c (by omega) hc]; omega⟩,
            fun _ hr0' => by
              have h0eq : (⟨0, hr0'⟩ : Fin r) = ⟨0, hr0⟩ := rfl
              rw [h0eq]
              exact ⟨by dsimp only [uSeq']; simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact hu1_eq,
                     fun c hc => by rw [hf'0 c]; exact hf0_pos c hc,
                     fun c hc => by rw [hf'0 c]; exact hf0_zero c hc⟩,
            fun _ hr1' => by
              have h1eq : (⟨1, hr1'⟩ : Fin r) = tFin := rfl
              rw [h1eq]
              refine ⟨p, m, ?_, hm_le_p, ?_, hf'1_p, hf'1_m, ?_⟩
              · dsimp only [kNews']; simp only [htFin_val, ↓reduceIte]; omega
              · simpa [uSeq'] using hpm_le_u1
              · intro c h1 h2; simp only [uSeq', show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at h2
                exact hf'1_z c h1 h2,
            fun _ h2 hk => by omega, fun _ h2 hk => by omega, fun _ h2 hk => by omega⟩
        · -- STEP `t ≥ 2`: simultaneous run-lex + block + firstNz + new-coord canonicalization!
          have ht2 : 2 ≤ t := by omega
          by_cases hkNew0 : ∀ c : Fin a, ut ≤ c.1 → f tFin c = 0
          · -- SUBCASE A (`kNew_t = 0`): maximize `(q, s, ρ)` over `InRun t × {±1} × rowStab t f`!
            let InRun (q : Fin r) : Prop :=
              t ≤ q.1 ∧ ∀ j : Fin r, t ≤ j.1 → j.1 ≤ q.1 →
                l1Weight (f j) = l1Weight (f tFin) ∧ ∀ c : Fin a, ut ≤ c.1 → f j c = 0
            let Cand := { p : Fin r × Bool × Equiv.Perm (Fin a) // InRun p.1 ∧ p.2.2 ∈ rowStab t f }
            have hCand_ne : Nonempty Cand :=
              ⟨⟨(tFin, false, 1), ⟨le_rfl, fun j h1 h2 => by
                have hj : j = tFin := Fin.ext (by rw [htFin_val] at h2 ⊢; omega); subst hj; exact ⟨rfl, hkNew0⟩⟩, rowStab_one t f⟩⟩
            let sOf (b : Bool) : ℤ := if b then -1 else 1
            let keyOf (x : Cand) : Fin a → ℤ := fun c => sOf x.1.2.1 * f x.1.1 (x.1.2.2 c)
            obtain ⟨xStar, hxStar_max⟩ := exists_vecLex_max keyOf
            let qStar : Fin r := xStar.1.1
            let sStar : ℤ := sOf xStar.1.2.1
            let ρStar : Equiv.Perm (Fin a) := xStar.1.2.2
            have hqStar_run : InRun qStar := xStar.2.1
            have hρStar_stab : ρStar ∈ rowStab t f := xStar.2.2
            have hsStar : sStar = 1 ∨ sStar = -1 := by dsimp only [sStar, sOf]; cases xStar.1.2.1 <;> simp
            -- Swap rows `tFin` and `qStar`, scale row `tFin` by `sStar`, and apply col perm `ρStar`!
            let σ : Equiv.Perm (Fin r) := Equiv.swap tFin qStar
            let fSwap : Fin r → Fin a → ℤ := fun k c =>
              (if k = tFin then sStar else 1) * f (σ k) c
            let f' : Fin r → Fin a → ℤ := fun k c => fSwap k (ρStar c)
            -- First prove `fSwap` preserves weights, ternary, `hf_core`, and rows `0..t-1`!
            have hσ_fix_lt : ∀ j : Fin r, j.1 < t → σ j = j := fun j hj =>
              Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; have := hqStar_run.1; omega)
            have hσ_wt : ∀ k : Fin r, l1Weight (f (σ k)) = l1Weight (f k) := fun k => by
              by_cases hkt : k = tFin
              · subst hkt; simp [σ, (hqStar_run.2 qStar hqStar_run.1 le_rfl).1]
              · by_cases hkq : k = qStar
                · subst hkq; simp [σ, (hqStar_run.2 qStar hqStar_run.1 le_rfl).1]
                · simp [σ, Equiv.swap_apply_of_ne_of_ne hkt hkq]
            have hfSwap_wt : ∀ k : Fin r, l1Weight (fSwap k) = l1Weight (f k) := fun k => by
              have hsign : (if k = tFin then sStar else 1) = 1 ∨ (if k = tFin then sStar else 1) = -1 := by
                split_ifs; exact hsStar; exact Or.inl rfl
              rw [show fSwap k = fun c => (if k = tFin then sStar else 1) * f (σ k) c from rfl,
                l1Weight_smul_sign hsign, hσ_wt k]
            have hfSwap_tern : ∀ k c, fSwap k c = 1 ∨ fSwap k c = -1 ∨ fSwap k c = 0 := fun k c => by
              dsimp only [fSwap]
              have hsign : (if k = tFin then sStar else 1) = 1 ∨ (if k = tFin then sStar else 1) = -1 := by
                split_ifs; exact hsStar; exact Or.inl rfl
              rcases hsign with h1 | h1 <;> rcases hf_tern (σ k) c with h2 | h2 | h2 <;> simp [h1, h2]
            have hfSwap_core :
                let vCur : Fin a → ℕ := fun c => v0 (π c)
                let fU : Fin r → Fin a → ℤ := fun k c => sg c * fSwap k c
                (∀ k : Fin r, fU k ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z))) ∧
                LinearIndependent ℚ (fun k : Fin r => vecQ (fU k)) ∧
                Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k)) =
                  Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => h0 k (π c))) ∧
                (∀ x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)),
                  vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k))) ∧
                (∀ (j : Fin r) (x : Fin a → ℤ),
                  x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)) →
                  vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU ⟨k.1, by omega⟩)) →
                  l1Weight (fU j) ≤ l1Weight x) := by
              rcases hf_core with ⟨h1, h2, h3, h4, h5⟩
              have hspan_full : Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => sg c * fSwap k c)) =
                  Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => sg c * f k c)) := by
                apply le_antisymm <;> (rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩)
                · have hv : vecQ (fun c => sg c * fSwap k c) =
                      ((if k = tFin then sStar else 1 : ℤ) : ℚ) • vecQ (fun c => sg c * f (σ k) c) := by
                    funext c; by_cases hk : k = tFin
                    · simp [vecQ, fSwap, hk]; ring
                    · simp [vecQ, fSwap, hk]
                  change vecQ (fun c => sg c * fSwap k c) ∈ _
                  rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ k, rfl⟩)
                · have hv : vecQ (fun c => sg c * f k c) =
                      ((if σ k = tFin then sStar else 1 : ℤ) : ℚ) • vecQ (fun c => sg c * fSwap (σ k) c) := by
                    funext c; simp only [vecQ, fSwap, Pi.smul_apply, smul_eq_mul]
                    have hss : σ (σ k) = k := Equiv.swap_apply_self tFin qStar k
                    rw [hss]; split_ifs
                    · rcases hsStar with hs | hs <;> simp [hs]
                    · simp
                  change vecQ (fun c => sg c * f k c) ∈ _
                  rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ k, rfl⟩)
              refine ⟨?_, ?_, hspan_full.trans h3, fun x hx => hspan_full ▸ h4 x hx, ?_⟩
              · intro k
                have hsign : (if k = tFin then sStar else 1) = 1 ∨ (if k = tFin then sStar else 1) = -1 := by
                  split_ifs; exact hsStar; exact Or.inl rfl
                have heq : (fun c => sg c * fSwap k c) = fun c => (if k = tFin then sStar else 1) * (sg c * f (σ k) c) := by
                  funext c; by_cases hk : k = tFin
                  · simp [fSwap, hk]; ring
                  · simp [fSwap, hk]
                dsimp only; rw [heq]
                have hkO := h1 (σ k); rw [Finset.mem_filter] at hkO ⊢
                refine ⟨?_, by rw [l1Weight_smul_sign hsign]; exact hkO.2⟩
                rw [mem_ternaryRels] at hkO ⊢
                refine ⟨fun c => ?_, ?_⟩
                · rcases hsign with hs | hs <;> rcases hkO.1.1 c with h' | h' | h' <;> simp [hs, h']
                · calc ∑ c : Fin a, (if k = tFin then sStar else 1) * (sg c * f (σ k) c) * (v0 (π c) : ℤ)
                      = (if k = tFin then sStar else 1) * ∑ c : Fin a, sg c * f (σ k) c * (v0 (π c) : ℤ) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                    _ = 0 := by rw [hkO.1.2, mul_zero]
              · rw [Fintype.linearIndependent_iff] at h2 ⊢
                intro c hc
                let c' : Fin r → ℚ := fun k => c (σ k) * ((if σ k = tFin then sStar else 1 : ℤ) : ℚ)
                have hc' : ∑ k : Fin r, c' k • vecQ (fun i => sg i * f k i) = 0 := by
                  rw [← hc]
                  rw [← Equiv.sum_comp σ (fun k => c k • vecQ (fun i => sg i * fSwap k i))]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  funext i
                  have hss : σ (σ k) = k := Equiv.swap_apply_self tFin qStar k
                  simp only [c', Pi.smul_apply, smul_eq_mul, vecQ, fSwap, hss]
                  push_cast; ring
                have h0c := h2 c' hc'
                intro k
                have hk0 := h0c (σ k)
                have hss : σ (σ k) = k := Equiv.swap_apply_self tFin qStar k
                simp only [c', hss] at hk0
                split_ifs at hk0
                · rcases hsStar with hs | hs <;> simp [hs] at hk0 <;> exact hk0
                · simpa using hk0
              · intro j x hx hnot
                -- Three ranges for `j`: `j < t`, `t ≤ j ≤ qStar`, `qStar < j`!
                have hU_wt : l1Weight (fun c => sg c * fSwap j c) = l1Weight (f j) := by
                  have h1' : l1Weight (fun c => sg c * fSwap j c) = l1Weight (fSwap j) := by
                    simpa using l1Weight_signed_perm 1 sg hsg (fSwap j)
                  rw [h1', hfSwap_wt j]
                have hU_wt_orig : ∀ m : Fin r, l1Weight (fun c => sg c * f m c) = l1Weight (f m) := fun m => by
                  simpa using l1Weight_signed_perm 1 sg hsg (f m)
                rw [hU_wt]
                by_cases hj_lt : j.1 < t
                · have hsp_eq : Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c)) =
                      Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) := by
                    congr 1; ext z; simp only [Set.mem_range]; refine exists_congr fun k => ?_
                    have hk_ne : (⟨k.1, by omega⟩ : Fin r) ≠ tFin := fun h => by
                      have := congrArg Fin.val h; dsimp only at this; rw [htFin_val] at this; omega
                    have hsk : σ ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := hσ_fix_lt _ (by dsimp; omega)
                    simp [fSwap, hk_ne, hsk]
                  rw [hsp_eq] at hnot
                  have := h5 j x hx hnot
                  rwa [hU_wt_orig j] at this
                · by_cases hj_le : j.1 ≤ qStar.1
                  · -- `t ≤ j ≤ qStar`: `l1Weight (f j) = l1Weight (f tFin)` and `span(0..t-1) ⊆ span(fSwap 0..j-1)`!
                    have hsub : Submodule.span ℚ (Set.range fun k : Fin t => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) ≤
                        Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c)) := by
                      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
                      have hk_ne : (⟨k.1, by omega⟩ : Fin r) ≠ tFin := fun h => by
                        have := congrArg Fin.val h; dsimp only at this; rw [htFin_val] at this; omega
                      have hsk : σ ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := hσ_fix_lt _ k.2
                      have heq : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                          vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c) := by funext c; simp [fSwap, hk_ne, hsk]
                      change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                      rw [heq]; exact Submodule.subset_span ⟨⟨k.1, by omega⟩, rfl⟩
                    have hnot_t : vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin t => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) :=
                      fun hm => hnot (hsub hm)
                    have hle := h5 tFin x hx hnot_t
                    rw [hU_wt_orig tFin] at hle
                    rw [(hqStar_run.2 j (by omega) hj_le).1]; exact hle
                  · -- `qStar < j`: `σ` maps `{0..j-1}` onto `{0..j-1}`, so spans are IDENTICAL!
                    have hsp_eq : Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c)) =
                        Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) := by
                      apply le_antisymm <;> (rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩)
                      · have hlt_j : (σ ⟨k.1, by omega⟩).1 < j.1 := by
                          by_cases h1' : (⟨k.1, by omega⟩ : Fin r) = tFin
                          · rw [h1']; simp [σ]; omega
                          · by_cases h2' : (⟨k.1, by omega⟩ : Fin r) = qStar
                            · rw [h2']; simp [σ]; omega
                            · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']; exact k.2
                        have hv : vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c) =
                            ((if (⟨k.1, by omega⟩ : Fin r) = tFin then sStar else 1 : ℤ) : ℚ) •
                              vecQ (fun c => sg c * f ⟨(σ ⟨k.1, by omega⟩).1, by omega⟩ c) := by
                          funext c; by_cases hk : (⟨k.1, by omega⟩ : Fin r) = tFin
                          · simp [vecQ, fSwap, hk]; ring
                          · simp [vecQ, fSwap, hk]
                        change vecQ (fun c => sg c * fSwap ⟨k.1, by omega⟩ c) ∈ _
                        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(σ ⟨k.1, by omega⟩).1, hlt_j⟩, rfl⟩)
                      · have hlt_j : (σ ⟨k.1, by omega⟩).1 < j.1 := by
                          by_cases h1' : (⟨k.1, by omega⟩ : Fin r) = tFin
                          · rw [h1']; simp [σ]; omega
                          · by_cases h2' : (⟨k.1, by omega⟩ : Fin r) = qStar
                            · rw [h2']; simp [σ]; omega
                            · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']; exact k.2
                        have hss : σ (σ ⟨k.1, by omega⟩) = ⟨k.1, by omega⟩ := Equiv.swap_apply_self tFin qStar _
                        have hv : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                            ((if σ ⟨k.1, by omega⟩ = tFin then sStar else 1 : ℤ) : ℚ) •
                              vecQ (fun c => sg c * fSwap ⟨(σ ⟨k.1, by omega⟩).1, by omega⟩ c) := by
                          funext c; simp only [vecQ, fSwap, Pi.smul_apply, smul_eq_mul]
                          have he : (⟨(σ ⟨k.1, by omega⟩).1, by omega⟩ : Fin r) = σ ⟨k.1, by omega⟩ := rfl
                          rw [he, hss]; split_ifs
                          · rcases hsStar with hs | hs <;> simp [hs]
                          · simp
                        change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(σ ⟨k.1, by omega⟩).1, hlt_j⟩, rfl⟩)
                    rw [hsp_eq] at hnot
                    have := h5 j x hx hnot
                    rwa [hU_wt_orig j] at this
            -- Apply col perm `ρStar` (with `ε = 1`) via `hcol_pres`!
            obtain ⟨hsg', hwt_f', htern', hcore'⟩ :=
              hcol_pres π ρStar sg (fun _ => 1) fSwap hsg (fun _ => Or.inl rfl) hfSwap_tern hfSwap_core
            -- Clean simplification: `f'` agrees with `f` on ALL rows `< t`!
            have hf'_lt : ∀ j : Fin r, j.1 < t → ∀ c : Fin a, f' j c = f j c := fun j hj c => by
              have hj_ne : j ≠ tFin := fun h => by rw [h] at hj; omega
              simp [f', fSwap, hj_ne, hσ_fix_lt j hj, hρStar_stab j hj c]
            -- `ρStar` maps `[0, ut)` to `[0, ut)` and `[ut, a)` to `[ut, a)`!
            have hρStar_lt : ∀ c : Fin a, c.1 < ut ↔ (ρStar c).1 < ut := fun c => by
              constructor
              · intro hc
                obtain ⟨j, hjt, hnz⟩ := hact_nz (by omega) c hc
                rw [← hρStar_stab j hjt c] at hnz
                by_contra hge
                exact hnz (hrow_hi j hjt (ρStar c) (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega))
              · intro hrc
                obtain ⟨j, hjt, hnz⟩ := hact_nz (by omega) (ρStar c) hrc
                rw [hρStar_stab j hjt c] at hnz
                by_contra hge
                exact hnz (hrow_hi j hjt c (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega))
            have hf't_eq : ∀ c : Fin a, f' tFin c = keyOf xStar c := fun c => by
              simp [f', fSwap, σ, keyOf, sStar, qStar, ρStar]
            have hf't_hi : ∀ c : Fin a, ut ≤ c.1 → f' tFin c = 0 := fun c hc => by
              rw [hf't_eq c]; dsimp only [keyOf]
              have hge : ut ≤ (ρStar c).1 := by
                by_contra hlt; have := (hρStar_lt c).mpr (by omega); omega
              rw [(hqStar_run.2 qStar hqStar_run.1 le_rfl).2 (ρStar c) hge, mul_zero]
            -- Key properties of `f' tFin` from `hxStar_max`!
            have hf't_max : ∀ q : Fin r, t ≤ q.1 →
                (∀ j : Fin r, t ≤ j.1 → j.1 ≤ q.1 →
                  l1Weight (f' j) = l1Weight (f' tFin) ∧ ∀ c : Fin a, ut ≤ c.1 → f' j c = 0) →
                ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ ρ ∈ rowStab t f',
                  ¬ vecLexLt a (f' tFin) (fun c => s * f' q (ρ c)) := by
              intro q hqt hrun' s hs ρ hρ
              -- Pull `(q, s, ρ)` back to `Cand`!
              have hρ_old : ρ ∈ rowStab t f := fun j hj c => by
                have := hρ j hj c; rwa [hf'_lt j hj (ρ c), hf'_lt j hj c] at this
              have hρ_comp : ρStar * ρ ∈ rowStab t f := rowStab_mul hρStar_stab hρ_old
              have hσq_run : InRun (σ q) := by
                have hwt_t : l1Weight (f' tFin) = l1Weight (f tFin) := by
                  have h1 : l1Weight (f' tFin) = l1Weight (fSwap tFin) := by
                    simpa [f'] using hwt_f' tFin
                  rw [h1, hfSwap_wt tFin]
                -- Notice every `j ∈ [t, q]` has `f' j` of weight `w_t` and zero on `[ut, a)`.
                -- Since `σ` swaps `tFin` and `qStar` (and `qStar` is ALREADY in `InRun`), BOTH `q` and `σ q`
                -- lie in `InRun`!
                by_cases hq_le : q.1 ≤ qStar.1
                · have hsq_le : (σ q).1 ≤ qStar.1 := by
                    by_cases h1 : q = tFin
                    · rw [h1]; simp [σ]
                    · by_cases h2 : q = qStar
                      · rw [h2]; simp [σ]; exact hqStar_run.1
                      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hq_le
                  have hsq_ge : t ≤ (σ q).1 := by
                    by_cases h1 : q = tFin
                    · rw [h1]; simp [σ]; exact hqStar_run.1
                    · by_cases h2 : q = qStar
                      · rw [h2]; simp [σ, htFin_val]
                      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hqt
                  exact ⟨hsq_ge, fun j hj1 hj2 => hqStar_run.2 j hj1 (le_trans hj2 hsq_le)⟩
                · -- `qStar < q`: `σ q = q`, and every `j ∈ [t, q]` is either `≤ qStar` (already in `InRun`) or `> qStar` (`σ j = j`, so `f j` matches `f' j`!)
                  have hsq_eq : σ q = q := Equiv.swap_apply_of_ne_of_ne
                    (fun h => by rw [h] at hq_le; have := hqStar_run.1; omega)
                    (fun h => by rw [h] at hq_le; omega)
                  rw [hsq_eq]
                  refine ⟨hqt, fun j hj1 hj2 => ?_⟩
                  by_cases hj_le : j.1 ≤ qStar.1
                  · exact hqStar_run.2 j hj1 hj_le
                  · have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne
                      (fun h => by rw [h] at hj_le; have := hqStar_run.1; omega)
                      (fun h => by rw [h] at hj_le; omega)
                    have hj_ne : j ≠ tFin := fun h => by rw [h] at hj_le; have := hqStar_run.1; omega
                    have hj' := hrun' j hj1 hj2
                    refine ⟨?_, ?_⟩
                    · have h1 : l1Weight (f' j) = l1Weight (fSwap j) := by simpa [f'] using hwt_f' j
                      rw [h1, hfSwap_wt j, hwt_t] at hj'; exact hj'.1
                    · intro c hc
                      have hrc_ge : ut ≤ (ρStar.symm c).1 := by
                        by_contra hlt
                        have := (hρStar_lt (ρStar.symm c)).mp (by omega)
                        simp at this; omega
                      have h0 := hj'.2 (ρStar.symm c) hrc_ge
                      simpa [f', fSwap, hj_ne, hσj] using h0
              let sEff : ℤ := s * (if q = tFin then sStar else 1)
              have hsEff : sEff = 1 ∨ sEff = -1 := by
                dsimp only [sEff]; split_ifs
                · rcases hs with h1 | h1 <;> rcases hsStar with h2 | h2 <;> simp [h1, h2]
                · simpa using hs
              let bEff : Bool := decide (sEff = -1)
              have hbEff : sOf bEff = sEff := by
                dsimp only [sOf, bEff]; rcases hsEff with h | h <;> simp [h]
              let y : Cand := ⟨(σ q, bEff, ρStar * ρ), hσq_run, hρ_comp⟩
              have hkey_eq : keyOf y = fun c => s * f' q (ρ c) := by
                funext c; dsimp only [keyOf, y, f', fSwap, Equiv.Perm.mul_apply]; rw [hbEff]; dsimp only [sEff]; ring
              have hmax := hxStar_max y
              rw [hkey_eq] at hmax
              rwa [show keyOf xStar = f' tFin from funext fun c => (hf't_eq c).symm] at hmax
            -- Deduce `firstNz = +1` and `blocksOk` for `f' tFin` directly from `hf't_max`!
            have hf't_fnz : l1Weight (h tFin) - 0 > 0 →
                ∃ c : Fin a, c.1 < ut ∧ (∀ j : Fin a, j.1 < c.1 → f' tFin j = 0) ∧ f' tFin c = 1 := by
              intro _
              have hwt_pos : 0 < l1Weight (f' tFin) := by
                have h1 : l1Weight (f' tFin) = l1Weight (fSwap tFin) := by simpa [f'] using hwt_f' tFin
                rw [h1, hfSwap_wt tFin, hf_wt tFin]; have := (hwt_ge3 tFin).1; omega
              have hex : ∃ i : ℕ, ∃ hi : i < a, f' tFin ⟨i, hi⟩ ≠ 0 := by
                by_contra hall; push Not at hall
                have : l1Weight (f' tFin) = 0 := Finset.sum_eq_zero fun c _ => by simp [hall c.1 c.2]
                omega
              set i0 := Nat.find hex
              obtain ⟨hi0, hne0⟩ := Nat.find_spec hex
              have hzero_lt : ∀ j : Fin a, j.1 < i0 → f' tFin j = 0 := fun j hj => by
                by_contra hne; exact Nat.find_min hex hj ⟨j.2, hne⟩
              have hi0_lt : i0 < ut := by
                by_contra hge; exact hne0 (hf't_hi ⟨i0, hi0⟩ (by dsimp; omega))
              have hpos : f' tFin ⟨i0, hi0⟩ = 1 := by
                have ht' : f' tFin ⟨i0, hi0⟩ = 1 ∨ f' tFin ⟨i0, hi0⟩ = -1 ∨ f' tFin ⟨i0, hi0⟩ = 0 := by
                  simpa [f'] using htern' tFin ⟨i0, hi0⟩
                rcases ht' with h1 | hm1 | h0
                · exact h1
                · exfalso
                  have hmax := hf't_max tFin le_rfl (fun j h1 h2 => by
                    have hj : j = tFin := Fin.ext (by rw [htFin_val] at h2 ⊢; omega); subst hj; exact ⟨rfl, hf't_hi⟩)
                    (-1) (Or.inr rfl) 1 (rowStab_one t f')
                  apply hmax
                  refine ⟨⟨i0, hi0⟩, fun j hj => by simp [hzero_lt j hj], ?_⟩
                  simp [hm1]
                · exact (hne0 h0).elim
              exact ⟨⟨i0, hi0⟩, hi0_lt, hzero_lt, hpos⟩
            have hf't_blk : ∀ c1 c2 : Fin a, c1.1 < c2.1 → c2.1 < ut →
                (∀ j : Fin r, j.1 < t → f' j c1 = f' j c2) → f' tFin c2 ≤ f' tFin c1 := by
              intro c1 c2 h12 hc2 heq
              by_contra hlt; push Not at hlt
              have hswap_stab : Equiv.swap c1 c2 ∈ rowStab t f' := fun j hj c => by
                by_cases h1 : c = c1
                · subst h1; simp [heq j hj]
                · by_cases h2 : c = c2
                  · subst h2; simp [heq j hj]
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hmax := hf't_max tFin le_rfl (fun j h1 h2 => by
                have hj : j = tFin := Fin.ext (by rw [htFin_val] at h2 ⊢; omega); subst hj; exact ⟨rfl, hf't_hi⟩)
                1 (Or.inl rfl) (Equiv.swap c1 c2) hswap_stab
              apply hmax
              refine ⟨c1, fun j hj => ?_, by simp [hlt]⟩
              have hne1 : j ≠ c1 := fun h => by rw [h] at hj; omega
              have hne2 : j ≠ c2 := fun h => by rw [h] at hj; omega
              simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            -- Update `uSeq`, `kNews` (`u_{t+1} = ut`, `kNews t = 0`)
            let uSeq' : Fin (r + 1) → ℕ := fun i => if i.1 = t + 1 then ut else uSeq i
            let kNews' : Fin r → ℕ := fun k => if k.1 = t then 0 else kNews k
            refine ⟨π * ρStar, fun c => sg (ρStar c) * 1, f', uSeq', kNews',
              by simpa using hsg',
              fun k => by
                have h1 : l1Weight (f' k) = l1Weight (fSwap k) := by simpa [f'] using hwt_f' k
                rw [h1, hfSwap_wt k, hf_wt k],
              by simpa [f'] using htern',
              by simpa [f'] using hcore',
              by dsimp only [uSeq']; simpa using hu0,
              fun _ => by simp [uSeq', hut_le'],
              fun k hk => by
                by_cases hkt : k.1 < t
                · simp [uSeq', kNews', show k.1 ≠ t + 1 by omega,
                    show k.1 ≠ t by omega, hu_step k hkt]
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq', kNews']; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte, Nat.add_zero]; rfl,
              fun k hk => by
                by_cases hkt : k.1 < t
                · simp [uSeq', kNews', show k.1 ≠ t + 1 by omega, show k.1 ≠ t by omega, hk_le k hkt]
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq', kNews']; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte, Nat.add_zero]
                  exact ⟨Nat.zero_le _, hut_le'⟩,
              fun k hk c hlo hhi => by
                by_cases hkt : k.1 < t
                · rw [hf'_lt k hkt c]
                  simp only [uSeq', show k.1 ≠ t + 1 by omega, show k.1 + 1 ≠ t + 1 by omega, ↓reduceIte] at hlo hhi
                  exact hrow_new k hkt c hlo hhi
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hlo hhi; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hlo hhi
                  dsimp only [ut] at hhi; omega,
              fun k hk c hlo => by
                by_cases hkt : k.1 < t
                · rw [hf'_lt k hkt c]
                  simp only [uSeq', show k.1 + 1 ≠ t + 1 by omega, ↓reduceIte] at hlo
                  exact hrow_hi k hkt c hlo
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hlo; simp only [htFin_val, ↓reduceIte] at hlo
                  exact hf't_hi c hlo,
              fun _ c hc => by
                simp only [uSeq', ↓reduceIte] at hc
                obtain ⟨j, hjt, hnz⟩ := hact_nz (by omega) c hc
                exact ⟨j, by omega, by rwa [hf'_lt j hjt c]⟩,
              fun _ hr0 => by
                have h0lt : (⟨0, hr0⟩ : Fin r).1 < t := by dsimp; omega
                obtain ⟨hu1, hp1, hz1⟩ := hrow0_old (by omega) hr0
                refine ⟨by dsimp only [uSeq']; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte]; exact hu1,
                  fun c hc => by rw [hf'_lt _ h0lt c]; exact hp1 c hc,
                  fun c hc => by rw [hf'_lt _ h0lt c]; exact hz1 c hc⟩,
              fun _ hr1' => by
                have h1lt : (⟨1, hr1'⟩ : Fin r).1 < t := by dsimp; omega
                obtain ⟨p, m, hpm, hmp, hpmu, hp1, hm1, hz1⟩ := hrow1_old (by omega) hr1'
                refine ⟨p, m, by dsimp only [kNews']; simp only [show (1 : ℕ) ≠ t by omega, ↓reduceIte]; exact hpm, hmp,
                  by dsimp only [uSeq']; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte]; exact hpmu,
                  fun c hc => by rw [hf'_lt _ h1lt c]; exact hp1 c hc,
                  fun c h1 h2 => by rw [hf'_lt _ h1lt c]; exact hm1 c h1 h2,
                  fun c h1 h2 => by
                    dsimp only [uSeq'] at h2; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte] at h2
                    rw [hf'_lt _ h1lt c]; exact hz1 c h1 h2⟩,
              fun k hk2 hkt hpos => by
                by_cases hlt : k.1 < t
                · simp only [kNews', show k.1 ≠ t by omega, uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hpos ⊢
                  obtain ⟨c, hc1, hc2, hc3⟩ := hfnz_old k hk2 hlt hpos
                  exact ⟨c, hc1, fun j hj => by rw [hf'_lt k hlt j]; exact hc2 j hj, by rw [hf'_lt k hlt c]; exact hc3⟩
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [kNews', uSeq'] at hpos ⊢; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hpos ⊢
                  exact hf't_fnz hpos,
              fun k hk2 hkt c1 c2 h12 hc2 heq => by
                by_cases hlt : k.1 < t
                · simp only [uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hc2
                  rw [hf'_lt k hlt c1, hf'_lt k hlt c2]
                  exact hblk_old k hk2 hlt c1 c2 h12 hc2 (fun j hj => by
                    have := heq j hj; rwa [hf'_lt j (by omega) c1, hf'_lt j (by omega) c2] at this)
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hc2; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hc2
                  exact hf't_blk c1 c2 h12 hc2 heq,
              fun k hk2 hkt hk0 q hkq hrun' s hs ρ hρ => by
                by_cases hlt : k.1 < t
                · simp only [kNews', show k.1 ≠ t by omega, uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hk0 hrun' ⊢
                  -- Pull back `(q, s, ρ)` to `hmax_old k`!
                  have hρ_old : ρ ∈ rowStab k.1 f := fun j hj c => by
                    have := hρ j hj c; rwa [hf'_lt j (by omega) (ρ c), hf'_lt j (by omega) c] at this
                  have hρStar_k : ρStar ∈ rowStab k.1 f := rowStab_mono (by omega) hρStar_stab
                  have hcomp_k : ρStar * ρ ∈ rowStab k.1 f := rowStab_mul hρStar_k hρ_old
                  -- Note `uSeq k ≤ ut`, and if `t ≤ q`, then `uSeq k = ut` (all intermediate rows `k..t-1` are 0 on `[u_k, a)`!)
                  --Wait: we check whether `q < t` or `t ≤ q`!
                  have hwt_k_eq : l1Weight (f' k) = l1Weight (f k) := by
                    have h1 : l1Weight (f' k) = l1Weight (fSwap k) := by simpa [f'] using hwt_f' k
                    rw [h1, hfSwap_wt k]
                  have hρStar_uk : ∀ c : Fin a, c.1 < uSeq ⟨k.1, by omega⟩ ↔ (ρStar c).1 < uSeq ⟨k.1, by omega⟩ := by
                    intro c
                    have hcov : ∀ m, (hm : m ≤ t) → ∀ x : Fin a, x.1 < uSeq ⟨m, by omega⟩ → ∃ j : Fin r, j.1 < m ∧ f j x ≠ 0 := by
                      intro m
                      induction m with
                      | zero => intro _ x hx; rw [hu0] at hx; omega
                      | succ m ihm =>
                        intro hm x hx
                        by_cases hxm : x.1 < uSeq ⟨m, by omega⟩
                        · obtain ⟨j, hjm, hnz⟩ := ihm (by omega) x hxm; exact ⟨j, by omega, hnz⟩
                        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, by
                            rw [hrow_new ⟨m, by omega⟩ (by dsimp; omega) x (by dsimp; omega) hx]; omega⟩
                    constructor
                    · intro hc
                      obtain ⟨j, hjk, hnz⟩ := hcov k.1 (by omega) c hc
                      rw [← hρStar_k j hjk c] at hnz
                      by_contra hge
                      exact hnz (hrow_hi j (by omega) (ρStar c) (by have := hmono_u (j.1 + 1) k.1 (by omega) (by omega); omega))
                    · intro hrc
                      obtain ⟨j, hjk, hnz⟩ := hcov k.1 (by omega) (ρStar c) hrc
                      rw [hρStar_k j hjk c] at hnz
                      by_contra hge
                      exact hnz (hrow_hi j (by omega) c (by have := hmono_u (j.1 + 1) k.1 (by omega) (by omega); omega))
                  have hσq_run_k : k.1 ≤ (σ q).1 ∧ ∀ j : Fin r, k.1 ≤ j.1 → j.1 ≤ (σ q).1 →
                      l1Weight (f j) = l1Weight (f k) ∧ ∀ c : Fin a, uSeq ⟨k.1, by omega⟩ ≤ c.1 → f j c = 0 := by
                    by_cases hqt : q.1 < t
                    · have hσq : σ q = q := hσ_fix_lt q hqt
                      rw [hσq]
                      refine ⟨hkq, fun j hj1 hj2 => ?_⟩
                      have hj' := hrun' j hj1 hj2
                      have hjlt : j.1 < t := by omega
                      refine ⟨?_, fun c hc => by have := hj'.2 c hc; rwa [hf'_lt j hjlt c] at this⟩
                      have h1 : l1Weight (f' j) = l1Weight (f j) := by congr 1; funext c; exact hf'_lt j hjlt c
                      rw [h1, hwt_k_eq] at hj'; exact hj'.1
                    · -- `t ≤ q`: then `t` lies in `[k, q]`, so `f tFin` has `l1Weight = l1Weight (f k)` and `supp ⊆ [0, u_k)`!
                      -- Moreover `uSeq k = ut`, because every `j ∈ [k, t-1]` has `f j = 0` on `[u_k, a)` so `kNews j = 0`!
                      have huk_eq_ut : uSeq ⟨k.1, by omega⟩ = ut := by
                        have hle : uSeq ⟨k.1, by omega⟩ ≤ ut := hmono_u k.1 t (by omega) le_rfl
                        by_contra hne
                        have hlt_u : uSeq ⟨k.1, by omega⟩ < ut := by omega
                        -- Find `j` with `k ≤ j < t` introducing coordinate `uSeq k`!
                        have hstep_eq : ∀ m, (hkm : k.1 ≤ m) → (hmt : m ≤ t) → uSeq ⟨m, by omega⟩ = uSeq ⟨k.1, by omega⟩ := by
                          intro m
                          induction m with
                          | zero => intro hkm _; omega
                          | succ m ihm =>
                            intro hkm hmt
                            by_cases hm : k.1 ≤ m
                            · have hm_eq := ihm hm (by omega)
                              have hst := hu_step ⟨m, by omega⟩ (by dsimp; omega)
                              by_cases hkm0 : kNews ⟨m, by omega⟩ = 0
                              · dsimp only at hst; omega
                              · exfalso
                                have hlt_a : uSeq ⟨m, by omega⟩ < a := by
                                  have := (hk_le ⟨m, by omega⟩ (by dsimp; omega)).2; dsimp only at this; omega
                                let c0 : Fin a := ⟨uSeq ⟨m, by omega⟩, hlt_a⟩
                                have h1 := hrow_new ⟨m, by omega⟩ (by dsimp; omega) c0 le_rfl (by dsimp only [c0] at *; omega)
                                have h0 := (hrun' ⟨m, by omega⟩ hm (by dsimp; omega)).2 c0 (by dsimp only [c0]; omega)
                                rw [hf'_lt ⟨m, by omega⟩ (by dsimp; omega) c0, h1] at h0; omega
                            · have hkm_eq : m + 1 = k.1 := by omega
                              congr 1; exact Fin.ext hkm_eq
                        exact hne (hstep_eq t (by omega) le_rfl).symm
                      -- Since `uSeq k = ut`, `InRun_t qStar` merges seamlessly with `[k, t)`!
                      have hwt_t_k : l1Weight (f tFin) = l1Weight (f k) := by
                        have h1 := (hrun' tFin (by omega) (by omega)).1
                        have h2 : l1Weight (f' tFin) = l1Weight (f tFin) := by
                          have ha' : l1Weight (f' tFin) = l1Weight (fSwap tFin) := by simpa [f'] using hwt_f' tFin
                          rw [ha', hfSwap_wt tFin]
                        rw [h2, hwt_k_eq] at h1; exact h1
                      have hσq_ge : k.1 ≤ (σ q).1 := by
                        by_cases h1 : q = tFin
                        · rw [h1]; simp [σ]; have := hqStar_run.1; omega
                        · by_cases h2 : q = qStar
                          · rw [h2]; simp [σ]; omega
                          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hkq
                      refine ⟨hσq_ge, fun j hj1 hj2 => ?_⟩
                      by_cases hjlt : j.1 < t
                      · have hj' := hrun' j hj1 (by omega)
                        have h1 : l1Weight (f' j) = l1Weight (f j) := by congr 1; funext c; exact hf'_lt j hjlt c
                        rw [h1, hwt_k_eq] at hj'
                        exact ⟨hj'.1, fun c hc => by have := hj'.2 c hc; rwa [hf'_lt j hjlt c] at this⟩
                      · by_cases hj_le : j.1 ≤ qStar.1
                        · have hjr := hqStar_run.2 j (by omega) hj_le
                          exact ⟨hjr.1.trans hwt_t_k, fun c hc => hjr.2 c (by omega)⟩
                        · -- `qStar < j ≤ σ q`, so `qStar < q` and `σ q = q`, `σ j = j`!
                          have hqq : qStar.1 < q.1 := by
                            by_contra hle'
                            have : (σ q).1 ≤ qStar.1 := by
                              by_cases h1 : q = tFin
                              · rw [h1]; simp [σ]
                              · by_cases h2 : q = qStar
                                · rw [h2]; simp [σ]; exact hqStar_run.1
                                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
                            omega
                          have hσq : σ q = q := Equiv.swap_apply_of_ne_of_ne
                            (fun h => by rw [h] at hqq; have := hqStar_run.1; omega)
                            (fun h => by rw [h] at hqq; omega)
                          rw [hσq] at hj2
                          have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne
                            (fun h => by rw [h] at hj_le; have := hqStar_run.1; omega)
                            (fun h => by rw [h] at hj_le; omega)
                          have hj_ne : j ≠ tFin := fun h => by rw [h] at hj_le; have := hqStar_run.1; omega
                          have hj' := hrun' j hj1 hj2
                          refine ⟨?_, ?_⟩
                          · have h1 : l1Weight (f' j) = l1Weight (fSwap j) := by simpa [f'] using hwt_f' j
                            rw [h1, hfSwap_wt j, hwt_k_eq] at hj'; exact hj'.1
                          · intro c hc
                            have hrc_ge : uSeq ⟨k.1, by omega⟩ ≤ (ρStar.symm c).1 := by
                              by_contra hlt'
                              have := (hρStar_uk (ρStar.symm c)).mp (by omega)
                              simp at this; omega
                            have h0 := hj'.2 (ρStar.symm c) hrc_ge
                            simpa [f', fSwap, hj_ne, hσj] using h0
                  let sEff : ℤ := s * (if q = tFin then sStar else 1)
                  have hsEff : sEff = 1 ∨ sEff = -1 := by
                    dsimp only [sEff]; split_ifs
                    · rcases hs with h1 | h1 <;> rcases hsStar with h2 | h2 <;> simp [h1, h2]
                    · simpa using hs
                  have hmax := hmax_old k hk2 hlt hk0 (σ q) hσq_run_k.1 hσq_run_k.2 sEff hsEff (ρStar * ρ) hcomp_k
                  have hfk_eq : f' k = f k := funext (hf'_lt k hlt)
                  have hfq_eq : (fun c => s * f' q (ρ c)) = fun c => sEff * f (σ q) ((ρStar * ρ) c) := by
                    funext c; dsimp only [f', fSwap, sEff, Equiv.Perm.mul_apply]; ring
                  rw [hfk_eq, hfq_eq]; exact hmax
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hrun' ⊢; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hrun' ⊢
                  exact hf't_max q (by rw [← htFin_val]; exact hkq) hrun' s hs ρ hρ⟩
          · -- SUBCASE B (`kNew_t > 0`): maximize `(s, ρ)` on `[0, ut)`, then put new support on `[ut, ut + kNew_t)`!
            let Cand := { p : Bool × Equiv.Perm (Fin a) // p.2 ∈ rowStab t f }
            have hCand_ne : Nonempty Cand := ⟨⟨(false, 1), rowStab_one t f⟩⟩
            let sOf (b : Bool) : ℤ := if b then -1 else 1
            let keyOf (x : Cand) : Fin a → ℤ := fun c =>
              if c.1 < ut then sOf x.1.1 * f tFin (x.1.2 c) else 0
            obtain ⟨xStar, hxStar_max⟩ := exists_vecLex_max keyOf
            let sStar : ℤ := sOf xStar.1.1
            let ρStar : Equiv.Perm (Fin a) := xStar.1.2
            have hρStar_stab : ρStar ∈ rowStab t f := xStar.2
            have hsStar : sStar = 1 ∨ sStar = -1 := by dsimp only [sStar, sOf]; cases xStar.1.1 <;> simp
            -- Scale row `tFin` by `sStar` -> `f1`
            let f1 : Fin r → Fin a → ℤ := fun k c => if k = tFin then sStar * f k c else f k c
            have hf1_tern : ∀ k c, f1 k c = 1 ∨ f1 k c = -1 ∨ f1 k c = 0 := fun k c => by
              dsimp only [f1]; split_ifs
              · rcases hsStar with hs | hs <;> rcases hf_tern k c with h' | h' | h' <;> simp [hs, h']
              · exact hf_tern k c
            have hf1_core :
                let vCur : Fin a → ℕ := fun c => v0 (π c)
                let fU : Fin r → Fin a → ℤ := fun k c => sg c * f1 k c
                (∀ k : Fin r, fU k ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z))) ∧
                LinearIndependent ℚ (fun k : Fin r => vecQ (fU k)) ∧
                Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k)) =
                  Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => h0 k (π c))) ∧
                (∀ x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)),
                  vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fU k))) ∧
                (∀ (j : Fin r) (x : Fin a → ℤ),
                  x ∈ (ternaryRels vCur).filter (fun z => Odd (l1Weight z)) →
                  vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (fU ⟨k.1, by omega⟩)) →
                  l1Weight (fU j) ≤ l1Weight x) := by
              rcases hf_core with ⟨h1, h2, h3, h4, h5⟩
              have hspan_sub : ∀ m : ℕ, (hm : m ≤ r) →
                  Submodule.span ℚ (Set.range fun k : Fin m => vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c)) =
                  Submodule.span ℚ (Set.range fun k : Fin m => vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c)) := by
                intro m hm
                apply le_antisymm <;> (rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩)
                · by_cases hk : (⟨k.1, by omega⟩ : Fin r) = tFin
                  · have hv : vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) =
                        (sStar : ℚ) • vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) := by
                      funext c; simp [vecQ, f1, hk]; ring
                    change vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) ∈ _
                    rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
                  · have hv : vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) =
                        vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) := by funext c; simp [vecQ, f1, hk]
                    change vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) ∈ _
                    rw [hv]; exact Submodule.subset_span ⟨k, rfl⟩
                · by_cases hk : (⟨k.1, by omega⟩ : Fin r) = tFin
                  · have hv : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                        (sStar : ℚ) • vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) := by
                      funext c; simp [vecQ, f1, hk]; rcases hsStar with hs | hs <;> simp [hs]
                    change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                    rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
                  · have hv : vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) =
                        vecQ (fun c => sg c * f1 ⟨k.1, by omega⟩ c) := by funext c; simp [vecQ, f1, hk]
                    change vecQ (fun c => sg c * f ⟨k.1, by omega⟩ c) ∈ _
                    rw [hv]; exact Submodule.subset_span ⟨k, rfl⟩
              have hspan_full := hspan_sub r le_rfl
              refine ⟨?_, ?_, hspan_full.trans h3, fun x hx => hspan_full ▸ h4 x hx, ?_⟩
              · intro k
                by_cases hk : k = tFin
                · have heq : (fun c => sg c * f1 k c) = fun c => sStar * (sg c * f k c) := by
                    funext c; simp [f1, hk]; ring
                  dsimp only; rw [heq]; have hkO := h1 k; rw [Finset.mem_filter] at hkO ⊢
                  refine ⟨?_, by rw [l1Weight_smul_sign hsStar]; exact hkO.2⟩
                  rw [mem_ternaryRels] at hkO ⊢
                  refine ⟨fun c => by rcases hsStar with hs | hs <;> rcases hkO.1.1 c with h' | h' | h' <;> simp [hs, h'], ?_⟩
                  calc ∑ c : Fin a, sStar * (sg c * f k c) * (v0 (π c) : ℤ)
                      = sStar * ∑ c : Fin a, sg c * f k c * (v0 (π c) : ℤ) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                    _ = 0 := by rw [hkO.1.2, mul_zero]
                · simpa [f1, hk] using h1 k
              · rw [Fintype.linearIndependent_iff] at h2 ⊢
                intro c hc
                let c' : Fin r → ℚ := fun k => if k = tFin then c k * (sStar : ℚ) else c k
                have hc' : ∑ k : Fin r, c' k • vecQ (fun i => sg i * f k i) = 0 := by
                  rw [← hc]; refine Finset.sum_congr rfl fun k _ => ?_
                  funext i; by_cases hk : k = tFin <;> simp [c', f1, vecQ, hk]; ring
                have h0c := h2 c' hc'
                intro k; have hk0 := h0c k
                by_cases hk : k = tFin
                · subst hk; simp only [c', ↓reduceIte] at hk0
                  rcases hsStar with hs | hs
                  · rw [hs, Int.cast_one, mul_one] at hk0; exact hk0
                  · rw [hs, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_eq_zero] at hk0; exact hk0
                · simpa [c', hk] using hk0
              · intro j x hx hnot
                rw [hspan_sub j.1 (by omega)] at hnot
                have hle := h5 j x hx hnot
                by_cases hj : j = tFin
                · have heq : (fun c => sg c * f1 j c) = fun c => sStar * (sg c * f j c) := by
                    funext c; simp [f1, hj]; ring
                  dsimp only; rwa [heq, l1Weight_smul_sign hsStar]
                · simpa [f1, hj] using hle
            -- Now permute `[ut, a)` via `ρNew` so `supp(f1 tFin ∘ ρStar) ∩ [ut, a)` lands on `[ut, ut + kNewt)`!
            obtain ⟨ρNew, hρNew_out, hρNew_in, hρNew_notin, hρNew_int⟩ :=
              exists_perm_interval_partition hut_le' le_rfl (fun c : Fin a => f1 tFin (ρStar c) ≠ 0)
            set NewT := Finset.univ.filter fun c : Fin a => ut ≤ c.1 ∧ c.1 < a ∧ f1 tFin (ρStar c) ≠ 0
            set kNewt := NewT.card
            let ρ : Equiv.Perm (Fin a) := ρStar * ρNew
            let ε : Fin a → ℤ := fun c => if ut ≤ c.1 ∧ f1 tFin (ρ c) = -1 then -1 else 1
            have hε : ∀ c, ε c = 1 ∨ ε c = -1 := fun c => by dsimp only [ε]; split_ifs <;> simp
            obtain ⟨hsg', hwt_f', htern', hcore'⟩ := hcol_pres π ρ sg ε f1 hsg hε hf1_tern hf1_core
            let f' : Fin r → Fin a → ℤ := fun k c => ε c * f1 k (ρ c)
            -- `ρNew` fixes `[0, ut)`, so `ρNew ∈ rowStab t f` (rows `< t` are 0 on `[ut, a)`)!
            have hρNew_stab : ρNew ∈ rowStab t f := fun j hj c => by
              by_cases hcu : c.1 < ut
              · rw [hρNew_out c (Or.inl hcu)]
              · have hge := (hρNew_int c (by omega) c.2).1
                rw [hrow_hi j hj (ρNew c) (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega),
                    hrow_hi j hj c (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega)]
            have hρ_stab : ρ ∈ rowStab t f := rowStab_mul hρStar_stab hρNew_stab
            have hf'_lt : ∀ j : Fin r, j.1 < t → ∀ c : Fin a, f' j c = f j c := fun j hj c => by
              have hj_ne : j ≠ tFin := fun h => by rw [h] at hj; omega
              dsimp only [f', f1]; simp only [hj_ne, ↓reduceIte]
              by_cases hcu : c.1 < ut
              · have hε1 : ε c = 1 := by simp [ε, show ¬(ut ≤ c.1) by omega]
                rw [hε1, one_mul, hρ_stab j hj c]
              · rw [hρ_stab j hj c, hrow_hi j hj c (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega), mul_zero]
            have hf't_lt : ∀ c : Fin a, c.1 < ut → f' tFin c = keyOf xStar c := fun c hc => by
              have hε1 : ε c = 1 := by simp [ε, show ¬(ut ≤ c.1) by omega]
              have hN : ρNew c = c := hρNew_out c (Or.inl hc)
              simp [f', f1, ρ, hε1, hN, keyOf, hc, sStar, ρStar]
            have hf't_new : ∀ c : Fin a, ut ≤ c.1 → c.1 < ut + kNewt → f' tFin c = 1 := fun c h1 h2 => by
              have hnz : f1 tFin (ρ c) ≠ 0 := hρNew_in c h1 h2
              dsimp only [f', ε]
              rcases hf1_tern tFin (ρ c) with h' | h' | h' <;> simp [h1, h'] at hnz ⊢
            have hf't_hi : ∀ c : Fin a, ut + kNewt ≤ c.1 → f' tFin c = 0 := fun c h1 => by
              have hz : f1 tFin (ρ c) = 0 := by
                by_contra hnz; exact hρNew_notin c h1 c.2 hnz
              simp [f', hz]
            have huk_le : ut + kNewt ≤ a := by
              have hsub : NewT ⊆ Finset.univ.filter (fun c : Fin a => ut ≤ c.1 ∧ c.1 < a) := fun c hc => by
                simp only [NewT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
              have hc := finset_filter_interval_card a ut a hut_le' le_rfl
              have : kNewt ≤ a - ut := (Finset.card_le_card hsub).trans (le_of_eq hc)
              omega
            have hkNewt_le_wt : kNewt ≤ l1Weight (h tFin) := by
              have hwt_t : l1Weight (f' tFin) = l1Weight (h tFin) := by
                rw [hwt_f' tFin, ← hf_wt tFin]
                simpa [f1] using l1Weight_smul_sign hsStar (f tFin)
              rw [← hwt_t]; unfold l1Weight
              have hsub : Finset.univ.filter (fun c : Fin a => ut ≤ c.1 ∧ c.1 < ut + kNewt) ⊆ Finset.univ :=
                Finset.subset_univ _
              calc kNewt = (Finset.univ.filter (fun c : Fin a => ut ≤ c.1 ∧ c.1 < ut + kNewt)).card := by
                      simpa [Nat.add_sub_cancel_left] using (finset_filter_interval_card a ut (ut + kNewt) (by omega) huk_le).symm
                _ = ∑ c ∈ Finset.univ.filter (fun c : Fin a => ut ≤ c.1 ∧ c.1 < ut + kNewt), (f' tFin c).natAbs := by
                      rw [Finset.card_eq_sum_ones]
                      refine Finset.sum_congr rfl fun c hc => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                      rw [hf't_new c hc.1 hc.2]; rfl
                _ ≤ ∑ c : Fin a, (f' tFin c).natAbs := Finset.sum_le_sum_of_subset hsub
            have hkNewt_pos : 0 < kNewt := by
              -- Since `¬ ∀ c ≥ ut, f tFin c = 0`, pick `c0 ≥ ut` with `f tFin c0 ≠ 0`; `ρStar.symm c0 ≥ ut`!
              push Not at hkNew0
              rcases hkNew0 with ⟨c0, hc0_ge, hc0_nz⟩
              have hρ_ge : ut ≤ (ρStar.symm c0).1 := by
                by_contra hlt
                obtain ⟨j, hjt, hnz⟩ := hact_nz (by omega) (ρStar.symm c0) (by omega)
                have h1 := hρStar_stab j hjt (ρStar.symm c0)
                simp only [Equiv.apply_symm_apply] at h1
                rw [hrow_hi j hjt c0 (by have := hmono_u (j.1 + 1) t (by omega) le_rfl; omega)] at h1
                exact hnz h1.symm
              have hmem : ρStar.symm c0 ∈ NewT := by
                simp only [NewT, Finset.mem_filter, Finset.mem_univ, true_and, (ρStar.symm c0).2, hρ_ge, f1, ↓reduceIte]
                simp only [Equiv.apply_symm_apply]
                rcases hsStar with hs | hs <;> simp [hs, hc0_nz]
              exact Finset.card_pos.mpr ⟨_, hmem⟩
            -- Deduce `firstNz = +1` and `blocksOk` on `[0, ut)` from `hxStar_max`!
            have hf't_fnz : l1Weight (h tFin) - kNewt > 0 →
                ∃ c : Fin a, c.1 < ut ∧ (∀ j : Fin a, j.1 < c.1 → f' tFin j = 0) ∧ f' tFin c = 1 := by
              intro hpos_old
              have hex : ∃ i : ℕ, ∃ hi : i < ut, f' tFin ⟨i, by omega⟩ ≠ 0 := by
                by_contra hall; push Not at hall
                have hwt_t : l1Weight (f' tFin) = l1Weight (h tFin) := by
                  rw [hwt_f' tFin, ← hf_wt tFin]
                  simpa [f1] using l1Weight_smul_sign hsStar (f tFin)
                have hle : l1Weight (f' tFin) ≤ kNewt := by
                  unfold l1Weight
                  have hpart : ∀ c : Fin a, (f' tFin c).natAbs =
                      if ut ≤ c.1 ∧ c.1 < ut + kNewt then 1 else 0 := fun c => by
                    by_cases h1 : c.1 < ut
                    · rw [hall c.1 h1]; simp [show ¬(ut ≤ c.1 ∧ c.1 < ut + kNewt) by omega]
                    · by_cases h2 : c.1 < ut + kNewt
                      · rw [hf't_new c (by omega) h2]; simp [show ut ≤ c.1 ∧ c.1 < ut + kNewt by omega]
                      · rw [hf't_hi c (by omega)]; simp [show ¬(ut ≤ c.1 ∧ c.1 < ut + kNewt) by omega]
                  simp_rw [hpart, ← Finset.card_filter]
                  have hcb : (Finset.univ.filter (fun c : Fin a => ut ≤ c.1 ∧ c.1 < ut + kNewt)).card = kNewt := by
                    simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a ut (ut + kNewt) (by omega) huk_le
                  omega
                omega
              set i0 := Nat.find hex
              obtain ⟨hi0, hne0⟩ := Nat.find_spec hex
              have hzero_lt : ∀ j : Fin a, j.1 < i0 → f' tFin j = 0 := fun j hj => by
                by_contra hne; exact Nat.find_min hex hj ⟨by omega, hne⟩
              have hpos : f' tFin ⟨i0, by omega⟩ = 1 := by
                rcases htern' tFin ⟨i0, by omega⟩ with h1 | hm1 | h0
                · exact h1
                · exfalso
                  let y : Cand := ⟨(!xStar.1.1, ρStar), hρStar_stab⟩
                  have hmax := hxStar_max y
                  apply hmax
                  refine ⟨⟨i0, by omega⟩, fun j hj => ?_, ?_⟩
                  · have hj_lt : j.1 < i0 := hj
                    have hju : j.1 < ut := lt_trans hj_lt hi0
                    have hj0 : f' tFin j = 0 := hzero_lt j hj_lt
                    rw [hf't_lt j hju] at hj0
                    dsimp only [keyOf, y] at hj0 ⊢
                    simp only [hju, ↓reduceIte] at hj0 ⊢
                    have hf0 : f tFin (xStar.1.2 j) = 0 := by
                      cases hb : xStar.1.1 <;> simp [hb, sOf] at hj0 <;> exact hj0
                    simp [hf0, ρStar]
                  · have hi0_eq := hf't_lt ⟨i0, by omega⟩ hi0
                    have hk_m1 : keyOf xStar ⟨i0, by omega⟩ = -1 := hi0_eq.symm.trans hm1
                    dsimp only [keyOf, y] at hk_m1 ⊢
                    simp only [show (⟨i0, by omega⟩ : Fin a).1 < ut from hi0, ↓reduceIte] at hk_m1 ⊢
                    dsimp only [ρStar]
                    cases hb : xStar.1.1 <;> simp only [hb, sOf, ↓reduceIte, Bool.not_true, Bool.not_false,
                      Bool.false_eq_true] at hk_m1 ⊢ <;> omega
                · exact (hne0 h0).elim
              exact ⟨⟨i0, by omega⟩, hi0, hzero_lt, hpos⟩
            have hf't_blk : ∀ c1 c2 : Fin a, c1.1 < c2.1 → c2.1 < ut →
                (∀ j : Fin r, j.1 < t → f' j c1 = f' j c2) → f' tFin c2 ≤ f' tFin c1 := by
              intro c1 c2 h12 hc2 heq
              by_contra hlt; push Not at hlt
              have hswap_stab : Equiv.swap c1 c2 ∈ rowStab t f := fun j hj c => by
                have heqj : f j c1 = f j c2 := by
                  have := heq j hj; rwa [hf'_lt j hj c1, hf'_lt j hj c2] at this
                by_cases h1 : c = c1
                · subst h1; simp [heqj]
                · by_cases h2 : c = c2
                  · subst h2; simp [heqj]
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              let y : Cand := ⟨(xStar.1.1, ρStar * Equiv.swap c1 c2), rowStab_mul hρStar_stab hswap_stab⟩
              apply hxStar_max y
              refine ⟨c1, fun j hj => ?_, ?_⟩
              · have hju : j.1 < ut := by omega
                have hne1 : j ≠ c1 := fun h => by rw [h] at hj; omega
                have hne2 : j ≠ c2 := fun h => by rw [h] at hj; omega
                simp [keyOf, y, hju, ρStar, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              · have hc1u : c1.1 < ut := by omega
                have h1 := hf't_lt c1 hc1u
                have h2 := hf't_lt c2 hc2
                dsimp only [keyOf, y] at h1 h2 ⊢
                simp only [hc1u, hc2, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1 h2 ⊢
                rw [← h1, ← h2]; exact hlt
            let uSeq' : Fin (r + 1) → ℕ := fun i => if i.1 = t + 1 then ut + kNewt else uSeq i
            let kNews' : Fin r → ℕ := fun k => if k.1 = t then kNewt else kNews k
            refine ⟨π * ρ, fun c => sg (ρ c) * ε c, f', uSeq', kNews', hsg',
              fun k => by
                rw [hwt_f' k]
                by_cases hk : k = tFin
                · rw [← hf_wt k]; simpa [f1, hk] using l1Weight_smul_sign hsStar (f k)
                · simpa [f1, hk] using hf_wt k,
              htern', hcore',
              by dsimp only [uSeq']; simpa using hu0,
              fun _ => by simp [uSeq', huk_le],
              fun k hk => by
                by_cases hkt : k.1 < t
                · simp [uSeq', kNews', show k.1 ≠ t + 1 by omega,
                    show k.1 ≠ t by omega, hu_step k hkt]
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq', kNews']; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte]; rfl,
              fun k hk => by
                by_cases hkt : k.1 < t
                · simp [uSeq', kNews', show k.1 ≠ t + 1 by omega, show k.1 ≠ t by omega, hk_le k hkt]
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq', kNews']; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte]
                  exact ⟨hkNewt_le_wt, huk_le⟩,
              fun k hk c hlo hhi => by
                by_cases hkt : k.1 < t
                · rw [hf'_lt k hkt c]
                  simp only [uSeq', show k.1 ≠ t + 1 by omega, show k.1 + 1 ≠ t + 1 by omega, ↓reduceIte] at hlo hhi
                  exact hrow_new k hkt c hlo hhi
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hlo hhi; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hlo hhi
                  exact hf't_new c hlo hhi,
              fun k hk c hlo => by
                by_cases hkt : k.1 < t
                · rw [hf'_lt k hkt c]
                  simp only [uSeq', show k.1 + 1 ≠ t + 1 by omega, ↓reduceIte] at hlo
                  exact hrow_hi k hkt c hlo
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hlo; simp only [htFin_val, ↓reduceIte] at hlo
                  exact hf't_hi c hlo,
              fun _ c hc => by
                simp only [uSeq', ↓reduceIte] at hc
                by_cases hcu : c.1 < ut
                · obtain ⟨j, hjt, hnz⟩ := hact_nz (by omega) c hcu
                  exact ⟨j, by omega, by rwa [hf'_lt j hjt c]⟩
                · exact ⟨tFin, by rw [htFin_val]; exact Nat.lt_succ_self t, by rw [hf't_new c (by omega) hc]; omega⟩,
              fun _ hr0 => by
                have h0lt : (⟨0, hr0⟩ : Fin r).1 < t := by dsimp; omega
                obtain ⟨hu1, hp1, hz1⟩ := hrow0_old (by omega) hr0
                refine ⟨by dsimp only [uSeq']; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte]; exact hu1,
                  fun c hc => by rw [hf'_lt _ h0lt c]; exact hp1 c hc,
                  fun c hc => by rw [hf'_lt _ h0lt c]; exact hz1 c hc⟩,
              fun _ hr1' => by
                have h1lt : (⟨1, hr1'⟩ : Fin r).1 < t := by dsimp; omega
                obtain ⟨p, m, hpm, hmp, hpmu, hp1, hm1, hz1⟩ := hrow1_old (by omega) hr1'
                refine ⟨p, m, by dsimp only [kNews']; simp only [show (1 : ℕ) ≠ t by omega, ↓reduceIte]; exact hpm, hmp,
                  by dsimp only [uSeq']; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte]; exact hpmu,
                  fun c hc => by rw [hf'_lt _ h1lt c]; exact hp1 c hc,
                  fun c h1 h2 => by rw [hf'_lt _ h1lt c]; exact hm1 c h1 h2,
                  fun c h1 h2 => by
                    dsimp only [uSeq'] at h2; simp only [show (1 : ℕ) ≠ t + 1 by omega, ↓reduceIte] at h2
                    rw [hf'_lt _ h1lt c]; exact hz1 c h1 h2⟩,
              fun k hk2 hkt hpos => by
                by_cases hlt : k.1 < t
                · simp only [kNews', show k.1 ≠ t by omega, uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hpos ⊢
                  obtain ⟨c, hc1, hc2, hc3⟩ := hfnz_old k hk2 hlt hpos
                  exact ⟨c, hc1, fun j hj => by rw [hf'_lt k hlt j]; exact hc2 j hj, by rw [hf'_lt k hlt c]; exact hc3⟩
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [kNews', uSeq'] at hpos ⊢; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hpos ⊢
                  exact hf't_fnz hpos,
              fun k hk2 hkt c1 c2 h12 hc2 heq => by
                by_cases hlt : k.1 < t
                · simp only [uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hc2
                  rw [hf'_lt k hlt c1, hf'_lt k hlt c2]
                  exact hblk_old k hk2 hlt c1 c2 h12 hc2 (fun j hj => by
                    have := heq j hj; rwa [hf'_lt j (by omega) c1, hf'_lt j (by omega) c2] at this)
                · have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [uSeq'] at hc2; simp only [htFin_val, show t ≠ t + 1 by omega, ↓reduceIte] at hc2
                  exact hf't_blk c1 c2 h12 hc2 heq,
              fun k hk2 hkt hk0 q hkq hrun' s hs ρq hρq => by
                -- Note `kNews' t = kNewt > 0`, so `k < t`! And since `f' tFin` is `+1` at `ut ≥ uSeq k`, `q < t`!
                have hlt : k.1 < t := by
                  by_contra hge
                  have hke : k = tFin := Fin.ext (by rw [htFin_val]; omega); subst hke
                  dsimp only [kNews'] at hk0; simp only [htFin_val, ↓reduceIte] at hk0; omega
                simp only [kNews', show k.1 ≠ t by omega, uSeq', show k.1 ≠ t + 1 by omega, ↓reduceIte] at hk0 hrun' ⊢
                have hqlt : q.1 < t := by
                  by_contra hge
                  have hle_u : uSeq ⟨k.1, by omega⟩ ≤ ut := hmono_u k.1 t (by omega) le_rfl
                  have h0 := (hrun' tFin (by omega) (by rw [htFin_val]; omega)).2 ⟨ut, by omega⟩ hle_u
                  rw [hf't_new ⟨ut, by omega⟩ le_rfl (by dsimp; omega)] at h0; omega
                have hρq_old : ρq ∈ rowStab k.1 f := fun j hj c => by
                  have := hρq j hj c; rwa [hf'_lt j (by omega) (ρq c), hf'_lt j (by omega) c] at this
                have hrun_old : ∀ j : Fin r, k.1 ≤ j.1 → j.1 ≤ q.1 →
                    l1Weight (f j) = l1Weight (f k) ∧ ∀ c : Fin a, uSeq ⟨k.1, by omega⟩ ≤ c.1 → f j c = 0 := by
                  intro j hj1 hj2
                  have hj' := hrun' j hj1 hj2
                  have hjlt : j.1 < t := by omega
                  have hwk : l1Weight (f' k) = l1Weight (f k) := by congr 1; funext c; exact hf'_lt k hlt c
                  have hwj : l1Weight (f' j) = l1Weight (f j) := by congr 1; funext c; exact hf'_lt j hjlt c
                  rw [hwk, hwj] at hj'
                  exact ⟨hj'.1, fun c hc => by have := hj'.2 c hc; rwa [hf'_lt j hjlt c] at this⟩
                have hmax := hmax_old k hk2 hlt hk0 q hkq hrun_old s hs ρq hρq_old
                have hfk_eq : f' k = f k := funext (hf'_lt k hlt)
                have hfq_eq : (fun c => s * f' q (ρq c)) = fun c => s * f q (ρq c) := by
                  funext c; rw [hf'_lt q hqlt (ρq c)]
                rw [hfk_eq, hfq_eq]; exact hmax⟩
  -- Extract `Inv r` and package into `CanonicalDFSBasis v h`!
  obtain ⟨π, sg, f, uSeq, kNews, hsg, hf_wt, hf_tern, ⟨hfO, hfli, hfsp, hfspO, hfgr⟩,
    hu0, hur_le, hu_step, hk_le, hrow_new, hrow_hi, _,
    hrow0_fin, hrow1_fin, hfnz_fin, hblk_fin, hmax_fin⟩ := hInv r le_rfl
  -- Prove `uSeq r = a` from full support of `h0`!
  have hur : uSeq ⟨r, Nat.lt_succ_self r⟩ = a := by
    have hle := hur_le le_rfl
    by_contra hne
    have hlt : uSeq ⟨r, Nat.lt_succ_self r⟩ < a := by omega
    let c0 : Fin a := ⟨uSeq ⟨r, Nat.lt_succ_self r⟩, hlt⟩
    -- Every row `f k` vanishes at `c0` (since `uSeq (k+1) ≤ uSeq r = c0.1`), so every element of `span (fU)` vanishes at `c0`!
    have hmono_u : ∀ d1 d2 : ℕ, (h12 : d1 ≤ d2) → (hd2 : d2 ≤ r) → uSeq ⟨d1, by omega⟩ ≤ uSeq ⟨d2, by omega⟩ := by
      intro d1 d2
      induction d2 with
      | zero => intro h12 _; rcases show d1 = 0 by omega with rfl; exact le_rfl
      | succ d ihd =>
        intro h12 hd2
        by_cases h1 : d1 ≤ d
        · have hst := hu_step ⟨d, by omega⟩ (by dsimp; omega)
          have hih := ihd h1 (by omega)
          dsimp only at hst hih; omega
        · rcases show d1 = d + 1 by omega with rfl; exact le_rfl
    have hzero_fU : ∀ k : Fin r, sg c0 * f k c0 = 0 := fun k => by
      rw [hrow_hi k k.2 c0 (hmono_u (k.1 + 1) r (by omega) le_rfl), mul_zero]
    have hzero_span : ∀ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (fun c => sg c * f k c)), x c0 = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩; simp [vecQ, hzero_fU k]
      · simp
      · intro x y _ _ hx0 hy0; simp [hx0, hy0]
      · intro q x _ hx0; simp [hx0]
    obtain ⟨k, hknz⟩ := hh0_full (π c0)
    have hmem : vecQ (fun c => h0 k (π c)) ∈ Submodule.span ℚ (Set.range fun m : Fin r => vecQ (fun c => sg c * f m c)) := by
      rw [hfsp]; exact Submodule.subset_span ⟨k, rfl⟩
    have := hzero_span _ hmem
    simp [vecQ, hknz] at this
  -- Encode `brows k := mkBitRow a (f k)`!
  let brows : Fin r → BitRow := fun k => mkBitRow a (f k)
  have hbr_spec : ∀ k : Fin r, ValidBitRow a (brows k) ∧ ∀ c : Fin a, (brows k).vec c.1 = f k c :=
    fun k => mkBitRow_spec ha20 (f k) (hf_tern k)
  have hbr_vecFin : ∀ k : Fin r, (brows k).vecFin a = f k := fun k => funext (hbr_spec k).2
  have hbr_valid : ∀ k : Fin r, ValidBitRow a (brows k) ∧ (brows k).wt.toNat = l1Weight (h k) := fun k => by
    refine ⟨(hbr_spec k).1, ?_⟩
    rw [(hbr_spec k).1.wt_eq_sum_natAbs, ← hf_wt k]; unfold l1Weight
    refine Finset.sum_congr rfl fun c _ => by rw [(hbr_spec k).2 c]
  have hliQ : LinearIndependent ℚ (fun k : Fin r => vecQ ((brows k).vecFin a)) := by
    have := linearIndependent_signed_perm (fun k c => sg c * f k c) 1 sg hsg hfli
    convert this using 1; funext k; funext c
    rw [hbr_vecFin k]; simp only [vecQ, Equiv.Perm.coe_one, id_eq]
    rcases hsg c with hs | hs <;> simp [hs]
  have hliR : LinearIndependent ℝ (fun k : Fin r => vecR ((brows k).vecFin a)) :=
    linearIndependent_vecR_of_vecQ hliQ
  let S : Fin a ↪ Fin n := π.toEmbedding.trans eS.toEmbedding
  have hS_range : Set.range S = (Sset : Set (Fin n)) := by
    ext j; simp only [Set.mem_range, S, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      RelEmbedding.coe_toEmbedding, Finset.mem_coe]
    constructor
    · rintro ⟨c, rfl⟩; exact Finset.orderEmbOfFin_mem Sset hsupp (π c)
    · intro hj
      obtain ⟨y, hy⟩ := (Sset.orderIsoOfFin hsupp).surjective ⟨j, hj⟩
      refine ⟨π.symm y, ?_⟩
      change (Sset.orderIsoOfFin hsupp (π (π.symm y))).1 = j
      rw [Equiv.apply_symm_apply, hy]
  refine ⟨{
    S := S
    sg := sg
    hsg := hsg
    brows := brows
    uSeq := uSeq
    kNews := kNews
    hvalid := hbr_valid
    hwt_ge3 := hwt_ge3
    hmono := hh_mono
    hliQ := hliQ
    hliR := hliR
    horth := fun k => by
      have hkO := (mem_ternaryRels.mp (Finset.mem_filter.mp (hfO k)).1).2
      rw [← hkO]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [(hbr_spec k).2 c]
      change f k c * (sg c * (v (eS (π c)) : ℤ)) = sg c * f k c * (v (eS (π c)) : ℤ); ring
    hspan_orig := fun k => by
      -- `fU k ∈ span_ℚ (h0 ∘ π)` lifts directly to `span_ℚ h` because `h m` vanishes outside `Sset`!
      have hmem : vecQ (fun c => sg c * f k c) ∈ Submodule.span ℚ (Set.range fun m : Fin r => vecQ (fun c => sg c * f m c)) :=
        Submodule.subset_span ⟨k, rfl⟩
      rw [hfsp, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨coeff, hcoeff⟩
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨coeff, ?_⟩
      funext j
      by_cases hj : j ∈ Set.range S
      · let c := Classical.choose hj
        have hSc : S c = j := Classical.choose_spec hj
        have hcj := congrFun hcoeff c
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h0] at hcj ⊢
        simp only [hj, ↓reduceDIte]
        change _ = ((sg c * (brows k).vec c.1 : ℤ) : ℚ)
        rw [(hbr_spec k).2 c, ← hcj]
        refine Finset.sum_congr rfl fun m _ => ?_
        have : eS (π c) = j := hSc
        rw [this]
      · have hjS : j ∉ Sset := fun hmemS => hj (hS_range.symm ▸ hmemS)
        simp only [hj, ↓reduceDIte, vecQ, Int.cast_zero, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun m _ => by rw [hh_van m j hjS, Int.cast_zero, mul_zero]
    hodd_transfer := fun z hz => by
      have hz_span := hh_span z hz
      have hvan_z : ∀ j : Fin n, j ∉ Set.range S → z j = 0 := by
        intro j hj
        have hjS : j ∉ Sset := fun hmemS => hj (hS_range.symm ▸ hmemS)
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, vecQ z, hz_span, Int.cast_ne_zero.mpr hne⟩)
      refine ⟨hvan_z, ?_⟩
      -- Restrict `z` to `S`: `zS c = z (S c)` is in `(ternaryRels (v0 ∘ π)).filter Odd`!
      let zS : Fin a → ℤ := fun c => z (S c)
      have hzS_wt : l1Weight zS = l1Weight z := by
        unfold l1Weight
        let img : Finset (Fin n) := Finset.univ.image S
        rw [← Finset.sum_add_sum_compl img]
        have hcomp0 : ∑ j ∈ imgᶜ, (z j).natAbs = 0 := Finset.sum_eq_zero fun j hj => by
          have hnot : j ∉ Set.range S := by simpa [img, Set.mem_range] using hj
          rw [hvan_z j hnot]; rfl
        rw [hcomp0, add_zero]
        dsimp only [img]
        rw [Finset.sum_image (fun c1 _ c2 _ hEq => S.injective hEq)]
      have hzS_mem : zS ∈ (ternaryRels (fun c => v0 (π c))).filter (fun y => Odd (l1Weight y)) := by
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨?_, by rw [hzS_wt]; exact hz.2⟩
        rw [mem_ternaryRels] at hz ⊢
        refine ⟨fun c => hz.1.1 (S c), ?_⟩
        rw [← hz.1.2]
        let img : Finset (Fin n) := Finset.univ.image S
        rw [← Finset.sum_add_sum_compl img]
        have hcomp0 : ∑ j ∈ imgᶜ, z j * (v j : ℤ) = 0 := Finset.sum_eq_zero fun j hj => by
          have hnot : j ∉ Set.range S := by simpa [img, Set.mem_range] using hj
          rw [hvan_z j hnot, zero_mul]
        rw [hcomp0, add_zero]
        dsimp only [img]
        rw [Finset.sum_image (fun c1 _ c2 _ hEq => S.injective hEq)]
        rfl
      have hmem := hfspO zS hzS_mem
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem ⊢
      rcases hmem with ⟨coeff, hcoeff⟩
      refine ⟨coeff, ?_⟩
      funext c
      have hc := congrFun hcoeff c
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, BitRow.vecFin,
        (hbr_spec _).2, zS] at hc ⊢
      have hmul := congrArg (fun q : ℚ => (sg c : ℚ) * q) hc
      rw [Finset.mul_sum] at hmul
      have hL : (sg c : ℚ) * (z (S c) : ℚ) = ((sg c * z (S c) : ℤ) : ℚ) := by push_cast; rfl
      rw [← hL, ← hmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hsg c with hs | hs <;> simp [hs]
    hgreedy_unsign := by
      dsimp only
      have hbr_f : ∀ k : Fin r, (fun c : Fin a => sg c * (brows k).vec c.1) = fun c => sg c * f k c :=
        fun k => funext fun c => by rw [(hbr_spec k).2 c]
      have hv_eq : (fun c : Fin a => v (S c)) = fun c => v0 (π c) := rfl
      simp_rw [hbr_f, hv_eq]
      exact ⟨hfO, hfli, hfspO, hfgr⟩
    hriesz_vS := by
      dsimp only
      have hv_eq : (fun c : Fin a => v (S c)) = fun c => v0 (π c) := rfl
      rw [hv_eq, riesz_sum_comp_perm (rieszDelta n) v0 π]
      exact hriesz0
    hu0 := hu0
    hur := hur
    hu_step := fun k => hu_step k k.2
    hk_le := fun k => hk_le k k.2
    hrow_new := fun k c h1 h2 => by
      have hca : c < a := by have := (hk_le k k.2).2; have := hu_step k k.2; omega
      rw [(hbr_spec k).2 ⟨c, hca⟩]; exact hrow_new k k.2 ⟨c, hca⟩ h1 h2
    hrow_hi := fun k c h1 => by
      by_cases hca : c < a
      · rw [(hbr_spec k).2 ⟨c, hca⟩]; exact hrow_hi k k.2 ⟨c, hca⟩ h1
      · exact (hbr_spec k).1.vec_eq_zero_of_ge (by omega)
    hrow0 := fun hr0 => by
      obtain ⟨hu1, hp1, hz1⟩ := hrow0_fin hr1 hr0
      refine ⟨hu1, ?_⟩
      have hw0_le : l1Weight (h ⟨0, hr0⟩) ≤ a := (hwt_ge3 ⟨0, hr0⟩).2.1
      have hw0_pos : 0 < l1Weight (h ⟨0, hr0⟩) := by have := (hwt_ge3 ⟨0, hr0⟩).1; omega
      let br0 : BitRow := { pos := ((1 : UInt32) <<< UInt32.ofNat (l1Weight (h ⟨0, hr0⟩))) - 1,
                            neg := 0, wt := UInt32.ofNat (l1Weight (h ⟨0, hr0⟩)) }
      have hbr0_bit : ∀ c, bitAt32 br0.pos c = decide (c < l1Weight (h ⟨0, hr0⟩)) :=
        fun c => bitAt32_mask_lt (by omega)
      have hbr0_val : ValidBitRow a br0 := by
        refine ⟨ha20, by simp [br0], fun c hc => ⟨by rw [hbr0_bit c]; simp [show ¬(c < l1Weight (h ⟨0, hr0⟩)) by omega], bitAt32_zero c⟩, ?_⟩
        apply UInt32.toNat_inj.mp
        rw [show br0.wt = UInt32.ofNat (l1Weight (h ⟨0, hr0⟩)) from rfl,
          uint32_toNat_ofNat_lt (by omega), show br0.neg = 0 from rfl, UInt32.or_zero,
          popcount32_toNat_fin br0.pos (a := a) (by omega) (fun c hc => by rw [hbr0_bit c]; simp [show ¬(c < l1Weight (h ⟨0, hr0⟩)) by omega])]
        have hfilt : (Finset.univ.filter fun c : Fin a => bitAt32 br0.pos c.1) =
            Finset.univ.filter fun c : Fin a => c.1 < l1Weight (h ⟨0, hr0⟩) := by
          ext c; simp [hbr0_bit]
        rw [hfilt]
        simpa using (finset_filter_interval_card a 0 (l1Weight (h ⟨0, hr0⟩)) (Nat.zero_le _) hw0_le).symm
      apply ValidBitRow.ext (hbr_spec ⟨0, hr0⟩).1 hbr0_val
      intro c hca
      rw [(hbr_spec ⟨0, hr0⟩).2 ⟨c, hca⟩]
      change f ⟨0, hr0⟩ ⟨c, hca⟩ = if bitAt32 br0.pos c then 1 else if bitAt32 0 c then -1 else 0
      rw [hbr0_bit c, bitAt32_zero]
      by_cases hlt : c < l1Weight (h ⟨0, hr0⟩)
      · rw [hp1 ⟨c, hca⟩ hlt]; simp [hlt]
      · rw [hz1 ⟨c, hca⟩ (by dsimp; omega)]; simp [hlt]
    hrow1 := fun hr1' => by
      obtain ⟨p, m, hpm, hmp, hpmu, hp1, hm1, hz1⟩ := hrow1_fin (by omega) hr1'
      have hu1_le : uSeq ⟨1, by omega⟩ ≤ a := by
        have h1 := (hk_le ⟨0, by omega⟩ (by dsimp; omega)).2
        have h2 := hu_step ⟨0, by omega⟩ (by dsimp; omega)
        exact h2 ▸ h1
      refine ⟨p, m, hpm, hmp, hpmu,
        fun c hc => by rw [(hbr_spec ⟨1, hr1'⟩).2 ⟨c, by omega⟩]; exact hp1 ⟨c, by omega⟩ (by dsimp; omega),
        fun c h1 h2 => by rw [(hbr_spec ⟨1, hr1'⟩).2 ⟨c, by omega⟩]; exact hm1 ⟨c, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        fun c h1 h2 => by rw [(hbr_spec ⟨1, hr1'⟩).2 ⟨c, by omega⟩]; exact hz1 ⟨c, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
    hrow_firstNz := fun k hk2 hpos => by
      obtain ⟨c, hcu, hz, hp⟩ := hfnz_fin k hk2 k.2 hpos
      exact ⟨c.1, hcu, fun j hj => by rw [(hbr_spec k).2 ⟨j, by omega⟩]; exact hz ⟨j, by omega⟩ hj,
        by rw [(hbr_spec k).2 c]; exact hp⟩
    hrow_blocks := fun k hk2 c1 c2 h12 hc2 heq => by
      have hu_le : uSeq ⟨k.1, by omega⟩ ≤ a := by
        have := (hk_le k k.2).2; omega
      rw [(hbr_spec k).2 ⟨c1, by omega⟩, (hbr_spec k).2 ⟨c2, by omega⟩]
      exact hblk_fin k hk2 k.2 ⟨c1, by omega⟩ ⟨c2, by omega⟩ h12 hc2 (fun j hj => by
        have := heq j hj; rwa [(hbr_spec j).2 ⟨c1, by omega⟩, (hbr_spec j).2 ⟨c2, by omega⟩] at this)
    hrow_lex := fun k1 k2 hk1 h12 hrun => by
      rw [vecLexLt_iff_bitRow_gt (hbr_spec k1).1 (hbr_spec k2).1, hbr_vecFin k1, hbr_vecFin k2]
      have hne : f k1 ≠ f k2 := by
        intro heq
        have hli_f : LinearIndependent ℚ (fun k : Fin r => vecQ (f k)) := by
          convert hliQ using 1; funext k; rw [hbr_vecFin k]
        have := hli_f.injective (show vecQ (f k1) = vecQ (f k2) by funext c; simp [vecQ, heq])
        have hval := congrArg Fin.val this; omega
      have hnot_lt : ¬ vecLexLt a (f k1) (f k2) := by
        -- Every `j ∈ [k1, k2]` has `kNews j = 0`, so `uSeq (j+1) = uSeq k1`!
        have hu_const : ∀ m, (h1 : k1.1 ≤ m) → (h2 : m ≤ k2.1 + 1) → uSeq ⟨m, by omega⟩ = uSeq ⟨k1.1, by omega⟩ := by
          intro m
          induction m with
          | zero => intro h1 _; omega
          | succ m ihm =>
            intro h1 h2
            by_cases hm : k1.1 ≤ m
            · have hm_eq := ihm hm (by omega)
              have hst := hu_step ⟨m, by omega⟩ (by dsimp; omega)
              have hk0 := (hrun ⟨m, by omega⟩ hm (by dsimp; omega)).2
              dsimp only at hst hk0; omega
            · have hme : m + 1 = k1.1 := by omega
              congr 1; exact Fin.ext hme
        have hmax := hmax_fin k1 hk1 k1.2 (hrun k1 le_rfl (by omega)).2 k2 (by omega)
          (fun j hj1 hj2 => by
            refine ⟨by rw [hf_wt j, hf_wt k1]; exact (hrun j hj1 hj2).1, fun c hc => ?_⟩
            exact hrow_hi j j.2 c (by rw [hu_const (j.1 + 1) (by omega) (by omega)]; exact hc))
          1 (Or.inl rfl) 1 (rowStab_one k1.1 f)
        simpa using hmax
      exact (vecLexLt_total hne).resolve_left hnot_lt
  }⟩

/-! ## §3. Exact Integer Bareiss Gram-Schmidt & Hadamard/Fischer Bounds -/

/-- Orthogonal projection residual of `x` modulo `span{w 0, ..., w (ell-1)}`. -/
noncomputable def orthProj {ell a : ℕ} (w : Fin ell → Fin a → ℝ) (x : Fin a → ℝ) : Fin a → ℝ :=
  x - ∑ i : Fin ell, (dotVec x (gramSchmidt w i) / normSq (gramSchmidt w i)) • gramSchmidt w i

/-- Leading `k × k` Gram determinant `D_k = det(Gram(w_0..w_{k-1}))`. -/
noncomputable def prefixDet {ell a : ℕ} (w : Fin ell → Fin a → ℝ) (k : ℕ) (hk : k ≤ ell) : ℝ :=
  (gramMat (fun j : Fin k => w ⟨j.1, by omega⟩)).det

lemma gramSchmidt_prefix_eq {ell k a : ℕ} (hk : k ≤ ell) (w : Fin ell → Fin a → ℝ) (i : Fin k) :
    gramSchmidt (fun j : Fin k => w ⟨j.1, by omega⟩) i = gramSchmidt w ⟨i.1, by omega⟩ := by
  suffices hgen : ∀ (d : ℕ) (i : Fin k), i.1 = d →
      gramSchmidt (fun j : Fin k => w ⟨j.1, by omega⟩) i = gramSchmidt w ⟨i.1, by omega⟩ from
    hgen i.1 i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hi
    rw [gramSchmidt_eq, gramSchmidt_eq]
    congr 1
    have hsplit : ∀ (m : ℕ) (f : Fin m → Fin a → ℝ) (hd : d ≤ m),
        (∑ j : Fin m, if j.1 < d then f j else 0) = ∑ j : Fin d, f ⟨j.1, by omega⟩ := by
      intro m f hd
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.1, by simp at hj; exact hj⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have h1 := hsplit k (fun j => gsCoeff (fun m : Fin k => w ⟨m.1, by omega⟩) i j •
      gramSchmidt (fun m : Fin k => w ⟨m.1, by omega⟩) j) (by omega)
    have h2 := hsplit ell (fun j => gsCoeff w ⟨i.1, by omega⟩ j • gramSchmidt w j) (by omega)
    simp only [hi] at h1 h2 ⊢
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgs_j := ih j.1 j.2 ⟨j.1, by omega⟩ rfl
    simp only [gsCoeff, hgs_j, hi]

lemma gramSchmidt_snoc_init {ell a : ℕ} (w : Fin ell → Fin a → ℝ) (x : Fin a → ℝ) (i : Fin ell) :
    gramSchmidt (Fin.snoc (α := fun _ => Fin a → ℝ) w x) i.castSucc = gramSchmidt w i := by
  have hpref := gramSchmidt_prefix_eq (k := ell) (ell := ell + 1) (Nat.le_succ ell) (Fin.snoc (α := fun _ => Fin a → ℝ) w x) i
  have heq : (fun j : Fin ell => Fin.snoc (α := fun _ => Fin a → ℝ) w x ⟨j.1, by omega⟩) = w := by
    funext j; exact Fin.snoc_castSucc (α := fun _ => Fin a → ℝ) x w j
  rw [heq] at hpref
  exact hpref.symm

lemma gramSchmidt_snoc_last {ell a : ℕ} (w : Fin ell → Fin a → ℝ) (x : Fin a → ℝ) :
    gramSchmidt (Fin.snoc (α := fun _ => Fin a → ℝ) w x) (Fin.last ell) = orthProj w x := by
  rw [gramSchmidt_eq]; unfold orthProj
  congr 1
  · exact Fin.snoc_last (α := fun _ => Fin a → ℝ) x w
  · rw [Fin.sum_univ_castSucc]
    have hlast : (if (Fin.last ell).1 < (Fin.last ell).1 then
        gsCoeff (Fin.snoc (α := fun _ => Fin a → ℝ) w x) (Fin.last ell) (Fin.last ell) •
          gramSchmidt (Fin.snoc (α := fun _ => Fin a → ℝ) w x) (Fin.last ell) else 0) = 0 := by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (i.castSucc).1 < (Fin.last ell).1 := i.2
    simp only [hlt, ↓reduceIte, gsCoeff]
    rw [gramSchmidt_snoc_init w x i, Fin.snoc_last]

lemma prefixDet_zero {ell a : ℕ} (w : Fin ell → Fin a → ℝ) :
    prefixDet w 0 (Nat.zero_le ell) = 1 := by
  unfold prefixDet; simp [Matrix.det_fin_zero]

lemma prefixDet_eq_prod_gs {ell a : ℕ} {w : Fin ell → Fin a → ℝ}
    (hw : LinearIndependent ℝ w) (k : ℕ) (hk : k ≤ ell) :
    prefixDet w k hk = ∏ i : Fin k, normSq (gramSchmidt w ⟨i.1, by omega⟩) := by
  unfold prefixDet
  have hw_k : LinearIndependent ℝ (fun j : Fin k => w ⟨j.1, by omega⟩) :=
    hw.comp (fun j : Fin k => (⟨j.1, by omega⟩ : Fin ell)) (fun _ _ h => Fin.ext (Fin.mk.inj h))
  rw [gramMat_det_eq_prod_gs hw_k]
  refine Finset.prod_congr rfl fun i _ => by rw [gramSchmidt_prefix_eq hk w i]

lemma prefixDet_succ {ell a : ℕ} {w : Fin ell → Fin a → ℝ}
    (hw : LinearIndependent ℝ w) (k : ℕ) (hk : k < ell) :
    prefixDet w (k + 1) (by omega) = prefixDet w k (by omega) * normSq (gramSchmidt w ⟨k, hk⟩) := by
  rw [prefixDet_eq_prod_gs hw (k + 1) (by omega), prefixDet_eq_prod_gs hw k (by omega), Fin.prod_univ_castSucc]
  rfl

lemma prefixDet_pos {ell a : ℕ} {w : Fin ell → Fin a → ℝ}
    (hw : LinearIndependent ℝ w) (k : ℕ) (hk : k ≤ ell) :
    0 < prefixDet w k hk := by
  rw [prefixDet_eq_prod_gs hw k hk]
  exact Finset.prod_pos fun i _ => normSq_pos (gramSchmidt_ne_zero hw ⟨i.1, by omega⟩)

lemma orthProj_zero {a : ℕ} (w : Fin 0 → Fin a → ℝ) (x : Fin a → ℝ) :
    orthProj w x = x := by
  unfold orthProj; simp

lemma orthProj_step {ell a : ℕ} (w : Fin ell → Fin a → ℝ) (x : Fin a → ℝ) (i : ℕ) (hi : i < ell) :
    orthProj (fun j : Fin (i + 1) => w ⟨j.1, by omega⟩) x =
      orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) x -
        (dotVec x (gramSchmidt w ⟨i, hi⟩) / normSq (gramSchmidt w ⟨i, hi⟩)) • gramSchmidt w ⟨i, hi⟩ := by
  unfold orthProj
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin i, gramSchmidt (fun m : Fin (i + 1) => w ⟨m.1, by omega⟩) j.castSucc =
      gramSchmidt (fun m : Fin i => w ⟨m.1, by omega⟩) j := fun j => by
    have ha : gramSchmidt (fun m : Fin (i + 1) => w ⟨m.1, by omega⟩) j.castSucc = gramSchmidt w ⟨j.1, by omega⟩ :=
      gramSchmidt_prefix_eq (by omega) w j.castSucc
    have hb : gramSchmidt (fun m : Fin i => w ⟨m.1, by omega⟩) j = gramSchmidt w ⟨j.1, by omega⟩ :=
      gramSchmidt_prefix_eq (by omega) w j
    exact ha.trans hb.symm
  have h2 : gramSchmidt (fun m : Fin (i + 1) => w ⟨m.1, by omega⟩) (Fin.last i) = gramSchmidt w ⟨i, hi⟩ :=
    gramSchmidt_prefix_eq (by omega) w (Fin.last i)
  simp_rw [h1, h2]
  abel

lemma orthProj_dot_gs_eq {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) (i : ℕ) (hi : i < ell) :
    dotVec (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) x) (gramSchmidt w ⟨i, hi⟩) =
      dotVec x (gramSchmidt w ⟨i, hi⟩) := by
  unfold orthProj
  rw [dotVec_sub_left, dotVec_sum_left]
  have h0 : ∑ j : Fin i, dotVec ((dotVec x (gramSchmidt (fun m : Fin i => w ⟨m.1, by omega⟩) j) /
      normSq (gramSchmidt (fun m : Fin i => w ⟨m.1, by omega⟩) j)) •
        gramSchmidt (fun m : Fin i => w ⟨m.1, by omega⟩) j) (gramSchmidt w ⟨i, hi⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [dotVec_smul_left, gramSchmidt_prefix_eq (by omega) w j,
      gramSchmidt_orthog hw (show (⟨j.1, by omega⟩ : Fin ell) ≠ ⟨i, hi⟩ from fun h => by simp [Fin.ext_iff] at h; omega),
      mul_zero]
  rw [h0, sub_zero]

lemma orthProj_orth_prefix {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) (i : Fin ell) :
    dotVec (orthProj w x) (gramSchmidt w i) = 0 := by
  unfold orthProj
  rw [dotVec_sub_left, dotVec_sum_left]
  have hsum : (∑ j : Fin ell, dotVec ((dotVec x (gramSchmidt w j) / normSq (gramSchmidt w j)) •
      gramSchmidt w j) (gramSchmidt w i)) = dotVec x (gramSchmidt w i) := by
    rw [Finset.sum_eq_single i]
    · rw [dotVec_smul_left]
      have hpos : normSq (gramSchmidt w i) ≠ 0 := ne_of_gt (normSq_pos (gramSchmidt_ne_zero hw i))
      unfold normSq at hpos ⊢; field_simp [hpos]
    · intro j _ hji
      rw [dotVec_smul_left, gramSchmidt_orthog hw hji, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rw [hsum, sub_self]

lemma orthProj_orth_w {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) (i : Fin ell) :
    dotVec (orthProj w x) (w i) = 0 := by
  rw [eq_sum_gramSchmidt w i, dotVec_add_right, orthProj_orth_prefix hw x i, zero_add, dotVec_sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rw [dotVec_smul_right, orthProj_orth_prefix hw x j, mul_zero]
  · exact dotVec_zero_right _

lemma dotVec_orthProj_self_eq {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) :
    dotVec (orthProj w x) x = normSq (orthProj w x) := by
  have h1 : x = orthProj w x + ∑ i : Fin ell, (dotVec x (gramSchmidt w i) / normSq (gramSchmidt w i)) • gramSchmidt w i := by
    unfold orthProj; abel
  calc dotVec (orthProj w x) x
      = dotVec (orthProj w x) (orthProj w x + ∑ i : Fin ell, (dotVec x (gramSchmidt w i) / normSq (gramSchmidt w i)) • gramSchmidt w i) := by
          rw [← h1]
    _ = normSq (orthProj w x) + ∑ i : Fin ell, dotVec (orthProj w x)
          ((dotVec x (gramSchmidt w i) / normSq (gramSchmidt w i)) • gramSchmidt w i) := by
          rw [dotVec_add_right, dotVec_sum_right]; rfl
    _ = normSq (orthProj w x) := by
          have h0 : ∑ i : Fin ell, dotVec (orthProj w x)
              ((dotVec x (gramSchmidt w i) / normSq (gramSchmidt w i)) • gramSchmidt w i) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [dotVec_smul_right, orthProj_orth_prefix hw x i, mul_zero]
          rw [h0, add_zero]

lemma normSq_orthProj_step {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) (i : ℕ) (hi : i < ell) :
    normSq (orthProj (fun j : Fin (i + 1) => w ⟨j.1, by omega⟩) x) =
      normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) x) -
        (dotVec x (gramSchmidt w ⟨i, hi⟩)) ^ 2 / normSq (gramSchmidt w ⟨i, hi⟩) := by
  rw [orthProj_step w x i hi, normSq_sub, dotVec_smul_right, normSq_smul, orthProj_dot_gs_eq hw x i hi]
  have hpos : normSq (gramSchmidt w ⟨i, hi⟩) ≠ 0 := ne_of_gt (normSq_pos (gramSchmidt_ne_zero hw ⟨i, hi⟩))
  field_simp [hpos]; ring

lemma normSq_orthProj_le {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) :
    normSq (orthProj w x) ≤ normSq x := by
  have h1 : ∀ k : ℕ, (hk : k ≤ ell) → normSq (orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) x) ≤ normSq x := by
    intro k
    induction k with
    | zero => intro _; rw [orthProj_zero]
    | succ k ih =>
      intro hk
      rw [normSq_orthProj_step hw x k (by omega)]
      have hnn : 0 ≤ (dotVec x (gramSchmidt w ⟨k, by omega⟩)) ^ 2 / normSq (gramSchmidt w ⟨k, by omega⟩) :=
        div_nonneg (sq_nonneg _) (normSq_nonneg _)
      linarith [ih (by omega)]
  exact h1 ell le_rfl

lemma gramMat_snoc_det_eq {ell a : ℕ} {w : Fin ell → Fin a → ℝ} (hw : LinearIndependent ℝ w)
    (x : Fin a → ℝ) :
    (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w x)).det = prefixDet w ell le_rfl * normSq (orthProj w x) := by
  by_cases hli : LinearIndependent ℝ (Fin.snoc (α := fun _ => Fin a → ℝ) w x)
  · rw [gramMat_det_eq_prod_gs hli, Fin.prod_univ_castSucc, prefixDet_eq_prod_gs hw ell le_rfl]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by rw [gramSchmidt_snoc_init w x i]
    · exact congrArg normSq (gramSchmidt_snoc_last w x)
  · -- Linearly dependent: `x ∈ span w`, so `orthProj w x = 0` and `(gramMat (Fin.snoc w x)).det = 0`!
    have hdet0 : (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w x)).det = 0 := by
      rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨c, hc_sum, i0, hi0⟩ := hli
      by_contra hne
      have hinj : Function.Injective (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w x)).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hmul0 : (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w x)).mulVec c = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
        have hdot : ∑ j : Fin (ell + 1), dotVec (Fin.snoc (α := fun _ => Fin a → ℝ) w x i) (Fin.snoc (α := fun _ => Fin a → ℝ) w x j) * c j =
            dotVec (Fin.snoc (α := fun _ => Fin a → ℝ) w x i) (∑ j : Fin (ell + 1), c j • Fin.snoc (α := fun _ => Fin a → ℝ) w x j) := by
          rw [dotVec_sum_right]; refine Finset.sum_congr rfl fun j _ => by rw [dotVec_smul_right]; ring
        rw [hdot, hc_sum, dotVec_zero_right]
      exact hi0 (congrFun (hinj (hmul0.trans (Matrix.mulVec_zero _).symm)) i0)
    have hmem : x ∈ Submodule.span ℝ (Set.range w) := by
      rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨c, hc_sum, i0, hi0⟩ := hli
      rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hc_sum
      have hinit : ∀ j : Fin ell, Fin.snoc (α := fun _ => Fin a → ℝ) w x j.castSucc = w j :=
        fun j => Fin.snoc_castSucc (α := fun _ => Fin a → ℝ) x w j
      simp_rw [hinit] at hc_sum
      have hcl_ne : c (Fin.last ell) ≠ 0 := by
        intro h0; rw [h0, zero_smul, add_zero] at hc_sum
        have hc0 := Fintype.linearIndependent_iff.mp hw (fun j => c j.castSucc) hc_sum
        by_cases hlast : i0 = Fin.last ell
        · rw [hlast] at hi0; exact hi0 h0
        · have hilt : i0.1 < ell := by have := Fin.val_ne_of_ne hlast; simp [Fin.last] at this; omega
          have hi0_eq : (⟨i0.1, hilt⟩ : Fin ell).castSucc = i0 := Fin.ext rfl
          rw [← hi0_eq] at hi0; exact hi0 (hc0 ⟨i0.1, hilt⟩)
      have hx_eq : x = ∑ j : Fin ell, (-(c j.castSucc / c (Fin.last ell))) • w j := by
        have h1 : c (Fin.last ell) • x = -(∑ j : Fin ell, c j.castSucc • w j) := eq_neg_of_add_eq_zero_right hc_sum
        have h2 := congrArg (fun v => (c (Fin.last ell))⁻¹ • v) h1
        simp only [smul_smul, inv_mul_cancel₀ hcl_ne, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← neg_smul]; congr 1; ring
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have horth0 : orthProj w x = 0 := by
      have hns0 : normSq (orthProj w x) = 0 := by
        rw [← dotVec_orthProj_self_eq hw x]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        rcases hmem with ⟨c, rfl⟩
        simp only [Finsupp.sum, dotVec_sum_right, dotVec_smul_right]
        exact Finset.sum_eq_zero fun j _ => by rw [orthProj_orth_w hw _ j, mul_zero]
      by_contra hne; exact ne_of_gt (normSq_pos hne) hns0
    rw [hdet0, horth0]; simp [normSq, dotVec]

/-- **Exact Integrality of Bareiss Vectors and Residuals (via Adjugate of Integer Gram Matrix):**
For any integral linearly independent `h : Fin ell → Fin a → ℤ` and any integral `x : Fin a → ℤ`:
- `D_ell = (gramMat (vecR ∘ h)).det` is a positive integer,
- `D_ell • orthProj (vecR ∘ h) (vecR x)` is an exact integer vector `vZ : Fin a → ℤ`,
- `D_ell * normSq (orthProj (vecR ∘ h) (vecR x))` is an exact integer `rZ = ∑ c, vZ c * x c`. -/
lemma prefixDet_smul_orthProj_int {ell a : ℕ} {h : Fin ell → Fin a → ℤ}
    (hli : LinearIndependent ℝ (fun i : Fin ell => vecR (h i))) (x : Fin a → ℤ) :
    ∃ (dZ : ℤ) (vZ : Fin a → ℤ) (rZ : ℤ),
      0 < dZ ∧
      (dZ : ℝ) = prefixDet (fun i => vecR (h i)) ell le_rfl ∧
      (∀ c : Fin a, (vZ c : ℝ) = (dZ : ℝ) * orthProj (fun i => vecR (h i)) (vecR x) c) ∧
      rZ = ∑ c : Fin a, vZ c * x c ∧
      (rZ : ℝ) = (dZ : ℝ) * normSq (orthProj (fun i => vecR (h i)) (vecR x)) := by
  let w : Fin ell → Fin a → ℝ := fun i => vecR (h i)
  let GZ : Matrix (Fin ell) (Fin ell) ℤ := Matrix.of fun i j => ∑ c : Fin a, h i c * h j c
  let GR : Matrix (Fin ell) (Fin ell) ℝ := gramMat w
  have hGR_eq : GR = GZ.map (Int.castRingHom ℝ) := by
    ext i j; simp [GR, GZ, gramMat, dotVec, w, vecR]
  let dZ : ℤ := GZ.det
  have hdZ_eq : (dZ : ℝ) = prefixDet w ell le_rfl := by
    have : prefixDet w ell le_rfl = GR.det := rfl
    rw [this, hGR_eq]
    change (dZ : ℝ) = ((Int.castRingHom ℝ).mapMatrix GZ).det
    rw [← RingHom.map_det]; rfl
  have hdZ_pos : 0 < dZ := by
    have hp : (0 : ℝ) < (dZ : ℝ) := by rw [hdZ_eq]; exact prefixDet_pos hli ell le_rfl
    exact_mod_cast hp
  -- Write `orthProj w (vecR x) = vecR x - ∑ i, α_i • w_i`, where `GR *ᵥ α = (fun i => dotVec (w i) (vecR x))`!
  let rhsZ : Fin ell → ℤ := fun i => ∑ c : Fin a, h i c * x c
  let αZ : Fin ell → ℤ := GZ.adjugate.mulVec rhsZ
  let vZ : Fin a → ℤ := fun c => dZ * x c - ∑ i : Fin ell, αZ i * h i c
  let rZ : ℤ := ∑ c : Fin a, vZ c * x c
  -- Check `vR = dZ • orthProj w (vecR x)` by checking BOTH lie in `dZ • vecR x + span w` and are orthogonal to `w`!
  have hvZ_eq : ∀ c : Fin a, (vZ c : ℝ) = (dZ : ℝ) * orthProj w (vecR x) c := by
    let vR : Fin a → ℝ := fun c => (vZ c : ℝ)
    let target : Fin a → ℝ := (dZ : ℝ) • orthProj w (vecR x)
    have hvR_orth : ∀ i : Fin ell, dotVec vR (w i) = 0 := by
      intro i
      -- `dotVec vR (w i) = dZ * rhsZ i - ∑ j, αZ j * GZ i j = dZ * rhsZ i - (GZ * GZ.adjugate *ᵥ rhsZ) i = 0`!
      have hint0 : ∑ c : Fin a, vZ c * h i c = 0 := by
        have h1 : ∑ c : Fin a, vZ c * h i c = dZ * rhsZ i - (GZ.mulVec αZ) i := by
          simp only [vZ, rhsZ, GZ, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        rw [h1]
        have hadj : GZ.mulVec αZ = dZ • rhsZ := by
          dsimp only [αZ]
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hadj, Pi.smul_apply, smul_eq_mul, sub_self]
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hint0
      simpa [dotVec, vR, w, vecR] using hcast
    have hdiff_span : vR - target ∈ Submodule.span ℝ (Set.range w) := by
      -- Both `vR` and `target` equal `(dZ : ℝ) • vecR x - (element of span w)`!
      have hvR_eq : vR = (dZ : ℝ) • vecR x - ∑ i : Fin ell, (αZ i : ℝ) • w i := by
        funext c; simp [vR, vZ, vecR, w]
      have ht_eq : target = (dZ : ℝ) • vecR x -
          ∑ i : Fin ell, ((dZ : ℝ) * (dotVec (vecR x) (gramSchmidt w i) / normSq (gramSchmidt w i))) • gramSchmidt w i := by
        funext c; simp only [target, orthProj, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
          mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hgs_span : ∀ i : Fin ell, gramSchmidt w i ∈ Submodule.span ℝ (Set.range w) := fun i => by
        obtain ⟨μ, _, _, hμ⟩ := gramSchmidt_mem_span w i
        rw [hμ]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hsub_eq : vR - target =
          (∑ i : Fin ell, ((dZ : ℝ) * (dotVec (vecR x) (gramSchmidt w i) / normSq (gramSchmidt w i))) • gramSchmidt w i) -
          (∑ i : Fin ell, (αZ i : ℝ) • w i) := by rw [hvR_eq, ht_eq]; abel
      rw [hsub_eq]
      exact Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgs_span i))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hdiff_orth : ∀ i : Fin ell, dotVec (vR - target) (w i) = 0 := fun i => by
      rw [dotVec_sub_left, hvR_orth i, dotVec_smul_left, orthProj_orth_w hli (vecR x) i, mul_zero, sub_zero]
    have hdiff_zero : vR - target = 0 := by
      have hns : normSq (vR - target) = 0 := by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hdiff_span
        rcases hdiff_span with ⟨c, hc⟩
        unfold normSq
        calc dotVec (vR - target) (vR - target)
            = dotVec (vR - target) (c.sum fun i α => α • w i) := by rw [← hc]
          _ = 0 := by
            simp only [Finsupp.sum, dotVec_sum_right, dotVec_smul_right]
            exact Finset.sum_eq_zero fun i _ => by rw [hdiff_orth i, mul_zero]
      by_contra hne; exact ne_of_gt (normSq_pos hne) hns
    intro c
    have hc := congrFun (sub_eq_zero.mp hdiff_zero) c
    exact hc
  have hrZ_eq : (rZ : ℝ) = (dZ : ℝ) * normSq (orthProj w (vecR x)) := by
    rw [← dotVec_orthProj_self_eq hli (vecR x)]
    dsimp only [rZ, dotVec]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [hvZ_eq c]; simp [vecR]; ring
  exact ⟨dZ, vZ, rZ, hdZ_pos, hdZ_eq, hvZ_eq, rfl, hrZ_eq⟩

/-- Exact Bareiss Gram-Schmidt state invariant maintained along every DFS branch. -/
structure BareissInv (ell a : ℕ) (h : Fin ell → Fin a → ℤ) (dPrev uRows : Array Int64) : Prop where
  ha : a ≤ 20
  hli : LinearIndependent ℝ (fun i : Fin ell => vecR (h i))
  hd_sz : ell + 1 ≤ dPrev.size
  hu_sz : ell * a ≤ uRows.size
  hd_spec : ∀ k : Fin (ell + 1),
    ((dPrev[k.1]!).toInt : ℝ) = prefixDet (fun i => vecR (h i)) k.1 (by omega) ∧
    1 ≤ (dPrev[k.1]!).toInt ∧ (dPrev[k.1]!).toInt ≤ GRAM_LIM.toInt
  hu_spec : ∀ (i : Fin ell) (c : Fin a),
    ((uRows[i.1 * a + c.1]!).toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) i.1 (by omega) * gramSchmidt (fun j => vecR (h j)) i c ∧
    -(GRAM_LIM.toInt) ≤ (uRows[i.1 * a + c.1]!).toInt ∧ (uRows[i.1 * a + c.1]!).toInt ≤ GRAM_LIM.toInt

lemma gramLim_toInt : GRAM_LIM.toInt = 50000000 := by decide

/-- Bound `|br.dotInt64 uRows base|` and exact equality with `∑ c < a, br.vec c * uRows[base + c]`. -/
lemma bitRow_dotInt64_bareiss {ell a : ℕ} {h : Fin ell → Fin a → ℤ} {dPrev uRows : Array Int64}
    (hb : BareissInv ell a h dPrev uRows) {br : BitRow} (hbr : ValidBitRow a br) (i : Fin ell) :
    ((br.dotInt64 uRows (i.1 * a)).toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) i.1 (by omega) *
        dotVec (vecR (br.vecFin a)) (gramSchmidt (fun j => vecR (h j)) i) ∧
    -(1000000000 : ℤ) ≤ (br.dotInt64 uRows (i.1 * a)).toInt ∧
    (br.dotInt64 uRows (i.1 * a)).toInt ≤ 1000000000 := by
  have hbound : ∀ c < a, (uRows[i.1 * a + c]!).toInt.natAbs ≤ 50000000 := fun c hc => by
    have hsp := hb.hu_spec i ⟨c, hc⟩
    rw [gramLim_toInt] at hsp
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hsp.2.1, hsp.2.2⟩)
  have hbase : i.1 * a + a ≤ uRows.size := by
    have h1 : (i.1 + 1) * a ≤ ell * a := Nat.mul_le_mul_right a i.2
    have := hb.hu_sz; nlinarith
  have hdot := FastGenumCore.BitRow.dotInt64_spec hbr (M := 50000000) hbase hbound (by have := hb.ha; omega)
  have habs_le : |(br.dotInt64 uRows (i.1 * a)).toInt| ≤ 1000000000 := by
    rw [hdot]
    calc |∑ c : Fin a, br.vec c.1 * (uRows[i.1 * a + c.1]!).toInt|
        ≤ ∑ c : Fin a, |br.vec c.1 * (uRows[i.1 * a + c.1]!).toInt| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin a, (50000000 : ℤ) := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          have hv : |br.vec c.1| ≤ 1 := by rcases hbr.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
          have hu_le : |(uRows[i.1 * a + c.1]!).toInt| ≤ 50000000 := by
            have := Int.ofNat_le.mpr (hbound c.1 c.2); simpa [Int.natCast_natAbs] using this
          calc |br.vec c.1| * |(uRows[i.1 * a + c.1]!).toInt| ≤ 1 * 50000000 :=
                mul_le_mul hv hu_le (abs_nonneg _) (by omega)
            _ = 50000000 := one_mul _
      _ = (a : ℤ) * 50000000 := by simp
      _ ≤ 20 * 50000000 := by have := hb.ha; omega
      _ = 1000000000 := by norm_num
  have hreal : ((br.dotInt64 uRows (i.1 * a)).toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) i.1 (by omega) *
        dotVec (vecR (br.vecFin a)) (gramSchmidt (fun j => vecR (h j)) i) := by
    rw [hdot]; push_cast
    unfold dotVec; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hb.hu_spec i c).1]; simp [vecR, BitRow.vecFin]; ring
  exact ⟨hreal, (abs_le.mp habs_le).1, (abs_le.mp habs_le).2⟩

/-- **Exact specification of `computeR`:**
Under `BareissInv ell a h dPrev uRows` and `ValidBitRow a br`, `computeR br ell a dPrev uRows`
computes the EXACT integer `det(G(h_0..h_{ell-1}, br)) = D_ell * ‖br_⊥^{(ell)}‖²` with zero
`Int64` wraparound! -/
theorem computeR_spec {ell a : ℕ} {h : Fin ell → Fin a → ℤ} {dPrev uRows : Array Int64}
    (hb : BareissInv ell a h dPrev uRows) {br : BitRow} (hbr : ValidBitRow a br) :
    ((computeR br ell a dPrev uRows).toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) ell le_rfl *
        normSq (orthProj (fun j => vecR (h j)) (vecR (br.vecFin a))) ∧
    ((computeR br ell a dPrev uRows).toInt : ℝ) =
      (gramMat (Fin.snoc (fun j => vecR (h j)) (vecR (br.vecFin a)))).det ∧
    0 ≤ (computeR br ell a dPrev uRows).toInt := by
  let w : Fin ell → Fin a → ℝ := fun j => vecR (h j)
  let x : Fin a → ℤ := br.vecFin a
  have hx_norm : normSq (vecR x) = (br.wt.toNat : ℝ) := by
    rw [hbr.wt_eq_sum_natAbs]; unfold normSq dotVec vecR; simp only [x, BitRow.vecFin]; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases hbr.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
  have hwt_le20 : br.wt.toNat ≤ 20 := by
    have := hbr.wt_le_a; have := hb.ha; omega
  -- Prove invariant of `computeR.go` by induction on `ell - i`!
  have hgo : ∀ (i : ℕ) (hi : i ≤ ell) (rv : Int64),
      ((rv.toInt : ℝ) = prefixDet w i hi * normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) (vecR x))) →
      0 ≤ rv.toInt →
      ((computeR.go br ell a dPrev uRows i rv).toInt : ℝ) =
        prefixDet w ell le_rfl * normSq (orthProj w (vecR x)) ∧
      0 ≤ (computeR.go br ell a dPrev uRows i rv).toInt := by
    intro i
    induction hrem : ell - i generalizing i with
    | zero =>
      intro hi rv hrv hnn
      have hie : i = ell := by omega
      subst hie
      unfold computeR.go; simp only [ge_iff_le, le_rfl, ↓reduceIte]
      exact ⟨hrv, hnn⟩
    | succ d ih =>
      intro hi rv hrv hnn
      have hilt : i < ell := by omega
      unfold computeR.go
      simp only [ge_iff_le, show ¬(ell ≤ i) by omega, ↓reduceIte]
      set proj := br.dotInt64 uRows (i * a)
      set di := dPrev[i]!
      set di1 := dPrev[i + 1]!
      obtain ⟨hprojR, hproj_lo, hproj_hi⟩ := bitRow_dotInt64_bareiss hb hbr ⟨i, hilt⟩
      obtain ⟨hdiR, hdi_lo, hdi_hi⟩ := hb.hd_spec ⟨i, by omega⟩
      obtain ⟨hdi1R, hdi1_lo, hdi1_hi⟩ := hb.hd_spec ⟨i + 1, by omega⟩
      rw [gramLim_toInt] at hdi_hi hdi1_hi
      -- Bound `rv.toInt ≤ 20 * 50000000 = 10^9`!
      have hrv_le : rv.toInt ≤ 1000000000 := by
        have hns_le : normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) (vecR x)) ≤ 20 := by
          calc normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) (vecR x))
              ≤ normSq (vecR x) := normSq_orthProj_le (hb.hli.comp (fun j : Fin i => (⟨j.1, by omega⟩ : Fin ell))
                  (fun _ _ h => Fin.ext (Fin.mk.inj h))) (vecR x)
            _ = (br.wt.toNat : ℝ) := hx_norm
            _ ≤ 20 := by exact_mod_cast hwt_le20
        have hR : (rv.toInt : ℝ) ≤ (1000000000 : ℝ) := by
          rw [hrv, ← hdiR]
          calc (di.toInt : ℝ) * normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) (vecR x))
              ≤ (50000000 : ℝ) * 20 := mul_le_mul (by exact_mod_cast hdi_hi) hns_le (normSq_nonneg _) (by norm_num)
            _ = 1000000000 := by norm_num
        exact_mod_cast hR
      -- Exact integer `rNext` at level `i + 1`!
      have hli_i1 : LinearIndependent ℝ (fun j : Fin (i + 1) => vecR (h ⟨j.1, by omega⟩)) :=
        hb.hli.comp (fun j : Fin (i + 1) => (⟨j.1, by omega⟩ : Fin ell)) (fun _ _ h => Fin.ext (Fin.mk.inj h))
      obtain ⟨dZ1, _, rNext, _, hdZ1R, _, _, hrNextR⟩ := prefixDet_smul_orthProj_int hli_i1 x
      have hdZ1_eq : (dZ1 : ℝ) = prefixDet w (i + 1) (by omega) := hdZ1R
      -- Prove the exact integer identity `di1.toInt * rv.toInt - proj.toInt * proj.toInt = rNext * di.toInt`!
      have hexactR : ((di1.toInt * rv.toInt - proj.toInt * proj.toInt : ℤ) : ℝ) = ((rNext * di.toInt : ℤ) : ℝ) := by
        push_cast
        rw [hdi1R, hrv, hprojR, hrNextR, hdZ1_eq, hdiR]
        change prefixDet w (i + 1) (by omega) * (prefixDet w i hi * normSq (orthProj (fun j : Fin i => w ⟨j.1, by omega⟩) (vecR x))) -
            (prefixDet w i hi * dotVec (vecR x) (gramSchmidt w ⟨i, hilt⟩)) *
            (prefixDet w i hi * dotVec (vecR x) (gramSchmidt w ⟨i, hilt⟩)) =
            prefixDet w (i + 1) (by omega) * normSq (orthProj (fun j : Fin (i + 1) => w ⟨j.1, by omega⟩) (vecR x)) * prefixDet w i hi
        rw [normSq_orthProj_step hb.hli (vecR x) i hilt]
        have hd_succ : prefixDet w (i + 1) (by omega) = prefixDet w i hi * normSq (gramSchmidt w ⟨i, hilt⟩) :=
          prefixDet_succ hb.hli i hilt
        have hgs_ne : normSq (gramSchmidt w ⟨i, hilt⟩) ≠ 0 :=
          ne_of_gt (normSq_pos (gramSchmidt_ne_zero hb.hli ⟨i, hilt⟩))
        rw [hd_succ]; dsimp only [w] at hgs_ne ⊢; field_simp [hgs_ne]
      have hexactZ : di1.toInt * rv.toInt - proj.toInt * proj.toInt = rNext * di.toInt := by
        exact_mod_cast hexactR
      -- Zero Int64 overflow!
      have hm1 : (di1 * rv).toInt = di1.toInt * rv.toInt :=
        int64_toInt_mul (by nlinarith) (by nlinarith)
      have hm2 : (proj * proj).toInt = proj.toInt * proj.toInt :=
        int64_toInt_mul (by nlinarith) (by nlinarith)
      have hsub : (di1 * rv - proj * proj).toInt = di1.toInt * rv.toInt - proj.toInt * proj.toInt := by
        rw [int64_toInt_sub (by rw [hm1, hm2]; nlinarith) (by rw [hm1, hm2]; nlinarith), hm1, hm2]
      have hdi_pos : (0 : ℤ) < di.toInt := lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hdi_lo
      have hdiv : ((di1 * rv - proj * proj) / di).toInt = rNext :=
        int64_toInt_div_exact hdi_pos (by rw [hsub, hexactZ])
      have hrNext_nn : 0 ≤ rNext := by
        have hR : (0 : ℝ) ≤ (rNext : ℝ) := by
          rw [hrNextR, hdZ1_eq]
          exact mul_nonneg (le_of_lt (prefixDet_pos hb.hli (i + 1) (by omega))) (normSq_nonneg _)
        exact_mod_cast hR
      by_cases hle0 : ((di1 * rv - proj * proj) / di) ≤ 0
      · simp only [hle0, ↓reduceIte]
        have hrNext0 : rNext = 0 := by
          have : ((di1 * rv - proj * proj) / di).toInt ≤ 0 := by
            have := Int64.le_iff_toInt_le.mp hle0; simpa using this
          omega
        -- `rNext = 0` implies `orthProj_{i+1} = 0`, hence `orthProj_ell = 0`!
        have hns0 : normSq (orthProj (fun j : Fin (i + 1) => w ⟨j.1, by omega⟩) (vecR x)) = 0 := by
          rw [hrNext0, Int.cast_zero, hdZ1_eq] at hrNextR
          exact (mul_eq_zero.mp hrNextR.symm).resolve_left (ne_of_gt (prefixDet_pos hb.hli (i + 1) (by omega)))
        have hns_ell0 : normSq (orthProj w (vecR x)) = 0 := by
          have hle_ns : ∀ m, i + 1 ≤ m → (hm : m ≤ ell) →
              normSq (orthProj (fun j : Fin m => w ⟨j.1, by omega⟩) (vecR x)) ≤ 0 := by
            intro m
            induction m with
            | zero => intro h1; omega
            | succ m ihm =>
              intro h1 hm
              by_cases hmeq : i + 1 = m + 1
              · rcases show m = i by omega with rfl
                exact le_of_eq hns0
              · rw [normSq_orthProj_step hb.hli (vecR x) m (by omega)]
                have hnn' : 0 ≤ (dotVec (vecR x) (gramSchmidt w ⟨m, by omega⟩)) ^ 2 / normSq (gramSchmidt w ⟨m, by omega⟩) :=
                  div_nonneg (sq_nonneg _) (normSq_nonneg _)
                linarith [ihm (by omega) (by omega)]
          exact le_antisymm (hle_ns ell (by omega) le_rfl) (normSq_nonneg _)
        refine ⟨by rw [hns_ell0, mul_zero]; simp [show (0 : Int64).toInt = 0 from rfl], by decide⟩
      · simp only [hle0, ↓reduceIte]
        exact ih (i + 1) (by omega) (by omega) _ (by rw [hdiv, hrNextR, hdZ1_eq]) (by omega)
  unfold computeR
  have hinit : ((Int64.ofNat br.wt.toNat).toInt : ℝ) =
      prefixDet w 0 (Nat.zero_le ell) * normSq (orthProj (fun j : Fin 0 => w ⟨j.1, by omega⟩) (vecR x)) := by
    rw [prefixDet_zero, one_mul, orthProj_zero, hx_norm, int64_toInt_ofNat (by omega)]; simp
  have hres := hgo 0 (Nat.zero_le ell) (Int64.ofNat br.wt.toNat) hinit
    (by rw [int64_toInt_ofNat (by omega)]; exact Int.natCast_nonneg _)
  exact ⟨hres.1, hres.1.trans (gramMat_snoc_det_eq hb.hli (vecR x)).symm, hres.2⟩

/-- **Exact specification of `pushOrthRow`:**
Whenever `pushOrthRow br ell a dPrev uRows = some (dNew, uNew)` under `BareissInv ell a h dPrev uRows`
and `ValidBitRow a br`, `(dNew, uNew)` gives the exact Bareiss Gram-Schmidt extension to `ell + 1`! -/
theorem pushOrthRow_spec {ell a : ℕ} {h : Fin ell → Fin a → ℤ} {dPrev uRows : Array Int64}
    (hb : BareissInv ell a h dPrev uRows) {br : BitRow} (hbr : ValidBitRow a br)
    {dNew : Int64} {uNew : Array Int64}
    (hpush : pushOrthRow br ell a dPrev uRows = some (dNew, uNew))
    (hd_sz' : ell + 2 ≤ dPrev.size) (hu_sz' : (ell + 1) * a ≤ uRows.size) :
    let h' : Fin (ell + 1) → Fin a → ℤ := Fin.snoc h (br.vecFin a)
    let dPrevNew := dPrev.set! (ell + 1) dNew
    let uRowsNew := Id.run (forIn [0 : a] uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
    dNew = computeR br ell a dPrev uRows ∧
    uNew.size = a ∧
    (∀ c : Fin a, ((uNew[c.1]!).toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) ell le_rfl *
        orthProj (fun j => vecR (h j)) (vecR (br.vecFin a)) c ∧
      -(GRAM_LIM.toInt) ≤ (uNew[c.1]!).toInt ∧ (uNew[c.1]!).toInt ≤ GRAM_LIM.toInt) ∧
    BareissInv (ell + 1) a h' dPrevNew uRowsNew := by
  let w : Fin ell → Fin a → ℝ := fun j => vecR (h j)
  let x : Fin a → ℤ := br.vecFin a
  have hwt_le20 : br.wt.toNat ≤ 20 := by have := hbr.wt_le_a; have := hb.ha; omega
  have hx_norm : normSq (vecR x) = (br.wt.toNat : ℝ) := by
    rw [hbr.wt_eq_sum_natAbs]; unfold normSq dotVec vecR; simp only [x, BitRow.vecFin]; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases hbr.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
  -- Unfold `pushOrthRow` and characterize the outer `for i in [0 : ell]` loop!
  let stepC (i : ℕ) (dot di di1 : Int64) (arr : Array Int64) (c : ℕ) : Array Int64 :=
    arr.set! c ((di1 * arr[c]! - dot * uRows[i * a + c]!) / di)
  let stepI (arr : Array Int64) (i : ℕ) : Array Int64 :=
    let dot := br.dotInt64 uRows (i * a)
    let di := dPrev[i]!
    let di1 := dPrev[i + 1]!
    (List.range a).foldl (stepC i dot di di1) arr
  let v0 : Array Int64 := Array.ofFn fun c : Fin a => br.entry c.1
  let vFin : Array Int64 := (List.range ell).foldl stepI v0
  -- Characterize the `k`-th prefix `(List.range k).foldl stepI v0` for all `k ≤ ell`!
  have hv_inv : ∀ (k : ℕ) (hk : k ≤ ell),
      ((List.range k).foldl stepI v0).size = a ∧
      ∀ c : Fin a,
        ((((List.range k).foldl stepI v0)[c.1]!).toInt : ℝ) =
          prefixDet w k hk * orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [v0], fun c => ?_⟩
      simp only [List.range_zero, List.foldl_nil, v0]
      have hlt : c.1 < (Array.ofFn fun c : Fin a => br.entry c.1).size := by simp [c.2]
      rw [getElem!_pos _ c.1 hlt, Array.getElem_ofFn, FastGenumCore.BitRow.entry_toInt br (by have := hb.ha; omega),
        prefixDet_zero, one_mul, orthProj_zero]; rfl
    | succ k ih =>
      intro hk
      obtain ⟨hsz_k, hval_k⟩ := ih (by omega)
      set vk := (List.range k).foldl stepI v0
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepI]
      set dot := br.dotInt64 uRows (k * a)
      set di := dPrev[k]!
      set di1 := dPrev[k + 1]!
      obtain ⟨hdotR, hdot_lo, hdot_hi⟩ := bitRow_dotInt64_bareiss hb hbr ⟨k, by omega⟩
      obtain ⟨hdiR, hdi_lo, hdi_hi⟩ := hb.hd_spec ⟨k, by omega⟩
      obtain ⟨hdi1R, hdi1_lo, hdi1_hi⟩ := hb.hd_spec ⟨k + 1, by omega⟩
      rw [gramLim_toInt] at hdi_hi hdi1_hi
      -- Exact integer vector `vZ_next` at level `k + 1`!
      have hli_k1 : LinearIndependent ℝ (fun j : Fin (k + 1) => vecR (h ⟨j.1, by omega⟩)) :=
        hb.hli.comp (fun j : Fin (k + 1) => (⟨j.1, by omega⟩ : Fin ell)) (fun _ _ h => Fin.ext (Fin.mk.inj h))
      obtain ⟨dZ1, vZ1, _, _, hdZ1R, hvZ1R, _, _⟩ := prefixDet_smul_orthProj_int hli_k1 x
      -- For each coordinate `c : Fin a`, show `(di1 * vk[c] - dot * uRows[k*a+c]) / di = vZ1 c` with zero overflow!
      have hcoord : ∀ c : Fin a,
          ((di1 * vk[c.1]! - dot * uRows[k * a + c.1]!) / di).toInt = vZ1 c := by
        intro c
        obtain ⟨huR, hu_lo, hu_hi⟩ := hb.hu_spec ⟨k, by omega⟩ c
        rw [gramLim_toInt] at hu_lo hu_hi
        -- Bound `|vk[c].toInt| ≤ 5 * 50000000 = 250000000` (since `(orthProj_k c)^2 ≤ ‖orthProj_k‖^2 ≤ 20 < 25`)!
        have hvk_abs : |((vk[c.1]!).toInt)| ≤ 250000000 := by
          have hsq : (orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c) ^ 2 ≤ 20 := by
            have h1 : (orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c) ^ 2 ≤
                normSq (orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x)) := by
              unfold normSq dotVec
              have hterm : ∀ j : Fin a, 0 ≤ orthProj (fun m : Fin k => w ⟨m.1, by omega⟩) (vecR x) j *
                  orthProj (fun m : Fin k => w ⟨m.1, by omega⟩) (vecR x) j := fun j => mul_self_nonneg _
              simpa [sq] using Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ c)
            have h2 := normSq_orthProj_le (hb.hli.comp (fun j : Fin k => (⟨j.1, by omega⟩ : Fin ell))
              (fun _ _ h => Fin.ext (Fin.mk.inj h))) (vecR x)
            rw [hx_norm] at h2
            have h20 : (br.wt.toNat : ℝ) ≤ 20 := by exact_mod_cast hwt_le20
            change normSq (orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x)) ≤ _ at h2
            linarith
          have habs_p : |orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c| ≤ 5 := by
            rw [abs_le]; constructor <;> nlinarith
          have hR : |((vk[c.1]!).toInt : ℝ)| ≤ 250000000 := by
            rw [hval_k c, ← hdiR, abs_mul]
            have hdi_pos : (0 : ℤ) < di.toInt := by dsimp only [di]; dsimp only at hdi_lo; omega
            have hdi_abs : |(di.toInt : ℝ)| ≤ 50000000 := by
              rw [abs_of_pos (by exact_mod_cast hdi_pos)]; exact_mod_cast hdi_hi
            calc |(di.toInt : ℝ)| * |orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c|
                ≤ 50000000 * 5 := mul_le_mul hdi_abs habs_p (abs_nonneg _) (by norm_num)
              _ = 250000000 := by norm_num
          exact_mod_cast hR
        have hvk_lo : -(250000000 : ℤ) ≤ (vk[c.1]!).toInt := (abs_le.mp hvk_abs).1
        have hvk_hi : (vk[c.1]!).toInt ≤ 250000000 := (abs_le.mp hvk_abs).2
        have hexactR : ((di1.toInt * (vk[c.1]!).toInt - dot.toInt * (uRows[k * a + c.1]!).toInt : ℤ) : ℝ) =
            ((vZ1 c * di.toInt : ℤ) : ℝ) := by
          push_cast
          rw [hdi1R, hval_k c, hdotR, huR, hvZ1R c, hdZ1R, hdiR]
          change prefixDet w (k + 1) (by omega) * (prefixDet w k (by omega) * orthProj (fun j : Fin k => w ⟨j.1, by omega⟩) (vecR x) c) -
              (prefixDet w k (by omega) * dotVec (vecR x) (gramSchmidt w ⟨k, by omega⟩)) *
              (prefixDet w k (by omega) * gramSchmidt w ⟨k, by omega⟩ c) =
              prefixDet w (k + 1) (by omega) * orthProj (fun j : Fin (k + 1) => w ⟨j.1, by omega⟩) (vecR x) c * prefixDet w k (by omega)
          rw [orthProj_step w (vecR x) k (by omega)]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hd_succ := prefixDet_succ hb.hli k (by omega)
          have hgs_ne : normSq (gramSchmidt w ⟨k, by omega⟩) ≠ 0 :=
            ne_of_gt (normSq_pos (gramSchmidt_ne_zero hb.hli ⟨k, by omega⟩))
          rw [hd_succ]; dsimp only [w] at hgs_ne ⊢; field_simp [hgs_ne]
        have hexactZ : di1.toInt * (vk[c.1]!).toInt - dot.toInt * (uRows[k * a + c.1]!).toInt = vZ1 c * di.toInt := by
          exact_mod_cast hexactR
        have hm1 : (di1 * vk[c.1]!).toInt = di1.toInt * (vk[c.1]!).toInt :=
          int64_toInt_mul (by nlinarith) (by nlinarith)
        have hm2 : (dot * uRows[k * a + c.1]!).toInt = dot.toInt * (uRows[k * a + c.1]!).toInt :=
          int64_toInt_mul (by nlinarith) (by nlinarith)
        have hsub : (di1 * vk[c.1]! - dot * uRows[k * a + c.1]!).toInt =
            di1.toInt * (vk[c.1]!).toInt - dot.toInt * (uRows[k * a + c.1]!).toInt := by
          rw [int64_toInt_sub (by rw [hm1, hm2]; nlinarith) (by rw [hm1, hm2]; nlinarith), hm1, hm2]
        exact int64_toInt_div_exact (by dsimp only [di]; dsimp only at hdi_lo; omega : (0 : ℤ) < di.toInt) (by rw [hsub, hexactZ])
      -- Fold `stepC` over `List.range a`!
      have hfoldC : ∀ (m : ℕ) (hm : m ≤ a),
          ((List.range m).foldl (stepC k dot di di1) vk).size = a ∧
          (∀ c : Fin a, c.1 < m → (((List.range m).foldl (stepC k dot di di1) vk)[c.1]!).toInt = vZ1 c) ∧
          (∀ c : Fin a, m ≤ c.1 → ((List.range m).foldl (stepC k dot di di1) vk)[c.1]! = vk[c.1]!) := by
        intro m
        induction m with
        | zero => intro _; exact ⟨hsz_k, fun _ hc => by omega, fun _ _ => rfl⟩
        | succ m ihm =>
          intro hm
          obtain ⟨hs_m, hlt_m, hge_m⟩ := ihm (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set vm := (List.range m).foldl (stepC k dot di di1) vk
          dsimp only [stepC]
          simp only [Array.set!_eq_setIfInBounds]
          refine ⟨by simp [hs_m], fun c hc => ?_, fun c hc => ?_⟩
          · have hlt_a : c.1 < vm.size := by omega
            have hlt' : c.1 < (vm.setIfInBounds m ((di1 * vm[m]! - dot * uRows[k * a + m]!) / di)).size := by simp [hs_m, c.2]
            rw [getElem!_pos _ c.1 hlt', Array.getElem_setIfInBounds (hj := hlt_a)]
            split_ifs with heq
            · have hcm : c = ⟨m, by omega⟩ := Fin.ext heq.symm
              rw [hcm, hge_m ⟨m, by omega⟩ le_rfl]
              exact hcoord ⟨m, by omega⟩
            · rw [← getElem!_pos vm c.1 hlt_a]; exact hlt_m c (by omega)
          · have hlt_a : c.1 < vm.size := by omega
            have hlt' : c.1 < (vm.setIfInBounds m ((di1 * vm[m]! - dot * uRows[k * a + m]!) / di)).size := by simp [hs_m, c.2]
            rw [getElem!_pos _ c.1 hlt', Array.getElem_setIfInBounds (hj := hlt_a)]
            split_ifs with heq
            · omega
            · rw [← getElem!_pos vm c.1 hlt_a]; exact hge_m c (by omega)
      obtain ⟨hs_a, hval_a, _⟩ := hfoldC a le_rfl
      refine ⟨hs_a, fun c => by rw [hval_a c c.2, hvZ1R c, hdZ1R]; rfl⟩
  -- Relate `pushOrthRow`'s `do` block to `vFin` and extract `dNew`, `uNew`, and range checks!
  have hpush_eq : pushOrthRow br ell a dPrev uRows =
      (let dNew := br.dotInt64 vFin 0
       if dNew <= 0 || dNew > GRAM_LIM then none
       else if (List.range a).all (fun c => decide (-(GRAM_LIM) ≤ vFin[c]! ∧ vFin[c]! ≤ GRAM_LIM)) then
         some (dNew, vFin)
       else none) := by
    unfold pushOrthRow
    have hloop_v : (Id.run (forIn [0 : ell] v0 fun i v => pure (ForInStep.yield
        (Id.run (forIn [0 : a] v fun c v' => pure (ForInStep.yield
          (v'.set! c ((dPrev[i + 1]! * v'[c]! - br.dotInt64 uRows (i * a) * uRows[i * a + c]!) / dPrev[i]!)))))))) = vFin := by
      rw [forIn_range_foldl]
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id']
      congr 1; funext v i
      rw [forIn_range_foldl]
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id']; rfl
    have hcheck_all : ∀ (v : Array Int64) (dN : Int64),
        (Id.run do
          for c in [0 : a] do
            let x := v[c]!
            if x < -GRAM_LIM || x > GRAM_LIM then return none
          return some (dN, v) : Option (Int64 × Array Int64)) =
        (if (List.range a).all (fun c => decide (-GRAM_LIM ≤ v[c]! ∧ v[c]! ≤ GRAM_LIM)) then some (dN, v) else none) := by
      intro v dN
      have hlist : ∀ (xs : List ℕ),
          (forIn (m := Id) xs ((none : Option (Option (Int64 × Array Int64))), ()) fun c _ =>
            if (v[c]! < -GRAM_LIM || v[c]! > GRAM_LIM) = true then pure (ForInStep.done (some none, ()))
            else pure (ForInStep.yield (none, ()))).run =
          (if xs.all (fun c => decide (-GRAM_LIM ≤ v[c]! ∧ v[c]! ≤ GRAM_LIM)) then none else some none, ()) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.forIn_cons, List.all_cons, pure, bind]
          by_cases hbad : (v[x]! < -GRAM_LIM || v[x]! > GRAM_LIM) = true
          · have hnot : ¬(-GRAM_LIM ≤ v[x]! ∧ v[x]! ≤ GRAM_LIM) := by
              rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbad
              intro ⟨h1, h2⟩; rcases hbad with h | h
              · exact not_le_of_gt (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp h1)
              · exact not_le_of_gt (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp h2)
            simp [Id.run, hbad, hnot]
          · have hok : -GRAM_LIM ≤ v[x]! ∧ v[x]! ≤ GRAM_LIM := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
              exact ⟨Int64.le_iff_toInt_le.mpr (le_of_not_gt (mt Int64.lt_iff_toInt_lt.mpr hbad.1)),
                     Int64.le_iff_toInt_le.mpr (le_of_not_gt (mt Int64.lt_iff_toInt_lt.mpr hbad.2))⟩
            simp only [hbad, Bool.false_eq_true, ↓reduceIte, hok, and_self, decide_true, Bool.true_and]
            exact ih
      have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([0 : a] : Std.Legacy.Range)
        ((none : Option (Option (Int64 × Array Int64))), ()) (fun c _ =>
          if (v[c]! < -GRAM_LIM || v[c]! > GRAM_LIM) = true then pure (ForInStep.done (some none, ()))
          else pure (ForInStep.yield (none, ())))
      have hr : ([0 : a] : Std.Legacy.Range).start = 0 ∧ ([0 : a] : Std.Legacy.Range).size = a ∧
          ([0 : a] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
      rw [hr.1, hr.2.1, hr.2.2, List.range'_eq_map_range] at hrew
      simp only [Nat.zero_add, List.map_id'] at hrew
      simp only [Id.run_bind]
      rw [hrew, hlist (List.range a)]
      split_ifs <;> rfl
    have hv_do : (Id.run do
        let mut v : Array Int64 := Array.ofFn fun (c : Fin a) => br.entry c.1
        for i in [0 : ell] do
          let dot := br.dotInt64 uRows (i * a)
          let di := dPrev[i]!
          let di1 := dPrev[i + 1]!
          let base := i * a
          for c in [0 : a] do
            let num := di1 * v[c]! - dot * uRows[base + c]!
            v := v.set! c (num / di)
        return v) = vFin := by
      rw [← hloop_v]; rfl
    dsimp only [Id.run, pure, bind]
    change (let v := (Id.run do
        let mut v : Array Int64 := Array.ofFn fun (c : Fin a) => br.entry c.1
        for i in [0 : ell] do
          let dot := br.dotInt64 uRows (i * a)
          let di := dPrev[i]!
          let di1 := dPrev[i + 1]!
          let base := i * a
          for c in [0 : a] do
            let num := di1 * v[c]! - dot * uRows[base + c]!
            v := v.set! c (num / di)
        return v)
      let dNew := br.dotInt64 v 0
      if dNew <= 0 || dNew > GRAM_LIM then none
      else (Id.run do
        for c in [0 : a] do
          let x := v[c]!
          if x < -GRAM_LIM || x > GRAM_LIM then return none
        return some (dNew, v))) = _
    dsimp only
    rw [hv_do, hcheck_all]
  rw [hpush_eq] at hpush
  dsimp only at hpush
  have hd_bad : ¬ ((br.dotInt64 vFin 0 ≤ 0 || br.dotInt64 vFin 0 > GRAM_LIM) = true) := by
    intro h; simp [h] at hpush
  simp only [Bool.eq_false_iff.mpr hd_bad, Bool.false_eq_true, ↓reduceIte] at hpush
  have hall_ok : ((List.range a).all fun c => decide (-GRAM_LIM ≤ vFin[c]! ∧ vFin[c]! ≤ GRAM_LIM)) = true := by
    by_contra h
    have hf : ((List.range a).all fun c => decide (-GRAM_LIM ≤ vFin[c]! ∧ vFin[c]! ≤ GRAM_LIM)) = false := Bool.eq_false_iff.mpr h
    rw [hf] at hpush; simp at hpush
  simp only [hall_ok, ↓reduceIte] at hpush
  have hpair := Option.some.inj hpush
  obtain ⟨hd_eq, hu_eq⟩ := Prod.mk.inj hpair
  dsimp only
  rw [← hd_eq, ← hu_eq]
  have hmain : br.dotInt64 vFin 0 = computeR br ell a dPrev uRows ∧
      vFin.size = a ∧
      (∀ c : Fin a, ((vFin[c.1]!).toInt : ℝ) =
        prefixDet (fun j => vecR (h j)) ell le_rfl *
          orthProj (fun j => vecR (h j)) (vecR (br.vecFin a)) c ∧
        -(GRAM_LIM.toInt) ≤ (vFin[c.1]!).toInt ∧ (vFin[c.1]!).toInt ≤ GRAM_LIM.toInt) ∧
      BareissInv (ell + 1) a (Fin.snoc (α := fun _ => Fin a → ℤ) h (br.vecFin a))
        (dPrev.set! (ell + 1) (br.dotInt64 vFin 0))
        (Id.run (forIn [0 : a] uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) vFin[c]!)))) := by
    obtain ⟨hvFin_sz, hvFin_val⟩ := hv_inv ell le_rfl
    have hall_b : ∀ c : Fin a, -(GRAM_LIM.toInt) ≤ (vFin[c.1]!).toInt ∧ (vFin[c.1]!).toInt ≤ GRAM_LIM.toInt := by
      rw [List.all_eq_true] at hall_ok
      intro c
      have hc := of_decide_eq_true (hall_ok c.1 (List.mem_range.mpr c.2))
      exact ⟨by have := Int64.le_iff_toInt_le.mp hc.1; simpa [gramLim_toInt] using this,
             by have := Int64.le_iff_toInt_le.mp hc.2; simpa [gramLim_toInt] using this⟩
    have hd_ok : 1 ≤ (br.dotInt64 vFin 0).toInt ∧ (br.dotInt64 vFin 0).toInt ≤ GRAM_LIM.toInt := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hd_bad
      have h1 : 0 < (br.dotInt64 vFin 0).toInt := by
        have hnot : ¬ (br.dotInt64 vFin 0).toInt ≤ 0 := fun h => hd_bad.1 (Int64.le_iff_toInt_le.mpr (by simpa using h))
        omega
      have h2 : (br.dotInt64 vFin 0).toInt ≤ GRAM_LIM.toInt := by
        have hnot : ¬ GRAM_LIM.toInt < (br.dotInt64 vFin 0).toInt := fun h => hd_bad.2 (Int64.lt_iff_toInt_lt.mpr h)
        omega
      exact ⟨by omega, h2⟩
    -- Prove `(br.dotInt64 vFin 0).toInt = D_ell * normSq (orthProj w (vecR x))`!
    have hdot_fin : ((br.dotInt64 vFin 0).toInt : ℝ) =
        prefixDet w ell le_rfl * normSq (orthProj w (vecR x)) := by
      have hbound : ∀ c < a, (vFin[0 + c]!).toInt.natAbs ≤ 50000000 := fun c hc => by
        have hsp := hall_b ⟨c, hc⟩; rw [gramLim_toInt] at hsp
        simpa [Nat.zero_add] using Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact abs_le.mpr hsp)
      have hvsz : 0 + a ≤ vFin.size := by rw [Nat.zero_add]; exact le_of_eq hvFin_sz.symm
      have hdot := FastGenumCore.BitRow.dotInt64_spec hbr (base := 0) (M := 50000000) hvsz hbound (by have := hb.ha; omega)
      rw [hdot]; push_cast
      rw [← dotVec_orthProj_self_eq hb.hli (vecR x)]
      unfold dotVec; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hvc : ((vFin[c.1]!).toInt : ℝ) = prefixDet w ell le_rfl * orthProj w (vecR x) c := hvFin_val c
      simp only [Nat.zero_add, hvc, vecR, x, BitRow.vecFin]; ring
    have hdNew_eq_comp : br.dotInt64 vFin 0 = computeR br ell a dPrev uRows := by
      apply Int64.toInt_inj.mp
      have hR : ((br.dotInt64 vFin 0).toInt : ℝ) = ((computeR br ell a dPrev uRows).toInt : ℝ) :=
        hdot_fin.trans (computeR_spec hb hbr).1.symm
      exact_mod_cast hR
    -- `dNew > 0` implies `normSq (orthProj w (vecR x)) > 0`, so `Fin.snoc h x` is linearly independent over `ℝ`!
    have hns_pos : 0 < normSq (orthProj w (vecR x)) := by
      have hpos : (0 : ℝ) < prefixDet w ell le_rfl * normSq (orthProj w (vecR x)) := by
        rw [← hdot_fin]; exact_mod_cast (by omega : (0 : ℤ) < (br.dotInt64 vFin 0).toInt)
      have hd_pos := prefixDet_pos hb.hli ell le_rfl
      nlinarith
    have hli_snoc : LinearIndependent ℝ (fun i : Fin (ell + 1) => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x i)) := by
      have heq_w : (fun i : Fin (ell + 1) => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x i)) =
          Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc, w]
      rw [heq_w]
      have hdet_pos : 0 < (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x))).det := by
        rw [gramMat_snoc_det_eq hb.hli (vecR x)]
        exact mul_pos (prefixDet_pos hb.hli ell le_rfl) hns_pos
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul0 : (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x))).mulVec c = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
        have hdot : ∑ j : Fin (ell + 1), dotVec (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) i)
              (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) j) * c j =
            dotVec (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) i)
              (∑ j : Fin (ell + 1), c j • Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) j) := by
          rw [dotVec_sum_right]; refine Finset.sum_congr rfl fun j _ => by rw [dotVec_smul_right]; ring
        rw [hdot, hc, dotVec_zero_right]
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos)))
      intro i; exact congrFun (hinj (hmul0.trans (Matrix.mulVec_zero _).symm)) i
    -- Characterize `uRowsNew`!
    set uRowsNew := Id.run (forIn [0 : a] uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) vFin[c]!)))
    have huNew_spec : uRowsNew.size = uRows.size ∧
        (∀ c : Fin a, uRowsNew[ell * a + c.1]! = vFin[c.1]!) ∧
        (∀ idx < ell * a, uRowsNew[idx]! = uRows[idx]!) := by
      dsimp only [uRowsNew]
      rw [forIn_range_foldl]
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id']
      have hfold : ∀ (m : ℕ) (hm : m ≤ a),
          ((List.range m).foldl (fun arr c => arr.set! (ell * a + c) vFin[c]!) uRows).size = uRows.size ∧
          (∀ c < m, ((List.range m).foldl (fun arr c => arr.set! (ell * a + c) vFin[c]!) uRows)[ell * a + c]! = vFin[c]!) ∧
          (∀ idx < ell * a, ((List.range m).foldl (fun arr c => arr.set! (ell * a + c) vFin[c]!) uRows)[idx]! = uRows[idx]!) := by
        intro m
        induction m with
        | zero => intro _; exact ⟨rfl, fun _ hc => by omega, fun _ _ => rfl⟩
        | succ m ihm =>
          intro hm
          obtain ⟨hs_m, hlt_m, hold_m⟩ := ihm (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set arr := (List.range m).foldl (fun arr c => arr.set! (ell * a + c) vFin[c]!) uRows
          simp only [Array.set!_eq_setIfInBounds]
          refine ⟨by simp [hs_m], fun c hc => ?_, fun idx hidx => ?_⟩
          · have hlt_u : ell * a + c < arr.size := by
              have : ell * a + c < (ell + 1) * a := by rw [Nat.add_mul, one_mul]; omega
              omega
            have hlt' : ell * a + c < (arr.setIfInBounds (ell * a + m) vFin[m]!).size := by simp [hlt_u]
            rw [getElem!_pos (arr.setIfInBounds (ell * a + m) vFin[m]!) (ell * a + c) hlt', Array.getElem_setIfInBounds (hj := hlt_u)]
            split_ifs with heq
            · have : m = c := by omega
              subst this; rfl
            · rw [← getElem!_pos arr (ell * a + c) hlt_u]; exact hlt_m c (by omega)
          · have hlt_u : idx < arr.size := by
              have : ell * a ≤ (ell + 1) * a := by rw [Nat.add_mul, one_mul]; omega
              omega
            have hlt' : idx < (arr.setIfInBounds (ell * a + m) vFin[m]!).size := by simp [hlt_u]
            rw [getElem!_pos _ idx hlt', Array.getElem_setIfInBounds (hj := hlt_u)]
            split_ifs with heq
            · omega
            · rw [← getElem!_pos arr idx hlt_u]; exact hold_m idx hidx
      obtain ⟨h1, h2, h3⟩ := hfold a le_rfl
      exact ⟨h1, fun c => h2 c.1 c.2, h3⟩
    have heq_w' : (fun i : Fin (ell + 1) => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x i)) =
        Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x) := by
      funext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc, w]) i
    have hpref_eq : ∀ k : ℕ, (hk : k ≤ ell) →
        prefixDet (fun i : Fin (ell + 1) => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x i)) k (by omega) = prefixDet w k hk := fun k hk => by
      unfold prefixDet
      congr 1; ext i j
      simp only [gramMat, Matrix.of_apply]
      change dotVec (vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x (⟨i.1, by omega⟩ : Fin ell).castSucc))
          (vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x (⟨j.1, by omega⟩ : Fin ell).castSucc)) =
        dotVec (w ⟨i.1, by omega⟩) (w ⟨j.1, by omega⟩)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine ⟨hdNew_eq_comp, hvFin_sz, fun c => ⟨hvFin_val c, (hall_b c).1, (hall_b c).2⟩, ?_⟩
    refine ⟨hb.ha, hli_snoc, by simp [hd_sz'], by rw [huNew_spec.1]; exact hu_sz', ?_, ?_⟩
    · intro k
      by_cases hke : k.1 = ell + 1
      · have hk_eq : k = Fin.last (ell + 1) := Fin.ext hke
        subst hk_eq
        simp only [Array.set!_eq_setIfInBounds, Fin.val_last]
        have hlt_d : ell + 1 < dPrev.size := by omega
        have hlt' : ell + 1 < (dPrev.setIfInBounds (ell + 1) (br.dotInt64 vFin 0)).size := by simp [hlt_d]
        rw [getElem!_pos _ (ell + 1) hlt', Array.getElem_setIfInBounds (hj := hlt_d)]
        simp only [↓reduceIte]
        have hdet_eq : prefixDet (fun i : Fin (ell + 1) => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h x i)) (ell + 1) le_rfl =
            (gramMat (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x))).det := by
          unfold prefixDet; rw [heq_w']
        rw [hdet_eq, gramMat_snoc_det_eq hb.hli (vecR x)]
        exact ⟨hdot_fin, hd_ok.1, hd_ok.2⟩
      · simp only [Array.set!_eq_setIfInBounds]
        have hlt_d : k.1 < dPrev.size := by omega
        have hlt' : k.1 < (dPrev.setIfInBounds (ell + 1) (br.dotInt64 vFin 0)).size := by simp [hlt_d]
        rw [getElem!_pos _ k.1 hlt', Array.getElem_setIfInBounds (hj := hlt_d)]
        simp only [show ell + 1 ≠ k.1 by omega, ↓reduceIte]
        rw [← getElem!_pos dPrev k.1 hlt_d, hpref_eq k.1 (by omega)]
        exact hb.hd_spec ⟨k.1, by omega⟩
    · intro i c
      by_cases hi : i.1 < ell
      · have hidx_lt : i.1 * a + c.1 < ell * a := by
          calc i.1 * a + c.1 < i.1 * a + a := by omega
            _ = (i.1 + 1) * a := by ring
            _ ≤ ell * a := Nat.mul_le_mul_right a hi
        have hgs : gramSchmidt (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR x)) i = gramSchmidt w ⟨i.1, hi⟩ := by
          rw [← gramSchmidt_snoc_init w (vecR x) ⟨i.1, hi⟩]
          congr 1
        rw [huNew_spec.2.2 _ hidx_lt, hpref_eq i.1 (by omega), heq_w', hgs]
        exact hb.hu_spec ⟨i.1, hi⟩ c
      · have hie : i = Fin.last ell := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
        subst hie
        simp only [Fin.val_last]
        rw [huNew_spec.2.1 c, hpref_eq ell le_rfl, heq_w', gramSchmidt_snoc_last w (vecR x)]
        exact ⟨hvFin_val c, (hall_b c).1, (hall_b c).2⟩
  exact hmain

/-- **Exact single-step Bareiss update in `searchEqTail`:**
Given `BareissInv ell a h dPrev uRows` and its extension `(dNew, uNew)` by `item.br` to `h' = Fin.snoc h item.br`,
if `c.br` has `rVal = D_ell * ‖(c.br)_⊥^{(ell)}‖²`, then
`rNew := (dNew * rVal - (c.br · uNew)^2) / dCurr` equals `D_{ell+1} * ‖(c.br)_⊥^{(ell+1)}‖²` with zero wraparound! -/
theorem bareiss_step_rVal {ell a : ℕ} {h : Fin ell → Fin a → ℤ} {dPrev uRows : Array Int64}
    (hb : BareissInv ell a h dPrev uRows) {brItem brC : BitRow}
    (hItem : ValidBitRow a brItem) (hC : ValidBitRow a brC)
    {dNew : Int64} {uNew : Array Int64}
    (hpush : pushOrthRow brItem ell a dPrev uRows = some (dNew, uNew))
    (hd_sz' : ell + 2 ≤ dPrev.size) (hu_sz' : (ell + 1) * a ≤ uRows.size)
    {rVal : Int64}
    (hrVal_eq : (rVal.toInt : ℝ) =
      prefixDet (fun j => vecR (h j)) ell le_rfl *
        normSq (orthProj (fun j => vecR (h j)) (vecR (brC.vecFin a))))
    (hrVal_nn : 0 ≤ rVal.toInt) :
    let proj := brC.dotInt64 uNew 0
    let rNew := (dNew * rVal - proj * proj) / dPrev[ell]!
    let h' : Fin (ell + 1) → Fin a → ℤ := Fin.snoc h (brItem.vecFin a)
    (rNew.toInt : ℝ) =
      prefixDet (fun j => vecR (h' j)) (ell + 1) le_rfl *
        normSq (orthProj (fun j => vecR (h' j)) (vecR (brC.vecFin a))) ∧
    0 ≤ rNew.toInt := by
  obtain ⟨hdNew_eq, huNew_sz, huNew_spec, hb'⟩ := pushOrthRow_spec hb hItem hpush hd_sz' hu_sz'
  let w : Fin ell → Fin a → ℝ := fun j => vecR (h j)
  let w' : Fin (ell + 1) → Fin a → ℝ := fun j => vecR (Fin.snoc (α := fun _ => Fin a → ℤ) h (brItem.vecFin a) j)
  let xC : Fin a → ℤ := brC.vecFin a
  have hwtC_le20 : brC.wt.toNat ≤ 20 := by have := hC.wt_le_a; have := hb.ha; omega
  have hxC_norm : normSq (vecR xC) = (brC.wt.toNat : ℝ) := by
    rw [hC.wt_eq_sum_natAbs]; unfold normSq dotVec vecR xC BitRow.vecFin; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases hC.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
  obtain ⟨hdiR, hdi_lo, hdi_hi⟩ := hb.hd_spec ⟨ell, Nat.lt_succ_self ell⟩
  have hdNew_sp := hb'.hd_spec ⟨ell + 1, Nat.lt_succ_self (ell + 1)⟩
  -- `dPrev.set! (ell+1) dNew` at `ell+1` equals `dNew`!
  have hdNew_at : (dPrev.set! (ell + 1) dNew)[ell + 1]! = dNew := by
    simp only [Array.set!_eq_setIfInBounds]
    have hlt_d : ell + 1 < dPrev.size := by omega
    have hlt' : ell + 1 < (dPrev.setIfInBounds (ell + 1) dNew).size := by simp [hlt_d]
    rw [getElem!_pos _ (ell + 1) hlt', Array.getElem_setIfInBounds (hj := hlt_d)]; simp
  rw [hdNew_at] at hdNew_sp
  obtain ⟨hdNewR, hdNew_lo, hdNew_hi⟩ := hdNew_sp
  rw [gramLim_toInt] at hdi_hi hdNew_hi
  -- Bound `rVal ≤ 10^9`
  have hrVal_le : rVal.toInt ≤ 1000000000 := by
    have hns_le : normSq (orthProj w (vecR xC)) ≤ 20 := by
      have h1 := normSq_orthProj_le hb.hli (vecR xC)
      rw [hxC_norm] at h1; exact le_trans h1 (by exact_mod_cast hwtC_le20)
    have hR : (rVal.toInt : ℝ) ≤ 1000000000 := by
      rw [hrVal_eq, ← hdiR]
      calc ((dPrev[ell]!).toInt : ℝ) * normSq (orthProj w (vecR xC))
          ≤ 50000000 * 20 := mul_le_mul (by exact_mod_cast hdi_hi) hns_le (normSq_nonneg _) (by norm_num)
        _ = 1000000000 := by norm_num
    exact_mod_cast hR
  -- Characterize `proj = brC.dotInt64 uNew 0`!
  have hboundU : ∀ c < a, (uNew[0 + c]!).toInt.natAbs ≤ 50000000 := fun c hc => by
    have hsp := huNew_spec ⟨c, hc⟩; rw [gramLim_toInt] at hsp
    simpa [Nat.zero_add] using Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hsp.2.1, hsp.2.2⟩)
  have hproj_sum := FastGenumCore.BitRow.dotInt64_spec hC (base := 0) (M := 50000000) (by omega) hboundU (by have := hb.ha; omega)
  have hproj_abs : |(brC.dotInt64 uNew 0).toInt| ≤ 1000000000 := by
    rw [hproj_sum]
    calc |∑ c : Fin a, brC.vec c.1 * (uNew[0 + c.1]!).toInt|
        ≤ ∑ c : Fin a, |brC.vec c.1 * (uNew[0 + c.1]!).toInt| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin a, (50000000 : ℤ) := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          have hv : |brC.vec c.1| ≤ 1 := by rcases hC.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
          have hu_le : |(uNew[0 + c.1]!).toInt| ≤ 50000000 := by
            have := Int.ofNat_le.mpr (hboundU c.1 c.2); simpa [Int.natCast_natAbs] using this
          calc |brC.vec c.1| * |(uNew[0 + c.1]!).toInt| ≤ 1 * 50000000 :=
                mul_le_mul hv hu_le (abs_nonneg _) (by omega)
            _ = 50000000 := one_mul _
      _ = (a : ℤ) * 50000000 := by simp
      _ ≤ 1000000000 := by have := hb.ha; omega
  have hproj_lo : -(1000000000 : ℤ) ≤ (brC.dotInt64 uNew 0).toInt := (abs_le.mp hproj_abs).1
  have hproj_hi : (brC.dotInt64 uNew 0).toInt ≤ 1000000000 := (abs_le.mp hproj_abs).2
  have heq_w' : w' = Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR (brItem.vecFin a)) := by
    funext i; refine Fin.lastCases (by simp [w', Fin.snoc_last]) (fun j => by simp [w', w, Fin.snoc_castSucc]) i
  have hprojR : ((brC.dotInt64 uNew 0).toInt : ℝ) =
      prefixDet w ell le_rfl * dotVec (vecR xC) (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩) := by
    rw [hproj_sum]; push_cast
    unfold dotVec; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hgs_last : gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩ = orthProj w (vecR (brItem.vecFin a)) := by
      rw [heq_w']; exact gramSchmidt_snoc_last w (vecR (brItem.vecFin a))
    rw [Nat.zero_add, (huNew_spec c).1, hgs_last]; simp [w, vecR, xC, BitRow.vecFin]; ring
  -- Exact integer `rNext` at level `ell + 1`!
  obtain ⟨dZ1, _, rNext, _, hdZ1R, _, _, hrNextR⟩ := prefixDet_smul_orthProj_int hb'.hli xC
  have hpref_ell : prefixDet w' ell (by omega) = prefixDet w ell le_rfl := by
    unfold prefixDet; congr 1; ext i j
    simp only [gramMat, Matrix.of_apply, heq_w']
    change dotVec (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR (brItem.vecFin a)) i.castSucc)
        (Fin.snoc (α := fun _ => Fin a → ℝ) w (vecR (brItem.vecFin a)) j.castSucc) = dotVec (w i) (w j)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have horth_ell : orthProj (fun j : Fin ell => w' ⟨j.1, by omega⟩) (vecR xC) = orthProj w (vecR xC) := by
    have : (fun j : Fin ell => w' ⟨j.1, by omega⟩) = w := by
      funext j; rw [heq_w']; exact Fin.snoc_castSucc (α := fun _ => Fin a → ℝ) _ w j
    rw [this]
  have hexactR : ((dNew.toInt * rVal.toInt - (brC.dotInt64 uNew 0).toInt * (brC.dotInt64 uNew 0).toInt : ℤ) : ℝ) =
      ((rNext * (dPrev[ell]!).toInt : ℤ) : ℝ) := by
    push_cast
    rw [hdNewR, hrVal_eq, hprojR, hrNextR, hdZ1R, hdiR]
    change prefixDet w' (ell + 1) le_rfl * (prefixDet w ell le_rfl * normSq (orthProj w (vecR xC))) -
        (prefixDet w ell le_rfl * dotVec (vecR xC) (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩)) *
        (prefixDet w ell le_rfl * dotVec (vecR xC) (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩)) =
        prefixDet w' (ell + 1) le_rfl * normSq (orthProj w' (vecR xC)) * prefixDet w ell le_rfl
    have hstep := normSq_orthProj_step hb'.hli (vecR xC) ell (Nat.lt_succ_self ell)
    change normSq (orthProj w' (vecR xC)) =
        normSq (orthProj (fun j : Fin ell => w' ⟨j.1, by omega⟩) (vecR xC)) -
          (dotVec (vecR xC) (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩)) ^ 2 /
            normSq (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩) at hstep
    rw [horth_ell] at hstep
    rw [hstep]
    have hd_succ : prefixDet w' (ell + 1) le_rfl = prefixDet w' ell (by omega) * normSq (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩) :=
      prefixDet_succ hb'.hli ell (Nat.lt_succ_self ell)
    rw [hpref_ell] at hd_succ
    have hgs_ne : normSq (gramSchmidt w' ⟨ell, Nat.lt_succ_self ell⟩) ≠ 0 :=
      ne_of_gt (normSq_pos (gramSchmidt_ne_zero hb'.hli ⟨ell, Nat.lt_succ_self ell⟩))
    rw [hd_succ]; field_simp [hgs_ne]
  have hexactZ : dNew.toInt * rVal.toInt - (brC.dotInt64 uNew 0).toInt * (brC.dotInt64 uNew 0).toInt =
      rNext * (dPrev[ell]!).toInt := by exact_mod_cast hexactR
  have hm1 : (dNew * rVal).toInt = dNew.toInt * rVal.toInt := int64_toInt_mul (by nlinarith) (by nlinarith)
  have hm2 : (brC.dotInt64 uNew 0 * brC.dotInt64 uNew 0).toInt =
      (brC.dotInt64 uNew 0).toInt * (brC.dotInt64 uNew 0).toInt := int64_toInt_mul (by nlinarith) (by nlinarith)
  have hsub : (dNew * rVal - brC.dotInt64 uNew 0 * brC.dotInt64 uNew 0).toInt =
      dNew.toInt * rVal.toInt - (brC.dotInt64 uNew 0).toInt * (brC.dotInt64 uNew 0).toInt := by
    rw [int64_toInt_sub (by rw [hm1, hm2]; nlinarith) (by rw [hm1, hm2]; nlinarith), hm1, hm2]
  have hdi_pos : (0 : ℤ) < (dPrev[ell]!).toInt := by dsimp only at hdi_lo; omega
  have hdiv : ((dNew * rVal - brC.dotInt64 uNew 0 * brC.dotInt64 uNew 0) / dPrev[ell]!).toInt = rNext :=
    int64_toInt_div_exact hdi_pos (by rw [hsub, hexactZ])
  have hrNext_nn : 0 ≤ rNext := by
    have hR : (0 : ℝ) ≤ (rNext : ℝ) := by
      rw [hrNextR, hdZ1R]
      exact mul_nonneg (le_of_lt (prefixDet_pos hb'.hli (ell + 1) le_rfl)) (normSq_nonneg _)
    exact_mod_cast hR
  exact ⟨by rw [hdiv, hrNextR, hdZ1R], by rw [hdiv]; exact hrNext_nn⟩

/-- **Gram-Schmidt Monotonicity:** for `ell ≤ k < r`, `‖gs_k‖² ≤ ‖(w_k)_⊥^{(ell)}‖²`. -/
lemma normSq_gs_le_normSq_orthProj {r a ell : ℕ} {w : Fin r → Fin a → ℝ}
    (hw : LinearIndependent ℝ w) (k : Fin r) (hlek : ell ≤ k.1) :
    normSq (gramSchmidt w k) ≤ normSq (orthProj (fun j : Fin ell => w ⟨j.1, by omega⟩) (w k)) := by
  have hgs_eq : gramSchmidt w k = orthProj (fun j : Fin k.1 => w ⟨j.1, by omega⟩) (w k) := by
    rw [gramSchmidt_eq]; unfold orthProj; congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => (⟨j.1, by simp at hj; exact hj⟩ : Fin k.1))
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by omega⟩, by simp; exact Fin.mk_lt_mk.mpr j.2, Fin.ext rfl⟩)
      (fun j hj => by
        have hjl : j.1 < k.1 := by simp at hj; exact hj
        simp only [gsCoeff]
        rw [gramSchmidt_prefix_eq (by omega) w ⟨j.1, hjl⟩])
  rw [hgs_eq]
  have hmono : ∀ m, ell ≤ m → (hm : m ≤ k.1) →
      normSq (orthProj (fun j : Fin m => w ⟨j.1, by omega⟩) (w k)) ≤
        normSq (orthProj (fun j : Fin ell => w ⟨j.1, by omega⟩) (w k)) := by
    intro m
    induction m with
    | zero => intro h1 _; rcases show ell = 0 by omega with rfl; exact le_rfl
    | succ m ihm =>
      intro h1 hm
      by_cases hmeq : ell = m + 1
      · rcases hmeq with rfl; exact le_rfl
      · rw [normSq_orthProj_step hw (w k) m (by omega)]
        have hnn : 0 ≤ (dotVec (w k) (gramSchmidt w ⟨m, by omega⟩)) ^ 2 / normSq (gramSchmidt w ⟨m, by omega⟩) :=
          div_nonneg (sq_nonneg _) (normSq_nonneg _)
        linarith [ihm (by omega) (by omega)]
  exact hmono k.1 hlek le_rfl

/-- **Master Fischer-Hadamard Suffix Product Bound (`searchEqTail`):**
`D_ell^{r - ell - 1} * det(G(w)) ≤ ∏_{k = ell}^{r - 1} (D_ell * ‖(w_k)_⊥^{(ell)}‖²)`. -/
theorem gramMat_det_mul_pow_le_prod_rVal {r a ell : ℕ} (hell : ell < r)
    {w : Fin r → Fin a → ℝ} (hw : LinearIndependent ℝ w) :
    prefixDet w ell (by omega) ^ (r - ell - 1) * (gramMat w).det ≤
      ∏ k : Fin (r - ell),
        (prefixDet w ell (by omega) * normSq (orthProj (fun j : Fin ell => w ⟨j.1, by omega⟩) (w ⟨ell + k.1, by omega⟩))) := by
  set D := prefixDet w ell (by omega)
  have hD_pos : 0 < D := prefixDet_pos hw ell (by omega)
  -- Split `det(G(w)) = D * ∏_{k=0}^{r-ell-1} normSq (gs (ell + k))`!
  have hdet_split : (gramMat w).det = D * ∏ k : Fin (r - ell), normSq (gramSchmidt w ⟨ell + k.1, by omega⟩) := by
    dsimp only [D]
    rw [gramMat_det_eq_prod_gs hw, prefixDet_eq_prod_gs hw ell (by omega)]
    -- Split `Finset.univ : Finset (Fin r)` into `< ell` and `≥ ell`!
    let S1 : Finset (Fin r) := Finset.univ.filter fun j : Fin r => j.1 < ell
    have hsp : (∏ j : Fin r, normSq (gramSchmidt w j)) =
        (∏ j ∈ S1, normSq (gramSchmidt w j)) * (∏ j ∈ S1ᶜ, normSq (gramSchmidt w j)) :=
      (Finset.prod_mul_prod_compl S1 _).symm
    rw [hsp]; congr 1
    · refine Finset.prod_bij (fun j hj => (⟨j.1, by simp [S1] at hj; exact hj⟩ : Fin ell))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, by omega⟩, by simp [S1, i.2], Fin.ext rfl⟩) (fun _ _ => rfl)
    · refine Finset.prod_bij (fun j hj => (⟨j.1 - ell, by simp [S1] at hj; omega⟩ : Fin (r - ell)))
        (fun _ _ => Finset.mem_univ _)
        (fun j1 h1 j2 h2 h => by simp [S1] at h1 h2; exact Fin.ext (by have := Fin.mk.inj h; omega))
        (fun k _ => ⟨⟨ell + k.1, by omega⟩, by simp [S1], Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by simp [S1] at hj; congr 2; exact Fin.ext (by dsimp; omega))
  rw [hdet_split]
  have hpow_mul : D ^ (r - ell - 1) * (D * ∏ k : Fin (r - ell), normSq (gramSchmidt w ⟨ell + k.1, by omega⟩)) =
      ∏ k : Fin (r - ell), (D * normSq (gramSchmidt w ⟨ell + k.1, by omega⟩)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hDpow : D ^ (r - ell) = D ^ (r - ell - 1) * D := by
      have hexp : r - ell = (r - ell - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
    rw [hDpow]; ring
  rw [hpow_mul]
  exact Finset.prod_le_prod₀ (fun k _ => mul_nonneg (le_of_lt hD_pos) (normSq_nonneg _)) fun k _ =>
    mul_le_mul_of_nonneg_left (normSq_gs_le_normSq_orthProj hw ⟨ell + k.1, by omega⟩ (by dsimp; omega)) (le_of_lt hD_pos)

/-- **Single-Candidate `rNew` Fischer Bound (`searchEqTail` `nextRThresh`):**
For `ell + 1 < r` and any `k0 : Fin (r - (ell + 1))` (writing `need = r - (ell + 1)`):
`D_ell^{need - 1} * det(G(w)) ≤ (D_{ell+1} * ‖(w_{ell+1+k0})_⊥^{(ell+1)}‖²) * ∏_{k ≠ k0} (D_ell * ‖(w_{ell+1+k})_⊥^{(ell)}‖²)`. -/
theorem gramMat_det_mul_pow_le_single_rNew_mul_prod_rVal {r a ell : ℕ} (hell : ell + 1 < r)
    {w : Fin r → Fin a → ℝ} (hw : LinearIndependent ℝ w) (k0 : Fin (r - (ell + 1))) :
    let need := r - (ell + 1)
    prefixDet w ell (by omega) ^ (need - 1) * (gramMat w).det ≤
      (prefixDet w (ell + 1) (by omega) *
        normSq (orthProj (fun j : Fin (ell + 1) => w ⟨j.1, by omega⟩) (w ⟨ell + 1 + k0.1, by omega⟩))) *
      ∏ k ∈ Finset.univ.erase k0,
        (prefixDet w ell (by omega) *
          normSq (orthProj (fun j : Fin ell => w ⟨j.1, by omega⟩) (w ⟨ell + 1 + k.1, by omega⟩))) := by
  set D := prefixDet w ell (by omega)
  set D1 := prefixDet w (ell + 1) (by omega)
  have hD_pos : 0 < D := prefixDet_pos hw ell (by omega)
  have hD1_pos : 0 < D1 := prefixDet_pos hw (ell + 1) (by omega)
  -- Split `det(G(w)) = D1 * ∏_{k : Fin need} normSq (gs (ell + 1 + k))`!
  have hdet_split : (gramMat w).det = D1 * ∏ k : Fin (r - (ell + 1)), normSq (gramSchmidt w ⟨ell + 1 + k.1, by omega⟩) := by
    dsimp only [D1]
    rw [gramMat_det_eq_prod_gs hw, prefixDet_eq_prod_gs hw (ell + 1) (by omega)]
    let S1 : Finset (Fin r) := Finset.univ.filter fun j : Fin r => j.1 < ell + 1
    rw [← Finset.prod_mul_prod_compl S1 _]; congr 1
    · refine Finset.prod_bij (fun j hj => (⟨j.1, by simp [S1] at hj; omega⟩ : Fin (ell + 1)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, by omega⟩, by simp [S1]; omega, Fin.ext rfl⟩) (fun _ _ => rfl)
    · refine Finset.prod_bij (fun j hj => (⟨j.1 - (ell + 1), by simp [S1] at hj; omega⟩ : Fin (r - (ell + 1))))
        (fun _ _ => Finset.mem_univ _)
        (fun j1 h1 j2 h2 h => by simp [S1] at h1 h2; exact Fin.ext (by have := Fin.mk.inj h; omega))
        (fun k _ => ⟨⟨ell + 1 + k.1, by omega⟩, by simp [S1]; omega, Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by simp [S1] at hj; congr 2; exact Fin.ext (by dsimp; omega))
  dsimp only
  rw [hdet_split, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
  have hcard_er : (Finset.univ.erase k0).card = r - (ell + 1) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_fin]
  have hlhs : D ^ (r - (ell + 1) - 1) * (D1 * (normSq (gramSchmidt w ⟨ell + 1 + k0.1, by omega⟩) *
      ∏ k ∈ Finset.univ.erase k0, normSq (gramSchmidt w ⟨ell + 1 + k.1, by omega⟩))) =
      (D1 * normSq (gramSchmidt w ⟨ell + 1 + k0.1, by omega⟩)) *
      ∏ k ∈ Finset.univ.erase k0, (D * normSq (gramSchmidt w ⟨ell + 1 + k.1, by omega⟩)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er]; ring
  rw [hlhs]
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (normSq_gs_le_normSq_orthProj hw ⟨ell + 1 + k0.1, by omega⟩ (by dsimp; omega)) (le_of_lt hD1_pos))
    (Finset.prod_le_prod₀ (fun k _ => mul_nonneg (le_of_lt hD_pos) (normSq_nonneg _)) fun k _ =>
      mul_le_mul_of_nonneg_left (normSq_gs_le_normSq_orthProj hw ⟨ell + 1 + k.1, by omega⟩ (by dsimp; omega)) (le_of_lt hD_pos))
    (Finset.prod_nonneg fun k _ => mul_nonneg (le_of_lt hD_pos) (normSq_nonneg _))
    (mul_nonneg (le_of_lt hD1_pos) (normSq_nonneg _))

/-! ## §3B. `powNat`, `prodTopNat`, and `insertTopK` Specifications -/

lemma powNat_eq (b e : ℕ) : powNat b e = b ^ e := by
  unfold powNat
  have hgo : ∀ (k acc : ℕ), powNat.go b k acc = acc * b ^ k := by
    intro k
    induction k with
    | zero => intro acc; simp [powNat.go]
    | succ k ih => intro acc; simp only [powNat.go, ih, pow_succ']; ring
  simpa using hgo e 1

lemma prodTopNat_eq (top : Array Int64) (k : ℕ) (hnn : ∀ i < k, 0 ≤ (top[i]!).toInt) :
    prodTopNat top k = ∏ i : Fin k, (top[i.1]!).toInt.toNat := by
  unfold prodTopNat
  let pred : ℕ → Bool := fun i => decide (0 < (top[i]!).toInt)
  have hfold_prod : ∀ (m : ℕ) (acc : ℕ),
      (List.range m).foldl (fun p i => p * (top[i]!).toInt.toNat) acc =
        acc * ∏ i : Fin m, (top[i.1]!).toInt.toNat := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.prod_univ_castSucc, mul_assoc]; rfl
  have hlist : ∀ (xs : List ℕ) (p : ℕ),
      (match (forIn (m := Id) xs ((none : Option ℕ), p) fun i __s =>
          let v := top[i]!
          if v <= 0 then pure (ForInStep.done (some 0, __s.2))
          else pure (ForInStep.yield (none, __s.2 * v.toInt.toNat))).run with
       | (some r, _) => r
       | (none, p') => p') =
      if xs.all pred then xs.foldl (fun acc i => acc * (top[i]!).toInt.toNat) p else 0 := by
    intro xs
    induction xs with
    | nil => intro p; rfl
    | cons x rest ih =>
      intro p
      simp only [List.forIn_cons, List.all_cons, List.foldl_cons, pure, bind]
      by_cases hle : top[x]! ≤ 0
      · have hpf : pred x = false := by
          dsimp only [pred]; rw [decide_eq_false_iff_not]
          have := Int64.le_iff_toInt_le.mp hle; simpa using this
        simp [Id.run, hle, hpf]
      · have hpt : pred x = true := by
          dsimp only [pred]; rw [decide_eq_true_iff]
          have hnot : ¬ (top[x]!).toInt ≤ 0 := fun h => hle (Int64.le_iff_toInt_le.mpr (by simpa using h))
          omega
        simp only [hle, ↓reduceIte, hpt, Bool.true_and]
        exact ih (p * (top[x]!).toInt.toNat)
  have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([0 : k] : Std.Legacy.Range)
    ((none : Option ℕ), (1 : ℕ)) (fun i __s =>
      let v := top[i]!
      if v <= 0 then pure (ForInStep.done (some 0, __s.2))
      else pure (ForInStep.yield (none, __s.2 * v.toInt.toNat)))
  have hr : ([0 : k] : Std.Legacy.Range).start = 0 ∧ ([0 : k] : Std.Legacy.Range).size = k ∧
      ([0 : k] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
  rw [hr.1, hr.2.1, hr.2.2, List.range'_eq_map_range] at hrew
  simp only [Nat.zero_add, List.map_id'] at hrew
  simp only [Id.run_bind]
  rw [hrew]
  have hst := hlist (List.range k) 1
  cases hfn : (forIn (m := Id) (List.range k) ((none : Option ℕ), (1 : ℕ)) fun i __s =>
      let v := top[i]!
      if v <= 0 then pure (ForInStep.done (some 0, __s.2))
      else pure (ForInStep.yield (none, __s.2 * v.toInt.toNat))).run with
  | mk o p' =>
    rw [hfn] at hst
    have htail : (if (List.range k).all pred then (List.range k).foldl (fun acc i => acc * (top[i]!).toInt.toNat) 1 else 0) =
        ∏ i : Fin k, (top[i.1]!).toInt.toNat := by
      split_ifs with hall
      · rw [hfold_prod k 1, one_mul]
      · have hex : ∃ i ∈ List.range k, pred i = false := by
          by_contra hno; push Not at hno
          exact hall (List.all_eq_true.mpr fun i hi => Bool.eq_true_of_not_eq_false (hno i hi))
        rcases hex with ⟨i0, hi0_mem, hi0_f⟩
        have hi0_lt : i0 < k := List.mem_range.mp hi0_mem
        have hi0_le0 : (top[i0]!).toInt ≤ 0 := by
          dsimp only [pred] at hi0_f; rw [decide_eq_false_iff_not] at hi0_f; omega
        have hi0_eq0 : (top[i0]!).toInt.toNat = 0 := by
          have := hnn i0 hi0_lt; omega
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i0, hi0_lt⟩ : Fin k)) hi0_eq0
    rw [← htail]
    cases o <;> dsimp only [Id.run, pure] at hst ⊢ <;> exact hst

/-- Initial level-1 `BareissInv` for `initProfile` (`h_0 = (+1^{w0}, 0^{a - w0})`). -/
theorem bareissInv_init {r a w0 : ℕ} (hr1 : 1 ≤ r) (ha20 : a ≤ 20) (hw0_pos : 0 < w0) (hw0_le : w0 ≤ a) :
    let s0Mask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat w0) - 1
    let br0 : BitRow := { pos := s0Mask, neg := 0, wt := UInt32.ofNat w0 }
    let dPrev := (Array.replicate (r + 1) (1 : Int64)).set! 1 (Int64.ofNat w0)
    let uRows := Id.run (forIn [0 : w0] (Array.replicate (r * a) (0 : Int64)) fun c arr =>
      pure (ForInStep.yield (arr.set! c 1)))
    BareissInv 1 a (fun _ : Fin 1 => br0.vecFin a) dPrev uRows := by
  intro s0Mask br0 dPrev uRows
  have hs0_bit : ∀ c, bitAt32 s0Mask c = decide (c < w0) := fun c => bitAt32_mask_lt (by omega)
  have hbr0_vec : ∀ c : Fin a, br0.vec c.1 = if c.1 < w0 then 1 else 0 := fun c => by
    unfold BitRow.vec; dsimp only [br0]; rw [hs0_bit c.1, bitAt32_zero]
    by_cases hlt : c.1 < w0 <;> simp [hlt]
  have hnorm0 : normSq (vecR (br0.vecFin a)) = (w0 : ℝ) := by
    unfold normSq dotVec vecR BitRow.vecFin
    have h1 : ∀ c : Fin a, ((br0.vec c.1 : ℤ) : ℝ) * ((br0.vec c.1 : ℤ) : ℝ) = if c.1 < w0 then 1 else 0 := fun c => by
      rw [hbr0_vec c]; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun c : Fin a => c.1 < w0).card = w0 := by
      simpa using finset_filter_interval_card a 0 w0 (Nat.zero_le _) hw0_le
    rw [hcard]
  have hli : LinearIndependent ℝ (fun _ : Fin 1 => vecR (br0.vecFin a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have h0 := congrFun hc ⟨0, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, vecR, BitRow.vecFin,
      hbr0_vec ⟨0, by omega⟩, hw0_pos, ↓reduceIte, Int.cast_one, mul_one, Pi.zero_apply] at h0
    exact h0
  have hu_spec : uRows.size = r * a ∧ ∀ c : Fin a, uRows[c.1]! = if c.1 < w0 then (1 : Int64) else 0 := by
    dsimp only [uRows]
    rw [forIn_range_foldl]
    have hmap : (List.range (w0 - 0)).map (· + 0) = List.range w0 := by simp
    rw [hmap]
    have hfold : ∀ (m : ℕ) (hm : m ≤ w0),
        ((List.range m).foldl (fun arr c => arr.set! c (1 : Int64)) (Array.replicate (r * a) (0 : Int64))).size = r * a ∧
        ∀ c : Fin a, ((List.range m).foldl (fun arr c => arr.set! c (1 : Int64)) (Array.replicate (r * a) (0 : Int64)))[c.1]! =
          if c.1 < m then (1 : Int64) else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨by simp, fun c => ?_⟩
        have hlt : c.1 < (Array.replicate (r * a) (0 : Int64)).size := by
          simp only [Array.size_replicate]
          calc c.1 < a := c.2
            _ = 1 * a := (one_mul a).symm
            _ ≤ r * a := Nat.mul_le_mul_right a hr1
        rw [getElem!_pos _ c.1 hlt]; simp
      | succ m ih =>
        intro hm
        obtain ⟨hs_m, hval_m⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set arr := (List.range m).foldl (fun arr c => arr.set! c (1 : Int64)) (Array.replicate (r * a) (0 : Int64))
        simp only [Array.set!_eq_setIfInBounds]
        refine ⟨by simp [hs_m], fun c => ?_⟩
        have hlt : c.1 < arr.size := by
          rw [hs_m]
          calc c.1 < a := c.2
            _ = 1 * a := (one_mul a).symm
            _ ≤ r * a := Nat.mul_le_mul_right a hr1
        have hlt' : c.1 < (arr.setIfInBounds m 1).size := by simp [hlt]
        rw [getElem!_pos _ c.1 hlt', Array.getElem_setIfInBounds (hj := hlt)]
        by_cases heq : m = c.1
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          rw [← getElem!_pos arr c.1 hlt, hval_m c]
          by_cases hcm : c.1 < m
          · simp [hcm, show c.1 < m + 1 by omega]
          · simp [hcm, show ¬(c.1 < m + 1) by omega]
    exact hfold w0 le_rfl
  refine ⟨ha20, hli, by simp [dPrev]; omega, by rw [hu_spec.1]; simpa using Nat.mul_le_mul_right a hr1, ?_, ?_⟩
  · intro k
    have hlt_d : k.1 < (Array.replicate (r + 1) (1 : Int64)).size := by simp; omega
    have hlt' : k.1 < ((Array.replicate (r + 1) (1 : Int64)).setIfInBounds 1 (Int64.ofNat w0)).size := by
      rw [Array.size_setIfInBounds]; exact hlt_d
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hk0
      clear hlt_d hlt' hk0; subst hk_eq
      dsimp only [dPrev]; simp only [Array.set!_eq_setIfInBounds]
      have hlt_d0 : 0 < (Array.replicate (r + 1) (1 : Int64)).size := by simp
      have hlt0' : 0 < ((Array.replicate (r + 1) (1 : Int64)).setIfInBounds 1 (Int64.ofNat w0)).size := by simp
      rw [getElem!_pos _ 0 hlt0', Array.getElem_setIfInBounds (hj := hlt_d0)]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Array.getElem_replicate, prefixDet_zero]
      exact ⟨by simp [show (1 : Int64).toInt = 1 from rfl], by decide, by rw [gramLim_toInt]; decide⟩
    · have hk_eq : k = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by have := k.2; dsimp; omega)
      clear hlt_d hlt' hk0; subst hk_eq
      dsimp only [dPrev]; simp only [Array.set!_eq_setIfInBounds]
      have hlt_d1 : 1 < (Array.replicate (r + 1) (1 : Int64)).size := by simp; omega
      have hlt1' : 1 < ((Array.replicate (r + 1) (1 : Int64)).setIfInBounds 1 (Int64.ofNat w0)).size := by simp; omega
      rw [getElem!_pos _ 1 hlt1', Array.getElem_setIfInBounds (hj := hlt_d1)]
      simp only [↓reduceIte]
      rw [prefixDet_succ hli 0 (Nat.zero_lt_one), prefixDet_zero, one_mul]
      change ((Int64.ofNat w0).toInt : ℝ) = normSq (gramSchmidt (fun _ : Fin 1 => vecR (br0.vecFin a)) 0) ∧ _
      rw [gramSchmidt_zero, hnorm0, int64_toInt_ofNat (by omega), gramLim_toInt]
      exact ⟨by simp, by omega, by omega⟩
  · intro i c
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    simp only [Fin.val_zero, zero_mul, zero_add, hu_spec.2 c, prefixDet_zero, one_mul, gramSchmidt_zero,
      vecR, BitRow.vecFin, hbr0_vec c, gramLim_toInt]
    split_ifs <;> exact ⟨by simp, by decide, by decide⟩

/-- Clean sorted-top-`k` invariant for `insertTopK`. -/
structure TopKInv (k : ℕ) (xs : List Int64) (top : Array Int64) : Prop where
  hsz : top.size = k
  hdesc : ∀ i j, i < j → j < k → (top[j]!).toInt ≤ (top[i]!).toInt
  hnn : ∀ i < k, 0 ≤ (top[i]!).toInt
  hbound : ∀ (m : ℕ), m ≤ k → ∀ (S : Finset (Fin xs.length)), S.card = m →
    (∀ i ∈ S, 0 ≤ (xs[i.1]'i.2).toInt) →
    ∏ i ∈ S, (xs[i.1]'i.2).toInt.toNat ≤ ∏ j : Fin m, (top[j.1]!).toInt.toNat

lemma topKInv_nil (k : ℕ) : TopKInv k [] (Array.replicate k (0 : Int64)) := by
  refine ⟨by simp, fun i j hij hj => ?_, fun i hi => ?_, fun m hm S hS _ => ?_⟩
  · have h1 : (Array.replicate k (0 : Int64))[i]! = 0 := by rw [getElem!_pos _ i (by simp; omega)]; simp
    have h2 : (Array.replicate k (0 : Int64))[j]! = 0 := by rw [getElem!_pos _ j (by simp; omega)]; simp
    rw [h1, h2]
  · have h1 : (Array.replicate k (0 : Int64))[i]! = 0 := by rw [getElem!_pos _ i (by simp; omega)]; simp
    rw [h1]; decide
  · by_cases hm0 : m = 0
    · subst hm0; simp [Finset.card_eq_zero.mp hS]
    · exfalso
      obtain ⟨i, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact Fin.elim0 i

lemma topKInv_insert {k : ℕ} {xs : List Int64} {top : Array Int64}
    (htop : TopKInv k xs top) (val : Int64) (_hval_nn : 0 ≤ val.toInt) :
    TopKInv k (xs ++ [val]) (insertTopK top k val) := by
  classical
  -- First prove the exact piecewise formula for `insertTopK top k val`:
  -- Either `k = 0 ∨ val ≤ top[k-1]!` (unchanged), OR there exists `pos < k` where `val` is inserted
  -- and elements `pos..k-2` shift right by 1!
  have hpiece : (insertTopK top k val).size = k ∧
      ∃ pos ≤ k,
        (∀ j < pos, (insertTopK top k val)[j]! = top[j]! ∧ val.toInt ≤ (top[j]!).toInt) ∧
        (∀ hpk : pos < k, (insertTopK top k val)[pos]! = val ∧ (top[pos]!).toInt < val.toInt) ∧
        (∀ j, pos < j → j < k → (insertTopK top k val)[j]! = top[j - 1]!) := by
    unfold insertTopK
    by_cases hskip : (k == 0 || val <= top[k - 1]!) = true
    · simp only [hskip, ↓reduceIte]
      refine ⟨htop.hsz, k, le_rfl, ?_, fun h => by omega, fun _ h1 h2 => by omega⟩
      intro j hj
      refine ⟨trivial, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip
      rcases hskip with hk0 | hle
      · omega
      · have hle' : val.toInt ≤ (top[k - 1]!).toInt := Int64.le_iff_toInt_le.mp hle
        by_cases hje : j = k - 1
        · rwa [hje]
        · exact le_trans hle' (htop.hdesc j (k - 1) (by omega) (by omega))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hskip
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hskip.1
      have hgt_last : (top[k - 1]!).toInt < val.toInt := by
        have hnot : ¬ val.toInt ≤ (top[k - 1]!).toInt := fun h => hskip.2 (Int64.le_iff_toInt_le.mpr h)
        omega
      -- Induct on `p` (`p < k`) for `insertTopK.go val p t`, where `t` already equals `top` on `[0..p]`
      -- and equals `top[j - 1]` on `[p+1..k-1]` and `top[p] < val`!
      have hgo : ∀ (p : ℕ) (hp : p < k) (t : Array Int64),
          t.size = k →
          (∀ j ≤ p, t[j]! = top[j]!) →
          (∀ j, p < j → j < k → t[j]! = top[j - 1]!) →
          (top[p]!).toInt < val.toInt →
          (insertTopK.go val p t).size = k ∧
          ∃ pos ≤ p,
            (∀ j < pos, (insertTopK.go val p t)[j]! = top[j]! ∧ val.toInt ≤ (top[j]!).toInt) ∧
            ((insertTopK.go val p t)[pos]! = val ∧ (top[pos]!).toInt < val.toInt) ∧
            (∀ j, pos < j → j < k → (insertTopK.go val p t)[j]! = top[j - 1]!) := by
        intro p
        induction p with
        | zero =>
          intro hp t htsz hle hgt hlt0
          unfold insertTopK.go
          simp only [Array.set!_eq_setIfInBounds]
          refine ⟨by simp [htsz], 0, le_rfl, fun _ hj => by omega, ?_, ?_⟩
          · have h0lt : 0 < t.size := by omega
            have h0lt' : 0 < (t.setIfInBounds 0 val).size := by simp [h0lt]
            rw [getElem!_pos _ 0 h0lt', Array.getElem_setIfInBounds (hj := h0lt)]
            exact ⟨by simp, hlt0⟩
          · intro j hj1 hj2
            have hjlt : j < t.size := by omega
            have hjlt' : j < (t.setIfInBounds 0 val).size := by simp [hjlt]
            rw [getElem!_pos _ j hjlt', Array.getElem_setIfInBounds (hj := hjlt)]
            split_ifs with heq
            · omega
            · rw [← getElem!_pos t j hjlt]; exact hgt j hj1 hj2
        | succ p' ih =>
          intro hp t htsz hle hgt hltp
          unfold insertTopK.go
          have htp' : t[p']! = top[p']! := hle p' (by omega)
          by_cases hval_gt : val > t[p']!
          · simp only [hval_gt, ↓reduceIte]
            have hltp' : (top[p']!).toInt < val.toInt := by
              rw [← htp']; exact Int64.lt_iff_toInt_lt.mp hval_gt
            set t' := t.set! (p' + 1) t[p']!
            have ht'_sz : t'.size = k := by simp [t', htsz]
            have ht'_le : ∀ j ≤ p', t'[j]! = top[j]! := fun j hj => by
              dsimp only [t']; simp only [Array.set!_eq_setIfInBounds]
              have hlt : j < t.size := by omega
              have hlt' : j < (t.setIfInBounds (p' + 1) t[p']!).size := by simp [hlt]
              rw [getElem!_pos _ j hlt', Array.getElem_setIfInBounds (hj := hlt)]
              split_ifs with heq
              · omega
              · rw [← getElem!_pos t j hlt]; exact hle j (by omega)
            have ht'_gt : ∀ j, p' < j → j < k → t'[j]! = top[j - 1]! := fun j hj1 hj2 => by
              dsimp only [t']; simp only [Array.set!_eq_setIfInBounds]
              have hlt : j < t.size := by omega
              have hlt' : j < (t.setIfInBounds (p' + 1) t[p']!).size := by simp [hlt]
              rw [getElem!_pos _ j hlt', Array.getElem_setIfInBounds (hj := hlt)]
              split_ifs with heq
              · have : j = p' + 1 := heq.symm; rw [this, Nat.add_sub_cancel, htp']
              · rw [← getElem!_pos t j hlt]; exact hgt j (by omega) hj2
            obtain ⟨hs, pos, hpos, h1, h2, h3⟩ := ih (by omega) t' ht'_sz ht'_le ht'_gt hltp'
            exact ⟨hs, pos, by omega, h1, h2, h3⟩
          · simp only [hval_gt, ↓reduceIte, Array.set!_eq_setIfInBounds]
            have hval_le_p' : val.toInt ≤ (top[p']!).toInt := by
              have hnot : ¬ (top[p']!).toInt < val.toInt := fun h => hval_gt (Int64.lt_iff_toInt_lt.mpr (by rwa [htp']))
              omega
            refine ⟨by simp [htsz], p' + 1, le_rfl, ?_, ?_, ?_⟩
            · intro j hj
              have hlt : j < t.size := by omega
              have hlt' : j < (t.setIfInBounds (p' + 1) val).size := by simp [hlt]
              rw [getElem!_pos _ j hlt', Array.getElem_setIfInBounds (hj := hlt)]
              split_ifs with heq
              · omega
              · rw [← getElem!_pos t j hlt, hle j (by omega)]
                refine ⟨rfl, ?_⟩
                by_cases hjp : j = p'
                · rwa [hjp]
                · exact le_trans hval_le_p' (htop.hdesc j p' (by omega) (by omega))
            · have hlt : p' + 1 < t.size := by omega
              have hlt' : p' + 1 < (t.setIfInBounds (p' + 1) val).size := by simp [hlt]
              rw [getElem!_pos _ (p' + 1) hlt', Array.getElem_setIfInBounds (hj := hlt)]
              exact ⟨by simp, hltp⟩
            · intro j hj1 hj2
              have hlt : j < t.size := by omega
              have hlt' : j < (t.setIfInBounds (p' + 1) val).size := by simp [hlt]
              rw [getElem!_pos _ j hlt', Array.getElem_setIfInBounds (hj := hlt)]
              split_ifs with heq
              · omega
              · rw [← getElem!_pos t j hlt]; exact hgt j hj1 hj2
      obtain ⟨hs, pos, hpos, h1, h2, h3⟩ := hgo (k - 1) (by omega) top htop.hsz (fun _ _ => rfl) (fun _ h1 h2 => by omega) hgt_last
      exact ⟨hs, pos, by omega, h1, fun _ => h2, h3⟩
  rcases hpiece with ⟨hsz', pos, hpos_le, hlt_pos, heq_pos, hgt_pos⟩
  set top' := insertTopK top k val
  -- Pointwise monotonicity `top[j] ≤ top'[j]` for all `j < k`!
  have hmono_pt : ∀ j < k, (top[j]!).toInt ≤ (top'[j]!).toInt := fun j hj => by
    by_cases h1 : j < pos
    · rw [(hlt_pos j h1).1]
    · by_cases h2 : j = pos
      · subst h2; rw [(heq_pos hj).1]; exact le_of_lt (heq_pos hj).2
      · rw [hgt_pos j (by omega) hj]; exact htop.hdesc (j - 1) j (by omega) hj
  refine ⟨hsz', ?_, ?_, ?_⟩
  · -- Descending order of `top'`
    intro i j hij hj
    by_cases hj1 : j < pos
    · rw [(hlt_pos i (by omega)).1, (hlt_pos j hj1).1]; exact htop.hdesc i j hij hj
    · by_cases hj2 : j = pos
      · subst hj2; rw [(hlt_pos i hij).1, (heq_pos hj).1]; exact (hlt_pos i hij).2
      · rw [hgt_pos j (by omega) hj]
        by_cases hi1 : i < pos
        · rw [(hlt_pos i hi1).1]
          by_cases hie : i = j - 1
          · rw [hie]
          · exact htop.hdesc i (j - 1) (by omega) (by omega)
        · by_cases hi2 : i = pos
          · rw [hi2, (heq_pos (by omega)).1]
            by_cases hjp : j - 1 = pos
            · rw [hjp]; exact le_of_lt (heq_pos (by omega)).2
            · exact le_trans (htop.hdesc pos (j - 1) (by omega) (by omega)) (le_of_lt (heq_pos (by omega)).2)
          · rw [hgt_pos i (by omega) (by omega)]; exact htop.hdesc (i - 1) (j - 1) (by omega) (by omega)
  · -- Nonnegativity of `top'`
    intro i hi; exact le_trans (htop.hnn i hi) (hmono_pt i hi)
  · -- Product bound for every `m ≤ k` and every `S` of card `m` in `xs ++ [val]`!
    intro m hm S hS hS_nn
    let lastIdx : Fin (xs ++ [val]).length := ⟨xs.length, by simp⟩
    have hget_old : ∀ (i : Fin (xs ++ [val]).length) (hlt : i.1 < xs.length),
        (xs ++ [val])[i.1]'i.2 = xs[i.1]'hlt := fun i hlt => List.getElem_append_left hlt
    have hget_last : (xs ++ [val])[lastIdx.1]'lastIdx.2 = val := by simp [lastIdx]
    by_cases hmem : lastIdx ∈ S
    · -- Case 2: `lastIdx ∈ S`! Peel off `lastIdx` and bound the remaining `m - 1` items!
      have hm_pos : 0 < m := by rw [← hS]; exact Finset.card_pos.mpr ⟨lastIdx, hmem⟩
      rw [← Finset.mul_prod_erase _ _ hmem, hget_last]
      let S' : Finset (Fin xs.length) := (S.erase lastIdx).attach.image fun x =>
        ⟨x.1.1, by
          have hne : x.1 ≠ lastIdx := (Finset.mem_erase.mp x.2).1
          have hlt : x.1.1 < xs.length + 1 := by simpa using x.1.2
          have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h)
          omega⟩
      have hS'_card : S'.card = m - 1 := by
        dsimp only [S']
        rw [Finset.card_image_of_injective _ (fun x1 x2 h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))),
          Finset.card_attach, Finset.card_erase_of_mem hmem, hS]
      have hS'_prod : ∏ i ∈ S.erase lastIdx, ((xs ++ [val])[i.1]'i.2).toInt.toNat =
          ∏ i ∈ S', (xs[i.1]'i.2).toInt.toNat := by
        symm; dsimp only [S']
        rw [Finset.prod_image (fun x1 _ x2 _ h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))]
        refine Finset.prod_bij (fun x _ => x.1) (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩) fun x _ => by
            have hne : x.1 ≠ lastIdx := (Finset.mem_erase.mp x.2).1
            have hlt : x.1.1 < xs.length := by
              have h1 : x.1.1 < xs.length + 1 := by simpa using x.1.2
              have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h); omega
            rw [hget_old x.1 hlt]
      have hS'_nn : ∀ i ∈ S', 0 ≤ (xs[i.1]'i.2).toInt := fun i hi => by
        dsimp only [S'] at hi; rw [Finset.mem_image] at hi
        rcases hi with ⟨x, _, rfl⟩
        have hlt : x.1.1 < xs.length := by
          have hne : x.1 ≠ lastIdx := (Finset.mem_erase.mp x.2).1
          have h1 : x.1.1 < xs.length + 1 := by simpa using x.1.2
          have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h); omega
        rw [← hget_old x.1 hlt]; exact hS_nn x.1 (Finset.mem_erase.mp x.2).2
      have hbd := htop.hbound (m - 1) (by omega) S' hS'_card hS'_nn
      rw [hS'_prod]
      calc val.toInt.toNat * ∏ i ∈ S', (xs[i.1]'i.2).toInt.toNat
          ≤ val.toInt.toNat * ∏ j : Fin (m - 1), (top[j.1]!).toInt.toNat := Nat.mul_le_mul_left _ hbd
        _ ≤ ∏ j : Fin m, (top'[j.1]!).toInt.toNat := by
          by_cases hpm : pos < m
          · -- Exact equality! `top'[0..pos-1] = top[0..pos-1]`, `top'[pos] = val`, `top'[pos+1..m-1] = top[pos..m-2]`!
            have hpos_lt_k : pos < k := by omega
            have heq_prod : ∏ j : Fin m, (top'[j.1]!).toInt.toNat =
                val.toInt.toNat * ∏ j : Fin (m - 1), (top[j.1]!).toInt.toNat := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨pos, hpm⟩ : Fin m)), (heq_pos hpos_lt_k).1]
              congr 1
              refine Finset.prod_bij (fun j hj => ⟨if j.1 < pos then j.1 else j.1 - 1, by
                  have hne : j ≠ ⟨pos, hpm⟩ := (Finset.mem_erase.mp hj).1
                  have : j.1 ≠ pos := fun h => hne (Fin.ext h)
                  split_ifs <;> omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun j1 h1 j2 h2 h => by
                  have hne1 : j1.1 ≠ pos := fun he => (Finset.mem_erase.mp h1).1 (Fin.ext he)
                  have hne2 : j2.1 ≠ pos := fun he => (Finset.mem_erase.mp h2).1 (Fin.ext he)
                  have hv := Fin.mk.inj h
                  split_ifs at hv <;> exact Fin.ext (by omega))
                (fun j _ => by
                  by_cases hjp : j.1 < pos
                  · refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by simp [Fin.ext_iff] at h; omega, Finset.mem_univ _⟩, ?_⟩
                    exact Fin.ext (by dsimp; simp [hjp])
                  · refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by simp [Fin.ext_iff] at h; omega, Finset.mem_univ _⟩, ?_⟩
                    exact Fin.ext (by dsimp; simp [show ¬(j.1 + 1 < pos) by omega])
                )
                (fun j hj => by
                  have hne : j.1 ≠ pos := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
                  dsimp only
                  by_cases hjp : j.1 < pos
                  · simp only [hjp, ↓reduceIte]; rw [(hlt_pos j.1 hjp).1]
                  · simp only [hjp, ↓reduceIte]; rw [hgt_pos j.1 (by omega) (by omega)])
            exact le_of_eq heq_prod.symm
          · -- `m ≤ pos`: `top'[j] = top[j]` for all `j < m`, and `val ≤ top[m - 1]`!
            have hle_last : val.toInt.toNat ≤ (top[m - 1]!).toInt.toNat := by
              have h1 := (hlt_pos (m - 1) (by omega)).2
              omega
            have hprod_m : (∏ j : Fin m, (top'[j.1]!).toInt.toNat) =
                (top[m - 1]!).toInt.toNat * ∏ j : Fin (m - 1), (top[j.1]!).toInt.toNat := by
              have hm_eq : m = (m - 1) + 1 := by omega
              have htop_eq : ∀ j : Fin m, top'[j.1]! = top[j.1]! := fun j => (hlt_pos j.1 (by omega)).1
              simp_rw [htop_eq]
              have hsp := Fin.prod_univ_castSucc (n := m - 1) (f := fun j : Fin ((m - 1) + 1) => (top[j.1]!).toInt.toNat)
              calc ∏ j : Fin m, (top[j.1]!).toInt.toNat
                  = ∏ j : Fin ((m - 1) + 1), (top[j.1]!).toInt.toNat := by
                    refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin ((m - 1) + 1))) (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
                _ = (∏ j : Fin (m - 1), (top[j.1]!).toInt.toNat) * (top[m - 1]!).toInt.toNat := hsp
                _ = (top[m - 1]!).toInt.toNat * ∏ j : Fin (m - 1), (top[j.1]!).toInt.toNat := Nat.mul_comm _ _
            rw [hprod_m]
            exact Nat.mul_le_mul_right _ hle_last
    · -- Case 1: `lastIdx ∉ S`! Bound via `htop.hbound` and pointwise monotonicity `top[j] ≤ top'[j]`!
      let S' : Finset (Fin xs.length) := S.attach.image fun x =>
        ⟨x.1.1, by
          have hne : x.1 ≠ lastIdx := fun h => hmem (h ▸ x.2)
          have h1 : x.1.1 < xs.length + 1 := by simpa using x.1.2
          have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h)
          omega⟩
      have hS'_card : S'.card = m := by
        dsimp only [S']
        rw [Finset.card_image_of_injective _ (fun x1 x2 h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))),
          Finset.card_attach, hS]
      have hS'_prod : ∏ i ∈ S, ((xs ++ [val])[i.1]'i.2).toInt.toNat =
          ∏ i ∈ S', (xs[i.1]'i.2).toInt.toNat := by
        symm; dsimp only [S']
        rw [Finset.prod_image (fun x1 _ x2 _ h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))]
        refine Finset.prod_bij (fun x _ => x.1) (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩) fun x _ => by
            have hne : x.1 ≠ lastIdx := fun h => hmem (h ▸ x.2)
            have hlt : x.1.1 < xs.length := by
              have h1 : x.1.1 < xs.length + 1 := by simpa using x.1.2
              have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h); omega
            rw [hget_old x.1 hlt]
      have hS'_nn : ∀ i ∈ S', 0 ≤ (xs[i.1]'i.2).toInt := fun i hi => by
        dsimp only [S'] at hi; rw [Finset.mem_image] at hi
        rcases hi with ⟨x, _, rfl⟩
        have hlt : x.1.1 < xs.length := by
          have hne : x.1 ≠ lastIdx := fun h => hmem (h ▸ x.2)
          have h1 : x.1.1 < xs.length + 1 := by simpa using x.1.2
          have : x.1.1 ≠ xs.length := fun h => hne (Fin.ext h); omega
        rw [← hget_old x.1 hlt]; exact hS_nn x.1 x.2
      rw [hS'_prod]
      calc ∏ i ∈ S', (xs[i.1]'i.2).toInt.toNat
          ≤ ∏ j : Fin m, (top[j.1]!).toInt.toNat := htop.hbound m hm S' hS'_card hS'_nn
        _ ≤ ∏ j : Fin m, (top'[j.1]!).toInt.toNat := Finset.prod_le_prod fun j _ => by
            have := hmono_pt j.1 (by omega); omega

end LonelyRunner.FastGenumSound


