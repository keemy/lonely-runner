module

public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.RelationRankTierB
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.StagedClosure

@[expose] public section

/-!
# Relation-Space Greedy Symmetry (`G-RowSym`), Theorem K Certificates, and `SC`/`SCP` Caps

This module implements:
1. **Theorem `G-RowSym`** (Silver, Theorem 3.2): canonical greedy bases, internal equal-weight
   zero-new-coordinate runs, strict row lexicographic sorting within any run, and preservation
   of span lattice, canonical form, weight sequence, greediness at every level, full Gram
   determinant, and Fischer prefix Gram-determinant bounds.
2. **Theorem K Kernel-Torus Refutation Checker** (`checkThmKCert`, `not_isCounterexample_of_thmKCert`):
   elementary 1D finite-grid Fourier time-averaging verifier (no `MeasureTheory`), certifying
   refutation of counterexample vectors `v` sharing a rational kernel lattice `L_H` via squared
   trigonometric test polynomials `W(t)^2` and Bernstein-certified cosine bump kernels `B(n, x)`.
3. **Profile-Level `SC`/`SCP` Gram-Determinant Caps (`n = 17..20`, `r = 4..11`)**:
   universal `suppVec` deduplication against even ternary relations (`universal_support_dedup_riesz_le`),
   generalized `checkProfileSC` (`cumKBounds` + `r6EigL` + `r6CountOddAux` + `r6AbelSum`),
   local `rieszDelta_{19,20}_ge`, and kernel-verified (`decide +kernel`) determinant cap tables
   across `n ∈ {17, 18, 19, 20}`, `r ∈ {4..11}`, `a ∈ {r+1..n}`.

MIT Attribution: Portions of this formalization adapt constructions from David H. Silver's
`lonely-runner` repository (`github.com/silverdavi/lonely-runner`, Zenodo `10.5281/zenodo.24822932`).
-/

namespace LonelyRunner.RelationCaps

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding

/-! ## §1. Theorem `G-RowSym`: Greedy-Run Basis Symmetry -/

section GRowSym

/-- Active coordinate set introduced by the first `ℓ` rows `h 0, ..., h (ℓ - 1)`. -/
def activeUnion {r n : ℕ} (h : Fin r → Fin n → ℤ) (ℓ : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin r => j.1 < ℓ).biUnion fun j => supp (h j)

/-- Number of active coordinates before level `ℓ`. -/
def activePrefixCount {r n : ℕ} (h : Fin r → Fin n → ℤ) (ℓ : ℕ) : ℕ :=
  (activeUnion h ℓ).card

lemma mem_activeUnion_iff {r n : ℕ} (h : Fin r → Fin n → ℤ) (ℓ : ℕ) (t : Fin n) :
    t ∈ activeUnion h ℓ ↔ ∃ j : Fin r, j.1 < ℓ ∧ h j t ≠ 0 := by
  simp [activeUnion, supp]

lemma activeUnion_mono {r n : ℕ} (h : Fin r → Fin n → ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    activeUnion h ℓ₁ ⊆ activeUnion h ℓ₂ := by
  intro t ht
  rw [mem_activeUnion_iff] at ht ⊢
  obtain ⟨j, hj, hnz⟩ := ht
  exact ⟨j, lt_of_lt_of_le hj hℓ, hnz⟩

/-- Canonical coordinate form:
1. every row has first nonzero entry `+1`;
2. each prefix active set `activeUnion h ℓ` is an initial coordinate segment `{0, ..., U_ℓ - 1}`;
3. any newly introduced coordinate of row `ℓ` has entry `+1`. -/
def IsCanonicalForm {r n : ℕ} (h : Fin r → Fin n → ℤ) : Prop :=
  (∀ k : Fin r, ∃ i0 : Fin n, (∀ t < i0, h k t = 0) ∧ h k i0 = 1) ∧
  (∀ ℓ : ℕ, ℓ ≤ r → activeUnion h ℓ = Finset.univ.filter fun t : Fin n => t.1 < activePrefixCount h ℓ) ∧
  (∀ ℓ : Fin r, ∀ t : Fin n, t ∈ supp (h ℓ) → t ∉ activeUnion h ℓ.1 → h ℓ t = 1)

/-- Greedy odd-weight basis of a finite set `O ⊆ Fin n → ℤ`. -/
def IsGreedyBasis {r n : ℕ} (O : Finset (Fin n → ℤ)) (h : Fin r → Fin n → ℤ) : Prop :=
  (∀ k : Fin r, h k ∈ O) ∧
  LinearIndependent ℚ (fun k => vecQ (h k)) ∧
  (∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2)) ∧
  (∀ x ∈ O, vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k))) ∧
  (∀ (ℓ : Fin r) (x : Fin n → ℤ), x ∈ O →
    vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin ℓ.1 => vecQ (h ⟨k.1, by omega⟩)) →
    l1Weight (h ℓ) ≤ l1Weight x)

/-- Combined canonical greedy basis predicate. -/
def IsCanonicalGreedyBasis {r n : ℕ} (O : Finset (Fin n → ℤ)) (h : Fin r → Fin n → ℤ) : Prop :=
  IsCanonicalForm h ∧ IsGreedyBasis O h

/-- Maximal internal equal-weight zero-new-coordinate run `{i, ..., j} ⊆ {2, ..., r - 1}`. -/
def IsInternalEqualWeightRun {r n : ℕ} (h : Fin r → Fin n → ℤ) (i j : ℕ) : Prop :=
  2 ≤ i ∧ i ≤ j ∧ j < r ∧
  (∀ hi : i < r, ∀ k : Fin r, i ≤ k.1 → k.1 ≤ j → l1Weight (h k) = l1Weight (h ⟨i, hi⟩)) ∧
  (∀ k : Fin r, i ≤ k.1 → k.1 ≤ j → supp (h k) ⊆ activeUnion h i) ∧
  (i = 2 ∨ ∀ hi : i - 1 < r, ∀ hi0 : i < r,
    l1Weight (h ⟨i - 1, hi⟩) ≠ l1Weight (h ⟨i, hi0⟩) ∨
    ¬ supp (h ⟨i - 1, hi⟩) ⊆ activeUnion h (i - 1)) ∧
  (j + 1 = r ∨ ∀ hj1 : j + 1 < r, ∀ hi0 : i < r,
    l1Weight (h ⟨j + 1, hj1⟩) ≠ l1Weight (h ⟨i, hi0⟩) ∨
    ¬ supp (h ⟨j + 1, hj1⟩) ⊆ activeUnion h (j + 1))

/-- Strict lexicographic order on integer row vectors `Fin n → ℤ`. -/
def rowLexLt {n : ℕ} (x y : Fin n → ℤ) : Prop :=
  ∃ p : Fin n, (∀ t < p, x t = y t) ∧ x p < y p

instance {n : ℕ} (x y : Fin n → ℤ) : Decidable (rowLexLt x y) := by
  unfold rowLexLt; infer_instance

lemma rowLexLt_irrefl {n : ℕ} (x : Fin n → ℤ) : ¬ rowLexLt x x := by
  rintro ⟨p, _, hp⟩; exact lt_irrefl _ hp

lemma rowLexLt_trans {n : ℕ} {x y z : Fin n → ℤ}
    (hxy : rowLexLt x y) (hyz : rowLexLt y z) : rowLexLt x z := by
  obtain ⟨p, hp_eq, hp_lt⟩ := hxy
  obtain ⟨q, hq_eq, hq_lt⟩ := hyz
  by_cases hpq : p ≤ q
  · refine ⟨p, fun t ht => (hp_eq t ht).trans (hq_eq t (lt_of_lt_of_le ht hpq)), ?_⟩
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact lt_trans hp_lt hq_lt
    · rw [← hq_eq p hlt]; exact hp_lt
  · have hqp : q < p := lt_of_not_ge hpq
    refine ⟨q, fun t ht => (hp_eq t (lt_trans ht hqp)).trans (hq_eq t ht), ?_⟩
    rw [hp_eq q hqp]; exact hq_lt

lemma rowLexLt_total {n : ℕ} {x y : Fin n → ℤ} (hne : x ≠ y) :
    rowLexLt x y ∨ rowLexLt y x := by
  classical
  have hex : ∃ p : Fin n, x p ≠ y p := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S := Finset.univ.filter fun p : Fin n => x p ≠ y p
  have hSne : S.Nonempty := by obtain ⟨p, hp⟩ := hex; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let p := S.min' hSne
  have hpS : p ∈ S := Finset.min'_mem S hSne
  have hpne : x p ≠ y p := (Finset.mem_filter.mp hpS).2
  have hlt : ∀ t < p, x t = y t := fun t ht => by
    by_contra hne_t
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne_t⟩
    exact not_le_of_gt ht (Finset.min'_le S t htS)
  rcases lt_trichotomy (x p) (y p) with hxy | hxy | hyx
  · exact Or.inl ⟨p, hlt, hxy⟩
  · exact absurd hxy hpne
  · exact Or.inr ⟨p, fun t ht => (hlt t ht).symm, hyx⟩

lemma rowLexLt_asymm {n : ℕ} {x y : Fin n → ℤ} (hxy : rowLexLt x y) : ¬ rowLexLt y x :=
  fun hyx => rowLexLt_irrefl x (rowLexLt_trans hxy hyx)

private def rowIdxOrder {r n : ℕ} (h : Fin r → Fin n → ℤ) (a b : Fin r) : Bool :=
  decide (rowLexLt (h a) (h b))

private lemma perm_span_int_eq {r n : ℕ} (h : Fin r → Fin n → ℤ) (σ : Equiv.Perm (Fin r)) :
    Submodule.span ℤ (Set.range fun k => h (σ k)) = Submodule.span ℤ (Set.range h) := by
  congr 1; ext x; constructor
  · rintro ⟨k, rfl⟩; exact ⟨σ k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨σ.symm k, by simp⟩

private lemma perm_span_rat_eq {r n : ℕ} (h : Fin r → Fin n → ℤ) (σ : Equiv.Perm (Fin r)) :
    Submodule.span ℚ (Set.range fun k => vecQ (h (σ k))) =
      Submodule.span ℚ (Set.range fun k => vecQ (h k)) := by
  congr 1; ext x; constructor
  · rintro ⟨k, rfl⟩; exact ⟨σ k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨σ.symm k, by simp⟩

private def rowLeKey {r n : ℕ} (h : Fin r → Fin n → ℤ) (a b : Fin r) : Bool :=
  decide (¬ rowLexLt (h b) (h a))

private lemma rowLeKey_iff {r n : ℕ} (h : Fin r → Fin n → ℤ) (a b : Fin r) :
    rowLeKey h a b = true ↔ ¬ rowLexLt (h b) (h a) :=
  decide_eq_true_iff

/-- **Theorem `G-RowSym` (Silver Theorem 3.2):**
Sorting rows within any internal equal-weight zero-new-coordinate run `{i, ..., j} ⊆ {2, ..., r-1}`
into strict lexicographic order preserves the span lattice, canonical coordinate form, weight
sequence, greediness at every level, full Gram determinant, and Fischer prefix Gram-determinant
bounds at every level `ℓ ≤ r`. -/
theorem growsym_preserves_span_greedy_fischer {r n : ℕ}
    {O : Finset (Fin n → ℤ)} {h : Fin r → Fin n → ℤ} {i j : ℕ}
    (hcan : IsCanonicalGreedyBasis O h) (hrun : IsInternalEqualWeightRun h i j) :
    ∃ σ : Equiv.Perm (Fin r),
      (∀ k : Fin r, k.1 < i ∨ j < k.1 → σ k = k) ∧
      let h' : Fin r → Fin n → ℤ := fun k => h (σ k)
      (∀ k1 k2 : Fin r, i ≤ k1.1 → k1.1 < k2.1 → k2.1 ≤ j → rowLexLt (h' k1) (h' k2)) ∧
      Submodule.span ℤ (Set.range h') = Submodule.span ℤ (Set.range h) ∧
      Submodule.span ℚ (Set.range fun k => vecQ (h' k)) = Submodule.span ℚ (Set.range fun k => vecQ (h k)) ∧
      (∀ k : Fin r, l1Weight (h' k) = l1Weight (h k)) ∧
      (∀ ℓ : ℕ, ℓ ≤ r → activePrefixCount h' ℓ = activePrefixCount h ℓ) ∧
      IsCanonicalGreedyBasis O h' ∧
      (gramMat (fun k => vecR (h' k))).det = (gramMat (fun k => vecR (h k))).det ∧
      (∀ ℓ : ℕ, (hℓ : ℓ ≤ r) →
        (gramMat (fun k => vecR (h' k))).det ≤
          (gramMat (fun k : Fin ℓ => vecR (h' ⟨k.1, by omega⟩))).det *
            ∏ m ∈ Finset.univ.filter (fun m : Fin r => ℓ ≤ m.1), normSq (vecR (h' m))) := by
  classical
  rcases hcan with ⟨⟨hcanon_pos, hcanon_seg, hcanon_new⟩, ⟨hmemO, hliQ, hmono, hspanQ, hgreedy⟩⟩
  rcases hrun with ⟨hi2, hij, hjr, hwt_run, hsupp_run, _, _⟩
  let runList : List (Fin r) := (List.finRange r).filter fun k => decide (i ≤ k.1 ∧ k.1 ≤ j)
  let sortedList : List (Fin r) := runList.mergeSort (rowLeKey h)
  have hperm : sortedList.Perm runList := List.mergeSort_perm runList (rowLeKey h)
  have hnodup_run : runList.Nodup := (List.nodup_finRange r).filter _
  have hnodup_sorted : sortedList.Nodup := hperm.nodup_iff.mpr hnodup_run
  have hmem_run : ∀ k : Fin r, k ∈ runList ↔ i ≤ k.1 ∧ k.1 ≤ j := fun k => by
    simp [runList]
  have hlen_run : runList.length = j + 1 - i := by
    have h1 : runList.toFinset = Finset.univ.filter (fun k : Fin r => i ≤ k.1 ∧ k.1 ≤ j) := by
      ext k; simp [hmem_run]
    have hcard : runList.toFinset.card = runList.length := List.toFinset_card_of_nodup hnodup_run
    have hbij : (Finset.univ.filter (fun k : Fin r => i ≤ k.1 ∧ k.1 ≤ j)).card = j + 1 - i := by
      rw [← Nat.card_Ico i (j + 1)]
      apply Finset.card_bij (fun k _ => k.1)
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact Finset.mem_Ico.mpr (by omega)
      · intro a _ b _ heq; exact Fin.ext heq
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, Nat.lt_succ_iff.mp hm.2⟩, rfl⟩
    rw [h1, hbij] at hcard
    exact hcard.symm
  have hlen_sorted : sortedList.length = j + 1 - i := hperm.length_eq.trans hlen_run
  let f : Fin r → Fin r := fun k =>
    if hk : i ≤ k.1 ∧ k.1 ≤ j then
      sortedList[k.1 - i]'(by omega)
    else k
  have hf_mem : ∀ k : Fin r, i ≤ k.1 ∧ k.1 ≤ j → i ≤ (f k).1 ∧ (f k).1 ≤ j := fun k hk => by
    dsimp only [f]; simp only [hk]
    have hm : sortedList[k.1 - i]'(by omega) ∈ sortedList := List.getElem_mem _
    exact (hmem_run _).mp (hperm.mem_iff.mp hm)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : i ≤ a.1 ∧ a.1 ≤ j <;> by_cases hb : i ≤ b.1 ∧ b.1 ≤ j
    · dsimp only [f] at hab; simp only [ha, hb] at hab
      have heq := (List.Nodup.getElem_inj_iff hnodup_sorted).mp hab
      apply Fin.ext; omega
    · have hfb := hf_mem a ha
      have hfbb : f b = b := by simp [f, hb]
      rw [hab, hfbb] at hfb
      exact absurd hfb hb
    · have hfb := hf_mem b hb
      have hfaa : f a = a := by simp [f, ha]
      rw [← hab, hfaa] at hfb
      exact absurd hfb ha
    · dsimp only [f] at hab; simp only [ha, hb] at hab; exact hab
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f hbij
  have hσ_out : ∀ k : Fin r, k.1 < i ∨ j < k.1 → σ k = k := fun k hk => by
    change f k = k; dsimp only [f]
    have hnot : ¬ (i ≤ k.1 ∧ k.1 ≤ j) := by omega
    simp [hnot]
  have hσ_in : ∀ k : Fin r, i ≤ k.1 ∧ k.1 ≤ j → i ≤ (σ k).1 ∧ (σ k).1 ≤ j := fun k hk => hf_mem k hk
  have hσ_in_iff : ∀ k : Fin r, (i ≤ (σ k).1 ∧ (σ k).1 ≤ j) ↔ (i ≤ k.1 ∧ k.1 ≤ j) := fun k => by
    constructor
    · intro h1; by_contra hnot
      rw [hσ_out k (by omega)] at h1; exact hnot h1
    · exact hσ_in k
  have hpair_sorted : sortedList.Pairwise (fun a b => rowLeKey h a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      rw [rowLeKey_iff] at hab hbc ⊢
      intro hca
      have hne_ab : h a ≠ h b := by
        intro heq
        have hba : rowLexLt (h c) (h b) := by rwa [← heq]
        exact hbc hba
      have hab' : rowLexLt (h a) (h b) := (rowLexLt_total hne_ab).resolve_right hab
      by_cases heq_bc : h b = h c
      · rw [heq_bc] at hab'
        exact rowLexLt_irrefl _ (rowLexLt_trans hab' hca)
      · have hbc_lt : rowLexLt (h b) (h c) := (rowLexLt_total heq_bc).resolve_right hbc
        exact rowLexLt_asymm (rowLexLt_trans hab' hbc_lt) hca
    · intro a b
      rw [Bool.or_eq_true, rowLeKey_iff, rowLeKey_iff]
      by_cases hba : rowLexLt (h b) (h a)
      · exact Or.inr (rowLexLt_asymm hba)
      · exact Or.inl hba
  refine ⟨σ, hσ_out, ?_⟩
  dsimp only
  let h' : Fin r → Fin n → ℤ := fun k => h (σ k)
  have hlex : ∀ k1 k2 : Fin r, i ≤ k1.1 → k1.1 < k2.1 → k2.1 ≤ j → rowLexLt (h' k1) (h' k2) := by
    intro k1 k2 h1 h12 h2
    have hk1 : i ≤ k1.1 ∧ k1.1 ≤ j := ⟨h1, by omega⟩
    have hk2 : i ≤ k2.1 ∧ k2.1 ≤ j := ⟨by omega, h2⟩
    change rowLexLt (h (f k1)) (h (f k2))
    have hfk_ne : f k1 ≠ f k2 := hf_inj.ne (fun h => by simp [Fin.ext_iff] at h; omega)
    dsimp only [f] at hfk_ne ⊢; simp only [hk1, hk2] at hfk_ne ⊢
    have hrel := List.pairwise_iff_getElem.mp hpair_sorted (k1.1 - i) (k2.1 - i)
      (by omega) (by omega) (by omega)
    rw [rowLeKey_iff] at hrel
    have hne_h : h (sortedList[k1.1 - i]'(by omega)) ≠ h (sortedList[k2.1 - i]'(by omega)) :=
      fun heq => hfk_ne (hliQ.injective (by ext t; simp [vecQ, heq]))
    exact (rowLexLt_total hne_h).resolve_right hrel
  have hspanZ := perm_span_int_eq h σ
  have hspanQ_eq := perm_span_rat_eq h σ
  have hwt_eq : ∀ k : Fin r, l1Weight (h' k) = l1Weight (h k) := fun k => by
    by_cases hk : i ≤ k.1 ∧ k.1 ≤ j
    · exact (hwt_run (by omega) (σ k) (hσ_in k hk).1 (hσ_in k hk).2).trans
        (hwt_run (by omega) k hk.1 hk.2).symm
    · rw [show h' k = h (σ k) from rfl, hσ_out k (by omega)]
  have hact_eq : ∀ ℓ : ℕ, activeUnion h' ℓ = activeUnion h ℓ := fun ℓ => by
    ext t; simp only [mem_activeUnion_iff]
    by_cases hle : ℓ ≤ i
    · constructor
      · rintro ⟨k, hk, hnz⟩
        have hk_lt : k.1 < i := lt_of_lt_of_le hk hle
        rw [show h' k = h (σ k) from rfl, hσ_out k (Or.inl hk_lt)] at hnz
        exact ⟨k, hk, hnz⟩
      · rintro ⟨k, hk, hnz⟩
        have hk_lt : k.1 < i := lt_of_lt_of_le hk hle
        exact ⟨k, hk, by simpa [h', hσ_out k (Or.inl hk_lt)] using hnz⟩
    · have hgt : i < ℓ := lt_of_not_ge hle
      by_cases hgtj : j < ℓ
      · constructor
        · rintro ⟨k, hk, hnz⟩
          refine ⟨σ k, ?_, hnz⟩
          by_cases hkin : i ≤ k.1 ∧ k.1 ≤ j
          · exact lt_of_le_of_lt (hσ_in k hkin).2 hgtj
          · rwa [hσ_out k (by omega)]
        · rintro ⟨k, hk, hnz⟩
          refine ⟨σ.symm k, ?_, by simpa [h'] using hnz⟩
          by_cases hkin : i ≤ k.1 ∧ k.1 ≤ j
          · have hsin : i ≤ (σ.symm k).1 ∧ (σ.symm k).1 ≤ j := by
              rw [← hσ_in_iff (σ.symm k)]; simpa using hkin
            exact lt_of_le_of_lt hsin.2 hgtj
          · have hsout : σ.symm k = k := by
              have hne : (σ.symm k).1 < i ∨ j < (σ.symm k).1 := by
                by_contra hcon; push Not at hcon
                have := hσ_in (σ.symm k) hcon; simp at this; omega
              calc σ.symm k = σ (σ.symm k) := (hσ_out (σ.symm k) hne).symm
                _ = k := by simp
            rwa [hsout]
      · -- `i < ℓ ≤ j`: every `k` in `[i..j]` has `supp (h k) ⊆ activeUnion h i`!
        have hi_le_j : ℓ ≤ j := by omega
        constructor
        · rintro ⟨k, hk, hnz⟩
          by_cases hk_lt : k.1 < i
          · exact ⟨k, lt_of_lt_of_le hk_lt (le_of_lt hgt), by simpa [h', hσ_out k (Or.inl hk_lt)] using hnz⟩
          · have hk_in : i ≤ k.1 ∧ k.1 ≤ j := ⟨by omega, by omega⟩
            have hmem := hsupp_run (σ k) (hσ_in k hk_in).1 (hσ_in k hk_in).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩)
            exact (mem_activeUnion_iff h ℓ t).mp (activeUnion_mono h (le_of_lt hgt) hmem)
        · rintro ⟨k, hk, hnz⟩
          by_cases hk_lt : k.1 < i
          · exact ⟨k, hk, by simpa [h', hσ_out k (Or.inl hk_lt)] using hnz⟩
          · have hk_in : i ≤ k.1 ∧ k.1 ≤ j := ⟨by omega, by omega⟩
            have hmem := hsupp_run k hk_in.1 hk_in.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩)
            rw [mem_activeUnion_iff] at hmem
            obtain ⟨m, hm, hmnz⟩ := hmem
            exact ⟨m, lt_trans hm hgt, by simpa [h', hσ_out m (Or.inl hm)] using hmnz⟩
  have hact_cnt : ∀ ℓ : ℕ, ℓ ≤ r → activePrefixCount h' ℓ = activePrefixCount h ℓ := fun ℓ _ => by
    unfold activePrefixCount; rw [hact_eq]
  have hcan' : IsCanonicalGreedyBasis O h' := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro k; exact hcanon_pos (σ k)
    · intro ℓ hℓ; rw [hact_eq, hcanon_seg ℓ hℓ, hact_cnt ℓ hℓ]
    · intro ℓ t ht hnot
      by_cases hℓ_in : i ≤ ℓ.1 ∧ ℓ.1 ≤ j
      · exfalso; apply hnot; rw [hact_eq]
        exact activeUnion_mono h hℓ_in.1 (hsupp_run (σ ℓ) (hσ_in ℓ hℓ_in).1 (hσ_in ℓ hℓ_in).2 ht)
      · rw [show h' ℓ = h (σ ℓ) from rfl, hσ_out ℓ (by omega)] at ht ⊢
        rw [hact_eq] at hnot
        exact hcanon_new ℓ t ht hnot
    · intro k; exact hmemO (σ k)
    · exact LinearIndependent.comp hliQ σ σ.injective
    · intro k1 k2 hk12; rw [hwt_eq k1, hwt_eq k2]; exact hmono k1 k2 hk12
    · intro x hx; rw [hspanQ_eq]; exact hspanQ x hx
    · intro ℓ x hx hnot
      have hℓ_lt : ℓ.1 < r := ℓ.2
      by_cases hℓ_in : i ≤ ℓ.1 ∧ ℓ.1 ≤ j
      · have hspan_eq : Submodule.span ℚ (Set.range fun k : Fin i => vecQ (h ⟨k.1, by omega⟩)) =
            Submodule.span ℚ (Set.range fun k : Fin i => vecQ (h' ⟨k.1, by omega⟩)) := by
          congr 1; ext y; simp only [Set.mem_range]
          constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩ <;> simp [h', hσ_out ⟨k.1, by omega⟩ (Or.inl k.2)]
        have hnot_i : vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin i => vecQ (h ⟨k.1, by omega⟩)) := by
          intro hmem; apply hnot; rw [hspan_eq] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨k, rfl⟩; exact ⟨⟨k.1, by omega⟩, rfl⟩
        have hle := hgreedy ⟨i, by omega⟩ x hx hnot_i
        rw [hwt_eq ℓ]; exact le_trans (le_of_eq (hwt_run (by omega) ℓ hℓ_in.1 hℓ_in.2)) hle
      · have hle_span : Submodule.span ℚ (Set.range fun k : Fin ℓ.1 => vecQ (h' ⟨k.1, by omega⟩)) =
            Submodule.span ℚ (Set.range fun k : Fin ℓ.1 => vecQ (h ⟨k.1, by omega⟩)) := by
          by_cases hlt_i : ℓ.1 ≤ i
          · congr 1; ext y; simp only [Set.mem_range]
            constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩ <;>
              simp [h', hσ_out ⟨k.1, by omega⟩ (Or.inl (lt_of_lt_of_le k.2 hlt_i))]
          · have hgt_j : j < ℓ.1 := by omega
            congr 1; ext y; simp only [Set.mem_range]
            constructor
            · rintro ⟨k, rfl⟩
              have hk_lt_l : k.1 < ℓ.1 := k.2
              have hk_lt : k.1 < r := by omega
              by_cases hkin : i ≤ k.1 ∧ k.1 ≤ j
              · exact ⟨⟨(σ ⟨k.1, hk_lt⟩).1, lt_of_le_of_lt (hσ_in ⟨k.1, hk_lt⟩ hkin).2 hgt_j⟩, rfl⟩
              · have hnot_in : (⟨k.1, hk_lt⟩ : Fin r).1 < i ∨ j < (⟨k.1, hk_lt⟩ : Fin r).1 := by
                  by_cases hi : k.1 < i
                  · exact Or.inl hi
                  · right; exact not_le.mp fun hj => hkin ⟨not_lt.mp hi, hj⟩
                have hfix : h' ⟨k.1, hk_lt⟩ = h ⟨k.1, hk_lt⟩ := by
                  dsimp only [h']; rw [hσ_out ⟨k.1, hk_lt⟩ hnot_in]
                exact ⟨k, by simp [hfix]⟩
            · rintro ⟨k, rfl⟩
              have hk_lt_l : k.1 < ℓ.1 := k.2
              have hk_lt : k.1 < r := by omega
              by_cases hkin : i ≤ k.1 ∧ k.1 ≤ j
              · have hsin : i ≤ (σ.symm ⟨k.1, hk_lt⟩).1 ∧ (σ.symm ⟨k.1, hk_lt⟩).1 ≤ j := by
                  rw [← hσ_in_iff (σ.symm ⟨k.1, hk_lt⟩)]; simpa using hkin
                exact ⟨⟨(σ.symm ⟨k.1, hk_lt⟩).1, lt_of_le_of_lt hsin.2 hgt_j⟩, by simp [h']⟩
              · have hsout : σ.symm ⟨k.1, hk_lt⟩ = ⟨k.1, hk_lt⟩ := by
                  have hne : (σ.symm ⟨k.1, hk_lt⟩).1 < i ∨ j < (σ.symm ⟨k.1, hk_lt⟩).1 := by
                    by_contra hcon; push Not at hcon
                    have := hσ_in (σ.symm ⟨k.1, hk_lt⟩) hcon; simp at this; omega
                  calc σ.symm ⟨k.1, hk_lt⟩ = σ (σ.symm ⟨k.1, hk_lt⟩) :=
                        (hσ_out (σ.symm ⟨k.1, hk_lt⟩) hne).symm
                    _ = ⟨k.1, hk_lt⟩ := by simp
                have hnot_in : (⟨k.1, hk_lt⟩ : Fin r).1 < i ∨ j < (⟨k.1, hk_lt⟩ : Fin r).1 := by
                  by_cases hi : k.1 < i
                  · exact Or.inl hi
                  · right; exact not_le.mp fun hj => hkin ⟨not_lt.mp hi, hj⟩
                have hfix : h' ⟨k.1, hk_lt⟩ = h ⟨k.1, hk_lt⟩ := by
                  dsimp only [h']; rw [hσ_out ⟨k.1, hk_lt⟩ hnot_in]
                exact ⟨k, by simp [hfix]⟩
        rw [hle_span] at hnot
        rw [show h' ℓ = h (σ ℓ) from rfl, hσ_out ℓ (by omega)]
        exact hgreedy ℓ x hx hnot
  have hdet_eq : (gramMat (fun k => vecR (h' k))).det = (gramMat (fun k => vecR (h k))).det := by
    have hsub : gramMat (fun k => vecR (h' k)) = (gramMat (fun k => vecR (h k))).submatrix σ σ := by
      ext a b; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  refine ⟨hlex, hspanZ, hspanQ_eq, hwt_eq, hact_cnt, hcan', hdet_eq, fun ℓ hℓ => ?_⟩
  exact gramMat_det_le_prefix_mul_suffix hℓ (fun k => vecR (h' k))

end GRowSym

/-! ## §2. Theorem K: Kernel-Torus Trigonometric Refutation Certificates -/

section TheoremK

/-- Linear-combination certificate over `ℚ` for Theorem K kernel-torus refutation:
- `pivots`: column indices of an `r × r` invertible submatrix of `H`
- `aInv`: rational inverse of `H[:, pivots]` (`aInv * H_piv = I_r`)
- `wTerms`: `(z, c_z)` pairs for `W(t) = ∑ c_z * cos(2π t (z · v))` (`z.length = n`)
- `xHi`, `yCut`: rational upper bound on `2π/(n+1)` and lower bound on `cos(2π/(n+1))`
- `beta`: Bernstein coefficients of `Q(y)` on `[yCut, 1]` (`∀ c ∈ beta, 1 ≤ c`)
- `bCos`: Fourier cosine coefficients of `B(x) = Q(cos(2π x))^2 = ∑ b_m cos(2π m x)`. -/
structure ThmKCert where
  pivots : List ℕ
  aInv : List (List ℚ)
  wTerms : List (List ℤ × ℚ)
  xHi : ℚ
  yCut : ℚ
  beta : List ℚ
  bCos : List ℚ
  deriving Repr, DecidableEq

/-- Power-basis polynomial addition over `ℚ` (coefficient `k` at index `k`). -/
def polyAddQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddQ as bs

/-- Power-basis scalar multiplication over `ℚ`. -/
def polyScaleQ (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (c * ·)

/-- Power-basis polynomial multiplication over `ℚ`. -/
def polyMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAddQ (polyScaleQ a q) (0 :: polyMulQ as q)

/-- Raise a `List ℚ` polynomial to natural power `k`. -/
def polyPowQ (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => polyMulQ p (polyPowQ p k)

/-- Trim trailing zeros so equal polynomials compare equal. -/
def polyTrimQ (p : List ℚ) : List ℚ :=
  (p.reverse.dropWhile (· == 0)).reverse

def polyEvalR (p : List ℚ) (y : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: as => (a : ℝ) + y * polyEvalR as y

lemma polyEvalR_add (p q : List ℚ) (y : ℝ) :
    polyEvalR (polyAddQ p q) y = polyEvalR p y + polyEvalR q y := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAddQ, polyEvalR]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddQ, polyEvalR]
    | cons b bs =>
      simp only [polyAddQ, polyEvalR, ih, Rat.cast_add]
      ring

lemma polyEvalR_scale (c : ℚ) (p : List ℚ) (y : ℝ) :
    polyEvalR (polyScaleQ c p) y = (c : ℝ) * polyEvalR p y := by
  induction p with
  | nil => simp [polyScaleQ, polyEvalR]
  | cons a as ih =>
    dsimp only [polyScaleQ] at ih ⊢
    simp only [List.map_cons, polyEvalR, ih, Rat.cast_mul]
    ring

lemma polyEvalR_mul (p q : List ℚ) (y : ℝ) :
    polyEvalR (polyMulQ p q) y = polyEvalR p y * polyEvalR q y := by
  induction p with
  | nil => simp [polyMulQ, polyEvalR]
  | cons a as ih =>
    simp only [polyMulQ, polyEvalR_add, polyEvalR_scale, polyEvalR, ih]
    ring

lemma polyEvalR_pow (p : List ℚ) (k : ℕ) (y : ℝ) :
    polyEvalR (polyPowQ p k) y = (polyEvalR p y) ^ k := by
  induction k with
  | zero => simp [polyPowQ, polyEvalR]
  | succ k ih => simp [polyPowQ, polyEvalR_mul, ih, pow_succ']

lemma polyEvalR_trim (p : List ℚ) (y : ℝ) :
    polyEvalR (polyTrimQ p) y = polyEvalR p y := by
  have hrev : ∀ l : List ℚ, polyEvalR (l.dropWhile (· == 0)).reverse y = polyEvalR l.reverse y := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, ih]
        have hzero : ∀ xs : List ℚ, polyEvalR (xs ++ [0]) y = polyEvalR xs y := fun xs => by
          induction xs with
          | nil => simp [polyEvalR]
          | cons b bs ihb => simp [polyEvalR, ihb]
        rw [List.reverse_cons, hzero]
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne]
  simpa [polyTrimQ] using hrev p.reverse

/-- Convert Bernstein coefficients `β` on `[yCut, 1]` into power-basis polynomial `List ℚ`. -/
def bernsteinToPolyQ (β : List ℚ) (yCut : ℚ) : List ℚ :=
  let D := β.length - 1
  let d := 1 - yCut
  let uPoly : List ℚ := [-yCut * d.inv, d.inv]
  let vPoly : List ℚ := [d.inv, -d.inv]
  (List.range β.length).foldl (fun acc k =>
    let bk := β.getD k 0 * mkRat (Int.ofNat (Nat.choose D k)) 1
    polyAddQ acc (polyScaleQ bk (polyMulQ (polyPowQ uPoly k) (polyPowQ vPoly (D - k))))) []

/-- Evaluate Bernstein polynomial directly on `y : ℝ`. -/
noncomputable def bernsteinEvalR (β : List ℚ) (yCut : ℚ) (y : ℝ) : ℝ :=
  let D := β.length - 1
  let u := (y - (yCut : ℝ)) / (1 - (yCut : ℝ))
  let v := (1 - y) / (1 - (yCut : ℝ))
  ∑ k ∈ Finset.range β.length, (β.getD k 0 : ℝ) * (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k)

private lemma foldl_polyAddQ_eval (f : ℕ → List ℚ) (y : ℝ) :
    ∀ (N : ℕ) (init : List ℚ),
      polyEvalR ((List.range N).foldl (fun acc k => polyAddQ acc (f k)) init) y =
        polyEvalR init y + ∑ k ∈ Finset.range N, polyEvalR (f k) y := by
  intro N
  induction N with
  | zero => intro init; simp
  | succ N ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyEvalR_add, ih,
      Finset.sum_range_succ, add_assoc]

lemma polyEvalR_bernsteinToPolyQ (β : List ℚ) (yCut : ℚ) (y : ℝ) :
    polyEvalR (bernsteinToPolyQ β yCut) y = bernsteinEvalR β yCut y := by
  unfold bernsteinToPolyQ bernsteinEvalR
  set D := β.length - 1
  set d := 1 - yCut
  set uPoly : List ℚ := [-yCut * d.inv, d.inv]
  set vPoly : List ℚ := [d.inv, -d.inv]
  have hd_cast : (d : ℝ) = 1 - (yCut : ℝ) := by simp [d]
  have hdinv : ((d.inv : ℚ) : ℝ) = (1 - (yCut : ℝ))⁻¹ := by
    rw [show d.inv = d⁻¹ from rfl, Rat.cast_inv, hd_cast]
  have hu : polyEvalR uPoly y = (y - (yCut : ℝ)) / (1 - (yCut : ℝ)) := by
    simp only [uPoly, polyEvalR, Rat.cast_mul, Rat.cast_neg, hdinv]
    rw [mul_zero, add_zero]; ring
  have hv : polyEvalR vPoly y = (1 - y) / (1 - (yCut : ℝ)) := by
    simp only [vPoly, polyEvalR, Rat.cast_neg, hdinv]
    rw [mul_zero, add_zero]; ring
  rw [foldl_polyAddQ_eval (fun k => polyScaleQ (β.getD k 0 * mkRat (Int.ofNat (Nat.choose D k)) 1)
    (polyMulQ (polyPowQ uPoly k) (polyPowQ vPoly (D - k)))) y β.length []]
  simp only [polyEvalR, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polyEvalR_scale, polyEvalR_mul, polyEvalR_pow, polyEvalR_pow, hu, hv]
  have hmk : ((mkRat (Int.ofNat (Nat.choose D k)) 1 : ℚ) : ℝ) = (Nat.choose D k : ℝ) := by
    simp [Rat.mkRat_eq_div]
  push_cast
  rw [hmk]
  ring

lemma bernsteinEvalR_ge_one {β : List ℚ} {yCut : ℚ} (hβ_ne : 0 < β.length)
    (hβ_ge1 : ∀ c ∈ β, 1 ≤ c) (hyCut : yCut < 1) {y : ℝ} (hy_lo : (yCut : ℝ) ≤ y) (hy_hi : y ≤ 1) :
    1 ≤ bernsteinEvalR β yCut y := by
  unfold bernsteinEvalR
  set D := β.length - 1
  have hden : (0 : ℝ) < 1 - (yCut : ℝ) := by
    have : (yCut : ℝ) < 1 := by exact_mod_cast hyCut
    linarith
  set u := (y - (yCut : ℝ)) / (1 - (yCut : ℝ))
  set v := (1 - y) / (1 - (yCut : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hden)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (le_of_lt hden)
  have huv : u + v = 1 := by dsimp only [u, v]; field_simp [ne_of_gt hden]; ring
  have hterm : ∀ k ∈ Finset.range β.length,
      (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k) ≤
        (β.getD k 0 : ℝ) * (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k) := fun k hk => by
    have hk_lt : k < β.length := Finset.mem_range.mp hk
    have hget : β.getD k 0 = β[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    have hb1 : (1 : ℝ) ≤ (β.getD k 0 : ℝ) := by
      rw [hget]; exact_mod_cast hβ_ge1 β[k] (List.getElem_mem hk_lt)
    have hnn : 0 ≤ (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k) := by positivity
    nlinarith
  have hsum_le := Finset.sum_le_sum hterm
  have hlen : β.length = D + 1 := by omega
  have hbinom : ∑ k ∈ Finset.range (D + 1), (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k) = (u + v) ^ D := by
    rw [Commute.add_pow (Commute.all u v) D]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range β.length, (Nat.choose D k : ℝ) * u ^ k * v ^ (D - k) := by
    rw [hlen, hbinom, huv, one_pow]
  exact le_trans h1 hsum_le

/-- Chebyshev polynomial `T_m(y)` in power basis (`T_0 = 1, T_1 = y, T_{m+2} = 2 y T_{m+1} - T_m`). -/
def chebPolyQ : ℕ → List ℚ
  | 0 => [1]
  | 1 => [0, 1]
  | m + 2 => polyAddQ (0 :: polyScaleQ 2 (chebPolyQ (m + 1))) (polyScaleQ (-1) (chebPolyQ m))

lemma polyEvalR_chebPolyQ : ∀ m : ℕ, ∀ θ : ℝ,
    polyEvalR (chebPolyQ m) (Real.cos θ) = Real.cos ((m : ℝ) * θ)
  | 0, θ => by simp [chebPolyQ, polyEvalR]
  | 1, θ => by simp [chebPolyQ, polyEvalR]
  | m + 2, θ => by
    have ih1 := polyEvalR_chebPolyQ (m + 1) θ
    have ih0 := polyEvalR_chebPolyQ m θ
    simp only [chebPolyQ, polyEvalR_add, polyEvalR, polyEvalR_scale, ih1, ih0, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat]
    have hcos : Real.cos (((m + 2 : ℕ) : ℝ) * θ) + Real.cos ((m : ℝ) * θ) =
        2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      have hadd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
      have h1 : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((m + 1 : ℕ) : ℝ) * θ - θ = (m : ℝ) * θ := by push_cast; ring
      rw [h1] at hadd
      rw [h2] at hsub
      linarith
    push_cast at hcos ⊢
    linarith

/-- Convert cosine polynomial `∑ b_m cos(m θ)` into a `List ℚ` polynomial in `cos θ`. -/
def cosSumToPolyQ (bCos : List ℚ) : List ℚ :=
  (List.range bCos.length).foldl (fun acc m =>
    polyAddQ acc (polyScaleQ (bCos.getD m 0) (chebPolyQ m))) []

lemma polyEvalR_cosSumToPolyQ (bCos : List ℚ) (θ : ℝ) :
    polyEvalR (cosSumToPolyQ bCos) (Real.cos θ) =
      ∑ m ∈ Finset.range bCos.length, (bCos.getD m 0 : ℝ) * Real.cos ((m : ℝ) * θ) := by
  unfold cosSumToPolyQ
  have hfold : ∀ (N : ℕ) (init : List ℚ),
      polyEvalR ((List.range N).foldl (fun acc m =>
        polyAddQ acc (polyScaleQ (bCos.getD m 0) (chebPolyQ m))) init) (Real.cos θ) =
      polyEvalR init (Real.cos θ) +
        ∑ m ∈ Finset.range N, (bCos.getD m 0 : ℝ) * Real.cos ((m : ℝ) * θ) := by
    intro N
    induction N with
    | zero => intro init; simp
    | succ N ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyEvalR_add,
        polyEvalR_scale, polyEvalR_chebPolyQ, ih, Finset.sum_range_succ]
      ring
  have h0 := hfold bCos.length []
  simpa [polyEvalR] using h0

/-- Check `aInv * H[:, pivots] = I_r`. -/
def checkPivotInvQ {r n : ℕ} (H : Fin r → Fin n → ℤ) (pivots : List ℕ) (aInv : List (List ℚ)) : Bool :=
  (pivots.length == r) &&
  (pivots.all (· < n)) &&
  (aInv.length == r) &&
  (aInv.all (·.length == r)) &&
  ((List.finRange r).all fun i =>
    (List.finRange r).all fun j =>
      let entry := (List.finRange r).foldl (fun acc k =>
        let a_ik := (aInv.getD i.1 []).getD k.1 0
        let p_j := pivots.getD j.1 0
        let h_kj : ℚ := if hj : p_j < n then (H k ⟨p_j, hj⟩ : ℚ) else 0
        acc + a_ik * h_kj) 0
      entry == if i == j then 1 else 0)

/-- Decide `vecQ z ∈ span_ℚ H` using verified pivot inverse `(pivots, aInv)`:
computes `c_k = ∑_j z_{pivots[j]} * aInv[j, k]` and checks `z == ∑_k c_k H_k`. -/
def inSpanPivotQ {r n : ℕ} (H : Fin r → Fin n → ℤ) (pivots : List ℕ) (aInv : List (List ℚ))
    (z : List ℤ) : Bool :=
  (z.length == n) &&
  ((List.finRange n).all fun t =>
    let lhs : ℚ := (z.getD t.1 0 : ℚ)
    let rhs : ℚ := (List.finRange r).foldl (fun acc k =>
      let c_k : ℚ := (List.finRange r).foldl (fun s j =>
        let p_j := pivots.getD j.1 0
        s + (z.getD p_j 0 : ℚ) * (aInv.getD j.1 []).getD k.1 0) 0
      acc + c_k * (H k t : ℚ)) 0
    lhs == rhs)

private lemma foldl_finRange_sum {r : ℕ} (f : Fin r → ℚ) (init : ℚ) :
    (List.finRange r).foldl (fun acc k => acc + f k) init = init + ∑ k : Fin r, f k := by
  have h1 : ∀ (l : List (Fin r)) (s : ℚ), l.foldl (fun acc k => acc + f k) s = s + (l.map f).sum := by
    intro l; induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  have hmap : (List.finRange r).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [h1, hmap, List.sum_ofFn]

lemma inSpanPivotQ_iff {r n : ℕ} (H : Fin r → Fin n → ℤ) (pivots : List ℕ) (aInv : List (List ℚ))
    (hpiv : checkPivotInvQ H pivots aInv = true) (z : Fin n → ℤ) :
    inSpanPivotQ H pivots aInv (List.ofFn z) = true ↔
      vecQ z ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (H k)) := by
  unfold checkPivotInvQ at hpiv
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    decide_eq_true_eq] at hpiv
  rcases hpiv with ⟨⟨⟨⟨hp_len, hp_lt⟩, ha_len⟩, ha_row⟩, hinv⟩
  let piv : Fin r → Fin n := fun j =>
    ⟨pivots.getD j.1 0, by
      have hm := hp_lt (pivots.getD j.1 0)
      have hget : pivots.getD j.1 0 = pivots[j.1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show j.1 < pivots.length by omega]
      rw [hget] at hm ⊢
      exact hm (List.getElem_mem _)⟩
  let A : Fin r → Fin r → ℚ := fun i k => (aInv.getD i.1 []).getD k.1 0
  have hinv_mat : ∀ i j : Fin r, ∑ k : Fin r, A i k * (H k (piv j) : ℚ) = if i = j then 1 else 0 := by
    intro i j
    have hij := hinv i j
    have hpj : pivots.getD j.1 0 < n := (piv j).2
    have hfold : (List.finRange r).foldl (fun acc k =>
        let a_ik := (aInv.getD i.1 []).getD k.1 0
        let p_j := pivots.getD j.1 0
        let h_kj : ℚ := if hj : p_j < n then (H k ⟨p_j, hj⟩ : ℚ) else 0
        acc + a_ik * h_kj) 0 =
        ∑ k : Fin r, A i k * (H k (piv j) : ℚ) := by
      have heq : (fun acc (k : Fin r) =>
          acc + (aInv.getD i.1 []).getD k.1 0 *
            (if hj : pivots.getD j.1 0 < n then (H k ⟨pivots.getD j.1 0, hj⟩ : ℚ) else 0)) =
          fun acc (k : Fin r) => acc + A i k * (H k (piv j) : ℚ) := by
        funext acc k; simp only [A, piv, hpj, ↓reduceDIte]
      rw [heq, foldl_finRange_sum, zero_add]
    rw [hfold] at hij
    simpa [beq_iff_eq] using hij
  let cOf : Fin r → ℚ := fun k => ∑ j : Fin r, (z (piv j) : ℚ) * A j k
  have hin_eq : inSpanPivotQ H pivots aInv (List.ofFn z) = true ↔
      (∀ t : Fin n, (z t : ℚ) = ∑ k : Fin r, cOf k * (H k t : ℚ)) := by
    unfold inSpanPivotQ
    simp only [Bool.and_eq_true, List.length_ofFn, beq_iff_eq, List.all_eq_true, List.mem_finRange,
      true_implies, true_and]
    refine forall_congr' fun t => ?_
    have hz_get : ∀ m : Fin n, (List.ofFn z).getD m.1 0 = z m := fun m => by
      simp [List.getD_eq_getElem?_getD, m.2]
    have hfold_c : ∀ k : Fin r,
        (List.finRange r).foldl (fun s j =>
          s + ((List.ofFn z).getD (pivots.getD j.1 0) 0 : ℚ) * (aInv.getD j.1 []).getD k.1 0) 0 =
        cOf k := fun k => by
      have heq : (fun s (j : Fin r) =>
          s + ((List.ofFn z).getD (pivots.getD j.1 0) 0 : ℚ) * (aInv.getD j.1 []).getD k.1 0) =
          fun s (j : Fin r) => s + (z (piv j) : ℚ) * A j k := by
        funext s j
        have h1 : (List.ofFn z).getD (pivots.getD j.1 0) 0 = z (piv j) := hz_get (piv j)
        rw [h1]
      rw [heq, foldl_finRange_sum, zero_add]
    have hfold_r : (List.finRange r).foldl (fun acc k =>
        acc + ((List.finRange r).foldl (fun s j =>
          s + ((List.ofFn z).getD (pivots.getD j.1 0) 0 : ℚ) * (aInv.getD j.1 []).getD k.1 0) 0) *
          (H k t : ℚ)) 0 = ∑ k : Fin r, cOf k * (H k t : ℚ) := by
      have heq : (fun acc (k : Fin r) =>
          acc + ((List.finRange r).foldl (fun s j =>
            s + ((List.ofFn z).getD (pivots.getD j.1 0) 0 : ℚ) * (aInv.getD j.1 []).getD k.1 0) 0) *
            (H k t : ℚ)) = fun acc (k : Fin r) => acc + cOf k * (H k t : ℚ) := by
        funext acc k; rw [hfold_c k]
      rw [heq, foldl_finRange_sum, zero_add]
    rw [hz_get t, hfold_r]
  rw [hin_eq, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro h
    refine ⟨cOf, funext fun t => ?_⟩
    simpa [vecQ, Finset.sum_apply] using (h t).symm
  · rintro ⟨d, hd⟩ t
    have hdk : ∀ k : Fin r, d k = cOf k := fun k => by
      have hp_eq : ∀ j : Fin r, (z (piv j) : ℚ) = ∑ m : Fin r, d m * (H m (piv j) : ℚ) := fun j => by
        have := congrFun hd (piv j)
        simpa [vecQ, Finset.sum_apply] using this.symm
      dsimp only [cOf]; symm
      simp_rw [hp_eq]
      calc ∑ j : Fin r, (∑ m : Fin r, d m * (H m (piv j) : ℚ)) * A j k
          = ∑ j : Fin r, ∑ m : Fin r, d m * (A j k * (H m (piv j) : ℚ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin r, d m * ∑ j : Fin r, A j k * (H m (piv j) : ℚ) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        _ = d k := by
              let M_A : Matrix (Fin r) (Fin r) ℚ := Matrix.of A
              let M_H : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun m j => (H m (piv j) : ℚ)
              have hmul1 : M_A * M_H = 1 := by
                ext i j; simpa [M_A, M_H, Matrix.mul_apply, Matrix.one_apply] using hinv_mat i j
              have hmul2 : M_H * M_A = 1 := mul_eq_one_comm.mp hmul1
              have hrow : ∀ m : Fin r, ∑ j : Fin r, A j k * (H m (piv j) : ℚ) = if m = k then 1 else 0 := fun m => by
                have := congrFun (congrFun hmul2 m) k
                simpa [M_A, M_H, Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
              simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht := congrFun hd t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at ht
    rw [← ht]
    exact Finset.sum_congr rfl fun k _ => by rw [hdk k]

/-- Add two integer vectors componentwise. -/
def vecAddZ (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- Subtract two integer vectors componentwise. -/
def vecSubZ (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b

/-- Unit basis vector `d * e_j` of length `n`. -/
def basisVecZ (n j : ℕ) (d : ℤ) : List ℤ :=
  (List.range n).map fun t => if t == j then d else 0

/-- Expand `(∑ c_a cos(a·θ))^2` into `(coeff, freqVec)` pairs using `2 cos A cos B = cos(A+B) + cos(A-B)`. -/
def squareCosTerms (terms : List (List ℤ × ℚ)) : List (List ℤ × ℚ) :=
  terms.flatMap fun (a, ca) =>
    terms.flatMap fun (b, cb) =>
      let w := (ca * cb) * mkRat 1 2
      [(vecAddZ a b, w), (vecSubZ a b, w)]

/-- Multiply `cosSum` by `1 - ∑_{j < n} ∑_{m < |bCos|} bCos[m] cos(m v_j t)` and sum coeffs of kernel freqs. -/
def evalThmKAvg {r n : ℕ} (H : Fin r → Fin n → ℤ) (cert : ThmKCert) : ℚ :=
  let sqTerms := squareCosTerms cert.wTerms
  let prodTerms : List (List ℤ × ℚ) :=
    sqTerms.flatMap fun (z, cz) =>
      let selfTerm := [(z, cz)]
      let bumpTerms :=
        (List.range n).flatMap fun j =>
          (List.range cert.bCos.length).flatMap fun m =>
            let bm := cert.bCos.getD m 0
            let ej := basisVecZ n j (m : ℤ)
            let w := -(cz * bm) * mkRat 1 2
            [(vecAddZ z ej, w), (vecSubZ z ej, w)]
      selfTerm ++ bumpTerms
  prodTerms.foldl (fun acc (z, cz) =>
    acc + if inSpanPivotQ H cert.pivots cert.aInv z then cz else 0) 0

/-- Complete pure-kernel verifier for Theorem K certificates. -/
def checkThmKCert (n r : ℕ) (H : Fin r → Fin n → ℤ) (cert : ThmKCert) : Bool :=
  decide (2 ≤ n) &&
  decide (0 < cert.beta.length) &&
  (cert.beta.all fun c => decide (1 ≤ c)) &&
  decide (cert.yCut < 1) &&
  decide (0 < cert.xHi) &&
  decide (cert.xHi ≤ mkRat 3141592 1000000) &&
  decide (2 * mkRat 3141593 1000000 ≤ cert.xHi * (mkRat (Int.ofNat n) 1 + 1)) &&
  decide (cert.yCut ≤ 1 - cert.xHi ^ 2 * mkRat 1 2 + cert.xHi ^ 4 * mkRat 1 24 - cert.xHi ^ 6 * mkRat 1 720) &&
  (let qPoly := bernsteinToPolyQ cert.beta cert.yCut
   polyTrimQ (polyMulQ qPoly qPoly) == polyTrimQ (cosSumToPolyQ cert.bCos)) &&
  checkPivotInvQ H cert.pivots cert.aInv &&
  (cert.wTerms.all fun (z, _) => z.length == n) &&
  decide (0 < evalThmKAvg H cert)

/-- Kernel-lattice hypothesis on `v`: every `H k` is orthogonal to `v`, and every integer
orthogonal vector `z` lies in `span_ℚ H`. -/
def HasKernelLattice {r n : ℕ} (H : Fin r → Fin n → ℤ) (v : Fin n → ℕ) : Prop :=
  (∀ k : Fin r, ∑ i : Fin n, H k i * (v i : ℤ) = 0) ∧
  (∀ z : Fin n → ℤ, ∑ i : Fin n, z i * (v i : ℤ) = 0 →
    vecQ z ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (H k)))

private lemma sum_exp_grid_rc {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
      if m = 0 then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) = ζ ^ (k : ℕ) := fun k => by
    dsimp only [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hm0 : m = 0
  · subst hm0
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hm0, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
          Complex.I_ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmulZ : m = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hdiv
      have hdvd : N ∣ m.natAbs := ⟨q.natAbs, by rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
      exact not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd) hm
    rw [geom_sum_eq hζ_ne]
    have hpow : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN_ne]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hpow, sub_self, zero_div]

private lemma sum_cos_grid_rc {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    (∑ k : Fin N, Real.cos (2 * Real.pi * (m : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ))) =
      if m = 0 then (N : ℝ) else 0 := by
  have hre := congrArg Complex.re (sum_exp_grid_rc hN m hm)
  have hsum : (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))).re =
      ∑ k : Fin N, Real.cos (2 * Real.pi * (m : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
        ((2 * Real.pi * (m : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hsum] at hre
  rw [hre]
  split_ifs <;> simp

private lemma list_foldl_add_map {α : Type} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private lemma list_sum_flatMap_rat {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_flatMap_real {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private def freqOfList {n : ℕ} (v : Fin n → ℕ) (z : List ℤ) : ℤ :=
  (List.finRange n).foldl (fun acc i => acc + z.getD i.1 0 * (v i : ℤ)) 0

private lemma list_sum_mul_rc (l : List ℝ) (c : ℝ) : l.sum * c = (l.map (· * c)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.map_cons, add_mul, ih]

private lemma mul_list_sum_rc (c : ℝ) (l : List ℝ) : c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private lemma freqOfList_ofFn {n : ℕ} (v : Fin n → ℕ) (z : Fin n → ℤ) :
    freqOfList v (List.ofFn z) = ∑ i : Fin n, z i * (v i : ℤ) := by
  unfold freqOfList
  have h1 : ∀ (l : List (Fin n)) (s : ℤ),
      l.foldl (fun acc i => acc + (List.ofFn z).getD i.1 0 * (v i : ℤ)) s =
        s + (l.map fun i => z i * (v i : ℤ)).sum := by
    intro l; induction l with
    | nil => intro s; simp
    | cons a as ih =>
      intro s
      have hg : (List.ofFn z).getD a.1 0 = z a := by simp [List.getD_eq_getElem?_getD, a.2]
      rw [List.foldl_cons, hg, ih, List.map_cons, List.sum_cons, add_assoc]
  have hmap : (List.finRange n).map (fun i => z i * (v i : ℤ)) = List.ofFn (fun i => z i * (v i : ℤ)) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [h1, zero_add, hmap, List.sum_ofFn]

private lemma freqOfList_add {n : ℕ} (v : Fin n → ℕ) {a b : List ℤ}
    (ha : a.length = n) (hb : b.length = n) :
    freqOfList v (vecAddZ a b) = freqOfList v a + freqOfList v b := by
  unfold freqOfList vecAddZ
  have hget : ∀ i : Fin n, (List.zipWith (· + ·) a b).getD i.1 0 = a.getD i.1 0 + b.getD i.1 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, show i.1 < a.length by omega,
      show i.1 < b.length by omega]
  have hgen : ∀ (l : List (Fin n)) (f g : Fin n → ℤ),
      l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
    intro l f g
    have hfold : ∀ (l' : List (Fin n)) (s : ℤ) (φ : Fin n → ℤ), l'.foldl (fun acc i => acc + φ i) s = s + (l'.map φ).sum := by
      intro l' s φ; induction l' generalizing s with
      | nil => simp
      | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
    rw [hfold, hfold, hfold, zero_add, zero_add, zero_add]
    clear hfold
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have heq : (fun acc (i : Fin n) => acc + (List.zipWith (· + ·) a b).getD i.1 0 * (v i : ℤ)) =
      fun acc (i : Fin n) => acc + (a.getD i.1 0 * (v i : ℤ) + b.getD i.1 0 * (v i : ℤ)) := by
    funext acc i; rw [hget i]; ring
  rw [heq]
  exact hgen (List.finRange n) (fun i => a.getD i.1 0 * (v i : ℤ)) (fun i => b.getD i.1 0 * (v i : ℤ))

private lemma freqOfList_sub {n : ℕ} (v : Fin n → ℕ) {a b : List ℤ}
    (ha : a.length = n) (hb : b.length = n) :
    freqOfList v (vecSubZ a b) = freqOfList v a - freqOfList v b := by
  unfold freqOfList vecSubZ
  have hget : ∀ i : Fin n, (List.zipWith (· - ·) a b).getD i.1 0 = a.getD i.1 0 - b.getD i.1 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, show i.1 < a.length by omega,
      show i.1 < b.length by omega]
  have hgen : ∀ (l : List (Fin n)) (f g : Fin n → ℤ),
      l.foldl (fun acc i => acc + (f i - g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 - l.foldl (fun acc i => acc + g i) 0 := by
    intro l f g
    have hfold : ∀ (l' : List (Fin n)) (s : ℤ) (φ : Fin n → ℤ), l'.foldl (fun acc i => acc + φ i) s = s + (l'.map φ).sum := by
      intro l' s φ; induction l' generalizing s with
      | nil => simp
      | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
    rw [hfold, hfold, hfold, zero_add, zero_add, zero_add]
    clear hfold
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have heq : (fun acc (i : Fin n) => acc + (List.zipWith (· - ·) a b).getD i.1 0 * (v i : ℤ)) =
      fun acc (i : Fin n) => acc + (a.getD i.1 0 * (v i : ℤ) - b.getD i.1 0 * (v i : ℤ)) := by
    funext acc i; rw [hget i]; ring
  rw [heq]
  exact hgen (List.finRange n) (fun i => a.getD i.1 0 * (v i : ℤ)) (fun i => b.getD i.1 0 * (v i : ℤ))

private lemma freqOfList_basis {n : ℕ} (v : Fin n → ℕ) (j : Fin n) (d : ℤ) :
    freqOfList v (basisVecZ n j.1 d) = d * (v j : ℤ) := by
  unfold freqOfList basisVecZ
  have heq : (fun acc (i : Fin n) =>
      acc + ((List.range n).map fun t => if t == j.1 then d else 0).getD i.1 0 * (v i : ℤ)) =
      fun acc (i : Fin n) => acc + (if i = j then d * (v i : ℤ) else 0) := by
    funext acc i
    have hget : ((List.range n).map fun t => if t == j.1 then d else 0).getD i.1 0 =
        if i = j then d else 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (i.1 = j.1) := fun h => hij (Fin.ext h)
        simp [hij, hne]
    rw [hget]
    by_cases hij : i = j <;> simp [hij]
  have h1 : ∀ (l : List (Fin n)) (f : Fin n → ℤ) (s : ℤ),
      l.foldl (fun acc i => acc + f i) s = s + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  have hmap : (List.finRange n).map (fun i => if i = j then d * (v i : ℤ) else 0) =
      List.ofFn (fun i => if i = j then d * (v i : ℤ) else 0) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  rw [heq, h1, zero_add, hmap, List.sum_ofFn, Finset.sum_ite_eq']
  simp

/-- **Theorem K Kernel-Torus Refutation Soundness (`not_isCounterexample_of_thmKCert`):**
If `checkThmKCert n r H cert = true`, `v : Fin n → ℕ` has positive entries and kernel lattice
`HasKernelLattice H v`, then `HasLR v` holds (equivalently, `v` cannot be a counterexample). -/
theorem not_isCounterexample_of_thmKCert {n r : ℕ} (H : Fin r → Fin n → ℤ) (cert : ThmKCert)
    {v : Fin n → ℕ} (_hv_pos : ∀ i, 0 < v i) (hker : HasKernelLattice H v)
    (hchk : checkThmKCert n r H cert = true) (hce : ¬ HasLR v) : False := by
  classical
  have hchk0 := hchk
  unfold checkThmKCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hβ_pos⟩, hβ_ge1⟩, hyCut1⟩, hxHi_pos⟩, hxHi_pi⟩, hpi_n⟩, hyCut_tay⟩, hpoly_eq⟩, hpiv_ok⟩, hw_len⟩, havg_pos⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 0 < n + 1)
  -- 1. Show `yCut ≤ cos(2π/(n+1))`:
  have h2pi_le : 2 * Real.pi / ((n : ℝ) + 1) ≤ (cert.xHi : ℝ) := by
    have hpi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
    have hq : ((2 * mkRat 3141593 1000000 : ℚ) : ℝ) ≤ ((cert.xHi * (mkRat (Int.ofNat n) 1 + 1) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hpi_n
    have hmk1 : ((mkRat 3141593 1000000 : ℚ) : ℝ) = (3141593 / 1000000 : ℝ) := by norm_num
    have hmk2 : ((mkRat (Int.ofNat n) 1 : ℚ) : ℝ) = (n : ℝ) := by
      simp [Rat.mkRat_eq_div]
    push_cast at hq
    rw [hmk1, hmk2] at hq
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hxHi_le_pi : (cert.xHi : ℝ) ≤ Real.pi := by
    have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hq : (cert.xHi : ℝ) ≤ ((mkRat 3141592 1000000 : ℚ) : ℝ) := Rat.cast_le.mpr hxHi_pi
    have hmk : ((mkRat 3141592 1000000 : ℚ) : ℝ) = (3141592 / 1000000 : ℝ) := by norm_num
    rw [hmk] at hq
    linarith
  have hcos_cut : (cert.yCut : ℝ) ≤ Real.cos (2 * Real.pi / ((n : ℝ) + 1)) := by
    have hx0 : 0 ≤ 2 * Real.pi / ((n : ℝ) + 1) := by positivity
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi hx0 hxHi_le_pi h2pi_le
    have hxHi_nn : (0 : ℝ) ≤ (cert.xHi : ℝ) := by
      have : ((0 : ℚ) : ℝ) ≤ (cert.xHi : ℝ) := Rat.cast_le.mpr (le_of_lt hxHi_pos)
      simpa using this
    have htay := taylor6_le_cos hxHi_nn
    have hq : (cert.yCut : ℝ) ≤
        ((1 - cert.xHi ^ 2 * mkRat 1 2 + cert.xHi ^ 4 * mkRat 1 24 - cert.xHi ^ 6 * mkRat 1 720 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hyCut_tay
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hm2 : ((mkRat 1 24 : ℚ) : ℝ) = 1 / 24 := by norm_num
    have hm3 : ((mkRat 1 720 : ℚ) : ℝ) = 1 / 720 := by norm_num
    push_cast at hq
    rw [hm1, hm2, hm3] at hq
    linarith
  -- 2. Define `B(x)` and `W(t)` and prove `W(t) * (1 - ∑ i, B(t * v i)) ≤ 0` for all `t : ℝ`:
  let B : ℝ → ℝ := fun x =>
    ∑ m ∈ Finset.range cert.bCos.length, (cert.bCos.getD m 0 : ℝ) * Real.cos ((m : ℝ) * (2 * Real.pi * x))
  have hB_eq : ∀ x : ℝ, B x = (bernsteinEvalR cert.beta cert.yCut (Real.cos (2 * Real.pi * x))) ^ 2 := fun x => by
    have hp := congrArg (fun p => polyEvalR p (Real.cos (2 * Real.pi * x))) hpoly_eq
    rw [polyEvalR_trim, polyEvalR_trim, polyEvalR_mul, polyEvalR_bernsteinToPolyQ, polyEvalR_cosSumToPolyQ] at hp
    simpa [B, sq] using hp.symm
  have hB_nn : ∀ x : ℝ, 0 ≤ B x := fun x => by rw [hB_eq x]; exact sq_nonneg _
  have hB_ge1 : ∀ x : ℝ, distToInt x < 1 / ((n : ℝ) + 1) → 1 ≤ B x := fun x hx => by
    rw [hB_eq x]
    have hcos_ge : (cert.yCut : ℝ) ≤ Real.cos (2 * Real.pi * x) := by
      have hdist : |x - (round x : ℝ)| < 1 / ((n : ℝ) + 1) := by
        simpa only [distToInt_eq_dist1, dist1] using hx
      have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x - (round x : ℝ)|) := by
        have h1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (round x : ℝ))) := by
          have hmul : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + ((round x : ℤ) : ℝ) * (2 * Real.pi) := by ring
          rw [hmul, Real.cos_add_int_mul_two_pi]
        rw [h1, ← Real.cos_abs (2 * Real.pi * (x - (round x : ℝ))), abs_mul, abs_of_pos (by positivity)]
      rw [hper]
      have harg_le : 2 * Real.pi * |x - (round x : ℝ)| ≤ 2 * Real.pi / ((n : ℝ) + 1) := by
        calc 2 * Real.pi * |x - (round x : ℝ)| ≤ 2 * Real.pi * (1 / ((n : ℝ) + 1)) := by
              exact mul_le_mul_of_nonneg_left (le_of_lt hdist) (by positivity)
          _ = 2 * Real.pi / ((n : ℝ) + 1) := by ring
      have h2pi_le_pi : 2 * Real.pi / ((n : ℝ) + 1) ≤ Real.pi := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
        rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2pi_le_pi harg_le
      linarith
    have hbern := bernsteinEvalR_ge_one hβ_pos (fun c hc => hβ_ge1 c hc) hyCut1 hcos_ge (Real.cos_le_one _)
    nlinarith
  let W0 : ℝ → ℝ := fun t =>
    (cert.wTerms.map fun (a, ca) => (ca : ℝ) * Real.cos (2 * Real.pi * (freqOfList v a : ℝ) * t)).sum
  have hpoint : ∀ t : ℝ, (W0 t) ^ 2 * (1 - ∑ i : Fin n, B (t * (v i : ℝ))) ≤ 0 := fun t => by
    have hex : ∃ i : Fin n, distToInt (t * (v i : ℝ)) < 1 / ((n : ℝ) + 1) := by
      by_contra hall; push Not at hall
      exact hce (hasLR_of_exists_real_time ⟨t, fun i => hall i⟩)
    obtain ⟨i0, hi0⟩ := hex
    have hsum_ge1 : 1 ≤ ∑ i : Fin n, B (t * (v i : ℝ)) := by
      calc (1 : ℝ) ≤ B (t * (v i0 : ℝ)) := hB_ge1 _ hi0
        _ ≤ ∑ i : Fin n, B (t * (v i : ℝ)) :=
            Finset.single_le_sum (fun i _ => hB_nn (t * (v i : ℝ))) (Finset.mem_univ i0)
    have hW2 : 0 ≤ (W0 t) ^ 2 := sq_nonneg _
    nlinarith
  -- 3. Choose grid size `N > max |freq|` across `prodTerms`:
  let sqTerms := squareCosTerms cert.wTerms
  let prodTerms : List (List ℤ × ℚ) :=
    sqTerms.flatMap fun (z, cz) =>
      let selfTerm := [(z, cz)]
      let bumpTerms :=
        (List.range n).flatMap fun j =>
          (List.range cert.bCos.length).flatMap fun m =>
            let bm := cert.bCos.getD m 0
            let ej := basisVecZ n j (m : ℤ)
            let w := -(cz * bm) * mkRat 1 2
            [(vecAddZ z ej, w), (vecSubZ z ej, w)]
      selfTerm ++ bumpTerms
  let N : ℕ := 1 + prodTerms.foldl (fun acc (z, _) => max acc (freqOfList v z).natAbs) 0
  have hN_pos : 0 < N := by omega
  have hN_bound : ∀ p ∈ prodTerms, (freqOfList v p.1).natAbs < N := by
    have hfold : ∀ (l : List (List ℤ × ℚ)) (init : ℕ),
        ∀ p ∈ l, (freqOfList v p.1).natAbs ≤ l.foldl (fun acc (z, _) => max acc (freqOfList v z).natAbs) init := by
      intro l
      induction l with
      | nil => intro init p hp; simp at hp
      | cons a as ih =>
        intro init p hp
        have hmono : ∀ (l' : List (List ℤ × ℚ)) (x y : ℕ), x ≤ y →
            l'.foldl (fun acc (z, _) => max acc (freqOfList v z).natAbs) x ≤
            l'.foldl (fun acc (z, _) => max acc (freqOfList v z).natAbs) y := by
          intro l'; induction l' with
          | nil => intro x y hxy; exact hxy
          | cons b bs ihb => intro x y hxy; exact ihb _ _ (max_le_max hxy le_rfl)
        have hinit : ∀ (l' : List (List ℤ × ℚ)) (x : ℕ),
            x ≤ l'.foldl (fun acc (z, _) => max acc (freqOfList v z).natAbs) x := by
          intro l'; induction l' with
          | nil => intro x; exact le_rfl
          | cons b bs ihb => intro x; exact le_trans (le_max_left _ _) (ihb _)
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_trans (le_max_right _ _) (hinit as _)
        · exact ih (max init (freqOfList v a.1).natAbs) p hp'
    intro p hp
    have hle := hfold prodTerms 0 p hp
    omega
  -- 4. Expand `W0(t)^2 * (1 - ∑ B(t * v_i))` into `∑_{(z, c) ∈ prodTerms} c * cos(2π freq(z) t)`:
  have hW_len : ∀ a ∈ cert.wTerms, a.1.length = n := fun (a, _) ha => by
    exact hw_len (a, _) ha
  have hsq_len : ∀ p ∈ sqTerms, p.1.length = n := by
    intro p hp
    dsimp only [sqTerms, squareCosTerms] at hp
    rw [List.mem_flatMap] at hp; obtain ⟨⟨a, ca⟩, ha, hp⟩ := hp
    rw [List.mem_flatMap] at hp; obtain ⟨⟨b, cb⟩, hb, hp⟩ := hp
    have hal := hW_len (a, ca) ha
    have hbl := hW_len (b, cb) hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [vecAddZ, vecSubZ, hal, hbl]
  have hprod_len : ∀ p ∈ prodTerms, p.1.length = n := by
    intro p hp
    dsimp only [prodTerms] at hp
    rw [List.mem_flatMap] at hp; obtain ⟨⟨z, cz⟩, hz, hp⟩ := hp
    have hzl := hsq_len (z, cz) hz
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.mem_singleton] at hp; rcases hp with rfl; exact hzl
    · rw [List.mem_flatMap] at hp; obtain ⟨j, hj, hp⟩ := hp
      rw [List.mem_flatMap] at hp; obtain ⟨m, hm, hp⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hej : (basisVecZ n j (m : ℤ)).length = n := by simp [basisVecZ]
      rcases hp with rfl | rfl <;> simp [vecAddZ, vecSubZ, hzl, hej]
  have hexpand : ∀ t : ℝ,
      (W0 t) ^ 2 * (1 - ∑ i : Fin n, B (t * (v i : ℝ))) =
        (prodTerms.map fun (z, cz) => (cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t)).sum := by
    intro t
    have hcos_mul : ∀ A B_ang : ℝ, Real.cos A * Real.cos B_ang =
        (Real.cos (A + B_ang) + Real.cos (A - B_ang)) / 2 := fun A B_ang => by
      have h1 := Real.cos_add A B_ang
      have h2 := Real.cos_sub A B_ang
      linarith
    have hsq_eq : (W0 t) ^ 2 =
        (sqTerms.map fun (z, cz) => (cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t)).sum := by
      dsimp only [W0, sqTerms, squareCosTerms]
      rw [sq, list_sum_mul_rc, List.map_map, list_sum_flatMap_real]
      congr 1; apply List.map_congr_left
      rintro ⟨a, ca⟩ ha
      dsimp only [Function.comp_apply]
      rw [mul_list_sum_rc, List.map_map, list_sum_flatMap_real]
      congr 1; apply List.map_congr_left
      rintro ⟨b, cb⟩ hb
      have hal := hW_len (a, ca) ha
      have hbl := hW_len (b, cb) hb
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [freqOfList_add v hal hbl, freqOfList_sub v hal hbl]
      have ha1 : 2 * Real.pi * ((freqOfList v a + freqOfList v b : ℤ) : ℝ) * t =
          2 * Real.pi * (freqOfList v a : ℝ) * t + 2 * Real.pi * (freqOfList v b : ℝ) * t := by
        push_cast; ring
      have ha2 : 2 * Real.pi * ((freqOfList v a - freqOfList v b : ℤ) : ℝ) * t =
          2 * Real.pi * (freqOfList v a : ℝ) * t - 2 * Real.pi * (freqOfList v b : ℝ) * t := by
        push_cast; ring
      rw [ha1, ha2]
      push_cast
      have := hcos_mul (2 * Real.pi * (freqOfList v a : ℝ) * t) (2 * Real.pi * (freqOfList v b : ℝ) * t)
      calc (ca : ℝ) * Real.cos (2 * Real.pi * (freqOfList v a : ℝ) * t) *
            ((cb : ℝ) * Real.cos (2 * Real.pi * (freqOfList v b : ℝ) * t))
          = (ca : ℝ) * (cb : ℝ) * (Real.cos (2 * Real.pi * (freqOfList v a : ℝ) * t) *
              Real.cos (2 * Real.pi * (freqOfList v b : ℝ) * t)) := by ring
        _ = (ca : ℝ) * (cb : ℝ) * ((Real.cos _ + Real.cos _) / 2) := by rw [this]
        _ = (ca : ℝ) * (cb : ℝ) * ((mkRat 1 2 : ℚ) : ℝ) * Real.cos _ +
            (ca : ℝ) * (cb : ℝ) * ((mkRat 1 2 : ℚ) : ℝ) * Real.cos _ := by
          have hm : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
          rw [hm]; ring
    rw [hsq_eq]
    dsimp only [prodTerms]
    rw [list_sum_mul_rc, List.map_map, list_sum_flatMap_real]
    congr 1; apply List.map_congr_left
    rintro ⟨z, cz⟩ hz
    have hzl := hsq_len (z, cz) hz
    dsimp only [Function.comp_apply]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hBsum2 : ∑ i : Fin n, B (t * (v i : ℝ)) =
        ((List.range n).map fun j =>
          ((List.range cert.bCos.length).map fun m =>
            (cert.bCos.getD m 0 : ℝ) *
              Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)).sum).sum := by
      have hfin_range : (∑ i : Fin n, B (t * (v i : ℝ))) =
          ∑ j ∈ Finset.range n, if hj : j < n then B (t * (v ⟨j, hj⟩ : ℝ)) else 0 := by
        refine Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_range.mpr i.2)
          (fun a _ b _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp)
      have hsr : ∀ (N0 : ℕ) (g : ℕ → ℝ), (∑ i ∈ Finset.range N0, g i) = ((List.range N0).map g).sum := by
        intro N0 g; induction N0 with
        | zero => simp
        | succ N0 ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
      rw [hfin_range, hsr]; congr 1
      refine List.map_congr_left fun j hj => ?_
      have hj_lt : j < n := List.mem_range.mp hj
      simp only [hj_lt, ↓reduceDIte]
      dsimp only [B]; rw [hsr]
      refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
      rw [freqOfList_basis v ⟨j, hj_lt⟩ (m : ℤ)]
      congr 2; push_cast; ring
    have hneg_list : ∀ l : List ℝ, -l.sum = (l.map (- ·)).sum := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; ring
    have hsub_mul_list : ∀ (c : ℝ) (l : List ℝ), c - c * l.sum = c + (l.map fun y => -(c * y)).sum := fun c l => by
      rw [sub_eq_add_neg, mul_list_sum_rc, hneg_list, List.map_map]; rfl
    rw [hBsum2, mul_sub, mul_one, hsub_mul_list, list_sum_flatMap_real]
    congr 1; rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj_lt : j < n := List.mem_range.mp hj
    dsimp only [Function.comp_apply]
    have hneg_mul_eq : -((cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t) *
        ((List.range cert.bCos.length).map fun m =>
          (cert.bCos.getD m 0 : ℝ) *
            Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)).sum) =
        (-(cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t)) *
          ((List.range cert.bCos.length).map fun m =>
            (cert.bCos.getD m 0 : ℝ) *
              Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)).sum := by ring
    have h1_mul := mul_list_sum_rc (-(cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t))
      ((List.range cert.bCos.length).map fun m =>
        (cert.bCos.getD m 0 : ℝ) *
          Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t))
    rw [hneg_mul_eq, h1_mul, List.map_map, list_sum_flatMap_real]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    have hbm_len : (basisVecZ n j (m : ℤ)).length = n := by simp [basisVecZ]
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [freqOfList_add v hzl hbm_len, freqOfList_sub v hzl hbm_len]
    have ha1 : 2 * Real.pi * ((freqOfList v z + freqOfList v (basisVecZ n j (m : ℤ)) : ℤ) : ℝ) * t =
        2 * Real.pi * (freqOfList v z : ℝ) * t +
          2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t := by push_cast; ring
    have ha2 : 2 * Real.pi * ((freqOfList v z - freqOfList v (basisVecZ n j (m : ℤ)) : ℤ) : ℝ) * t =
        2 * Real.pi * (freqOfList v z : ℝ) * t -
          2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t := by push_cast; ring
    rw [ha1, ha2]; push_cast
    have hc := hcos_mul (2 * Real.pi * (freqOfList v z : ℝ) * t)
      (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)
    have h1 : (-(cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t)) *
        ((cert.bCos.getD m 0 : ℝ) * Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)) =
        -(cz : ℝ) * (cert.bCos.getD m 0 : ℝ) / 2 *
            Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t +
              2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t) +
          -(cz : ℝ) * (cert.bCos.getD m 0 : ℝ) / 2 *
            Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t -
              2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t) := by
      have hmul2 : Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t) *
          Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t) =
          (Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t +
              2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t) +
            Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t -
              2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)) / 2 := hc
      calc (-(cz : ℝ) * Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t)) *
            ((cert.bCos.getD m 0 : ℝ) * Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t))
          = -(cz : ℝ) * (cert.bCos.getD m 0 : ℝ) *
              (Real.cos (2 * Real.pi * (freqOfList v z : ℝ) * t) *
                Real.cos (2 * Real.pi * (freqOfList v (basisVecZ n j (m : ℤ)) : ℝ) * t)) := by ring
        _ = -(cz : ℝ) * (cert.bCos.getD m 0 : ℝ) * ((Real.cos _ + Real.cos _) / 2) := by rw [hmul2]
        _ = _ := by ring
    have hmk : -(cz : ℝ) * (cert.bCos.getD m 0 : ℝ) / 2 =
        -((cz : ℝ) * (cert.bCos.getD m 0 : ℝ)) * ((mkRat 1 2 : ℚ) : ℝ) := by
      have h1_mul2 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      rw [h1_mul2]; ring
    rw [hmk] at h1
    exact h1
  -- 5. Sum over `k : Fin N` at `t_k = (k : ℝ) / N` and match `evalThmKAvg`:
  have hsum_nonpos : ∑ k : Fin N,
      (W0 (((k : ℕ) : ℝ) / (N : ℝ))) ^ 2 *
        (1 - ∑ i : Fin n, B ((((k : ℕ) : ℝ) / (N : ℝ)) * (v i : ℝ))) ≤ 0 :=
    Finset.sum_nonpos fun k _ => hpoint _
  have hsum_eq : ∑ k : Fin N,
      (W0 (((k : ℕ) : ℝ) / (N : ℝ))) ^ 2 *
        (1 - ∑ i : Fin n, B ((((k : ℕ) : ℝ) / (N : ℝ)) * (v i : ℝ))) =
      (N : ℝ) * (evalThmKAvg H cert : ℝ) := by
    simp_rw [hexpand]
    have hswap : ∀ (l : List (List ℤ × ℚ)),
        (∑ k : Fin N, (l.map fun p => (p.2 : ℝ) * Real.cos (2 * Real.pi * (freqOfList v p.1 : ℝ) * (((k : ℕ) : ℝ) / (N : ℝ)))).sum) =
        (l.map fun p => (p.2 : ℝ) * ∑ k : Fin N, Real.cos (2 * Real.pi * (freqOfList v p.1 : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum]
        congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring_nf
    rw [hswap prodTerms]
    have hfreq_iff : ∀ z ∈ prodTerms,
        (freqOfList v z.1 = 0 ↔ inSpanPivotQ H cert.pivots cert.aInv z.1 = true) := by
      intro ⟨z, cz⟩ hz
      have hz_len : z.length = n := hprod_len (z, cz) hz
      let zF : Fin n → ℤ := fun i => z.getD i.1 0
      have hz_eq : List.ofFn zF = z := by
        refine List.ext_getElem (by simp [hz_len]) fun idx h1 h2 => ?_
        simp [zF, List.getD_eq_getElem?_getD, h2]
      have hfr : freqOfList v z = ∑ i : Fin n, zF i * (v i : ℤ) := by
        rw [← hz_eq, freqOfList_ofFn v zF]
      rw [hfr, ← hz_eq, inSpanPivotQ_iff H cert.pivots cert.aInv hpiv_ok zF]
      constructor
      · exact hker.2 zF
      · intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hzQ : (∑ i : Fin n, (zF i : ℚ) * (v i : ℚ)) = 0 := by
          have h1 : ∀ i : Fin n, (zF i : ℚ) = ∑ k : Fin r, c k * (H k i : ℚ) := fun i => by
            simpa [vecQ, Finset.sum_apply] using (congrFun hc i).symm
          simp_rw [h1]
          calc ∑ i : Fin n, (∑ k : Fin r, c k * (H k i : ℚ)) * (v i : ℚ)
              = ∑ i : Fin n, ∑ k : Fin r, c k * ((H k i : ℚ) * (v i : ℚ)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k : Fin r, c k * ∑ i : Fin n, (H k i : ℚ) * (v i : ℚ) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
            _ = 0 := Finset.sum_eq_zero fun k _ => by
                  have hk : ((∑ i : Fin n, H k i * (v i : ℤ) : ℤ) : ℚ) = 0 := by rw [hker.1 k]; norm_num
                  push_cast at hk; rw [hk, mul_zero]
        exact_mod_cast hzQ
    have hterms : (prodTerms.map fun p =>
          (p.2 : ℝ) * ∑ k : Fin N, Real.cos (2 * Real.pi * (freqOfList v p.1 : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ))).sum =
        (N : ℝ) * (evalThmKAvg H cert : ℝ) := by
      unfold evalThmKAvg
      dsimp only
      rw [list_foldl_add_map, zero_add]
      have hcast_sum : ∀ l : List ℚ, ((l.sum : ℚ) : ℝ) = (l.map fun q : ℚ => (q : ℝ)).sum := fun l => by
        induction l <;> simp [*]
      rw [hcast_sum, List.map_map, mul_list_sum_rc, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [sum_cos_grid_rc hN_pos _ (hN_bound p hp)]
      dsimp only [Function.comp_apply]
      by_cases hfr : freqOfList v p.1 = 0
      · have hpiv_t : inSpanPivotQ H cert.pivots cert.aInv p.1 = true := (hfreq_iff p hp).mp hfr
        simp [hfr, hpiv_t, mul_comm]
      · have hpiv_f : inSpanPivotQ H cert.pivots cert.aInv p.1 = false :=
          Bool.eq_false_iff.mpr fun h => hfr ((hfreq_iff p hp).mpr h)
        simp [hfr, hpiv_f]
    exact hterms
  rw [hsum_eq] at hsum_nonpos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have havgR : (0 : ℝ) < (evalThmKAvg H cert : ℝ) := Rat.cast_pos.mpr havg_pos
  nlinarith

end TheoremK


/-! ## §3. Universal Support Deduplication & Profile-Level `SC`/`SCP` Caps (`n = 17..20`, `r = 4..11`) -/

section ProfileCaps

/-- Degree-6 `rieszDelta` lower bounds at `n = 19` (`10431/1000`) and `n = 20` (`12008/1000`). -/
theorem rieszDelta_nineteen_ge : (((10431 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 19 := by
  refine rieszDelta_ge_of_hi (n := 19)
    (x_hi := 6283186 / 20000000) (d_lo := 10431 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

theorem rieszDelta_twenty_ge : (((12008 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 20 := by
  refine rieszDelta_ge_of_hi (n := 20)
    (x_hi := 6283186 / 21000000) (d_lo := 12008 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

private lemma ternary_eq_zero_of_l1Weight_le_two_rc {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {z : Fin a → ℤ} (hz : z ∈ ternaryRels v) (hw : l1Weight z ≤ 2) : z = 0 := by
  have hbox := (mem_ternaryRels.mp hz).1
  have horth := (mem_ternaryRels.mp hz).2
  by_contra hne
  have hex : ∃ i, z i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hi1 : (z i).natAbs = 1 := by rcases hbox i with h | h | h <;> simp_all
  have hother : ∑ j ∈ Finset.univ.erase i, (z j).natAbs ≤ 1 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun j => (z j).natAbs) (Finset.mem_univ i)
    unfold l1Weight at hw; omega
  by_cases h0 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0
  · have hzj : ∀ j ≠ i, z j = 0 := fun j hj => by
      have hle := Finset.single_le_sum (f := fun k => (z k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum1 : ∑ j : Fin a, z j * (v j : ℤ) = z i * (v i : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz0 : ∑ j ∈ Finset.univ.erase i, z j * (v j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzj j (Finset.ne_of_mem_erase hj), zero_mul]
      rw [hz0, add_zero]
    rw [hsum1] at horth
    have hvi : (v i : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (ne_of_gt (hv_pos i))
    rcases mul_eq_zero.mp horth with hz_zero | hv_zero
    · exact hi hz_zero
    · exact hvi hv_zero
  · have h1 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 1 := by omega
    obtain ⟨j, hj, hzj_pos⟩ : ∃ j ∈ Finset.univ.erase i, 0 < (z j).natAbs := by
      by_contra hall; push Not at hall
      have : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0 :=
        Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (by have := hall k hk; omega)
      omega
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hj1 : (z j).natAbs = 1 := by rcases hbox j with h | h | h <;> simp_all
    have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, z k = 0 := fun k hk => by
      have hsum_j := Finset.add_sum_erase (Finset.univ.erase i) (fun m => (z m).natAbs) hj
      have hk_le := Finset.single_le_sum (f := fun m => (z m).natAbs) (fun _ _ => Nat.zero_le _) hk
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum2 : ∑ k : Fin a, z k * (v k : ℤ) = z i * (v i : ℤ) + z j * (v j : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
      have hz0 : ∑ k ∈ (Finset.univ.erase i).erase j, z k * (v k : ℤ) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hrest k hk, zero_mul]
      rw [hz0, add_zero]
    rw [hsum2] at horth
    have hvi := hv_pos i
    have hvj := hv_pos j
    rcases hbox i with hzi | hzi | hzi <;> rcases hbox j with hzj | hzj | hzj <;> simp_all
    · linarith [Int.natCast_pos.mpr (hv_pos i), Int.natCast_pos.mpr (hv_pos j)]
    · exact hji (hv_inj (by omega)).symm
    · exact hji (hv_inj (by omega)).symm
    · linarith [Int.natCast_pos.mpr (hv_pos i), Int.natCast_pos.mpr (hv_pos j)]

private lemma l1Weight_ge_three_rc {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {z : Fin a → ℤ} (hz : z ∈ ternaryRels v) (hne : z ≠ 0) : 3 ≤ l1Weight z := by
  by_contra hlt
  exact hne (ternary_eq_zero_of_l1Weight_le_two_rc hv_pos hv_inj hz (by omega))

private lemma ternaryRel_mod2_split_rc {a : ℕ} {v : Fin a → ℕ}
    {x y : Fin a → ℤ} (hx : x ∈ ternaryRels v) (hy : y ∈ ternaryRels v)
    (hsupp : supp x = supp y) (hne1 : x ≠ y) (hne2 : x ≠ -y) :
    let e1 : Fin a → ℤ := fun i => (x i - y i) / 2
    let e2 : Fin a → ℤ := fun i => (x i + y i) / 2
    e1 ∈ ternaryRels v ∧ e2 ∈ ternaryRels v ∧ e1 ≠ 0 ∧ e2 ≠ 0 ∧
    l1Weight e1 + l1Weight e2 = l1Weight x ∧
    Disjoint (supp e1) (supp e2) ∧ supp e1 ∪ supp e2 = supp x ∧
    (∀ i, x i = e1 i + e2 i) ∧ (∀ i, y i = e2 i - e1 i) := by
  intro e1 e2
  have hbox_x := (mem_ternaryRels.mp hx).1
  have hbox_y := (mem_ternaryRels.mp hy).1
  have horth_x := (mem_ternaryRels.mp hx).2
  have horth_y := (mem_ternaryRels.mp hy).2
  have hs_iff : ∀ i : Fin a, x i ≠ 0 ↔ y i ≠ 0 := fun i => by
    have := congrArg (fun S : Finset (Fin a) => i ∈ S) hsupp
    simpa [supp] using this
  have hpt : ∀ i : Fin a,
      (e1 i = -1 ∨ e1 i = 0 ∨ e1 i = 1) ∧
      (e2 i = -1 ∨ e2 i = 0 ∨ e2 i = 1) ∧
      ((e1 i).natAbs + (e2 i).natAbs = (x i).natAbs) ∧
      (x i = e1 i + e2 i) ∧ (y i = e2 i - e1 i) ∧
      ((e1 i ≠ 0 ∨ e2 i ≠ 0) ↔ x i ≠ 0) ∧ ¬ (e1 i ≠ 0 ∧ e2 i ≠ 0) := by
    intro i
    have hsi := hs_iff i
    rcases hbox_x i with hxi | hxi | hxi <;> rcases hbox_y i with hyi | hyi | hyi <;>
      simp [e1, e2, hxi, hyi] at hsi ⊢
  have he1_orth : ∑ i : Fin a, e1 i * (v i : ℤ) = 0 := by
    have h2 : 2 * ∑ i : Fin a, e1 i * (v i : ℤ) =
        (∑ i : Fin a, x i * (v i : ℤ)) - ∑ i : Fin a, y i * (v i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := (hpt i).2.2.2.1; have h2 := (hpt i).2.2.2.2.1; rw [h1, h2]; ring
    rw [horth_x, horth_y, sub_self] at h2; omega
  have he2_orth : ∑ i : Fin a, e2 i * (v i : ℤ) = 0 := by
    have h2 : 2 * ∑ i : Fin a, e2 i * (v i : ℤ) =
        (∑ i : Fin a, x i * (v i : ℤ)) + ∑ i : Fin a, y i * (v i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := (hpt i).2.2.2.1; have h2 := (hpt i).2.2.2.2.1; rw [h1, h2]; ring
    rw [horth_x, horth_y, add_zero] at h2; omega
  refine ⟨mem_ternaryRels.mpr ⟨fun i => (hpt i).1, he1_orth⟩,
    mem_ternaryRels.mpr ⟨fun i => (hpt i).2.1, he2_orth⟩, ?_, ?_, ?_, ?_, ?_,
    fun i => (hpt i).2.2.2.1, fun i => (hpt i).2.2.2.2.1⟩
  · intro h0; apply hne1; funext i
    have hi : e1 i = 0 := congrFun h0 i
    have h1 := (hpt i).2.2.2.1; have h2 := (hpt i).2.2.2.2.1; linarith
  · intro h0; apply hne2; funext i
    have hi : e2 i = 0 := congrFun h0 i
    have h1 := (hpt i).2.2.2.1; have h2 := (hpt i).2.2.2.2.1; simp only [Pi.neg_apply]; linarith
  · unfold l1Weight; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hpt i).2.2.1
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact (hpt i).2.2.2.2.2.2 ⟨hi1, hi2⟩
  · ext i; simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hpt i).2.2.2.2.2.1

/-- **Universal Support-Fiber Deduplication Lemma (`universal_support_dedup_riesz_le`):**
Let `O` and `E` be the odd and nonzero even ternary relations of `v : Fin a → ℕ` (`hv_pos`, `hv_inj`).
Choose a subset `K ⊆ O` with one `±`-pair `{x₀, -x₀}` per non-empty support fiber `S = supp(x)`.
If `∑ x ∈ K, (δ + l1Weight x) / 2^(l1Weight x) ≤ δ` (for `δ ≥ 0`), then
`∑ x ∈ O, (δ + l1Weight x) / 2^(l1Weight x) - ∑ x ∈ E, (δ + l1Weight x) / 2^(l1Weight x) ≤ δ`. -/
theorem universal_support_dedup_riesz_le {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    ∃ K : Finset (Fin a → ℤ), K ⊆ O ∧
      (∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → y = x ∨ y = -x) ∧
      ((∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤ δ) →
        (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ E, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ) := by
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
  have hternary_suppVec_scalar : ∀ a b : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
      ((a : ZMod 2) = (b : ZMod 2) ↔ (a ≠ 0 ↔ b ≠ 0)) := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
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
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → y = x ∨ y = -x := by
    intro x hx y hy hsv
    have hxO := hK_sub hx
    have hyO := hK_sub hy
    have hs : supp x = supp y := (hsupp_iff_suppVec (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
      (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1).mp hsv
    have hrx := (Finset.mem_filter.mp hx).2
    have hry := (Finset.mem_filter.mp hy).2
    rw [← hs] at hry
    rcases hrx with hx_eq | hx_eq <;> rcases hry with hy_eq | hy_eq
    · exact Or.inl (hy_eq.trans hx_eq.symm)
    · exact Or.inr (hy_eq.trans (congrArg Neg.neg hx_eq).symm)
    · exact Or.inr (by rw [hy_eq, ← neg_neg (rep (supp x)), ← hx_eq])
    · exact Or.inl (hy_eq.trans hx_eq.symm)
  refine ⟨K, hK_sub, hK_uniq, fun hK_le => ?_⟩
  let wR : ℕ → ℝ := fun w => (δ + (w : ℝ)) / (2 : ℝ) ^ w
  have hwR_nn : ∀ w, 0 ≤ wR w := fun w => by dsimp only [wR]; positivity
  -- Positive canonical representatives for `E`:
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
  have hE_sum : ∑ e ∈ E, wR (l1Weight e) = ∑ e ∈ Epos, 2 * wR (l1Weight e) := by
    let Eneg := Epos.image (- ·)
    have hdisj : Disjoint Epos Eneg := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz2
      rcases hE_split e (Finset.mem_filter.mp he).1 with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn hz1
      · exact absurd he hn
    have hE_eq : E = Epos ∪ Eneg := by
      ext z; simp only [Eneg, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hz
        rcases hE_split z hz with ⟨hp, _⟩ | ⟨hn, _⟩
        · exact Or.inl hp
        · exact Or.inr ⟨-z, hn, by simp⟩
      · rintro (hz | ⟨e, he, rfl⟩)
        · exact (Finset.mem_filter.mp hz).1
        · exact hE_neg e (Finset.mem_filter.mp he).1
    rw [hE_eq, Finset.sum_union hdisj]
    have hneg_sum : ∑ e ∈ Eneg, wR (l1Weight e) = ∑ e ∈ Epos, wR (l1Weight e) := by
      dsimp only [Eneg]
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
      exact Finset.sum_congr rfl fun e _ => by rw [hwt_neg e]
    rw [hneg_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- Express `2 * ∑ S ∈ K_supps, ... = ∑ x ∈ K, ...`:
  let K_supps : Finset (Finset (Fin a)) := K.image supp
  have hK_supps_eq : K_supps = supps := by
    ext S; simp only [K_supps, supps, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hK_sub hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxS : supp x ∈ supps := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨hro, hrs⟩ := hrep_spec hxS
      exact ⟨rep (supp x), Finset.mem_filter.mpr ⟨hro, Or.inl (congrArg rep hrs).symm⟩, hrs⟩
  have hK_sum_double : ∀ g : ℕ → ℝ, ∑ x ∈ K, g (l1Weight x) = ∑ S ∈ K_supps, 2 * g S.card := by
    intro g
    have hpart : K = K_supps.biUnion fun S => K.filter fun x => supp x = S := by
      ext x; simp only [K_supps, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx => ⟨supp x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint (K_supps : Set (Finset (Fin a))) fun S => K.filter fun x => supp x = S := by
      intro S1 _ S2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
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
  -- Bound `∑ y ∈ O \ K, wR (l1Weight y) ≤ ∑ e ∈ Epos, 2 * wR (l1Weight e)`:
  let Drop := O \ K
  have hO_split : ∑ x ∈ O, wR (l1Weight x) = (∑ x ∈ K, wR (l1Weight x)) + ∑ y ∈ Drop, wR (l1Weight y) := by
    have hdisj : Disjoint K Drop := disjoint_sdiff_self_right
    have hu : K ∪ Drop = O := Finset.union_sdiff_of_subset hK_sub
    rw [← Finset.sum_union hdisj, hu]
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
    have hne1 : x0 ≠ y := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inl h.symm⟩)
    have hne2 : x0 ≠ -y := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inr (neg_eq_iff_eq_neg.mp h.symm)⟩)
    obtain ⟨he1_r, he2_r, he1_ne, he2_ne, hwt_sum, hdisj12, hsupp_u, hx_eq, hy_eq⟩ :=
      ternaryRel_mod2_split_rc (Finset.mem_filter.mp hx0O).1 (Finset.mem_filter.mp hyO).1
        hx0_supp hne1 hne2
    have hwt_x0_odd := (Finset.mem_filter.mp hx0O).2
    have hwt_y_odd : Odd (l1Weight y) := (Finset.mem_filter.mp hyO).2
    have hwt_x0_eq_y : l1Weight x0 = l1Weight y := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr
            (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1),
          hx0_supp,
          supp_card_eq_l1Weight (mem_ternaryBox.mpr
            (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1)]
    rw [hwt_x0_eq_y] at hwt_sum
    have hpar_cases : (Even (l1Weight ((fun i => (x0 i - y i) / 2))) ∧
        Odd (l1Weight ((fun i => (x0 i + y i) / 2)))) ∨
        (Even (l1Weight ((fun i => (x0 i + y i) / 2))) ∧
        Odd (l1Weight ((fun i => (x0 i - y i) / 2)))) := by
      rcases Nat.even_or_odd (l1Weight fun i => (x0 i - y i) / 2) with h1 | h1 <;>
        rcases Nat.even_or_odd (l1Weight fun i => (x0 i + y i) / 2) with h2 | h2
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hwt_y_odd; omega
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hwt_y_odd; omega
    let mkTuple : ∀ (e0 o0 : Fin a → ℤ), e0 ∈ E → o0 ∈ O →
        l1Weight e0 + l1Weight o0 = l1Weight y →
        Disjoint (supp e0) (supp o0) → supp e0 ∪ supp o0 = supp y →
        (∀ i ∈ supp e0, e0 i = x0 i) → ((∀ i, y i = x0 i - 2 * e0 i) ∨ (∀ i, y i = 2 * e0 i - x0 i)) →
        ∃ (e : Fin a → ℤ) (S_odd : Finset (Fin a)) (b : Bool),
          e ∈ Epos ∧ S_odd ∈ K_supps ∧ l1Weight y = l1Weight e + S_odd.card ∧
          Disjoint (supp e) S_odd ∧ supp y = supp e ∪ S_odd ∧
          y = if b then x0 - 2 • (if matchSign e x0 then e else -e) else 2 • (if matchSign e x0 then e else -e) - x0 :=
      fun e0 o0 he0E ho0O hsum_eo hdisj_eo hsupp_eo he_sgn hy_form => by
      let eStar := if e0 ∈ Epos then e0 else -e0
      have heStar_pos : eStar ∈ Epos := by
        dsimp only [eStar]; split_ifs with h
        · exact h
        · rcases hE_split e0 he0E with ⟨hp, _⟩ | ⟨hn, _⟩
          · exact absurd hp h
          · exact hn
      have ho0_supp : supp o0 ∈ K_supps := hK_supps_eq ▸ Finset.mem_image.mpr ⟨o0, ho0O, rfl⟩
      have hwt_eStar : l1Weight eStar = l1Weight e0 := by dsimp only [eStar]; split_ifs <;> simp [hwt_neg]
      have hsupp_eStar : supp eStar = supp e0 := by dsimp only [eStar]; split_ifs <;> simp [hsupp_neg]
      have hcard_o : (supp o0).card = l1Weight o0 :=
        supp_card_eq_l1Weight (mem_ternaryBox.mpr
          (mem_ternaryRels.mp (Finset.mem_filter.mp ho0O).1).1)
      let b : Bool := decide (y = x0 - 2 • e0)
      refine ⟨eStar, supp o0, b, heStar_pos, ho0_supp, by omega, hsupp_eStar ▸ hdisj_eo,
        by rw [hsupp_eStar, hsupp_eo], ?_⟩
      have hne_e : (Finset.univ.filter fun i : Fin a => eStar i ≠ 0).Nonempty := by
        obtain ⟨i, _, hp⟩ := (Finset.mem_filter.mp heStar_pos).2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      let i0 := (Finset.univ.filter fun i : Fin a => eStar i ≠ 0).min' hne_e
      have hi0_supp : i0 ∈ supp eStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem _ hne_e)).2⟩
      have hi0_e0 : i0 ∈ supp e0 := hsupp_eStar ▸ hi0_supp
      have hx0_eq_e0 : e0 i0 = x0 i0 := he_sgn i0 hi0_e0
      have he0_ne0 : e0 i0 ≠ 0 := (Finset.mem_filter.mp hi0_e0).2
      have hms_iff : matchSign eStar x0 ↔ eStar i0 = x0 i0 := by
        dsimp only [matchSign]
        simp only [hne_e, ↓reduceDIte]
        rfl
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
      · have hyeq : y = x0 - 2 • e0 := funext fun i => by simpa [smul_eq_mul] using hsub i
        simp [b, hyeq]
      · have hyeq : y = 2 • e0 - x0 := funext fun i => by simpa [smul_eq_mul] using hneg i
        by_cases hb : y = x0 - 2 • e0
        · simp [b, hb]
        · have hb' : b = false := beq_false_of_ne hb
          simp [hb', hyeq]
    have hs_eq : ∀ i : Fin a, x0 i ≠ 0 ↔ y i ≠ 0 := fun i => by
      simpa [supp] using congrArg (i ∈ ·) hx0_supp
    rcases hpar_cases with ⟨he_ev, ho_od⟩ | ⟨he_ev, ho_od⟩
    · exact mkTuple _ _ (Finset.mem_filter.mpr ⟨he1_r, he1_ne, he_ev⟩)
        (Finset.mem_filter.mpr ⟨he2_r, ho_od⟩) hwt_sum hdisj12 (by rw [hsupp_u, hx0_supp])
        (fun i hi => by
          have hi0 : (x0 i - y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi).2
          have hsi := hs_eq i
          rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
            rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
            (rw [hx, hy'] at hsi hi0 ⊢
             first | exact absurd hsi (by decide) | exact absurd hi0 (by decide) | rfl))
        (Or.inl fun i => by have h1 := hx_eq i; have h2 := hy_eq i; linarith)
    · exact mkTuple _ _ (Finset.mem_filter.mpr ⟨he2_r, he2_ne, he_ev⟩)
        (Finset.mem_filter.mpr ⟨he1_r, ho_od⟩) (by omega) hdisj12.symm
        (by rw [Finset.union_comm, hsupp_u, hx0_supp])
        (fun i hi => by
          have hi0 : (x0 i + y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi).2
          have hsi := hs_eq i
          rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
            rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
            (rw [hx, hy'] at hsi hi0 ⊢
             first | exact absurd hsi (by decide) | exact absurd hi0 (by decide) | rfl))
        (Or.inr fun i => by have h1 := hx_eq i; have h2 := hy_eq i; linarith)
  choose eOf sOf bOf heOf_mem hsOf_mem hwtOf _ hsuppOf hrecOf using hdrop_split
  let fDrop : {y // y ∈ Drop} → (Fin a → ℤ) × Finset (Fin a) × Bool := fun y =>
    (eOf y.1 y.2, sOf y.1 y.2, bOf y.1 y.2)
  have hfDrop_mem : ∀ y : {y // y ∈ Drop}, fDrop y ∈ Epos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)) := fun y => by
    simp only [fDrop, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨heOf_mem y.1 y.2, hsOf_mem y.1 y.2, by cases bOf y.1 y.2 <;> simp⟩
  have hfDrop_inj : Function.Injective fDrop := by
    intro y1 y2 heq
    have he12 : eOf y1.1 y1.2 = eOf y2.1 y2.2 := congrArg Prod.fst heq
    have hs12 : sOf y1.1 y1.2 = sOf y2.1 y2.2 := congrArg (fun p => p.2.1) heq
    have hb12 : bOf y1.1 y1.2 = bOf y2.1 y2.2 := congrArg (fun p => p.2.2) heq
    have hsupp12 : supp y1.1 = supp y2.1 := by rw [hsuppOf y1.1 y1.2, hsuppOf y2.1 y2.2, he12, hs12]
    have hr1 := hrecOf y1.1 y1.2
    have hr2 := hrecOf y2.1 y2.2
    apply Subtype.ext
    rw [hr1, hr2, he12, hb12, hsupp12]
  -- Sum `wR (l1Weight y)` over `Drop` ≤ sum over `Epos ×ˢ K_supps ×ˢ {false, true}`:
  have hdrop_le : ∑ y ∈ Drop, wR (l1Weight y) ≤
      ∑ p ∈ Epos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)), wR (l1Weight p.1 + p.2.1.card) := by
    have h1 : ∑ y ∈ Drop, wR (l1Weight y) =
        ∑ y ∈ Drop.attach, wR (l1Weight (fDrop y).1 + (fDrop y).2.1.card) := by
      rw [← Finset.sum_attach Drop (fun y => wR (l1Weight y))]
      exact Finset.sum_congr rfl fun y _ => by rw [hwtOf y.1 y.2]
    rw [h1, ← Finset.sum_image (f := fun p => wR (l1Weight p.1 + p.2.1.card)) (g := fDrop) (s := Drop.attach)
      (fun y1 _ y2 _ h => hfDrop_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun y _ => hfDrop_mem y) (fun _ _ _ => hwR_nn _)
  have hprod_sum : ∑ p ∈ Epos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)),
      wR (l1Weight p.1 + p.2.1.card) =
      ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_pair (by decide : false ≠ true)]
    dsimp only [wR]; push_cast; rw [pow_add]; ring
  -- For every `e ∈ Epos`, show `∑ S ∈ K_supps, 2 * (δ + w(e) + S.card) / 2^S.card ≤ 2 * (δ + w(e))`:
  have hinner_le : ∀ e ∈ Epos,
      ∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card ≤
        2 * (δ + (l1Weight e : ℝ)) := by
    intro e _
    have hK_rew : (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) =
        ∑ x ∈ K, (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      have h1 := hK_sum_double (fun w => (δ + (l1Weight e : ℝ) + (w : ℝ)) / (2 : ℝ) ^ w)
      rw [h1]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hK_rew]
    have hK3 : ∀ x ∈ K, 3 ≤ l1Weight x := fun x hx => by
      have hxO := hK_sub hx
      have hne0 : x ≠ 0 := fun h0 => by
        have ho := (Finset.mem_filter.mp hxO).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      exact l1Weight_ge_three_rc hv_pos hv_inj (Finset.mem_filter.mp hxO).1 hne0
    have hterm_le : ∀ x ∈ K,
        (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤
          ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * ((δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
      intro x hx
      have hx3 : (3 : ℝ) ≤ (l1Weight x : ℝ) := by exact_mod_cast hK3 x hx
      have hwe : (0 : ℝ) ≤ (l1Weight e : ℝ) := Nat.cast_nonneg _
      have hden1 : (0 : ℝ) < (2 : ℝ) ^ l1Weight x := by positivity
      have hden2 : (0 : ℝ) < δ + 3 := by linarith
      rw [div_mul_div_comm, div_le_div_iff₀ hden1 (mul_pos hden2 hden1)]
      have hnum : (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) * (δ + 3) ≤
          (δ + (l1Weight x : ℝ)) * (δ + (l1Weight e : ℝ) + 3) := by
        nlinarith only [hδ0, hwe, hx3]
      nlinarith only [hnum, hden1]
    have hsum_ratio : ∑ x ∈ K, (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤
        ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) *
          ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    have hscale : ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) *
        ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤
        ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * δ :=
      mul_le_mul_of_nonneg_left hK_le (by positivity)
    have hquad : ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * δ ≤ 2 * (δ + (l1Weight e : ℝ)) := by
      have hden : (0 : ℝ) < δ + 3 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hwe : (0 : ℝ) ≤ (l1Weight e : ℝ) := Nat.cast_nonneg _
      nlinarith only [hδ0, hwe]
    linarith
  have hdrop_le_E : ∑ y ∈ Drop, wR (l1Weight y) ≤ ∑ e ∈ E, wR (l1Weight e) := by
    rw [hE_sum]
    calc ∑ y ∈ Drop, wR (l1Weight y)
        ≤ ∑ p ∈ Epos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)),
            wR (l1Weight p.1 + p.2.1.card) := hdrop_le
      _ = ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
            (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := hprod_sum
      _ ≤ ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) * (2 * (δ + (l1Weight e : ℝ))) :=
            Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hinner_le e he) (by positivity)
      _ = ∑ e ∈ Epos, 2 * wR (l1Weight e) :=
            Finset.sum_congr rfl fun e _ => by dsimp only [wR]; ring
  linarith

/-! ### Generalized `checkProfileSC` Verifier and Soundness -/

/-- Exact cumulative `K` capacity (`M_K(w)`) matching `scripts/gen_sc_scp_caps.py`. -/
def cumKBound (a : ℕ) (s : List ℕ) (w : ℕ) : ℕ :=
  let jw := (s.filter (· ≤ w)).length
  if jw == 0 then 0
  else
    let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
    let supAcc := ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) 0
    min (2 ^ jw) supAcc

/-- Check a single nondecreasing odd weight sequence `s` of length `r` on support size `a`
against cap `T` and `rieszDelta n ≥ dNum / dDen`. -/
def checkSeqProfileSC (a T dNum dDen : ℕ) (s : List ℕ) : Bool :=
  let p := s.foldl (· * ·) 1
  if p ≤ T then true
  else
    let nOdd := if a % 2 == 1 then a else a - 1
    let rhs := dNum * 2 ^ nOdd
    if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ rhs then true
    else if 4 * T < p then false
    else
      let r := s.length
      let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
      let Md1 : ℕ → ℕ := fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound a s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else min cu (r6CountOddAux (s.take jw) L (1000 * w) w T p false)
      decide (r6AbelSum nOdd dNum dDen Md1 ≤ rhs)

/-- Recursive descending DFS verifying ALL greedy odd-weight sequences `s` of length `r`
with `∑ s ≥ a`, `p > T`, and `s[r-2] < a` (when `a` is odd). -/
def checkProfileSCAux (r a T dNum dDen nOdd : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSC a T dNum dDen acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkProfileSCAux r a T dNum dDen nOdd rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Top-level profile verifier for `(n, r, a, T)` at `rieszDelta n ≥ dNum / dDen`. -/
def checkProfileSC (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  checkProfileSCAux r a T dNum dDen nOdd r nOdd 0 1 []

private lemma foldl_mul_eq_prod (l : List ℕ) :
    l.foldl (· * ·) 1 = l.prod := by
  have h1 : ∀ (xs : List ℕ) (init : ℕ), xs.foldl (· * ·) init = init * xs.prod := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x t ih => intro init; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  rw [h1, one_mul]

private lemma list_prod_le_pow (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hM w (by simp)) (ih (fun u hu => hM u (by simp [hu])))

private lemma list_sum_le_mul (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    have hle := hM w (by simp)
    have ih' := ih (fun u hu => hM u (by simp [hu]))
    omega

private lemma normSq_eq_l1Weight_of_ternary_rc {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) :
    normSq (vecR x) = (l1Weight x : ℝ) := by
  unfold normSq dotVec l1Weight vecR
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx i with h | h | h <;> simp [h]

private lemma checkProfileSCAux_spec (r a T dNum dDen nOdd : ℕ) :
    ∀ (rem maxW sumSf prodSf : ℕ) (acc : List ℕ),
      Odd maxW →
      checkProfileSCAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true →
      ∀ pre : List ℕ,
        pre.length = rem →
        (∀ w ∈ pre, Odd w ∧ 3 ≤ w ∧ w ≤ maxW) →
        pre.Pairwise (· ≤ ·) →
        (pre ++ acc).length = r →
        sumSf = acc.sum →
        prodSf = acc.prod →
        a ≤ (pre ++ acc).sum →
        T < (pre ++ acc).prod →
        ¬ (a % 2 == 1 && 2 ≤ r && (pre ++ acc).getD (r - 2) 0 == a) →
        checkSeqProfileSC a T dNum dDen (pre ++ acc) = true := by
  intro rem
  induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pre hpre_len _ _ _ hsum hprod ha hT hno2
    cases pre with
    | nil =>
      unfold checkProfileSCAux at hchk
      rw [List.nil_append] at ha hT hno2 ⊢
      have ha' : a ≤ sumSf := by simpa [hsum] using ha
      have hT' : T < prodSf := by simpa [hprod] using hT
      have h1 : (sumSf < a || prodSf ≤ T) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk
      have h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = false :=
        Bool.eq_false_iff.mpr hno2
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
      exact hchk
    | cons _ _ => simp at hpre_len
  | succ rem ih =>
    intro maxW sumSf prodSf acc hmaxW_odd hchk pre hpre_len hpre_w hpre_pw hs_len hsum hprod ha hT hno2
    unfold checkProfileSCAux at hchk
    have hnot_prune : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have hpre_prod : pre.prod ≤ maxW ^ (rem + 1) := by
        simpa [hpre_len] using list_prod_le_pow pre maxW (fun u hu => (hpre_w u hu).2.2)
      have hpre_sum : pre.sum ≤ (rem + 1) * maxW := by
        simpa [hpre_len] using list_sum_le_mul pre maxW (fun u hu => (hpre_w u hu).2.2)
      have hs_prod_eq : (pre ++ acc).prod = prodSf * pre.prod := by
        rw [List.prod_append, hprod, mul_comm]
      have hs_sum_eq : (pre ++ acc).sum = sumSf + pre.sum := by
        rw [List.sum_append, hsum, add_comm]
      constructor
      · have hle : (pre ++ acc).prod ≤ prodSf * maxW ^ (rem + 1) := by
          rw [hs_prod_eq]; exact Nat.mul_le_mul_left _ hpre_prod
        omega
      · have hle : (pre ++ acc).sum ≤ sumSf + (rem + 1) * maxW := by
          rw [hs_sum_eq]; exact Nat.add_le_add_left hpre_sum _
        omega
    simp only [hnot_prune, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hchk
    have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_len; simp at hpre_len
    obtain ⟨pre', w_last, hpre_cat⟩ := List.eq_nil_or_concat pre |>.resolve_left hpre_ne
    rw [List.concat_eq_append] at hpre_cat
    subst hpre_cat
    have hpre'_len : pre'.length = rem := by simp at hpre_len; exact hpre_len
    obtain ⟨hw_odd, hw_ge3, hw_le⟩ := hpre_w w_last (by simp)
    have hi_ex : ∃ i < (maxW - 1) / 2, w_last = maxW - 2 * i := by
      obtain ⟨m, rfl⟩ := hmaxW_odd
      obtain ⟨k, rfl⟩ := hw_odd
      refine ⟨m - k, ?_, ?_⟩ <;> omega
    obtain ⟨i, hi_lt, hw_eq⟩ := hi_ex
    have hchk_rec := hchk i hi_lt
    change checkProfileSCAux r a T dNum dDen nOdd rem (maxW - 2 * i)
      (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) = true at hchk_rec
    rw [← hw_eq] at hchk_rec
    have hpre'_pw : pre'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpre_pw).1
    have hpre'_le_last : ∀ u ∈ pre', u ≤ w_last := fun u hu =>
      (List.pairwise_append.mp hpre_pw).2.2 _ hu _ (by simp)
    have hpre'_w : ∀ u ∈ pre', Odd u ∧ 3 ≤ u ∧ u ≤ w_last := fun u hu => by
      have hu' := hpre_w u (by simp [hu])
      exact ⟨hu'.1, hu'.2.1, hpre'_le_last u hu⟩
    have hrec := ih w_last (sumSf + w_last) (prodSf * w_last) (w_last :: acc) hw_odd hchk_rec pre'
      hpre'_len hpre'_w hpre'_pw (by simpa [List.append_assoc] using hs_len)
      (by rw [List.sum_cons, hsum, add_comm]) (by rw [List.prod_cons, hprod, mul_comm])
      (by simpa [List.append_assoc] using ha) (by simpa [List.append_assoc] using hT)
      (by simpa [List.append_assoc] using hno2)
    simpa [List.append_assoc] using hrec

private lemma filter_le_length_iff_mono {r : ℕ} (sFn : Fin r → ℕ)
    (hs_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → sFn k1 ≤ sFn k2) (w : ℕ) :
    let jw := ((List.ofFn sFn).filter (· ≤ w)).length
    jw ≤ r ∧ ∀ k : Fin r, k.1 < jw ↔ sFn k ≤ w := by
  classical
  let s := List.ofFn sFn
  set jw := (s.filter (· ≤ w)).length
  have hjw_le : jw ≤ r := by
    have h1 := List.length_filter_le (fun x => decide (x ≤ w)) s
    simpa [s, List.length_ofFn] using h1
  have hlen_eq : jw = (Finset.univ.filter fun k : Fin r => sFn k ≤ w).card := by
    have hs_eq : s = (List.finRange r).map sFn := by
      apply List.ext_getElem (by simp [s])
      intro i hi1 hi2; simp [s]
    dsimp only [jw]
    rw [hs_eq, List.filter_map, List.length_map]
    change ((List.finRange r).filter fun k => decide (sFn k ≤ w)).length = _
    have hnodup : ((List.finRange r).filter (fun k => decide (sFn k ≤ w))).Nodup :=
      (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext k
    simp
  refine ⟨hjw_le, fun k => ?_⟩
  let A := Finset.univ.filter fun m : Fin r => sFn m ≤ w
  have hA_down : ∀ m1 m2 : Fin r, m1 ≤ m2 → m2 ∈ A → m1 ∈ A := fun m1 m2 hle hm2 => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm2 ⊢
    exact le_trans (hs_mono m1 m2 hle) hm2
  have hk_lt_r : k.1 < r := k.2
  constructor
  · intro hk_lt
    by_contra hk_gt
    have hsub : A ⊆ Finset.univ.filter (fun m : Fin r => m.1 < k.1) := fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hm_ge
      exact hk_gt (by
        have := hA_down k m (by exact Fin.mk_le_mk.mpr (by omega)) hm
        simpa [A] using this)
    have hcard : jw ≤ (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card := by
      rw [hlen_eq]; exact Finset.card_le_card hsub
    have hcard_k : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = k.1 := by
      have heq : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)) =
          (Finset.range k.1).attach.image fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin r) := by
        ext m
        have hm_r : m.1 < r := m.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hm => ⟨m.1, hm, rfl⟩, fun ⟨x, hlt, heq⟩ => by
          have : x = m.1 := congrArg Fin.val heq
          omega⟩
      rw [heq, Finset.card_image_of_injOn]
      · simp
      · intro x _ y _ heq; exact Subtype.ext (by simpa using congrArg Fin.val heq)
    omega
  · intro hsk
    have hsub : Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1) ⊆ A := fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hA_down m k (Fin.mk_le_mk.mpr hm) (by simpa [A] using hsk)
    have hcard : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card ≤ jw := by
      rw [hlen_eq]; exact Finset.card_le_card hsub
    have hcard_k : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = k.1 + 1 := by
      have heq : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)) =
          (Finset.range (k.1 + 1)).attach.image fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin r) := by
        ext m
        have hm_r : m.1 < r := m.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hm => ⟨m.1, by omega, rfl⟩, fun ⟨x, hlt, heq⟩ => by
          have : x = m.1 := congrArg Fin.val heq
          omega⟩
      rw [heq, Finset.card_image_of_injOn]
      · simp
      · intro x _ y _ heq; exact Subtype.ext (by simpa using congrArg Fin.val heq)
    omega

private lemma odd_ternary_prefix_le_two_pow {a r : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (S : Finset (Fin a → ℤ))
    (hS_odd : ∀ x ∈ S, x ∈ ternaryRels v ∧ Odd (l1Weight x))
    (hS_uniq : ∀ x ∈ S, ∀ y ∈ S, suppVec x = suppVec y → x = y ∨ x = -y)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (hS_span : ∀ x ∈ S, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    S.card ≤ 2 ^ j := by
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  exact odd_ternary_in_span_card_le_two_pow hj1 (v := v) (h := hjf)
    hjf_li (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩) S hS_odd hS_span hS_uniq

private lemma card_K_le_cumKBound {a r : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (K : Finset (Fin a → ℤ))
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (w : ℕ) :
    (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k => l1Weight (h k)) w := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hO_ge3 : ∀ x ∈ O, 3 ≤ l1Weight x := fun x hx => by
    by_contra hlt
    have h0 := ternary_eq_zero_of_l1Weight_le_two_rc hv_pos hv_inj (Finset.mem_filter.mp hx).1 (by omega)
    have ho := (Finset.mem_filter.mp hx).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
  have hprefix_span : ∀ u (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ u →
      ∀ (ju : ℕ) (hju_eq : ju = ((List.ofFn sFn).filter (· ≤ u)).length) (hju_le : ju ≤ r),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin ju =>
          vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩)) := by
    intro u x hxO hxu ju hju_eq hju_le
    obtain ⟨_, hju_iff⟩ := filter_le_length_iff_mono sFn hh_mono u
    by_cases hju_r : ju = r
    · have hsp := hh_span x hxO
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
      rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · have hju_lt : ju < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨ju, hju_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hnot_lt : ¬ (⟨ju, hju_lt⟩ : Fin r).1 < ju := by simp
      have hgt : u < sFn ⟨ju, hju_lt⟩ := by
        by_contra hle
        have hlt := (hju_iff ⟨ju, hju_lt⟩).mpr (by omega)
        rw [← hju_eq] at hlt
        exact hnot_lt hlt
      change sFn ⟨ju, hju_lt⟩ ≤ l1Weight x at hgre
      omega
  have hK_empty_of_zero : ∀ u, (s.filter (· ≤ u)).length = 0 →
      (K.filter fun x => l1Weight x ≤ u) = ∅ := by
    intro u hu0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hsp := hprefix_span u x hxO (Finset.mem_filter.mp hx).2 0 hu0.symm (Nat.zero_le r)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    obtain ⟨c, hc⟩ := hsp
    have hx0 : vecQ x = 0 := by rw [← hc]; simp
    have hx0' : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun hx0 i)
    have hge3 := hO_ge3 x hxO; rw [hx0'] at hge3; simp [l1Weight] at hge3
  unfold cumKBound
  set jw := (s.filter (· ≤ w)).length with hjw_eq
  have hjw_le : jw ≤ r := (filter_le_length_iff_mono sFn hh_mono w).1
  dsimp only
  by_cases hj0 : jw = 0
  · change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    rw [hK_empty_of_zero w hj0, Finset.card_empty]
  change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
  simp only [hj0, beq_iff_eq, ↓reduceIte]
  have hjw_pos : 1 ≤ jw := Nat.pos_of_ne_zero hj0
  let Kw := K.filter fun x => l1Weight x ≤ w
  have hle_2pow : Kw.card ≤ 2 ^ jw :=
    odd_ternary_prefix_le_two_pow hh_li hh_orth Kw
      (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
      (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      jw hjw_pos hjw_le
      (fun x hx => hprefix_span w x (hK_sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2 jw hjw_eq hjw_le)
  let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let layerFn : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)
  have hfold_eq : ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) 0 =
      (ws.map layerFn).sum := by
    have heq_f : (fun acc u =>
        let ju := (s.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) =
        (fun acc u => acc + layerFn u) := by
      funext acc u; dsimp only [layerFn]; split_ifs <;> omega
    rw [heq_f, hfold_add, zero_add]
  have hlayer_bd : ∀ i ∈ Finset.range ((w - 1) / 2),
      (K.filter fun x => l1Weight x = 2 * i + 3).card ≤ layerFn (2 * i + 3) := by
    intro i _
    let u := 2 * i + 3
    let Ku := K.filter fun x => l1Weight x = u
    set ju := (s.filter (· ≤ u)).length with hju_eq
    change Ku.card ≤ if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)
    by_cases hju0 : ju = 0
    · simp only [hju0, beq_self_eq_true, ↓reduceIte]
      have hemp : Ku = ∅ := by
        have hsub : Ku ⊆ K.filter (fun x => l1Weight x ≤ u) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_of_eq (Finset.mem_filter.mp hx).2⟩
        rw [hK_empty_of_zero u hju0] at hsub; exact Finset.subset_empty.mp hsub
      rw [hemp, Finset.card_empty]
    simp only [hju0, beq_iff_eq, ↓reduceIte]
    have hju_pos : 1 ≤ ju := Nat.pos_of_ne_zero hju0
    have hju_le : ju ≤ r := (filter_le_length_iff_mono sFn hh_mono u).1
    refine le_min ?_ ?_
    · exact odd_ternary_prefix_le_two_pow hh_li hh_orth Ku
        (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
        (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        ju hju_pos hju_le
        (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
          (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
    · let supps := Ku.image supp
      have hpart : Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; constructor
          · intro hx; exact Finset.mem_biUnion.mpr ⟨supp x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
          · intro hx; obtain ⟨S, _, hx_fil⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hx_fil).1
        · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x hx1 hx2; exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hfib : ∀ S ∈ supps, (Ku.filter fun x => supp x = S).card ≤ 2 := fun S hS => by
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hS
        have hsub : (Ku.filter fun x => supp x = supp x0) ⊆ ({x0, -x0} : Finset (Fin a → ℤ)) := by
          intro y hy
          have hyK := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hy_supp := (Finset.mem_filter.mp hy).2
          have hsv : suppVec y = suppVec (x0 : Fin a → ℤ) := by
            funext idx
            have hy_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 idx
            have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx0).1)).1).1 idx
            have heq_mem : idx ∈ supp y ↔ idx ∈ supp x0 := by rw [hy_supp]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at heq_mem
            rcases hy_ter with h1 | h1 | h1 <;> rcases hx_ter with h2 | h2 | h2 <;>
              simp_all [suppVec]
          rcases hK_uniq y hyK x0 (Finset.mem_filter.mp hx0).1 hsv with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hsupps_le : supps.card ≤ Nat.choose a u := by
        have hsub : supps ⊆ (Finset.univ : Finset (Fin a)).powersetCard u := by
          intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1).1
          rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hx_ter)]
          exact (Finset.mem_filter.mp hx).2
        simpa using Finset.card_le_card hsub
      calc Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := hpart
        _ ≤ ∑ _S ∈ supps, 2 := Finset.sum_le_sum hfib
        _ = 2 * supps.card := by simp [mul_comm]
        _ ≤ 2 * Nat.choose a u := Nat.mul_le_mul_left 2 hsupps_le
  have hKw_sub : Kw ⊆ (Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3 := by
    intro x hx
    have hxK := (Finset.mem_filter.mp hx).1
    have hxw := (Finset.mem_filter.mp hx).2
    have hxO := hK_sub hxK
    have hge3 := hO_ge3 x hxO
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hxO).2
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hxK, by omega⟩⟩
  have hsum_map : (ws.map layerFn).sum = ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := by
    dsimp only [ws]; rw [List.map_map]
    induction ((w - 1) / 2) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp [Function.comp_def]
  have hle_sup : Kw.card ≤ (ws.map layerFn).sum := by
    rw [hsum_map]
    calc Kw.card ≤ ((Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3).card :=
          Finset.card_le_card hKw_sub
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), (K.filter fun x => l1Weight x = 2 * i + 3).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := Finset.sum_le_sum hlayer_bd
  dsimp only [s, sFn, ws] at hfold_eq
  simp only [beq_iff_eq] at hfold_eq
  rw [hfold_eq]
  exact le_min hle_2pow hle_sup

/-- **Complete Soundness of `checkProfileSC` (`rankR_profile_det_le_of_check`):**
For ANY `a, r, T, dNum, dDen` (`1 ≤ r`, `r + 1 ≤ a`, `0 < dDen`, `dNum / dDen ≤ δ`), if
`checkProfileSC r a T dNum dDen = true`, `v : Fin a → ℕ` is positive and injective with
`δ < Riesz(O) - Riesz(E)`, and `h : Fin r → Fin a → ℤ` is a greedy odd-weight basis spanning `O`
with full support `a`, then there exists an integral basis `b` of `span_ℝ h` orthogonal to `v`
with `(gramMat (fun k => vecR (b k))).det ≤ (T : ℝ)`. -/
theorem rankR_profile_det_le_of_check {a r T dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hra : r + 1 ≤ a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hchk : checkProfileSC r a T dNum dDen = true)
    {δ : ℝ} (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ δ)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ) := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  let p : ℕ := ∏ k : Fin r, sFn k
  let nOdd : ℕ := if a % 2 == 1 then a else a - 1
  have hO_wt : ∀ x ∈ O, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd := fun x hx => by
    have hx_ter := (Finset.mem_filter.mp hx).1
    have hx_odd := (Finset.mem_filter.mp hx).2
    have hge3 : 3 ≤ l1Weight x := by
      by_contra hlt
      have h0 := ternary_eq_zero_of_l1Weight_le_two_rc hv_pos hv_inj hx_ter (by omega)
      rw [h0] at hx_odd
      simp [l1Weight] at hx_odd
    have hle_a : l1Weight x ≤ a := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hx_ter).1)]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hle_nOdd : l1Weight x ≤ nOdd := by
      dsimp only [nOdd]
      by_cases ha : a % 2 = 1
      · simp [ha]; exact hle_a
      · have hne : l1Weight x ≠ a := by
          intro heq
          obtain ⟨m, hm⟩ := hx_odd
          omega
        simp [ha]; omega
    exact ⟨hx_odd, hge3, hle_nOdd⟩
  have h3a : 3 ≤ a := by
    have h0 := hO_wt (h ⟨0, hr1⟩) (hh_O ⟨0, hr1⟩)
    dsimp only [nOdd] at h0
    split_ifs at h0 <;> omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]
    by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hnOdd_ge3 : 3 ≤ nOdd := by dsimp only [nOdd]; by_cases ha : a % 2 = 1 <;> simp [ha] <;> omega
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hh_liR : LinearIndependent ℝ (fun k => vecR (h k)) := linearIndependent_real_of_rat hh_li
  have hhad_h : (gramMat (fun k => vecR (h k))).det ≤ (p : ℝ) := by
    have h1 := gramMat_det_le_prod_normSq (fun k => vecR (h k))
    have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
    simp only [hnorm] at h1
    simpa [p] using h1
  by_cases hpT : p ≤ T
  · refine ⟨h, hh_liR, hh_orth, rfl, le_trans hhad_h ?_⟩
    exact_mod_cast hpT
  have hT_lt_p : T < p := by omega
  -- `exists_saturated_basis_with_index`: get saturated basis `b` with index `d`.
  obtain ⟨b, d, hd1, hb_liQ, hb_orth, _, hb_spanR, _, hdet_eq, hprim⟩ :=
    exists_saturated_basis_with_index (by omega : r ≤ a) hh_li hh_orth
  have hb_liR : LinearIndependent ℝ (fun k => vecR (b k)) := linearIndependent_real_of_rat hb_liQ
  by_cases hdet_b : (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ)
  · exact ⟨b, hb_liR, hb_orth, hb_spanR, hdet_b⟩
  exfalso
  have hdet_b_gt : (T : ℝ) < (gramMat (fun k => vecR (b k))).det := lt_of_not_ge hdet_b
  -- `hchk` gives `checkSeqProfileSC a T dNum dDen s = true`!
  have ha_le_sum : a ≤ s.sum := by
    have hcov : (Finset.univ : Finset (Fin a)) ⊆ Finset.univ.biUnion (fun k : Fin r => supp (h k)) := by
      intro i _
      obtain ⟨k, hk⟩ := hh_full i
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hcard : a ≤ ∑ k : Fin r, (supp (h k)).card := by
      calc a = (Finset.univ : Finset (Fin a)).card := by simp
        _ ≤ (Finset.univ.biUnion (fun k : Fin r => supp (h k))).card := Finset.card_le_card hcov
        _ ≤ ∑ k : Fin r, (supp (h k)).card := Finset.card_biUnion_le
    have hsupp_eq : ∀ k : Fin r, (supp (h k)).card = sFn k := fun k =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1)
    simp only [hsupp_eq] at hcard
    dsimp only [s]
    simpa [List.sum_ofFn] using hcard
  have hno_two_full : ¬ (a % 2 == 1 && 2 ≤ r && s.getD (r - 2) 0 == a) := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
    obtain ⟨⟨ha_odd, hr2⟩, hs_r2⟩ := hbad
    have hr2_lt : r - 2 < r := by omega
    have hr1_lt : r - 1 < r := by omega
    have h_r2_eq : sFn ⟨r - 2, hr2_lt⟩ = a := by
      simpa [s, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr2_lt] using hs_r2
    have h_r1_eq : sFn ⟨r - 1, hr1_lt⟩ = a := by
      have hge := hh_mono ⟨r - 2, hr2_lt⟩ ⟨r - 1, hr1_lt⟩ (Fin.mk_le_mk.mpr (by omega))
      have hle : sFn ⟨r - 1, hr1_lt⟩ ≤ a := by
        dsimp only [sFn]
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1).1)]
        exact le_trans (Finset.card_le_univ _) (by simp)
      change sFn ⟨r - 2, hr2_lt⟩ ≤ sFn ⟨r - 1, hr1_lt⟩ at hge
      omega
    have hfull_supp : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels v → l1Weight z = a → suppVec z = fun _ => (1 : ZMod 2) := by
      intro z hz hwa
      have hcard : (supp z).card = a := by
        rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1)]; exact hwa
      have hsub : supp z = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
      funext i
      have hi : i ∈ supp z := by rw [hsub]; exact Finset.mem_univ i
      have hne : z i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases (mem_ternaryRels.mp hz).1 i with h | h | h
      · simp [suppVec, h]
      · exact absurd h hne
      · simp [suppVec, h]
    have hsupp_eq : suppVec (h ⟨r - 2, hr2_lt⟩) = suppVec (h ⟨r - 1, hr1_lt⟩) := by
      rw [hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 h_r2_eq,
          hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1 h_r1_eq]
    let Ssub : Submodule ℚ (Fin a → ℚ) :=
      Submodule.span ℚ (Set.range fun k : Fin (r - 1) => vecQ (h ⟨k.1, by omega⟩))
    have hz1_mem : (fun i => (h ⟨r - 2, hr2_lt⟩ i : ℚ)) ∈ Ssub :=
      Submodule.subset_span ⟨⟨r - 2, by omega⟩, rfl⟩
    have hz2_nmem : (fun i => (h ⟨r - 1, hr1_lt⟩ i : ℚ)) ∉ Ssub := by
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      let diff : Fin r → ℚ := fun k => (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) - if k.1 = r - 1 then 1 else 0
      have hcomb : ∑ k : Fin r, diff k • vecQ (h k) = 0 := by
        have hL : ∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) =
            vecQ (h ⟨r - 1, hr1_lt⟩) := by
          have hL_eq : vecQ (h ⟨r - 1, hr1_lt⟩) = ∑ k : Fin (r - 1), c k • vecQ (h ⟨k.1, by omega⟩) := by
            funext t; simpa [vecQ, Finset.sum_apply] using (congrFun hc t).symm
          rw [hL_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < r - 1)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < r - 1),
              (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (r - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        have hR : ∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k) =
            vecQ (h ⟨r - 1, hr1_lt⟩) := by
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · simp
          · intro k _ hne
            have hne' : k.1 ≠ r - 1 := fun heq => hne (Fin.ext heq)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsub : ∑ k : Fin r, diff k • vecQ (h k) =
            (∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k)) -
            (∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [diff]; rw [sub_smul]
        rw [hsub, hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb ⟨r - 1, hr1_lt⟩
      simp [diff] at hd0
    obtain ⟨x, hx_rel, hx_odd, hx_wt, hx_nmem⟩ := RankFourBounds.greedy_no_two_full_odd_rows hv_pos hv_inj Ssub
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1
      (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).2 hsupp_eq hz1_mem hz2_nmem
    have hgre := hh_greedy ⟨r - 1, hr1_lt⟩ x (Finset.mem_filter.mpr ⟨hx_rel, hx_odd⟩) hx_nmem
    have hgre' : sFn ⟨r - 1, hr1_lt⟩ ≤ l1Weight x := hgre
    have hx_wt' : l1Weight x + 3 ≤ sFn ⟨r - 2, hr2_lt⟩ := hx_wt
    rw [h_r1_eq] at hgre'
    rw [h_r2_eq] at hx_wt'
    omega
  have hs_pw : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj
    simp only [s, List.getElem_ofFn]
    exact hh_mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hs_prod_eq : s.prod = p := by simpa [s, p] using List.prod_ofFn
  have hchk_seq : checkSeqProfileSC a T dNum dDen s = true := by
    unfold checkProfileSC at hchk
    have hspec := checkProfileSCAux_spec r a T dNum dDen nOdd r nOdd 0 1 [] hnOdd_odd hchk s
      (by simp [s]) (fun w hw => by
        rw [List.mem_ofFn] at hw
        obtain ⟨k, rfl⟩ := hw
        exact hO_wt (h k) (hh_O k))
      hs_pw (by simp [s]) (by simp) (by simp) (by simpa using ha_le_sum) (by simpa [hs_prod_eq] using hT_lt_p) (by simpa using hno_two_full)
    simpa using hspec
  -- Universal support-fiber deduplication: get `K ⊆ O` with `δ < Riesz(K)`.
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, hK_sub, hK_uniq, hK_impl⟩ := universal_support_dedup_riesz_le hv_pos hv_inj hδ0
  have hK_uniq' : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := fun x hx y hy hsp => by
    rcases hK_uniq x hx y hy hsp with rfl | hne
    · exact Or.inl rfl
    · right; rw [hne, neg_neg]
  have hK_gt : δ < ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; exact absurd (hK_impl (not_lt.mp hle)) (not_le.mpr hriesz)
  -- Prefix span helper: any `x ∈ O` with `l1Weight x ≤ w` lies in `span_ℚ (h_0 .. h_{jw-1})`.
  have hprefix_span : ∀ w (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ w →
      let jw := ((List.ofFn sFn).filter (· ≤ w)).length
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin jw => vecQ (h ⟨k.1, by
        have := (filter_le_length_iff_mono sFn hh_mono w).1; omega⟩)) := by
    intro w x hxO hxw jw
    obtain ⟨hjw_le, hjw_iff⟩ := filter_le_length_iff_mono sFn hh_mono w
    change jw ≤ r at hjw_le
    by_cases hjw_r : jw = r
    · have hsp := hh_span x hxO
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
      rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · have hjw_lt : jw < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨jw, hjw_lt⟩ x hxO (by
        intro hmem
        apply hnmem
        simpa using hmem)
      have hnot_lt : ¬ (⟨jw, hjw_lt⟩ : Fin r).1 < jw := by simp
      have hgt : w < sFn ⟨jw, hjw_lt⟩ := by
        by_contra hle
        exact hnot_lt ((hjw_iff ⟨jw, hjw_lt⟩).mpr (by omega))
      change sFn ⟨jw, hjw_lt⟩ ≤ l1Weight x at hgre
      omega
  -- `cumKBound` soundness via `card_K_le_cumKBound`:
  have hcap_cum : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a s w := fun w _ _ _ =>
    card_K_le_cumKBound hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq' w
  -- Unpack `checkSeqProfileSC`!
  unfold checkSeqProfileSC at hchk_seq
  have hfold_p : s.foldl (· * ·) 1 = p := by rw [foldl_mul_eq_prod, hs_prod_eq]
  rw [hfold_p] at hchk_seq
  have hp_not_le : ¬ p ≤ T := by omega
  simp only [hp_not_le, ↓reduceIte] at hchk_seq
  change (if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd then true
    else if 4 * T < p then false
    else _) = true at hchk_seq
  by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
  · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
    linarith
  simp only [hcum, ↓reduceIte] at hchk_seq
  by_cases h4T : 4 * T < p
  · simp [h4T] at hchk_seq
  simp only [h4T, ↓reduceIte, decide_eq_true_eq] at hchk_seq
  have hp_le_4T : p ≤ 4 * T := by omega
  have hd_eq1 : d = 1 := by
    have hp_pos : 0 < p := Finset.prod_pos fun k _ => by
      have := (hO_wt (h k) (hh_O k)).2.1; dsimp only [sFn]; omega
    have hT_pos : 0 < T := by omega
    have hsq : ((d : ℝ) ^ 2) * (T : ℝ) < (4 : ℝ) * (T : ℝ) := by
      have h1 : ((d : ℝ) ^ 2) * (T : ℝ) < ((d : ℝ) ^ 2) * (gramMat (fun k => vecR (b k))).det :=
        mul_lt_mul_of_pos_left hdet_b_gt (by positivity)
      have h2 : (gramMat (fun k => vecR (h k))).det ≤ (4 : ℝ) * (T : ℝ) :=
        le_trans hhad_h (by exact_mod_cast hp_le_4T)
      linarith [hdet_eq]
    have hsq_nat : d * d < 4 := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have h1 : (d : ℝ) ^ 2 < 4 := by nlinarith
      have h2 : ((d * d : ℕ) : ℝ) < ((4 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    nlinarith
  have hdetH_gt_T : (T : ℝ) < (gramMat (fun k => vecR (h k))).det := by
    rw [hdet_eq, hd_eq1]; simpa using hdet_b_gt
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (r6CountOddAux (s.take jw) L (1000 * w) w T p false)
  have hcap_d1 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ Md1 w := fun w hw_odd hw3 hw_le => by
    have hcu := hcap_cum w hw_odd hw3 hw_le
    dsimp only [Md1]
    set jw := ((List.ofFn sFn).filter (· ≤ w)).length with hjw_def
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono sFn hh_mono w).1
    have hjw_s : (s.filter (· ≤ w)).length = jw := rfl
    change (K.filter fun x => l1Weight x ≤ w).card ≤
      if (s.filter (· ≤ w)).length == 0 then 0 else
      let L := Ls.getD (s.filter (· ≤ w)).length 0
      if L == 0 then cumKBound a s w
      else min (cumKBound a s w) (r6CountOddAux (s.take (s.filter (· ≤ w)).length) L (1000 * w) w T p false)
    rw [hjw_s]
    by_cases hj0 : jw = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte]
      have h0 : cumKBound a s w = 0 := by unfold cumKBound; rw [hjw_s]; simp [hj0]
      omega
    simp only [hj0, beq_iff_eq, ↓reduceIte]
    have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
      dsimp only [Ls]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp [hj0]
    set L := Ls.getD jw 0
    by_cases hL0 : L = 0
    · simp only [hL0, ↓reduceIte]; exact hcu
    simp only [hL0, ↓reduceIte]
    refine le_min hcu ?_
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_ok : r6EigOk jw p T L = true := by rw [hgetL_eq]; exact r6EigL_ok (by omega) p T
    let hjf : Fin jw → Fin a → ℤ := fun k => h ⟨k.1, by have := k.2; omega⟩
    let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have := k.2; omega⟩
    have htake_eq : s.take jw = List.ofFn s' := by
      apply List.ext_getElem (by simp [s, s', hjw_le])
      intro i hi1 hi2; simp only [s, s', List.getElem_take, List.getElem_ofFn]
    rw [htake_eq]
    have hdet_pre : (T : ℝ) < (gramMat (fun k => vecR (hjf k))).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ) := by
      have hfisch := gramMat_det_le_prefix_mul_suffix hjw_le (fun k => vecR (h k))
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hfisch
      exact lt_of_lt_of_le hdetH_gt_T hfisch
    have hprod_split : (∏ k : Fin jw, (s' k : ℝ)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) = (p : ℝ) := by
      have hpre_eq : (∏ k : Fin jw, (s' k : ℝ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ (jw ≤ k.1)), (sFn k : ℝ) := by
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hpre_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]
      dsimp only [p]; push_cast; rfl
    have hs'_pos : ∀ k : Fin jw, 0 < s' k := fun k => by
      have := (hO_wt (h ⟨k.1, by omega⟩) (hh_O ⟨k.1, by omega⟩)).2.1; dsimp only [s', sFn]; omega
    have hs'_posR : ∀ k : Fin jw, (0 : ℝ) < (s' k : ℝ) := fun k => Nat.cast_pos.mpr (hs'_pos k)
    have hprod_pre_pos : (0 : ℝ) < ∏ k : Fin jw, (s' k : ℝ) := Finset.prod_pos fun k _ => hs'_posR k
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      dsimp only [p]; exact_mod_cast Finset.prod_pos fun k _ => by
        have := (hO_wt (h k) (hh_O k)).2.1; dsimp only [sFn]; omega
    have hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hprod_pre_pos]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdet_pre) (le_of_lt hprod_pre_pos)
      calc (T : ℝ) * ∏ k : Fin jw, (s' k : ℝ)
          = (∏ k : Fin jw, (s' k : ℝ)) * (T : ℝ) := mul_comm _ _
        _ ≤ (∏ k : Fin jw, (s' k : ℝ)) * ((gramMat (fun k => vecR (hjf k))).det *
              ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := h1
        _ = (gramMat (fun k => vecR (hjf k))).det *
              ((∏ k : Fin jw, (s' k : ℝ)) * ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := by ring
        _ = (gramMat (fun k => vecR (hjf k))).det * (p : ℝ) := by rw [hprod_split]
    unfold r6EigOk at hL_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hL_ok
    have hℓ_pos : (0 : ℝ) < (L : ℝ) / 1000 := by positivity
    have hℓ_le1 : (L : ℝ) / 1000 ≤ 1 := by
      have : (L : ℝ) ≤ 1000 := by exact_mod_cast hL_ok.1
      linarith
    have hη : jw = 1 ∨ ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤
        (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      by_cases hj1 : jw = 1
      · exact Or.inl hj1
      right
      have hineq : L * (1000 * jw - L) ^ (jw - 1) * p ≤ T * 1000 ^ jw * (jw - 1) ^ (jw - 1) :=
        hL_ok.2.resolve_left hj1
      have hj2 : 2 ≤ jw := by omega
      have hineqR : ((L : ℝ) * ((1000 * jw - L : ℕ) : ℝ) ^ (jw - 1)) * (p : ℝ) ≤
          (T : ℝ) * (1000 : ℝ) ^ jw * ((jw - 1 : ℕ) : ℝ) ^ (jw - 1) := by exact_mod_cast hineq
      have hsub1 : ((1000 * jw - L : ℕ) : ℝ) = 1000 * (jw : ℝ) - (L : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((jw - 1 : ℕ) : ℝ) = (jw : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub1, hsub2] at hineqR
      have hj1_pos : (0 : ℝ) < (jw : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (jw : ℝ) := by exact_mod_cast hj2
        linarith
      have hden_pos : (0 : ℝ) < (1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1) := by positivity
      have hle_Tp : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤ (T : ℝ) / (p : ℝ) := by
        have hrewrite : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) =
            ((L : ℝ) * (1000 * (jw : ℝ) - (L : ℝ)) ^ (jw - 1)) / ((1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1)) := by
          have h1000 : (1000 : ℝ) ^ jw = 1000 * (1000 : ℝ) ^ (jw - 1) := by
            conv_lhs => rw [show jw = (jw - 1) + 1 by omega, pow_succ, mul_comm]
          have hdiv : ((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1) =
              (1000 * (jw : ℝ) - (L : ℝ)) / (1000 * ((jw : ℝ) - 1)) := by
            field_simp [ne_of_gt hj1_pos]
          rw [hdiv, div_pow, mul_pow, h1000]; ring
        rw [hrewrite, div_le_div_iff₀ hden_pos hp_pos]
        linarith
      exact le_trans hle_Tp hratio
    let Kw := K.filter fun x => l1Weight x ≤ w
    have hcoef_ex : ∀ x ∈ Kw, ∃ c : Fin jw → ℤ, x = ∑ k : Fin jw, c k • hjf k := fun x hx => by
      have hxO := hK_sub (Finset.mem_filter.mp hx).1
      obtain ⟨cr, hcr⟩ := hprim hd_eq1 x (hh_span x hxO)
      have hsp := hprefix_span w x hxO (Finset.mem_filter.mp hx).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp
      obtain ⟨cq, hcq⟩ := hsp
      have hcr_zero : ∀ k : Fin r, jw ≤ k.1 → cr k = 0 := fun k hk => by
        let diff : Fin r → ℚ := fun a => (cr a : ℚ) - if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0
        have hcomb : ∑ a : Fin r, diff a • vecQ (h a) = 0 := by
          have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (h a) = vecQ x := by
            funext i; rw [hcr]; simp [vecQ, Finset.sum_apply]
          have hR : ∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = vecQ x := by
            rw [← hcq]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw),
                (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = 0 :=
              Finset.sum_eq_zero fun a ha => by
                have hnot := (Finset.mem_filter.mp ha).2; simp [hnot]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun a ha => by have hlt := (Finset.mem_filter.mp ha).2; simp [hlt])
          have hsub : ∑ a : Fin r, diff a • vecQ (h a) =
              (∑ a : Fin r, (cr a : ℚ) • vecQ (h a)) -
              (∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; rw [sub_smul]
          rw [hsub, hL, hR, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb k
        have hnot : ¬ k.1 < jw := by omega
        simp only [diff, hnot, ↓reduceDIte, sub_zero] at hd0
        exact Int.cast_eq_zero.mp hd0
      refine ⟨fun k => cr ⟨k.1, by omega⟩, ?_⟩
      rw [hcr]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw), cr a • h a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hcr_zero a (by have := (Finset.mem_filter.mp ha).2; omega), zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun _ _ => rfl)
    let Cset : Finset (Fin jw → ℤ) := Kw.attach.image fun x => (hcoef_ex x.1 x.2).choose
    have hcard_eq : Kw.card = Cset.card := by
      have h1 : Cset.card = Kw.attach.card := Finset.card_image_of_injOn fun x _ y _ heq => by
        apply Subtype.ext
        rw [(hcoef_ex x.1 x.2).choose_spec, (hcoef_ex y.1 y.2).choose_spec, heq]
      rw [h1, Finset.card_attach]
    rw [hcard_eq]
    refine r6CountOddAux_ge_card jw s' hs'_pos L (1000 * w) w T p hL_pos false Cset fun c hc => ?_
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc
    let c := (hcoef_ex x hx).choose
    have hx_eq : x = ∑ k : Fin jw, c k • hjf k := (hcoef_ex x hx).choose_spec
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hwx : l1Weight x ≤ w := (Finset.mem_filter.mp hx).2
    have hpar : (∑ k : Fin jw, (c k).natAbs) % 2 = 1 := by
      have hsum_mod : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = 1 := by
        have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hcongr : ∀ i : Fin a, ((x i : ℤ) : ZMod 2) = ((x i).natAbs : ZMod 2) := fun i => by
          rcases hx_ter i with h' | h' | h' <;> simp [h']
        have hm : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((l1Weight x : ℕ) : ZMod 2) := by
          unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => hcongr i
        rw [hm]
        obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hxO).2
        rw [hm']; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hsum_eq : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) := by
        have hZ : (∑ i : Fin a, x i : ℤ) = ∑ k : Fin jw, c k * (∑ i : Fin a, hjf k i) := by
          conv_lhs => rw [hx_eq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hZ]; push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_k : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = 1 := by
          have hk_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
          have hcongr : ∀ i : Fin a, ((hjf k i : ℤ) : ZMod 2) = ((hjf k i).natAbs : ZMod 2) := fun i => by
            dsimp only [hjf]; rcases hk_ter i with h' | h' | h' <;> rw [h'] <;> decide
          have hm : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = ((l1Weight (hjf k) : ℕ) : ZMod 2) := by
            unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => hcongr i
          rw [hm]
          obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).2
          rw [hm']; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        rw [← Int.cast_sum, hodd_k, mul_one]
        rcases Int.natAbs_eq (c k) with h' | h'
        · conv_lhs => rw [h']
          rw [Int.cast_natCast]
        · conv_lhs => rw [h']
          rw [Int.cast_neg, Int.cast_natCast]
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          exact hneg _
      have hsum_mod' : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 1 := hsum_eq ▸ hsum_mod
      have hdiv : ¬ (2 ∣ ∑ k : Fin jw, (c k).natAbs) := fun h2 => by
        have h0 : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2
        rw [h0] at hsum_mod'; exact zero_ne_one hsum_mod'
      omega
    have hquad : L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w := by
      have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
      have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ jw)
        (fun k => vecR (hjf k)) (fun k => (s' k : ℝ)) hs'_posR hnorm_hjf hℓ_pos hℓ_le1 hη (fun k => (c k : ℝ))
      have hcomb_eq : (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) = vecR x := by
        funext i; rw [hx_eq]; simp [vecR, Finset.sum_apply]
      rw [hcomb_eq, normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1] at hwq
      have hsq_eq : ∑ k : Fin jw, (s' k : ℝ) * (c k : ℝ) ^ 2 = ((∑ k : Fin jw, s' k * (c k).natAbs ^ 2 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hsq : ((c k).natAbs : ℝ) ^ 2 = (c k : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact hsq.symm
      rw [hsq_eq] at hwq
      have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
      have h1000 : ((L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) : ℕ) : ℝ) ≤ ((1000 * w : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h1000
    have hcoord : ∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p := fun i => by
      let cr : Fin r → ℝ := fun k => if hk : k.1 < jw then (c ⟨k.1, hk⟩ : ℝ) else 0
      have hcr := coeff_sq_le_of_gram_det (fun k => vecR (h k)) cr ⟨i.1, by omega⟩
      have hcombr : (∑ k : Fin r, cr k • vecR (h k)) = vecR x := by
        funext t; rw [hx_eq]
        simp only [vecR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < jw)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < jw), cr k * (h k t : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2, hjf])
      rw [hcombr, normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1] at hcr
      have hci : cr ⟨i.1, by omega⟩ = (c i : ℝ) := by simp [cr, i.2]
      rw [hci] at hcr
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_rc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hcr
      have hprod_erase : (s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ) = (p : ℝ) := by
        dsimp only [s', p]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun k => (sFn k : ℝ)) (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left hcr (le_of_lt (hs'_posR i))
      have hR : ((c i).natAbs ^ 2 * T * s' i : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hcsq : ((c i).natAbs ^ 2 : ℝ) = (c i : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
        have h1 : (s' i : ℝ) * ((c i : ℝ) ^ 2 * (T : ℝ)) ≤ (s' i : ℝ) * ((c i : ℝ) ^ 2 * (gramMat (fun k => vecR (h k))).det) := by
          gcongr
        have h2 : (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) ≤ (w : ℝ) * (p : ℝ) := by
          calc (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ))
              = (l1Weight x : ℝ) * ((s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) := by ring
            _ = (l1Weight x : ℝ) * (p : ℝ) := by rw [hprod_erase]
            _ ≤ (w : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hwxR (le_of_lt hp_pos)
        rw [hcsq]; linarith
      exact_mod_cast hR
    exact ⟨hpar, hquad, hcoord⟩
  have hchk_seq' : r6AbelSum nOdd dNum dDen Md1 ≤ dNum * 2 ^ nOdd := by
    have hlen_s : s.length = r := List.length_ofFn
    simpa only [nOdd, s, Ls, hlen_s] using hchk_seq
  have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
    (fun x hx => hO_wt x (hK_sub hx)) Md1 hcap_d1 hchk_seq'
  linarith

def pascalStep (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (row ++ [0]) (0 :: row)

def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pascalStep (pascalRow n)

private lemma pascalRow_len (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, pascalStep, ih]

private lemma pascalRow_getD (n k : ℕ) : (pascalRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [pascalRow]
  | succ n ih =>
    simp only [pascalRow, pascalStep]
    have hlen : (pascalRow n).length = n + 1 := pascalRow_len n
    have hget : ∀ (l1 l2 : List ℕ) (m : ℕ), l1.length = l2.length →
        (List.zipWith (· + ·) l1 l2).getD m 0 = l1.getD m 0 + l2.getD m 0 := by
      intro l1; induction l1 with
      | nil => intro l2 m hl; cases l2 <;> simp_all
      | cons a l1 ih1 =>
        intro l2 m hl; cases l2 with
        | nil => simp at hl
        | cons b l2 =>
          cases m with
          | zero => simp
          | succ m => simpa using ih1 l2 m (by simpa using hl)
    rw [hget _ _ k (by simp [hlen])]
    have hL : (pascalRow n ++ [0]).getD k 0 = (pascalRow n).getD k 0 := by
      by_cases hk : k < n + 1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlen, hk]
      · have h1 : (pascalRow n).length ≤ k := by omega
        by_cases hk1 : k = n + 1
        · subst hk1; simp [List.getD_eq_getElem?_getD, hlen]
        · have hge : 1 ≤ k - (pascalRow n).length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
            List.getElem?_eq_none (by simp; omega : ([0] : List ℕ).length ≤ k - (pascalRow n).length),
            List.getElem?_eq_none h1]
    rw [hL]
    cases k with
    | zero =>
      have h0 := ih 0
      rw [Nat.choose_zero_right] at h0
      simpa [List.getD_eq_getElem?_getD] using h0
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [List.getD_cons_succ, h1, h2]
      rw [← Nat.succ_eq_add_one k]
      rw [Nat.choose_succ_succ n k]
      omega

def countLe (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ≤ w then 1 + countLe w xs else countLe w xs

private lemma countLe_eq (w : ℕ) (s : List ℕ) :
    countLe w s = (s.filter (· ≤ w)).length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [countLe, List.filter_cons]
    by_cases h : x ≤ w <;> simp [h, ih]; omega

def abelWeightCoeff (nOdd dNum dDen w : ℕ) : ℕ :=
  if w < nOdd then (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
  else dNum + w * dDen

def mkOddPrecomp (a nOdd dNum dDen : ℕ) : List (ℕ × ℕ × ℕ) :=
  let comb := pascalRow a
  (List.range ((nOdd - 1) / 2)).map fun i =>
    let w := 2 * i + 3
    (w, 2 * comb.getD w 0, abelWeightCoeff nOdd dNum dDen w)

def abelPureKFastAux (s : List ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, abelAcc => abelAcc
  | (w, twoC, coeff) :: rest, supAcc, abelAcc =>
    let ju := countLe w s
    if ju == 0 then
      abelPureKFastAux s rest supAcc abelAcc
    else
      let supAcc' := supAcc + min (2 ^ ju) twoC
      let mw := min (2 ^ ju) supAcc'
      abelPureKFastAux s rest supAcc' (abelAcc + mw * coeff)

def abelSCFastAux (s Ls : List ℕ) (T p : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, abelAcc => abelAcc
  | (w, twoC, coeff) :: rest, supAcc, abelAcc =>
    let ju := countLe w s
    if ju == 0 then
      abelSCFastAux s Ls T p rest supAcc abelAcc
    else
      let supAcc' := supAcc + min (2 ^ ju) twoC
      let cu := min (2 ^ ju) supAcc'
      let L := Ls.getD ju 0
      let mw := if L == 0 then cu else min cu (r6CountOddAux (s.take ju) L (1000 * w) w T p false)
      abelSCFastAux s Ls T p rest supAcc' (abelAcc + mw * coeff)

def checkSeqProfileSCFast (T rhs p : ℕ)
    (pre : List (ℕ × ℕ × ℕ)) (s : List ℕ) : Bool :=
  if p ≤ T then true
  else if abelPureKFastAux s pre 0 0 ≤ rhs then true
  else if 4 * T < p then false
  else
    let r := s.length
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    decide (abelSCFastAux s Ls T p pre 0 0 ≤ rhs)

def checkProfileSCAuxFast (r a T rhs : ℕ)
    (pre : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCFast T rhs prodSf pre acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && decide (abelPureKFastAux (List.replicate (rem + 1) 3 ++ acc) pre 0 0 ≤ rhs) then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkProfileSCAuxFast r a T rhs pre rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Fast kernel-verified profile verifier equivalent to `checkProfileSC`. -/
def checkProfileSCFast (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecomp a nOdd dNum dDen
  checkProfileSCAuxFast r a T rhs pre r nOdd 0 1 []

private def supSumPrefix (a : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    let u := 2 * i + 3
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)).sum

private lemma r6AbelSum_eq_map_sum (nOdd dNum dDen : ℕ) (M : ℕ → ℕ) :
    ((List.range ((nOdd - 1) / 2)).map fun i =>
      let w := 2 * i + 3
      M w * abelWeightCoeff nOdd dNum dDen w).sum =
    r6AbelSum nOdd dNum dDen M := by
  unfold r6AbelSum
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc w => acc + f w) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun w => M w * abelWeightCoeff nOdd dNum dDen w
  have heq : (fun acc w => if w < nOdd then acc + M w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
        else acc + M w * (dNum + w * dDen)) = fun acc w => acc + f w := by
    funext acc w; dsimp only [f, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]
  rfl

private lemma cumKBound_eq_supSum (a : ℕ) (s : List ℕ) (k : ℕ) :
    cumKBound a s (2 * k + 3) =
      let jw := (s.filter (· ≤ 2 * k + 3)).length
      if jw == 0 then 0 else min (2 ^ jw) (supSumPrefix a s (k + 1)) := by
  unfold cumKBound supSumPrefix
  have h1 : (2 * k + 3 - 1) / 2 = k + 1 := by omega
  rw [h1]
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)
  have heq : (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) =
      fun acc u => acc + f u := by
    funext acc u; dsimp only [f]; split_ifs <;> omega
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]
  rfl

private lemma list_range_drop_cons {n k : ℕ} (hk : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  have hklen : k < (List.range n).length := by simp [hk]
  rw [← List.getElem_cons_drop hklen]
  simp

private lemma abelPureKFast_eq (a nOdd dNum dDen : ℕ) (s : List ℕ) :
    abelPureKFastAux s (mkOddPrecomp a nOdd dNum dDen) 0 0 =
      r6AbelSum nOdd dNum dDen (cumKBound a s) := by
  have hgen : ∀ m k supAcc abelAcc, k + m = (nOdd - 1) / 2 →
      supAcc = supSumPrefix a s k →
      abelPureKFastAux s ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
        abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
          let w := 2 * i + 3
          cumKBound a s w * abelWeightCoeff nOdd dNum dDen w).sum := by
    intro m
    induction m with
    | zero =>
      intro k supAcc abelAcc hkm hsup
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      have hdrop1 : (mkOddPrecomp a nOdd dNum dDen).drop k = [] := by
        apply List.drop_eq_nil_of_le
        simpa [mkOddPrecomp] using hk
      have hdrop2 : (List.range ((nOdd - 1) / 2)).drop k = [] := by
        apply List.drop_eq_nil_of_le; simpa using hk
      rw [hdrop1, hdrop2]
      simp [abelPureKFastAux]
    | succ m ih =>
      intro k supAcc abelAcc hkm hsup
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR : (List.range ((nOdd - 1) / 2)).drop k =
          k :: (List.range ((nOdd - 1) / 2)).drop (k + 1) := list_range_drop_cons hk_lt
      have hdropP : (mkOddPrecomp a nOdd dNum dDen).drop k =
          (2 * k + 3, 2 * (pascalRow a).getD (2 * k + 3) 0,
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]
        rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]
      dsimp only [abelPureKFastAux]
      have hju_eq : countLe (2 * k + 3) s = (s.filter (· ≤ 2 * k + 3)).length := countLe_eq _ s
      have hch_eq : (pascalRow a).getD (2 * k + 3) 0 = Nat.choose a (2 * k + 3) :=
        pascalRow_getD a (2 * k + 3)
      have hsup_succ :
          (if countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ countLe (2 * k + 3) s) (2 * (pascalRow a).getD (2 * k + 3) 0)) =
            supSumPrefix a s (k + 1) := by
        rw [hsup, hju_eq, hch_eq]
        unfold supSumPrefix
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju) (2 * (pascalRow a).getD (2 * k + 3) 0)) := by
        rw [cumKBound_eq_supSum, hju_eq, hch_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefix a s (k + 1) =
              supSumPrefix a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length) (2 * Nat.choose a (2 * k + 3)) := by
            unfold supSumPrefix
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            simp [hj0]
          simp [hj0, hs1]
      by_cases hj0 : (countLe (2 * k + 3) s == 0) = true
      · simp only [hj0, ↓reduceIte] at hsup_succ hcum_eq ⊢
        rw [ih (k + 1) supAcc abelAcc (by omega) hsup_succ, hcum_eq, zero_mul, zero_add]
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hsup_succ hcum_eq ⊢
        rw [ih (k + 1) _ _ (by omega) hsup_succ, hcum_eq, add_assoc]
  have h0 := hgen ((nOdd - 1) / 2) 0 0 0 (by simp) (by simp [supSumPrefix])
  simp only [List.drop_zero, zero_add] at h0
  rw [h0]
  exact r6AbelSum_eq_map_sum nOdd dNum dDen (cumKBound a s)

private lemma abelSCFast_eq (a nOdd dNum dDen T p : ℕ) (s Ls : List ℕ) :
    abelSCFastAux s Ls T p (mkOddPrecomp a nOdd dNum dDen) 0 0 =
      r6AbelSum nOdd dNum dDen (fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound a s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else min cu (r6CountOddAux (s.take jw) L (1000 * w) w T p false)) := by
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (r6CountOddAux (s.take jw) L (1000 * w) w T p false)
  have hgen : ∀ m k supAcc abelAcc, k + m = (nOdd - 1) / 2 →
      supAcc = supSumPrefix a s k →
      abelSCFastAux s Ls T p ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
        abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
          let w := 2 * i + 3
          Md1 w * abelWeightCoeff nOdd dNum dDen w).sum := by
    intro m
    induction m with
    | zero =>
      intro k supAcc abelAcc hkm hsup
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      have hdrop1 : (mkOddPrecomp a nOdd dNum dDen).drop k = [] := by
        apply List.drop_eq_nil_of_le; simpa [mkOddPrecomp] using hk
      have hdrop2 : (List.range ((nOdd - 1) / 2)).drop k = [] := by
        apply List.drop_eq_nil_of_le; simpa using hk
      rw [hdrop1, hdrop2]; simp [abelSCFastAux]
    | succ m ih =>
      intro k supAcc abelAcc hkm hsup
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR : (List.range ((nOdd - 1) / 2)).drop k =
          k :: (List.range ((nOdd - 1) / 2)).drop (k + 1) := list_range_drop_cons hk_lt
      have hdropP : (mkOddPrecomp a nOdd dNum dDen).drop k =
          (2 * k + 3, 2 * (pascalRow a).getD (2 * k + 3) 0,
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]
        rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]
      dsimp only [abelSCFastAux]
      have hju_eq : countLe (2 * k + 3) s = (s.filter (· ≤ 2 * k + 3)).length := countLe_eq _ s
      have hch_eq : (pascalRow a).getD (2 * k + 3) 0 = Nat.choose a (2 * k + 3) :=
        pascalRow_getD a (2 * k + 3)
      have hsup_succ :
          (if countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ countLe (2 * k + 3) s) (2 * (pascalRow a).getD (2 * k + 3) 0)) =
            supSumPrefix a s (k + 1) := by
        rw [hsup, hju_eq, hch_eq]
        unfold supSumPrefix
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju) (2 * (pascalRow a).getD (2 * k + 3) 0)) := by
        rw [cumKBound_eq_supSum, hju_eq, hch_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefix a s (k + 1) =
              supSumPrefix a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length) (2 * Nat.choose a (2 * k + 3)) := by
            unfold supSumPrefix
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            simp [hj0]
          simp [hj0, hs1]
      by_cases hj0 : (countLe (2 * k + 3) s == 0) = true
      · simp only [hj0, ↓reduceIte] at hsup_succ ⊢
        have hMd0 : Md1 (2 * k + 3) = 0 := by
          dsimp only [Md1]; rw [← hju_eq]; simp [hj0]
        rw [ih (k + 1) supAcc abelAcc (by omega) hsup_succ, hMd0, zero_mul, zero_add]
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hsup_succ hcum_eq ⊢
        have hMd_eq : Md1 (2 * k + 3) =
            let ju := countLe (2 * k + 3) s
            let cu := min (2 ^ ju) (supAcc + min (2 ^ ju) (2 * (pascalRow a).getD (2 * k + 3) 0))
            let L := Ls.getD ju 0
            if L == 0 then cu
            else min cu (r6CountOddAux (s.take ju) L (1000 * (2 * k + 3)) (2 * k + 3) T p false) := by
          dsimp only [Md1]
          rw [← hju_eq, hcum_eq]
          simp [hj0]
        rw [ih (k + 1) _ _ (by omega) hsup_succ, hMd_eq, add_assoc]
  have h0 := hgen ((nOdd - 1) / 2) 0 0 0 (by simp) (by simp [supSumPrefix])
  simp only [List.drop_zero, zero_add] at h0
  rw [h0]
  exact r6AbelSum_eq_map_sum nOdd dNum dDen Md1

private lemma cumKBound_mono_filter (a : ℕ) {s1 s2 : List ℕ}
    (hs : ∀ u, (s1.filter (· ≤ u)).length ≤ (s2.filter (· ≤ u)).length) (w : ℕ) :
    cumKBound a s1 w ≤ cumKBound a s2 w := by
  unfold cumKBound
  have hfold_mono : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc u => acc + f1 u) i1 ≤ l.foldl (fun acc u => acc + f2 u) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun u =>
    let ju := (s1.filter (· ≤ u)).length; if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)
  let f2 : ℕ → ℕ := fun u =>
    let ju := (s2.filter (· ≤ u)).length; if ju == 0 then 0 else min (2 ^ ju) (2 * Nat.choose a u)
  have hf : ∀ u, f1 u ≤ f2 u := fun u => by
    dsimp only [f1, f2]
    have hu := hs u
    by_cases h1 : (s1.filter (· ≤ u)).length = 0
    · simp [h1]
    · have h2 : (s2.filter (· ≤ u)).length ≠ 0 := by omega
      simp only [h1, h2, beq_iff_eq, ↓reduceIte]
      exact min_le_min (Nat.pow_le_pow_right (by omega) hu) le_rfl
  have hsup1 : ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
      let ju := (s1.filter (· ≤ u)).length; if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) 0 ≤
      ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
        let ju := (s2.filter (· ≤ u)).length; if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) 0 := by
    have he1 : (fun acc u => let ju := (s1.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) = fun acc u => acc + f1 u := by
      funext acc u; dsimp only [f1]; split_ifs <;> omega
    have he2 : (fun acc u => let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * Nat.choose a u)) = fun acc u => acc + f2 u := by
      funext acc u; dsimp only [f2]; split_ifs <;> omega
    rw [he1, he2]
    exact hfold_mono _ f1 f2 0 0 le_rfl hf
  by_cases hw1 : (s1.filter (· ≤ w)).length = 0
  · simp [hw1]
  · have hw2 : (s2.filter (· ≤ w)).length ≠ 0 := by have := hs w; omega
    simp only [hw1, hw2, beq_iff_eq, ↓reduceIte]
    simp only [beq_iff_eq] at hsup1
    exact min_le_min (Nat.pow_le_pow_right (by omega) (hs w)) hsup1

private lemma filter_append_replicate_three {rem : ℕ} (w : ℕ) (hw : 3 ≤ w) (acc : List ℕ) (u : ℕ) :
    (((List.replicate rem 3 ++ (w :: acc)).filter (· ≤ u)).length) ≤
      (((List.replicate (rem + 1) 3 ++ acc).filter (· ≤ u)).length) := by
  simp only [List.filter_append, List.length_append, List.filter_cons, List.replicate_succ]
  by_cases hwu : w ≤ u
  · have h3u : 3 ≤ u := by omega
    simp [hwu, h3u]; omega
  · simp only [hwu, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

private lemma r6AbelSum_mono {nOdd dNum dDen : ℕ} {M1 M2 : ℕ → ℕ}
    (hM : ∀ w, M1 w ≤ M2 w) :
    r6AbelSum nOdd dNum dDen M1 ≤ r6AbelSum nOdd dNum dDen M2 := by
  unfold r6AbelSum
  have hfold : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc w => acc + f1 w) i1 ≤ l.foldl (fun acc w => acc + f2 w) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun w => M1 w * abelWeightCoeff nOdd dNum dDen w
  let f2 : ℕ → ℕ := fun w => M2 w * abelWeightCoeff nOdd dNum dDen w
  have he1 : (fun acc w => if w < nOdd then acc + M1 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M1 w * (dNum + w * dDen)) = fun acc w => acc + f1 w := by
    funext acc w; dsimp only [f1, abelWeightCoeff]; split_ifs <;> ring_nf
  have he2 : (fun acc w => if w < nOdd then acc + M2 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M2 w * (dNum + w * dDen)) = fun acc w => acc + f2 w := by
    funext acc w; dsimp only [f2, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [he1, he2]
  exact hfold _ f1 f2 0 0 le_rfl fun w => Nat.mul_le_mul_right _ (hM w)

private lemma checkProfileSCAux_true_of_pureK_le (r a T dNum dDen nOdd : ℕ)
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1) :
    ∀ rem maxW sumSf prodSf acc,
      r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ acc)) ≤ dNum * 2 ^ nOdd →
      checkProfileSCAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true := by
  intro rem
  induction rem with
  | zero =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCAux
    by_cases hskip : (sumSf < a || prodSf ≤ T) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
      · simp only [hodd, ↓reduceIte]
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        unfold checkSeqProfileSC
        simp only [List.replicate_zero, List.nil_append] at hpure
        dsimp only
        rw [← hnOdd]
        by_cases hpT : acc.foldl (· * ·) 1 ≤ T
        · simp [hpT]
        · simp [hpT, hpure]
  | succ rem ih =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCAux
    by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · simp [hpr]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro i hi
      have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
      have hw3 : 3 ≤ maxW - 2 * i := by omega
      refine ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) ?_
      exact le_trans (r6AbelSum_mono (cumKBound_mono_filter a (filter_append_replicate_three _ hw3 acc))) hpure

theorem checkProfileSC_of_fast {r a T dNum dDen : ℕ}
    (h : checkProfileSCFast r a T dNum dDen = true) :
    checkProfileSC r a T dNum dDen = true := by
  unfold checkProfileSCFast at h
  unfold checkProfileSC
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      prodSf = acc.prod →
      checkProfileSCAuxFast r a T (dNum * 2 ^ nOdd)
        (mkOddPrecomp a nOdd dNum dDen) rem maxW sumSf prodSf acc = true →
      checkProfileSCAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true := by
    intro rem
    induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hprod hf
      unfold checkProfileSCAuxFast at hf
      unfold checkProfileSCAux
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          unfold checkSeqProfileSCFast at hf
          unfold checkSeqProfileSC
          have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod, hprod]
          dsimp only at hf ⊢
          rw [hfp]
          have hno : (if a % 2 == 1 then a else a - 1) = nOdd := rfl
          rw [hno, abelPureKFast_eq, abelSCFast_eq a nOdd dNum dDen T prodSf acc] at *
          exact hf
    | succ rem ih =>
      intro maxW sumSf prodSf acc hprod hf
      unfold checkProfileSCAuxFast at hf
      unfold checkProfileSCAux
      by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
      · simp [hpr]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hpk : (decide (rem + 1 ≤ 2) &&
            decide (abelPureKFastAux (List.replicate (rem + 1) 3 ++ acc)
              (mkOddPrecomp a nOdd dNum dDen) 0 0 ≤ dNum * 2 ^ nOdd)) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpk
          rw [abelPureKFast_eq] at hpk
          have hres := checkProfileSCAux_true_of_pureK_le r a T dNum dDen nOdd rfl (rem + 1) maxW sumSf prodSf acc hpk.2
          unfold checkProfileSCAux at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hf
          rw [List.all_eq_true] at hf ⊢
          intro i hi
          refine ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) ?_ (hf i hi)
          rw [List.prod_cons, hprod, mul_comm]
  exact haux r nOdd 0 1 [] rfl h

end ProfileCaps

section VerifiedCaps

/-- Sanity check certificate for Theorem K on `n = 2, r = 1` (`v_0 = v_1`, `H = [[1, -1]]`). -/
def thmKDemoCert : ThmKCert :=
  { beta := [1, 5]
    bCos := [mkRat 75 8, mkRat 25 2, mkRat 25 8]
    yCut := mkRat (-3) 5
    xHi := mkRat 21 10
    pivots := [0]
    aInv := [[1]]
    wTerms := [([0, 0], 10), ([1, 0], -15), ([2, 0], 6), ([3, 0], -1)] }

theorem thmKDemoCert_ok :
    checkThmKCert 2 1 (fun _ => ![1, -1]) thmKDemoCert = true := by
  decide +kernel

/-- Lookup `(a, T)` in an association list, returning `0` if absent. -/
def lookupCap (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: ts => if a == k then v else lookupCap a ts

/-- Exact profile Gram-determinant caps (`n = 17`, `r = 4..11`, `a = r+1..17`),
computed by `scripts/gen_sc_scp_caps.py` at `rieszDelta 17 ≥ 7581/1000`. -/
def scCap17 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 375), (8, 315), (9, 315), (10, 315), (11, 297), (12, 297), (13, 351), (14, 351), (15, 405), (16, 405), (17, 459)]
  | 5 => lookupCap a [(6, 1125), (7, 2625), (8, 3125), (9, 2835), (10, 2835), (11, 2835), (12, 3267), (13, 3861), (14, 4563), (15, 5265), (16, 6075), (17, 6885)]
  | 6 => lookupCap a [(7, 15625), (8, 21875), (9, 60025), (10, 60025), (11, 60025), (12, 60025), (13, 56875), (14, 59319), (15, 68445), (16, 91125), (17, 103275)]
  | 7 => lookupCap a [(8, 153125), (9, 540225), (10, 756315), (11, 823543), (12, 823543), (13, 823543), (14, 823543), (15, 889785), (16, 1366875), (17, 1549125)]
  | 8 => lookupCap a [(9, 5294205), (10, 6806835), (11, 7411887), (12, 33480783), (13, 33480783), (14, 33480783), (15, 33480783), (16, 33480783), (17, 33480783)]
  | 9 => lookupCap a [(10, 61261515), (11, 66706983), (12, 301327047), (13, 368288613), (14, 368288613), (15, 435250179), (16, 435250179), (17, 473513931)]
  | 10 => lookupCap a [(11, 600362847), (12, 3314597517), (13, 3917251611), (14, 6051754863), (15, 16505633837), (16, 16505633837), (17, 16505633837)]
  | 11 => lookupCap a [(12, 36460572687), (13, 43089767721), (14, 77812273803), (15, 247584507555), (16, 247584507555), (17, 280595775229)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 18`, `r = 4..11`, `a = r+1..18`),
computed by `scripts/gen_sc_scp_caps.py` at `rieszDelta 18 ≥ 8956/1000`. -/
def scCap18 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 375), (8, 375), (9, 375), (10, 375), (11, 297), (12, 297), (13, 351), (14, 351), (15, 405), (16, 405), (17, 459), (18, 459)]
  | 5 => lookupCap a [(6, 1125), (7, 2625), (8, 3125), (9, 2835), (10, 2835), (11, 2835), (12, 3267), (13, 3861), (14, 4563), (15, 5265), (16, 6075), (17, 6885), (18, 7803)]
  | 6 => lookupCap a [(7, 15625), (8, 21875), (9, 42875), (10, 42875), (11, 42875), (12, 42875), (13, 42471), (14, 59319), (15, 68445), (16, 91125), (17, 103275), (18, 132651)]
  | 7 => lookupCap a [(8, 153125), (9, 540225), (10, 540225), (11, 756315), (12, 756315), (13, 756315), (14, 771147), (15, 889785), (16, 1366875), (17, 1549125), (18, 2255067)]
  | 8 => lookupCap a [(9, 5294205), (10, 4862025), (11, 7411887), (12, 33480783), (13, 33480783), (14, 33480783), (15, 33480783), (16, 33480783), (17, 33480783), (18, 38336139)]
  | 9 => lookupCap a [(10, 43758225), (11, 66706983), (12, 301327047), (13, 368288613), (14, 368288613), (15, 435250179), (16, 435250179), (17, 473513931), (18, 651714363)]
  | 10 => lookupCap a [(11, 600362847), (12, 3314597517), (13, 3917251611), (14, 4951435797), (15, 16505633837), (16, 16505633837), (17, 16505633837), (18, 16505633837)]
  | 11 => lookupCap a [(12, 36460572687), (13, 43089767721), (14, 63664587657), (15, 247584507555), (16, 247584507555), (17, 280595775229), (18, 280595775229)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 19`, `r = 4..11`, `a = r+1..19`),
computed by `scripts/gen_sc_scp_caps.py` at `rieszDelta 19 ≥ 10431/1000`. -/
def scCap19 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 189), (8, 189), (9, 243), (10, 243), (11, 297), (12, 297), (13, 297), (14, 297), (15, 351), (16, 351), (17, 405), (18, 405), (19, 459)]
  | 5 => lookupCap a [(6, 1125), (7, 2625), (8, 2205), (9, 2625), (10, 2625), (11, 2673), (12, 3267), (13, 3861), (14, 3861), (15, 4455), (16, 5265), (17, 5967), (18, 6885), (19, 7695)]
  | 6 => lookupCap a [(7, 15625), (8, 15435), (9, 39375), (10, 39375), (11, 37125), (12, 37125), (13, 42471), (14, 59319), (15, 68445), (16, 78975), (17, 89505), (18, 117045), (19, 130815)]
  | 7 => lookupCap a [(8, 108045), (9, 420175), (10, 540225), (11, 756315), (12, 756315), (13, 756315), (14, 756315), (15, 889785), (16, 1184625), (17, 1342575), (18, 1989765), (19, 2223855)]
  | 8 => lookupCap a [(9, 3781575), (10, 4862025), (11, 7411887), (12, 15752961), (13, 15752961), (14, 15752961), (15, 15752961), (16, 17769375), (17, 23236875), (18, 33826005), (19, 37805535)]
  | 9 => lookupCap a [(10, 43758225), (11, 66706983), (12, 263063295), (13, 301327047), (14, 368288613), (15, 358722675), (16, 358722675), (17, 358722675), (18, 559607373), (19, 642694095)]
  | 10 => lookupCap a [(11, 600362847), (12, 2711943423), (13, 3917251611), (14, 4706920449), (15, 11623211721), (16, 11623211721), (17, 11623211721), (18, 11623211721), (19, 11623211721)]
  | 11 => lookupCap a [(12, 29831377653), (13, 43089767721), (14, 61189965837), (15, 247584507555), (16, 247584507555), (17, 275879879847), (18, 275879879847), (19, 269916805521)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 20`, `r = 4..11`, `a = r+1..20`),
computed by `scripts/gen_sc_scp_caps.py` at `rieszDelta 20 ≥ 12008/1000`. -/
def scCap20 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 189), (8, 189), (9, 225), (10, 225), (11, 297), (12, 297), (13, 297), (14, 297), (15, 351), (16, 351), (17, 405), (18, 405), (19, 459), (20, 459)]
  | 5 => lookupCap a [(6, 1125), (7, 3125), (8, 2205), (9, 2025), (10, 2025), (11, 2625), (12, 3125), (13, 3267), (14, 3861), (15, 4455), (16, 5265), (17, 5967), (18, 6885), (19, 7695), (20, 8721)]
  | 6 => lookupCap a [(7, 15625), (8, 15435), (9, 42875), (10, 39375), (11, 37125), (12, 37125), (13, 37125), (14, 50193), (15, 57915), (16, 78975), (17, 89505), (18, 117045), (19, 130815), (20, 165699)]
  | 7 => lookupCap a [(8, 108045), (9, 352947), (10, 540225), (11, 756315), (12, 756315), (13, 756315), (14, 756315), (15, 752895), (16, 1184625), (17, 1342575), (18, 1989765), (19, 2223855), (20, 3148281)]
  | 8 => lookupCap a [(9, 2701125), (10, 4862025), (11, 7411887), (12, 11160261), (13, 10706059), (14, 10706059), (15, 10706059), (16, 17769375), (17, 20138625), (18, 33826005), (19, 37805535), (20, 59817339)]
  | 9 => lookupCap a [(10, 43758225), (11, 66706983), (12, 301327047), (13, 301327047), (14, 301327047), (15, 301327047), (16, 301327047), (17, 301327047), (18, 575042085), (19, 642694095), (20, 1136529441)]
  | 10 => lookupCap a [(11, 600362847), (12, 2711943423), (13, 3917251611), (14, 4501536501), (15, 7502560835), (16, 7502560835), (17, 7502560835), (18, 9509900499), (19, 10503585169), (20, 21594059379)]
  | 11 => lookupCap a [(12, 29831377653), (13, 43089767721), (14, 58519974513), (15, 184679919567), (16, 214573239881), (17, 214573239881), (18, 214573239881), (19, 214573239881), (20, 389061369015)]
  | _ => 0

/-- Check `checkProfileSCFast r a (capFn r a) dNum dDen` across all `a ∈ {r + 1, ..., n}`. -/
def checkCapRowRange (n r dNum dDen : ℕ) (capFn : ℕ → ℕ → ℕ) : Bool :=
  ((List.range (n + 1)).drop (r + 1)).all fun a =>
    checkProfileSCFast r a (capFn r a) dNum dDen

lemma checkProfileSC_of_rowRange {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapRowRange n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :
    checkProfileSC r a (capFn r a) dNum dDen = true := by
  unfold checkCapRowRange at hrow
  have ha : a ∈ (List.range (n + 1)).drop (r + 1) := by
    refine List.mem_iff_getElem.mpr ⟨a - (r + 1), by simp; omega, ?_⟩
    simp; omega
  exact checkProfileSC_of_fast (List.all_eq_true.mp hrow a ha)

theorem scCap17_r4_ok : checkCapRowRange 17 4 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r5_ok : checkCapRowRange 17 5 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r6_ok : checkCapRowRange 17 6 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r7_ok : checkCapRowRange 17 7 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r8_ok : checkCapRowRange 17 8 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r9_ok : checkCapRowRange 17 9 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r10_ok : checkCapRowRange 17 10 7581 1000 scCap17 = true := by decide +kernel
theorem scCap17_r11_ok : checkCapRowRange 17 11 7581 1000 scCap17 = true := by decide +kernel

theorem scCap18_r4_ok : checkCapRowRange 18 4 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r5_ok : checkCapRowRange 18 5 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r6_ok : checkCapRowRange 18 6 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r7_ok : checkCapRowRange 18 7 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r8_ok : checkCapRowRange 18 8 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r9_ok : checkCapRowRange 18 9 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r10_ok : checkCapRowRange 18 10 8956 1000 scCap18 = true := by decide +kernel
theorem scCap18_r11_ok : checkCapRowRange 18 11 8956 1000 scCap18 = true := by decide +kernel

theorem scCap19_r4_ok : checkCapRowRange 19 4 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r5_ok : checkCapRowRange 19 5 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r6_ok : checkCapRowRange 19 6 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r7_ok : checkCapRowRange 19 7 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r8_ok : checkCapRowRange 19 8 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r9_ok : checkCapRowRange 19 9 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r10_ok : checkCapRowRange 19 10 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r11_ok : checkCapRowRange 19 11 10431 1000 scCap19 = true := by decide +kernel

theorem scCap20_r4_ok : checkCapRowRange 20 4 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r5_ok : checkCapRowRange 20 5 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r6_ok : checkCapRowRange 20 6 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r7_ok : checkCapRowRange 20 7 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r8_ok : checkCapRowRange 20 8 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r9_ok : checkCapRowRange 20 9 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r10_ok : checkCapRowRange 20 10 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r11_ok : checkCapRowRange 20 11 12008 1000 scCap20 = true := by decide +kernel

theorem checkProfileSC_scCap17 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17) :
    checkProfileSC r a (scCap17 r a) 7581 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap17_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap17_r11_ok hra han

theorem checkProfileSC_scCap18 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18) :
    checkProfileSC r a (scCap18 r a) 8956 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap18_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap18_r11_ok hra han

theorem checkProfileSC_scCap19 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19) :
    checkProfileSC r a (scCap19 r a) 10431 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap19_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r11_ok hra han

theorem checkProfileSC_scCap20 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20) :
    checkProfileSC r a (scCap20 r a) 12008 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap20_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r11_ok hra han

/-- Unconditional Gram-determinant bound at `n = 17` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..17`. -/
theorem rankR_det_le_scCap17 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 17 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap17 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap17 hr4 hr11 hra han)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Unconditional Gram-determinant bound at `n = 18` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..18`. -/
theorem rankR_det_le_scCap18 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 18 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap18 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap18 hr4 hr11 hra han)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Unconditional Gram-determinant bound at `n = 19` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..19`. -/
theorem rankR_det_le_scCap19 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 19 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap19 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap19 hr4 hr11 hra han)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Unconditional Gram-determinant bound at `n = 20` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..20`. -/
theorem rankR_det_le_scCap20 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 20 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap20 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap20 hr4 hr11 hra han)
    (by have h := rieszDelta_twenty_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Every `n = 18` `SC` cap in `scCap18` satisfies (strictly dominates) Silver's `SC` thresholds. -/
theorem scCap18_silver_sc_le :
    (∀ a, 8 ≤ a → a ≤ 12 → scCap18 5 a ≤ 4375) ∧
    scCap18 6 8 ≤ 30625 ∧
    (∀ a, 9 ≤ a → a ≤ 14 → scCap18 6 a ≤ 60025) ∧
    scCap18 7 8 ≤ 214375 ∧
    (∀ a, 9 ≤ a → a ≤ 10 → scCap18 7 a ≤ 823543) ∧
    (∀ a, 11 ≤ a → a ≤ 14 → scCap18 7 a ≤ 1058841) := by
  decide +kernel

end VerifiedCaps

end LonelyRunner.RelationCaps
