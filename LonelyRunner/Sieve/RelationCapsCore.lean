module

public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.RelationRankTierB
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.RelationRankLow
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


/-! ## §2b. Sound `mOut = n - a ≥ 0` Theorem-K / Ternary-SOS Refutation Certificates -/

section TheoremKMOut

/-- Single sum-of-squares term `weight * |∑_{(m, c) ∈ pairs} c * exp(2π i (m · u))|²` (`weight ≥ 0`). -/
structure SosTermQ where
  weight : ℚ
  pairs : List (List ℤ × ℤ)
  deriving Repr, DecidableEq

/-- Exact rational `mOut = n - a ≥ 0` Ternary-Riesz SOS refutation certificate for `(n, r, a)`,
matching `tools/genum/src/thmk_mout.rs::ThmKMOutCert` bit-for-bit. -/
structure ThmKMOutCert where
  ker : List (List ℤ)
  kPivots : List ℕ
  kAInv : List (List ℤ)
  kDet : ℤ
  xHi : ℚ
  yCut : ℚ
  tVal : ℚ
  fgTern : List (List ℤ × ℚ × ℚ)
  sosF : List SosTermQ
  sosG : List SosTermQ
  strips : List (List SosTermQ × List SosTermQ)
  deriving Repr, DecidableEq

/-- Negate an integer frequency vector. -/
def vecNegZ (a : List ℤ) : List ℤ := a.map (- ·)

/-- Lexicographic strict comparison on `List ℤ`. -/
def vecLtZ : List ℤ → List ℤ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else vecLtZ as bs

/-- Matrix-vector product `ker * h` over `ℤ`. -/
def kerMulVecZ (ker : List (List ℤ)) (h : List ℤ) : List ℤ :=
  ker.map fun row => (List.zipWith (· * ·) row h).sum

/-- Check whether an integer vector is all zeros. -/
def isZeroVecZ (v : List ℤ) : Bool := v.all (· == 0)

/-- Merge adjacent equal frequencies in a sorted `List (List ℤ × ℚ)` and drop zero coefficients. -/
def mergeSortedTrigQ (ps : List (List ℤ × ℚ)) : List (List ℤ × ℚ) :=
  match ps with
  | [] => []
  | [(fr, c)] => if c == 0 then [] else [(fr, c)]
  | (fr1, c1) :: (fr2, c2) :: rest =>
    if fr1 == fr2 then
      mergeSortedTrigQ ((fr1, c1 + c2) :: rest)
    else if c1 == 0 then
      mergeSortedTrigQ ((fr2, c2) :: rest)
    else
      (fr1, c1) :: mergeSortedTrigQ ((fr2, c2) :: rest)
termination_by ps.length

/-- Canonicalize a trigonometric polynomial `List (List ℤ × ℚ)` by sorting and merging equal frequencies. -/
def normalizeTrigPolyQ (ps : List (List ℤ × ℚ)) : List (List ℤ × ℚ) :=
  mergeSortedTrigQ (ps.mergeSort fun a b => !vecLtZ b.1 a.1)

/-- Exact polynomial equality after normalization. -/
def trigPolyEqQ (p q : List (List ℤ × ℚ)) : Bool :=
  normalizeTrigPolyQ p == normalizeTrigPolyQ q

/-- Expand a list of `SosTermQ` terms into raw `(freq, coeff)` pairs. -/
def expandSosTermsQ (dKer : ℕ) (sos : List SosTermQ) : List (List ℤ × ℚ) :=
  sos.flatMap fun st =>
    st.pairs.flatMap fun (mi, ci) =>
      st.pairs.flatMap fun (mj, cj) =>
        if mi.length == dKer && mj.length == dKer then
          let c : ℚ := st.weight * ((ci * cj : ℤ) : ℚ)
          if c == 0 then [] else [(vecSubZ mi mj, c)]
        else []

/-- Multiply a trigonometric polynomial `ps` by `cos(2π k_i · u) - yCut`. -/
def mulCosSubYCutQ (ki : List ℤ) (yCut : ℚ) (ps : List (List ℤ × ℚ)) : List (List ℤ × ℚ) :=
  ps.flatMap fun (fr, c) =>
    let halfC := c * mkRat 1 2
    [(vecAddZ fr ki, halfC), (vecSubZ fr ki, halfC), (fr, -(yCut * c))]

/-- Check `kAInv * ker[:, kPivots] = kDet * I_{dKer}` with `0 < kDet`. -/
def checkKerFullRankQ (dKer a : ℕ) (ker : List (List ℤ)) (kPivots : List ℕ)
    (kAInv : List (List ℤ)) (kDet : ℤ) : Bool :=
  decide (0 < kDet) &&
  (ker.length == dKer) &&
  (ker.all (·.length == a)) &&
  (kPivots.length == dKer) &&
  (kPivots.all (· < a)) &&
  (kAInv.length == dKer) &&
  (kAInv.all (·.length == dKer)) &&
  ((List.finRange dKer).all fun i =>
    (List.finRange dKer).all fun j =>
      let pj := kPivots.getD j.1 0
      let entry : ℤ := ((List.finRange dKer).map fun k =>
        (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD pj 0).sum
      entry == if i == j then kDet else 0)

/-- Build projected `(fProj, gProj, dProj)` from `fgTern` and `ker`. -/
def fgTernProjectQ (ker : List (List ℤ)) (tVal : ℚ) (fgTern : List (List ℤ × ℚ × ℚ)) :
    List (List ℤ × ℚ) × List (List ℤ × ℚ) × List (List ℤ × ℚ) :=
  let fProj := fgTern.flatMap fun (h, fh, _) =>
    let kh := kerMulVecZ ker h
    if h.all (· == 0) then [(kh, fh)] else [(kh, fh), (vecNegZ kh, fh)]
  let gProj := fgTern.flatMap fun (h, _, gh) =>
    let kh := kerMulVecZ ker h
    if h.all (· == 0) then [(kh, gh)] else [(kh, gh), (vecNegZ kh, gh)]
  let dProj := fgTern.flatMap fun (h, fh, gh) =>
    let kh := kerMulVecZ ker h
    let dh := gh - tVal * fh
    if h.all (· == 0) then [(kh, dh)] else [(kh, dh), (vecNegZ kh, dh)]
  (fProj, gProj, dProj)

/-- Compute `mainObj = ∑_{h ∈ span H} mult(h) * (g_h + (mOut - tVal) * f_h)`. -/
def fgTernMainObjQ (ker : List (List ℤ)) (mOut : ℕ) (tVal : ℚ)
    (fgTern : List (List ℤ × ℚ × ℚ)) : ℚ :=
  let mOutSubT : ℚ := (mOut : ℚ) - tVal
  (fgTern.map fun (h, fh, gh) =>
    let kh := kerMulVecZ ker h
    if isZeroVecZ kh then
      let mult : ℚ := if h.all (· == 0) then 1 else 2
      mult * (gh + mOutSubT * fh)
    else 0).sum

/-- Check every `fgTern` entry is ternary, canonical, and satisfies all `mOut` even/odd `wo` bounds. -/
def checkFGTernAllQ (a mOut : ℕ) (ker : List (List ℤ)) (tVal : ℚ)
    (fgTern : List (List ℤ × ℚ × ℚ)) : Bool :=
  let maxE := if mOut % 2 == 0 then mOut else mOut - 1
  let maxO := if mOut % 2 == 1 then mOut else mOut - 1
  let mOutSubT : ℚ := (mOut : ℚ) - tVal
  fgTern.all fun (h, fh, gh) =>
    (h.length == a) &&
    (h.all fun x => x == -1 || x == 0 || x == 1) &&
    let wt := (h.map Int.natAbs).sum
    let inSpan := isZeroVecZ (kerMulVecZ ker h)
    if wt % 2 == 0 then
      let wMin := if wt == 0 || inSpan then 2 else 0
      (decide (wMin ≤ mOut) → decide (gh + (mOutSubT - 2 * (wMin : ℚ)) * fh ≤ 0)) &&
      (decide (maxE ≤ mOut) → decide (gh + (mOutSubT - 2 * (maxE : ℚ)) * fh ≤ 0))
    else if mOut ≥ 1 then
      decide (0 ≤ gh + (mOutSubT - 2 * (1 : ℚ)) * fh) &&
      (decide (maxO ≤ mOut) → decide (0 ≤ gh + (mOutSubT - 2 * (maxO : ℚ)) * fh))
    else true

/-- Complete pure-kernel verifier for sound `mOut = n - a ≥ 0` Ternary-Riesz SOS certificates. -/
def checkThmKMOutCert (n r a : ℕ) (cert : ThmKMOutCert) : Bool :=
  let dKer := a - r
  let mOut := n - a
  decide (2 ≤ n) &&
  decide (r < a) &&
  decide (a ≤ n) &&
  checkKerFullRankQ dKer a cert.ker cert.kPivots cert.kAInv cert.kDet &&
  decide (0 < cert.xHi) &&
  decide (cert.xHi ≤ mkRat 3141592 1000000) &&
  decide (2 * mkRat 3141593 1000000 ≤ cert.xHi * ((n : ℚ) + 1)) &&
  decide (cert.yCut < 1) &&
  decide (cert.yCut ≤ 1 - cert.xHi ^ 2 * mkRat 1 2 + cert.xHi ^ 4 * mkRat 1 24 - cert.xHi ^ 6 * mkRat 1 720) &&
  decide (cert.tVal * (1 - cert.yCut) = 1 + cert.yCut) &&
  checkFGTernAllQ a mOut cert.ker cert.tVal cert.fgTern &&
  decide (fgTernMainObjQ cert.ker mOut cert.tVal cert.fgTern < 0) &&
  (cert.sosF.all fun st => decide (0 ≤ st.weight)) &&
  (cert.sosG.all fun st => decide (0 ≤ st.weight)) &&
  (cert.strips.length == a) &&
  let (fProj, gProj, dProj) := fgTernProjectQ cert.ker cert.tVal cert.fgTern
  trigPolyEqQ fProj (expandSosTermsQ dKer cert.sosF) &&
  trigPolyEqQ gProj (expandSosTermsQ dKer cert.sosG) &&
  ((List.finRange a).all fun i =>
    let (sTerms, pTerms) := cert.strips.getD i.1 ([], [])
    let ki := cert.ker.map fun row => row.getD i.1 0
    (sTerms.all fun st => decide (0 ≤ st.weight)) &&
    (pTerms.all fun st => decide (0 ≤ st.weight)) &&
    trigPolyEqQ dProj (expandSosTermsQ dKer sTerms ++ mulCosSubYCutQ ki cert.yCut (expandSosTermsQ dKer pTerms)))

private noncomputable def freqDotZ {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℝ :=
  ∑ d : Fin dKer, (m.getD d.1 0 : ℝ) * u d

private noncomputable def cExpZ {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * freqDotZ m u : ℝ) * Complex.I)

private noncomputable def evalTrigQ {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) : ℂ :=
  (ps.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum

private lemma evalTrigQ_append {dKer : ℕ} (p q : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (p ++ q) u = evalTrigQ p u + evalTrigQ q u := by
  simp [evalTrigQ]

private lemma evalTrigQ_perm {dKer : ℕ} {p q : List (List ℤ × ℚ)} (h : p.Perm q)
    (u : Fin dKer → ℝ) : evalTrigQ p u = evalTrigQ q u :=
  (h.map _).sum_eq

private lemma evalTrigQ_mergeSorted {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (mergeSortedTrigQ ps) u = evalTrigQ ps u := by
  induction hn : ps.length using Nat.strong_induction_on generalizing ps with
  | _ m ih =>
    match ps with
    | [] => simp [mergeSortedTrigQ]
    | [(fr, c)] =>
      unfold mergeSortedTrigQ evalTrigQ
      by_cases hc : c = 0
      · subst hc; simp
      · have hne : (c == 0) = false := beq_false_of_ne hc
        simp [hne]
    | (fr1, c1) :: (fr2, c2) :: rest =>
      have hlen1 : ((fr1, c1 + c2) :: rest).length < m := by simp [← hn]
      have hlen2 : ((fr2, c2) :: rest).length < m := by simp [← hn]
      unfold mergeSortedTrigQ
      by_cases heq : (fr1 == fr2) = true
      · have hfr : fr1 = fr2 := by simpa using heq
        subst hfr
        simp only [heq, ↓reduceIte]
        rw [ih _ hlen1 _ rfl]
        simp only [evalTrigQ, List.map_cons, List.sum_cons, Rat.cast_add, Complex.ofReal_add]
        ring
      · have heqf : (fr1 == fr2) = false := Bool.eq_false_iff.mpr heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (c1 == 0) = true
        · have hc0 : c1 = 0 := by simpa using hc1
          subst hc0
          simp only [hc1, ↓reduceIte]
          rw [ih _ hlen2 _ rfl]
          simp [evalTrigQ]
        · have hc1f : (c1 == 0) = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
          simp only [evalTrigQ, List.map_cons, List.sum_cons]
          have hsub := ih _ hlen2 _ rfl
          simp only [evalTrigQ, List.map_cons, List.sum_cons] at hsub
          rw [hsub]

private lemma evalTrigQ_normalize {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (normalizeTrigPolyQ ps) u = evalTrigQ ps u := by
  unfold normalizeTrigPolyQ
  rw [evalTrigQ_mergeSorted]
  exact evalTrigQ_perm (List.mergeSort_perm ps _) u

private lemma evalTrigQ_of_trigPolyEqQ {dKer : ℕ} {p q : List (List ℤ × ℚ)}
    (h : trigPolyEqQ p q = true) (u : Fin dKer → ℝ) :
    evalTrigQ p u = evalTrigQ q u := by
  have heq : normalizeTrigPolyQ p = normalizeTrigPolyQ q := by simpa [trigPolyEqQ] using h
  rw [← evalTrigQ_normalize p u, ← evalTrigQ_normalize q u, heq]

private lemma freqDotZ_add {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecAddZ a b) u = freqDotZ a u + freqDotZ b u := by
  unfold freqDotZ vecAddZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· + ·) a b).getD d.1 0 = a.getD d.1 0 + b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecSubZ a b) u = freqDotZ a u - freqDotZ b u := by
  unfold freqDotZ vecSubZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· - ·) a b).getD d.1 0 = a.getD d.1 0 - b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ_neg {dKer : ℕ} {a : List ℤ} (ha : a.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecNegZ a) u = -freqDotZ a u := by
  unfold freqDotZ vecNegZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (a.map (- ·)).getD d.1 0 = -a.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega]
  rw [h1]; push_cast; ring

private lemma cExpZ_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : cExpZ (vecSubZ a b) u = cExpZ a u * starRingEnd ℂ (cExpZ b u) := by
  unfold cExpZ
  rw [freqDotZ_sub ha hb, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma evalTrigQ_expandSosTermsQ {dKer : ℕ} (sos : List SosTermQ)
    (hnn : ∀ st ∈ sos, 0 ≤ st.weight) (u : Fin dKer → ℝ) :
    (∀ p ∈ expandSosTermsQ dKer sos, p.1.length = dKer) ∧
    ∃ r : ℝ, 0 ≤ r ∧ evalTrigQ (expandSosTermsQ dKer sos) u = (r : ℂ) := by
  induction sos with
  | nil => exact ⟨fun _ hp => by simp [expandSosTermsQ] at hp, 0, le_rfl, rfl⟩
  | cons st rest ih =>
    obtain ⟨hrest_len, r_rest, hr_rest, hev_rest⟩ := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    have hw_nn : (0 : ℝ) ≤ (st.weight : ℝ) := Rat.cast_nonneg.mpr (hnn st (List.mem_cons_self ..))
    let Z : ℂ := (st.pairs.map fun p => if p.1.length = dKer then (p.2 : ℂ) * cExpZ p.1 u else 0).sum
    let singleList : List (List ℤ × ℚ) :=
      st.pairs.flatMap fun (mi, ci) =>
        st.pairs.flatMap fun (mj, cj) =>
          if mi.length == dKer && mj.length == dKer then
            let c : ℚ := st.weight * ((ci * cj : ℤ) : ℚ)
            if c == 0 then [] else [(vecSubZ mi mj, c)]
          else []
    have hsingle_len : ∀ p ∈ singleList, p.1.length = dKer := by
      intro p hp
      dsimp only [singleList] at hp
      rw [List.mem_flatMap] at hp; obtain ⟨⟨mi, ci⟩, _, hp⟩ := hp
      rw [List.mem_flatMap] at hp; obtain ⟨⟨mj, cj⟩, _, hp⟩ := hp
      split_ifs at hp with hlen hc0
      · simp at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hlen
        simp [vecSubZ, hlen.1, hlen.2]
      · simp at hp
    have hsum_flat_C : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ),
        ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
      intro α β l f g; induction l with
      | nil => simp
      | cons a as ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
    have hsingle_ev : evalTrigQ singleList u = (((st.weight : ℝ) * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hnorm]
      have hscal : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l <;> simp [mul_add, *]
      have hmul_list : ∀ (l1 l2 : List ℂ), l1.sum * l2.sum = (l1.map fun a => (l2.map fun b => a * b).sum).sum := by
        intro l1 l2
        induction l1 with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.sum_cons, add_mul, List.map_cons, ihx]
          rw [hscal x l2]
      have hconj_list : ∀ l : List ℂ, starRingEnd ℂ l.sum = (l.map (starRingEnd ℂ)).sum := by
        intro l; induction l <;> simp [*]
      dsimp only [evalTrigQ, singleList, Z]
      rw [hsum_flat_C, hconj_list, hmul_list, List.map_map, List.map_map]
      rw [hscal, List.map_map]
      congr 1; refine List.map_congr_left fun p _ => ?_
      rcases p with ⟨mi, ci⟩
      dsimp only [Function.comp_apply]
      rw [hsum_flat_C, hscal]
      simp only [List.map_map]
      congr 1; refine List.map_congr_left fun q _ => ?_
      rcases q with ⟨mj, cj⟩
      dsimp only [Function.comp_apply]
      by_cases hlen : mi.length = dKer ∧ mj.length = dKer
      · simp only [hlen.1, hlen.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hterm : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) * cExpZ (vecSubZ mi mj) u =
            ((st.weight : ℝ) : ℂ) * (((ci : ℂ) * cExpZ mi u) * starRingEnd ℂ ((cj : ℂ) * cExpZ mj u)) := by
          rw [cExpZ_sub hlen.1 hlen.2, map_mul, map_intCast]
          push_cast; ring
        by_cases hc0 : st.weight * ((ci * cj : ℤ) : ℚ) = 0
        · have hc0b : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = true := by simpa using hc0
          simp only [hc0b, ↓reduceIte, List.map_nil, List.sum_nil]
          have h0 : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by rw [hc0]; simp
          rw [h0, Complex.ofReal_zero, zero_mul] at hterm
          exact hterm
        · have hne : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = false := beq_false_of_ne hc0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          exact hterm
      · have hlen_b : (mi.length == dKer && mj.length == dKer) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        simp only [hlen_b, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        by_cases hi : mi.length = dKer
        · have hj : mj.length ≠ dKer := fun h => hlen ⟨hi, h⟩
          simp [hi, hj]
        · simp [hi]
    refine ⟨?_, (st.weight : ℝ) * ‖Z‖ ^ 2 + r_rest, by positivity, ?_⟩
    · intro p hp
      change p ∈ singleList ++ expandSosTermsQ dKer rest at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hsingle_len p h1
      · exact hrest_len p h2
    · change evalTrigQ (singleList ++ expandSosTermsQ dKer rest) u = _
      rw [evalTrigQ_append, hsingle_ev, hev_rest, Complex.ofReal_add]

private lemma evalTrigQ_mulCosSubYCutQ {dKer : ℕ} {ki : List ℤ} (hki : ki.length = dKer)
    (yCut : ℚ) (ps : List (List ℤ × ℚ)) (hps : ∀ p ∈ ps, p.1.length = dKer) (u : Fin dKer → ℝ) :
    evalTrigQ (mulCosSubYCutQ ki yCut ps) u =
      ((Real.cos (2 * Real.pi * freqDotZ ki u) - (yCut : ℝ) : ℝ) : ℂ) * evalTrigQ ps u := by
  induction ps with
  | nil => simp [mulCosSubYCutQ, evalTrigQ]
  | cons p rest ih =>
    rcases p with ⟨fr, c⟩
    have hfr : fr.length = dKer := hps (fr, c) (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hcons : mulCosSubYCutQ ki yCut ((fr, c) :: rest) =
        [(vecAddZ fr ki, c * mkRat 1 2), (vecSubZ fr ki, c * mkRat 1 2), (fr, -(yCut * c))] ++
          mulCosSubYCutQ ki yCut rest := rfl
    rw [hcons, evalTrigQ_append, ih']
    simp only [evalTrigQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcos : ((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
        ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u =
        (Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) * cExpZ fr u := by
      unfold cExpZ
      rw [freqDotZ_add hfr hki, freqDotZ_sub hfr hki, Complex.ofReal_cos, Complex.cos, neg_mul]
      have he1 : Complex.exp ((2 * Real.pi * (freqDotZ fr u + freqDotZ ki u) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * freqDotZ ki u : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * freqDotZ fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((2 * Real.pi * (freqDotZ fr u - freqDotZ ki u) : ℝ) * Complex.I) =
          Complex.exp (-((2 * Real.pi * freqDotZ ki u : ℝ) * Complex.I)) *
          Complex.exp ((2 * Real.pi * freqDotZ fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; push_cast; ring
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    simp only [Rat.cast_mul, Rat.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sub, hm1]
    calc (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
            (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u +
              -(((yCut : ℝ) : ℂ) * ((c : ℝ) : ℂ)) * cExpZ fr u)) +
            ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum
        = ((c : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
            ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u) -
            ((yCut : ℝ) : ℂ) * (((c : ℝ) : ℂ) * cExpZ fr u) +
            ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum := by ring
      _ = ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
            (((c : ℝ) : ℂ) * cExpZ fr u + (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum) := by
          rw [hcos]; ring

private lemma checkKerFullRankQ_li {dKer a : ℕ} {ker : List (List ℤ)} {kPivots : List ℕ}
    {kAInv : List (List ℤ)} {kDet : ℤ}
    (h : checkKerFullRankQ dKer a ker kPivots kAInv kDet = true) :
    ker.length = dKer ∧ (∀ row ∈ ker, row.length = a) ∧
    LinearIndependent ℚ (fun d : Fin dKer => fun c : Fin a => (((ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ)) := by
  unfold checkKerFullRankQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hdet_pos, hker_len⟩, hker_row⟩, hpiv_len⟩, hpiv_lt⟩, hainv_len⟩, hainv_row⟩, hmul⟩
  refine ⟨hker_len, hker_row, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hdetQ : (kDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hdet_pos)
  let piv : Fin dKer → Fin a := fun j =>
    ⟨kPivots.getD j.1 0, by
      have hm := hpiv_lt (kPivots.getD j.1 0)
      have hget : kPivots.getD j.1 0 = kPivots[j.1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show j.1 < kPivots.length by omega]
      rw [hget] at hm ⊢; exact hm (List.getElem_mem _)⟩
  have hmat : ∀ i j : Fin dKer,
      ∑ k : Fin dKer, (((kAInv.getD i.1 []).getD k.1 0 : ℤ) : ℚ) *
        (((ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ) =
      if i = j then (kDet : ℚ) else 0 := fun i j => by
    have hij := hmul i j
    have hsum : ((List.finRange dKer).map fun k =>
        (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0).sum =
        ∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0 := by
      have hof : (List.finRange dKer).map (fun k : Fin dKer =>
          (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) =
          List.ofFn (fun k : Fin dKer => (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) := by
        apply List.ext_getElem (by simp); intro m _ _; simp
      rw [hof, List.sum_ofFn]
    rw [hsum] at hij
    have hij' : (∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) =
        if i = j then kDet else 0 := by simpa [beq_iff_eq] using hij
    have hQ : ((∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ) =
        ((if i = j then kDet else 0 : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) hij'
    push_cast at hQ
    simpa [apply_ite] using hQ
  let MA : Matrix (Fin dKer) (Fin dKer) ℚ :=
    Matrix.of fun i k => (((kAInv.getD i.1 []).getD k.1 0 : ℤ) : ℚ) / (kDet : ℚ)
  let MK : Matrix (Fin dKer) (Fin dKer) ℚ :=
    Matrix.of fun k j => (((ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ)
  have h1 : MA * MK = 1 := by
    ext i j
    simp only [MA, MK, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, div_mul_eq_mul_div,
      ← Finset.sum_div, hmat i j]
    split_ifs <;> simp [hdetQ]
  have h2 : MK * MA = 1 := mul_eq_one_comm.mp h1
  intro d
  have hα_piv : ∀ j : Fin dKer, ∑ k : Fin dKer, α k * MK k j = 0 := fun j => by
    have := congrFun hα (piv j)
    simpa [MK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hcalc : α d = ∑ j : Fin dKer, (∑ k : Fin dKer, α k * MK k j) * MA j d := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ k : Fin dKer, ∑ j : Fin dKer, MK k j * MA j d = if k = d then 1 else 0 := fun k => by
      have := congrFun (congrFun h2 k) d
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc α d = ∑ k : Fin dKer, α k * (if k = d then 1 else 0) := by simp
      _ = ∑ k : Fin dKer, α k * ∑ j : Fin dKer, MK k j * MA j d := by simp_rw [hrow]
      _ = ∑ k : Fin dKer, ∑ j : Fin dKer, α k * MK k j * MA j d := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcalc]
  exact Finset.sum_eq_zero fun j _ => by rw [hα_piv j, zero_mul]

private lemma orthogonal_span_eq_ker_rc {r dKer a : ℕ} (hdim : r + dKer = a)
    {H : Fin r → Fin a → ℚ} {K : Fin dKer → Fin a → ℚ}
    (hH : LinearIndependent ℚ H) (hK : LinearIndependent ℚ K)
    (horth : ∀ k : Fin r, ∀ d : Fin dKer, ∑ c : Fin a, H k c * K d c = 0) :
    (∀ x : Fin a → ℚ, (∀ k : Fin r, ∑ c : Fin a, H k c * x c = 0) ↔
      ∃ u : Fin dKer → ℚ, ∀ c : Fin a, x c = ∑ d : Fin dKer, u d * K d c) ∧
    (∀ y : Fin a → ℚ, (∀ d : Fin dKer, ∑ c : Fin a, K d c * y c = 0) ↔
      y ∈ Submodule.span ℚ (Set.range H)) := by
  let fH : (Fin a → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun x k => ∑ c : Fin a, H k c * x c
      map_add' := fun x y => by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by ext k; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  let fK : (Fin a → ℚ) →ₗ[ℚ] (Fin dKer → ℚ) :=
    { toFun := fun y d => ∑ c : Fin a, K d c * y c
      map_add' := fun x y => by ext d; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by ext d; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  have hleK : Submodule.span ℚ (Set.range K) ≤ LinearMap.ker fH := by
    rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩
    change fH (K d) = 0; ext k; exact horth k d
  have hleH : Submodule.span ℚ (Set.range H) ≤ LinearMap.ker fK := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    change fK (H k) = 0; ext d; simpa [fK, mul_comm] using horth k d
  have hfinH : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) = r := by
    rw [finrank_span_eq_card hH, Fintype.card_fin]
  have hfinK : Module.finrank ℚ (Submodule.span ℚ (Set.range K)) = dKer := by
    rw [finrank_span_eq_card hK, Fintype.card_fin]
  have hkerH_fin : Module.finrank ℚ (LinearMap.ker fH) ≤ dKer := by
    have hsurj : Function.Surjective fH := by
      -- `fH` is surjective because `H` is linearly independent (`finrank (range fH) = r`)
      have hker_triv : ∀ α : Fin r → ℚ, (∀ x : Fin a → ℚ, ∑ k : Fin r, α k * fH x k = 0) → α = 0 := by
        intro α hα
        rw [Fintype.linearIndependent_iff] at hH
        funext k
        refine hH α ?_ k
        funext c
        have hc := hα (Pi.single c 1)
        simp only [fH, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
      have htop : LinearMap.range fH = ⊤ := by
        by_contra hne
        obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range fH) (lt_top_iff_ne_top.mpr hne)
        let α : Fin r → ℚ := fun k => φ (Pi.single k 1)
        have hα0 : α = 0 := hker_triv α fun x => by
          have hmem : fH x ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self fH x)
          have hdecomp : fH x = ∑ k : Fin r, fH x k • Pi.single k (1 : ℚ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
          simpa [α, smul_eq_mul, mul_comm] using hmem
        apply hφ_ne; apply LinearMap.ext; intro y
        have hdecomp : y = ∑ k : Fin r, y k • Pi.single k (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        exact Finset.sum_eq_zero fun k _ => by
          have := congrFun hα0 k
          simp [α] at this; simp [this]
      intro y; rw [← LinearMap.mem_range, htop]; trivial
    have hrk := LinearMap.finrank_range_add_finrank_ker fH
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have hkerK_fin : Module.finrank ℚ (LinearMap.ker fK) ≤ r := by
    have hsurj : Function.Surjective fK := by
      have hker_triv : ∀ α : Fin dKer → ℚ, (∀ x : Fin a → ℚ, ∑ d : Fin dKer, α d * fK x d = 0) → α = 0 := by
        intro α hα
        rw [Fintype.linearIndependent_iff] at hK
        funext d
        refine hK α ?_ d
        funext c
        have hc := hα (Pi.single c 1)
        simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
      have htop : LinearMap.range fK = ⊤ := by
        by_contra hne
        obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range fK) (lt_top_iff_ne_top.mpr hne)
        let α : Fin dKer → ℚ := fun d => φ (Pi.single d 1)
        have hα0 : α = 0 := hker_triv α fun x => by
          have hmem : fK x ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self fK x)
          have hdecomp : fK x = ∑ d : Fin dKer, fK x d • Pi.single d (1 : ℚ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
          simpa [α, smul_eq_mul, mul_comm] using hmem
        apply hφ_ne; apply LinearMap.ext; intro y
        have hdecomp : y = ∑ d : Fin dKer, y d • Pi.single d (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        exact Finset.sum_eq_zero fun d _ => by
          have := congrFun hα0 d
          simp [α] at this; simp [this]
      intro y; rw [← LinearMap.mem_range, htop]; trivial
    have hrk := LinearMap.finrank_range_add_finrank_ker fK
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have heqK : Submodule.span ℚ (Set.range K) = LinearMap.ker fH := by
    have hmono : Module.finrank ℚ (Submodule.span ℚ (Set.range K)) ≤ Module.finrank ℚ (LinearMap.ker fH) :=
      Submodule.finrank_mono hleK
    exact Submodule.eq_of_le_of_finrank_eq hleK (by omega)
  have heqH : Submodule.span ℚ (Set.range H) = LinearMap.ker fK := by
    have hmono : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) ≤ Module.finrank ℚ (LinearMap.ker fK) :=
      Submodule.finrank_mono hleH
    exact Submodule.eq_of_le_of_finrank_eq hleH (by omega)
  constructor
  · intro x
    have : x ∈ LinearMap.ker fH ↔ x ∈ Submodule.span ℚ (Set.range K) := by rw [heqK]
    rw [LinearMap.mem_ker, funext_iff, Submodule.mem_span_range_iff_exists_fun] at this
    simpa [fH, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm] using this
  · intro y
    have : y ∈ LinearMap.ker fK ↔ y ∈ Submodule.span ℚ (Set.range H) := by rw [heqH]
    rw [LinearMap.mem_ker, funext_iff] at this
    simpa [fK] using this

private lemma one_sub_cos_eq_sum_exp_rc (θ : ℝ) :
    ((1 - Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((-1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

private lemma one_add_cos_eq_sum_exp_rc (θ : ℝ) :
    ((1 + Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

private lemma prod_one_sub_cos_eq_sum_rc {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∏ j : Fin m, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((-1 / 2 : ℂ) ^ l1Weight β) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_prod]
  simp_rw [one_sub_cos_eq_sum_exp_rc]
  rw [Finset.prod_univ_sum]
  change (∑ β ∈ ternaryBox m, _) = _
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
  congr 1; congr 1
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma sum_one_add_cos_prod_eq_sum_rc {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∑ i : Fin m, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        (((m : ℂ) - 2 * (l1Weight β : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have hsingle : ∀ i : Fin m,
      (((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox m,
          (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) *
            ((-1 / 2 : ℂ) ^ l1Weight β) *
            Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
    intro i
    have hprod :
        ((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
          (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) =
          ∏ j : Fin m, (if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1; refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hprod, Complex.ofReal_prod]
    have hfac : ∀ j : Fin m,
        (((if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
          ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
            ((if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ a.natAbs) *
              Complex.exp ((a : ℂ) * (((2 * Real.pi * (v j : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
      intro j; split_ifs
      · exact one_add_cos_eq_sum_exp_rc _
      · exact one_sub_cos_eq_sum_exp_rc _
    simp_rw [hfac]
    rw [Finset.prod_univ_sum]
    change (∑ β ∈ ternaryBox m, _) = _
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : (∏ j ∈ Finset.univ.erase i,
          (if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ (β j).natAbs) =
          (-1 / 2 : ℂ) ^ (∑ j ∈ Finset.univ.erase i, (β j).natAbs) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [herase]
      have hw : l1Weight β = (β i).natAbs + ∑ j ∈ Finset.univ.erase i, (β j).natAbs :=
        (Finset.add_sum_erase Finset.univ (fun j => (β j).natAbs) (Finset.mem_univ i)).symm
      rw [hw, pow_add]
      rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
    · congr 1
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [Complex.ofReal_sum]
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hterm : ∀ i : Fin m,
      (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) = 1 - 2 * ((β i).natAbs : ℂ) := by
    intro i; rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
  unfold l1Weight; push_cast; rfl

private lemma affine_le_zero_between_rc {c0 c1 : ℝ} {lo mid hi : ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h1 : c0 + c1 * (lo : ℝ) ≤ 0) (h2 : c0 + c1 * (hi : ℝ) ≤ 0) :
    c0 + c1 * (mid : ℝ) ≤ 0 := by
  have hloR : (lo : ℝ) ≤ (mid : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (mid : ℝ) ≤ (hi : ℝ) := Nat.cast_le.mpr hhi
  by_cases hEq : lo = hi
  · have hm : mid = lo := by omega
    subst hm; exact h1
  · have hpos : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by
      have : (lo : ℝ) < (hi : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hcomb : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) ≤ 0 := by nlinarith
    have hid : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) =
        ((hi : ℝ) - (lo : ℝ)) * (c0 + c1 * (mid : ℝ)) := by ring
    nlinarith

private lemma yCut_lt_cos_of_distToInt_rc {n : ℕ} {xHi yCut x : ℝ}
    (hxHi_pos : 0 < xHi)
    (hxHi_le : xHi ≤ 3141592 / 1000000)
    (h2pi_le : 2 * 3141593 / 1000000 ≤ xHi * ((n : ℝ) + 1))
    (hyCut_le : yCut ≤ 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720)
    (hdist : distToInt x < 1 / ((n : ℝ) + 1)) :
    yCut < Real.cos (2 * Real.pi * x) := by
  have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * distToInt x) := by
    rw [distToInt_eq_dist1, dist1]
    have h1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (round x : ℝ))) := by
      have hmul : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + ((round x : ℤ) : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.cos_add_int_mul_two_pi]
    rw [h1, ← Real.cos_abs (2 * Real.pi * (x - (round x : ℝ))), abs_mul, abs_of_pos (by positivity)]
  rw [hper]
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hxHi_lt_pi : xHi < Real.pi := lt_of_le_of_lt hxHi_le hpi_gt
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pi_lt : 2 * Real.pi / ((n : ℝ) + 1) < xHi := by rw [div_lt_iff₀ hn1_pos]; linarith
  have harg_nn : 0 ≤ 2 * Real.pi * distToInt x := mul_nonneg (by positivity) (distToInt_nonneg x)
  have harg_lt : 2 * Real.pi * distToInt x < xHi := by
    have h1 : 2 * Real.pi * distToInt x < 2 * Real.pi / ((n : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < 2 * Real.pi)
      rwa [mul_one_div] at this
    exact lt_trans h1 h2pi_lt
  have hcos_gt : Real.cos xHi < Real.cos (2 * Real.pi * distToInt x) :=
    Real.strictAntiOn_cos ⟨harg_nn, le_of_lt (lt_trans harg_lt hxHi_lt_pi)⟩
      ⟨le_of_lt hxHi_pos, le_of_lt hxHi_lt_pi⟩ harg_lt
  have htay : 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720 ≤ Real.cos xHi :=
    taylor6_le_cos (le_of_lt hxHi_pos)
  linarith

set_option maxHeartbeats 800000 in
/-- **Pure-Kernel Soundness Theorem for `mOut = n - a ≥ 0` Ternary-Riesz SOS Refutation (`not_isCounterexample_of_thmKMOutCert`):**
If `checkThmKMOutCert n r a cert = true`, then NO positive counterexample `v : Fin n → ℕ` (`¬ HasLR v`)
can have its odd-weight ternary relations supported on `S : Fin a ↪ Fin n` and spanned by `H : Fin r → Fin a → ℚ`
orthogonal to `cert.ker` (accounting rigorously for all `mOut = n - a` outside runners). -/
theorem not_isCounterexample_of_thmKMOutCert {n r a : ℕ} {cert : ThmKMOutCert}
    (hcert : checkThmKMOutCert n r a cert = true)
    {v : Fin n → ℕ} (_hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (H : Fin r → Fin a → ℚ) (hH_li : LinearIndependent ℚ H)
    (horth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c : Fin a, H k c * (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ) = 0)
    (horth_v : ∀ k : Fin r, ∑ c : Fin a, H k c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H)) :
    False := by
  classical
  set dKer := a - r
  set mOut := n - a
  unfold checkThmKMOutCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hra⟩, han⟩, hker_ok⟩, hxHi_pos⟩, hxHi_le⟩, h2pi_le⟩,
    hyCut_lt1⟩, hyCut_tay⟩, htVal_eq⟩, hfg_ok⟩, hmain_lt0⟩, hsosF_nn⟩, hsosG_nn⟩, hstrips_len⟩,
    ⟨⟨hpeF, hpeG⟩, hstrips_ok⟩⟩
  have hdim : r + dKer = a := by omega
  obtain ⟨hker_len, hker_row, hker_li⟩ := checkKerFullRankQ_li hker_ok
  let K' : Fin dKer → Fin a → ℚ := fun d c => (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ)
  obtain ⟨hspanK, hspanH⟩ := orthogonal_span_eq_ker_rc hdim hH_li hker_li horth_ker
  obtain ⟨u0, hu0⟩ := (hspanK (fun c => ((sg c * (v (S c) : ℤ) : ℤ) : ℚ))).mp horth_v
  let uOf (t : ℝ) : Fin dKer → ℝ := fun d => (u0 d : ℝ) * t
  have hu_dot_c : ∀ (t : ℝ) (c : Fin a),
      ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d =
        (sg c : ℝ) * (v (S c) : ℝ) * t := fun t c => by
    have hQ : (∑ d : Fin dKer, u0 d * K' d c) = ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) := (hu0 c).symm
    have hR : (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) = (sg c : ℝ) * (v (S c) : ℝ) := by
      have hc := congrArg (fun q : ℚ => (q : ℝ)) hQ
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hc
    calc ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d
        = (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) * t := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by dsimp only [K', uOf]; push_cast; ring
      _ = (sg c : ℝ) * (v (S c) : ℝ) * t := by rw [hR]
  have hcos_active : ∀ (t : ℝ) (c : Fin a),
      Real.cos (2 * Real.pi * freqDotZ (cert.ker.map fun row => row.getD c.1 0) (uOf t)) =
        Real.cos (2 * Real.pi * (v (S c) : ℝ) * t) := fun t c => by
    have hdot : freqDotZ (cert.ker.map fun row => row.getD c.1 0) (uOf t) =
        ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d := by
      unfold freqDotZ
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd : d.1 < cert.ker.length := by omega
      have h1 : (cert.ker.map fun row => row.getD c.1 0).getD d.1 0 = (cert.ker.getD d.1 []).getD c.1 0 := by
        simp [List.getD_eq_getElem?_getD, hd]
      rw [h1]
    rw [hdot, hu_dot_c t c]
    rcases hsg c with h1 | hm1
    · simp [h1]; ring_nf
    · simp only [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [show 2 * Real.pi * (-(v (S c) : ℝ) * t) = -(2 * Real.pi * (v (S c) : ℝ) * t) by ring, Real.cos_neg]
  -- Parameterize the `mOut = n - a` outer runners via `eOut`
  have hcard_out : Fintype.card {j : Fin n // j ∉ Set.range S} = mOut := by
    rw [Fintype.card_subtype]
    have hcomp : ((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Set.range S)) =
        Finset.univ \ (Finset.univ.image S) := by ext j; simp [Set.mem_range]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ S.injective, Finset.card_univ, Fintype.card_fin]
  let eOut : Fin mOut ≃ {j : Fin n // j ∉ Set.range S} := (Fintype.equivFinOfCardEq hcard_out).symm
  let vOut : Fin mOut → ℕ := fun k => v (eOut k).1
  let P0 (t : ℝ) : ℝ := ∏ j : Fin mOut, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let P1 (t : ℝ) : ℝ := ∑ i : Fin mOut, (1 + Real.cos (2 * Real.pi * (vOut i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let fProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).1
  let gProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).2.1
  let dProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).2.2
  have hdProj_eq : ∀ u : Fin dKer → ℝ,
      evalTrigQ dProj u = evalTrigQ gProj u - ((cert.tVal : ℝ) : ℂ) * evalTrigQ fProj u := by
    intro u
    suffices h : ∀ xs : List (List ℤ × ℚ × ℚ),
        evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.2 u =
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.1 u -
          ((cert.tVal : ℝ) : ℂ) * evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).1 u from h cert.fgTern
    intro xs
    induction xs with
    | nil => simp [fgTernProjectQ, evalTrigQ]
    | cons item rest ih =>
      rcases item with ⟨h, fh, gh⟩
      simp only [fgTernProjectQ, List.flatMap_cons, evalTrigQ_append] at ih ⊢
      rw [ih]
      split_ifs <;> simp only [evalTrigQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Rat.cast_sub, Rat.cast_mul, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
  let Phi (t : ℝ) : ℂ :=
    evalTrigQ gProj (uOf t) * (P0 t : ℂ) +
      evalTrigQ fProj (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)
  -- STEP 1: Pointwise nonnegativity `∀ t, ∃ r ≥ 0, Phi t = (r : ℂ)`
  have hxHi_posR : (0 : ℝ) < (cert.xHi : ℝ) := Rat.cast_pos.mpr hxHi_pos
  have hxHi_leR : (cert.xHi : ℝ) ≤ 3141592 / 1000000 := by
    have hq : (cert.xHi : ℝ) ≤ ((mkRat 3141592 1000000 : ℚ) : ℝ) := by exact_mod_cast hxHi_le
    norm_num at hq; linarith
  have h2pi_leR : 2 * 3141593 / 1000000 ≤ (cert.xHi : ℝ) * ((n : ℝ) + 1) := by
    have hq : ((2 * mkRat 3141593 1000000 : ℚ) : ℝ) ≤ ((cert.xHi * ((n : ℚ) + 1) : ℚ) : ℝ) := by
      exact_mod_cast h2pi_le
    push_cast at hq; norm_num at hq; linarith
  have hyCut_lt1R : (cert.yCut : ℝ) < 1 := by exact_mod_cast hyCut_lt1
  have hyCut_tayR : (cert.yCut : ℝ) ≤ 1 - (cert.xHi : ℝ) ^ 2 / 2 + (cert.xHi : ℝ) ^ 4 / 24 - (cert.xHi : ℝ) ^ 6 / 720 := by
    have hq := Rat.cast_le (K := ℝ).mpr hyCut_tay
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hm2 : ((mkRat 1 24 : ℚ) : ℝ) = 1 / 24 := by norm_num
    have hm3 : ((mkRat 1 720 : ℚ) : ℝ) = 1 / 720 := by norm_num
    push_cast at hq; rw [hm1, hm2, hm3] at hq; linarith
  have htVal_eqR : (cert.tVal : ℝ) * (1 - (cert.yCut : ℝ)) = 1 + (cert.yCut : ℝ) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) htVal_eq; push_cast at hq; exact hq
  have hPhi_nonneg : ∀ t : ℝ, ∃ r : ℝ, 0 ≤ r ∧ Phi t = (r : ℂ) := by
    intro t
    obtain ⟨_, rf, hrf_nn, hrf_ev⟩ := evalTrigQ_expandSosTermsQ cert.sosF hsosF_nn (uOf t)
    obtain ⟨_, rg, hrg_nn, hrg_ev⟩ := evalTrigQ_expandSosTermsQ cert.sosG hsosG_nn (uOf t)
    have hf_eq : evalTrigQ fProj (uOf t) = (rf : ℂ) := (evalTrigQ_of_trigPolyEqQ hpeF (uOf t)).trans hrf_ev
    have hg_eq : evalTrigQ gProj (uOf t) = (rg : ℂ) := (evalTrigQ_of_trigPolyEqQ hpeG (uOf t)).trans hrg_ev
    have hc_nn : ∀ j : Fin mOut, 0 ≤ 1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.cos_le_one (2 * Real.pi * (vOut j : ℝ) * t)]
    have hp_nn : ∀ j : Fin mOut, 0 ≤ 1 + Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.neg_one_le_cos (2 * Real.pi * (vOut j : ℝ) * t)]
    have hP0_nn : 0 ≤ P0 t := Finset.prod_nonneg fun j _ => hc_nn j
    have hP1_nn : 0 ≤ P1 t := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
    refine ⟨rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t), ?_, ?_⟩
    · have hce_t : ∃ j0 : Fin n, distToInt (t * (v j0 : ℝ)) < 1 / ((n : ℝ) + 1) := by
        by_contra hall; push Not at hall
        exact hce (hasLR_of_exists_real_time ⟨t, fun j => hall j⟩)
      obtain ⟨j0, hj0⟩ := hce_t
      have hcos_gt : (cert.yCut : ℝ) < Real.cos (2 * Real.pi * (v j0 : ℝ) * t) := by
        have := yCut_lt_cos_of_distToInt_rc hxHi_posR hxHi_leR h2pi_leR hyCut_tayR hj0
        have hmul : 2 * Real.pi * (t * (v j0 : ℝ)) = 2 * Real.pi * (v j0 : ℝ) * t := by ring
        rwa [hmul] at this
      by_cases hmem : j0 ∈ Set.range S
      · obtain ⟨i, rfl⟩ := hmem
        obtain ⟨⟨hs_nn, hp_nn_st⟩, hpe_strip⟩ := hstrips_ok i
        let sTerms := (cert.strips.getD i.1 ([], [])).1
        let pTerms := (cert.strips.getD i.1 ([], [])).2
        let ki := cert.ker.map fun row => row.getD i.1 0
        have hki_len : ki.length = dKer := by simp [ki, hker_len, dKer]
        obtain ⟨_, rs, hrs_nn, hrs_ev⟩ := evalTrigQ_expandSosTermsQ sTerms hs_nn (uOf t)
        obtain ⟨hp_len, rp, hrp_nn, hrp_ev⟩ := evalTrigQ_expandSosTermsQ pTerms hp_nn_st (uOf t)
        have hd_ev := evalTrigQ_of_trigPolyEqQ hpe_strip (uOf t)
        rw [evalTrigQ_append, evalTrigQ_mulCosSubYCutQ hki_len cert.yCut _ hp_len (uOf t),
            hdProj_eq, hf_eq, hg_eq, hrs_ev, hrp_ev, hcos_active t i] at hd_ev
        have hre := congrArg Complex.re hd_ev
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re] at hre
        have hd_nn : 0 ≤ rg - (cert.tVal : ℝ) * rf := by rw [hre]; nlinarith
        have hrearr : rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t) =
            (rg - (cert.tVal : ℝ) * rf) * P0 t + rf * P1 t := by ring
        rw [hrearr]; nlinarith
      · let k0 : Fin mOut := eOut.symm ⟨j0, hmem⟩
        have hk0_v : vOut k0 = v j0 := by dsimp only [vOut, k0]; simp
        have hfac_pos : 0 < (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) -
            (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) := by
          rw [hk0_v]
          have h1my : 0 < 1 - (cert.yCut : ℝ) := by linarith
          have hmul : (1 - (cert.yCut : ℝ)) *
              ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t))) =
              2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - (cert.yCut : ℝ)) := by
            calc (1 - (cert.yCut : ℝ)) *
                  ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)))
                = (1 - (cert.yCut : ℝ)) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    ((cert.tVal : ℝ) * (1 - (cert.yCut : ℝ))) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by ring
              _ = (1 - (cert.yCut : ℝ)) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    (1 + (cert.yCut : ℝ)) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by rw [htVal_eqR]
              _ = 2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - (cert.yCut : ℝ)) := by ring
          nlinarith
        have hP0_split : P0 t = (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
            ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)).symm
        have hP1_ge : (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
            ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) ≤ P1 t :=
          Finset.single_le_sum
            (fun i _ => mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j))
            (Finset.mem_univ k0)
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
          Finset.prod_nonneg fun j _ => hc_nn j
        have hPdiff_nn : 0 ≤ P1 t - (cert.tVal : ℝ) * P0 t := by rw [hP0_split]; nlinarith
        nlinarith
    · dsimp only [Phi]; rw [hf_eq, hg_eq]; push_cast; rfl
  -- STEP 2: Average `Phi(k / N)` over exact finite grid `k : Fin N` (`N = (∑ j, v j) + 1`)
  let N : ℕ := (∑ j : Fin n, v j) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgrid_re_nn : 0 ≤ (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    obtain ⟨r, hr_nn, hr_eq⟩ := hPhi_nonneg (((k : ℕ) : ℝ) / (N : ℝ))
    rw [hr_eq, Complex.ofReal_re]; exact hr_nn
  -- Compute `freqDotZ (kerMulVecZ cert.ker h) (uOf t) = (∑ c, h[c] * sg c * v(S c)) * t`
  have hkerMul_len : ∀ h : List ℤ, (kerMulVecZ cert.ker h).length = dKer := fun h => by
    simp [kerMulVecZ, hker_len, dKer]
  have hkerMul_get : ∀ (h : List ℤ) (hh_len : h.length = a) (d : Fin dKer),
      (kerMulVecZ cert.ker h).getD d.1 0 = ∑ c : Fin a, (cert.ker.getD d.1 []).getD c.1 0 * h.getD c.1 0 := by
    intro h hh_len d
    have hd : d.1 < cert.ker.length := by omega
    have hrow_len : (cert.ker.getD d.1 []).length = a := by
      have hget : cert.ker.getD d.1 [] = cert.ker[d.1] := by simp [List.getD_eq_getElem?_getD, hd]
      rw [hget]; exact hker_row _ (List.getElem_mem hd)
    have h1 : (kerMulVecZ cert.ker h).getD d.1 0 = (List.zipWith (· * ·) (cert.ker.getD d.1 []) h).sum := by
      simp [kerMulVecZ, List.getD_eq_getElem?_getD, hd]
    rw [h1]
    set row := cert.ker.getD d.1 []
    have hzip : List.zipWith (· * ·) row h =
        List.ofFn (fun c : Fin a => row.getD c.1 0 * h.getD c.1 0) := by
      apply List.ext_getElem (by simp [hh_len, hrow_len])
      intro i hi1 hi2
      have hi_a : i < a := by simpa using hi2
      have hi_row : i < row.length := by omega
      have hi_h : i < h.length := by omega
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi_row, List.getElem?_eq_getElem hi_h, Option.getD_some]
    rw [hzip, List.sum_ofFn]
  have hfreq_h : ∀ (h : List ℤ) (hh_len : h.length = a) (t : ℝ),
      freqDotZ (kerMulVecZ cert.ker h) (uOf t) =
        (((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
    intro h hh_len t
    unfold freqDotZ
    calc ∑ d : Fin dKer, ((kerMulVecZ cert.ker h).getD d.1 0 : ℝ) * uOf t d
        = ∑ d : Fin dKer, (∑ c : Fin a, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * (h.getD c.1 0 : ℝ)) * uOf t d := by
            refine Finset.sum_congr rfl fun d _ => by rw [hkerMul_get h hh_len d]; push_cast; rfl
      _ = ∑ c : Fin a, (h.getD c.1 0 : ℝ) * (∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ c : Fin a, (h.getD c.1 0 : ℝ) * ((sg c : ℝ) * (v (S c) : ℝ) * t) := by
            refine Finset.sum_congr rfl fun c _ => by rw [hu_dot_c t c]
      _ = (((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
            push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  -- Evaluate grid average of a single `(h, ε, fh, gh)` term against `P0, P1 - tVal * P0`
  have hterm_grid : ∀ (h : List ℤ) (fh gh : ℚ) (ε : ℤ),
      h.length = a → (∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1) → (ε = 1 ∨ ε = -1) →
      let wt := (h.map Int.natAbs).sum
      let inSpan := isZeroVecZ (kerMulVecZ cert.ker h)
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
        (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) ≤ 0) →
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
        0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ)) →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)).re ≤
      (N : ℝ) * (if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) := by
    intro h fh gh ε hh_len htern hε wt inSpan hEven hOdd
    let dotH : ℤ := ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))
    have htern_get : ∀ c : Fin a, h.getD c.1 0 = -1 ∨ h.getD c.1 0 = 0 ∨ h.getD c.1 0 = 1 := fun c => by
      have hc : c.1 < h.length := by omega
      have hget : h.getD c.1 0 = h[c.1] := by simp [List.getD_eq_getElem?_getD, hc]
      rw [hget]; exact htern _ (List.getElem_mem hc)
    have hwt_eq : wt = ∑ c : Fin a, (h.getD c.1 0).natAbs := by
      dsimp only [wt]
      have hof : h.map Int.natAbs = List.ofFn (fun c : Fin a => (h.getD c.1 0).natAbs) := by
        apply List.ext_getElem (by simp [hh_len])
        intro i hi1 hi2
        have hi_lt : i < h.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi_lt, Option.getD_some]
      rw [hof, List.sum_ofFn]
    have hpt : ∀ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
      intro k; dsimp only
      set t := ((k : ℕ) : ℝ) / (N : ℝ)
      have hsub : ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) = (P1 t : ℂ) - ((cert.tVal : ℝ) : ℂ) * (P0 t : ℂ) := by
        push_cast; rfl
      rw [hsub]; dsimp only [P0, P1]
      rw [prod_one_sub_cos_eq_sum_rc vOut t, sum_one_add_cos_prod_eq_sum_rc vOut t]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hexp :
          Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) *
            Complex.exp (((∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) =
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [t]; push_cast; ring
      rw [← hexp]; push_cast; ring
    have hsum_pt :
        (∑ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
          (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
          (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) =
        ∑ k : Fin N, ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) :=
      Finset.sum_congr rfl fun k _ => hpt k
    rw [hsum_pt, Finset.sum_comm]
    -- Build full ternary vector `zOf β : Fin n → ℤ`
    let zOf (β : Fin mOut → ℤ) : Fin n → ℤ := fun j =>
      if hj : j ∈ Set.range S then
        let c : Fin a := Classical.choose hj
        ε * h.getD c.1 0 * sg c
      else β (eOut.symm ⟨j, hj⟩)
    have hz_active : ∀ (β : Fin mOut → ℤ) (c : Fin a), zOf β (S c) = ε * h.getD c.1 0 * sg c := fun β c => by
      have hmem : S c ∈ Set.range S := ⟨c, rfl⟩
      dsimp only [zOf]; rw [dite_eq_left hmem]
      have hc_eq : Classical.choose hmem = c := S.injective (Classical.choose_spec hmem)
      rw [hc_eq]
    have hz_out : ∀ (β : Fin mOut → ℤ) (k : Fin mOut), zOf β (eOut k).1 = β k := fun β k => by
      dsimp only [zOf]; rw [dite_eq_right (eOut k).2]
      have : eOut.symm ⟨(eOut k).1, (eOut k).2⟩ = k := by simp
      rw [this]
    have hz_box : ∀ β ∈ ternaryBox mOut, zOf β ∈ ternaryBox n := fun β hβ => by
      rw [mem_ternaryBox]; intro j; dsimp only [zOf]
      split_ifs with hj
      · let c := Classical.choose hj
        change (ε * h.getD c.1 0 * sg c = -1 ∨ ε * h.getD c.1 0 * sg c = 0 ∨ ε * h.getD c.1 0 * sg c = 1)
        rcases hε with rfl | rfl <;> rcases htern_get c with hc | hc | hc <;>
          rcases hsg c with hs | hs <;> rw [hc, hs] <;> decide
      · exact (mem_ternaryBox.mp hβ) _
    have hz_dot : ∀ β : Fin mOut → ℤ,
        ∑ j : Fin n, zOf β j * (v j : ℤ) = ε * dotH + ∑ k : Fin mOut, β k * (vOut k : ℤ) := fun β => by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image S) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        ext j; simp [Set.mem_range]; tauto
      have hdisj : Disjoint (Finset.univ.image S) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
        obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S.injective h)]
      congr 1
      · dsimp only [dotH]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [hz_active β c]; ring
      · symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out β k])
    have hz_wt : ∀ β : Fin mOut → ℤ, l1Weight (zOf β) = wt + l1Weight β := fun β => by
      unfold l1Weight; rw [hwt_eq]
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image S) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        ext j; simp [Set.mem_range]; tauto
      have hdisj : Disjoint (Finset.univ.image S) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
        obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S.injective h)]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => by
          rw [hz_active β c]
          rcases hε with rfl | rfl <;> rcases hsg c with hs | hs <;> simp [hs]
      · symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out β k])
    have hfreq_lt_N : ∀ β ∈ ternaryBox mOut,
        (ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ)).natAbs < N := fun β hβ => by
      rw [← hz_dot β]
      have hsum_le : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
          (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      have h1 := hsum_le Finset.univ (fun j => zOf β j * (v j : ℤ))
      have h2 : ∑ j : Fin n, (zOf β j * (v j : ℤ)).natAbs ≤ ∑ j : Fin n, v j :=
        Finset.sum_le_sum fun j _ => by
          rcases (mem_ternaryBox.mp (hz_box β hβ)) j with h0 | h0 | h0 <;> simp [h0]
      omega
    have hsum_eval :
        (∑ β ∈ ternaryBox mOut, ∑ k : Fin N,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))).re =
        ∑ β ∈ ternaryBox mOut,
          if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
            (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ)) *
              ((-1 / 2 : ℝ) ^ l1Weight β))
          else 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← Finset.mul_sum, sum_exp_grid_rc hN_pos _ (hfreq_lt_N β hβ)]
      split_ifs
      · have hcast : ((-1 / 2 : ℂ) ^ l1Weight β) = (((-1 / 2 : ℝ) ^ l1Weight β : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      · simp
    rw [hsum_eval]
    have h0_mem : (0 : Fin mOut → ℤ) ∈ ternaryBox mOut := by rw [mem_ternaryBox]; intro _; exact Or.inr (Or.inl rfl)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have herase_le0 :
        ∑ β ∈ (ternaryBox mOut).erase 0,
          (if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
            (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ)) *
              ((-1 / 2 : ℝ) ^ l1Weight β))
          else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun β hβ_er => ?_
      have hβ_ne0 : β ≠ 0 := Finset.ne_of_mem_erase hβ_er
      have hβ_mem : β ∈ ternaryBox mOut := Finset.mem_of_mem_erase hβ_er
      split_ifs with hrel
      · have hwo_le : l1Weight β ≤ mOut := by
          unfold l1Weight
          calc ∑ j : Fin mOut, (β j).natAbs ≤ ∑ _j : Fin mOut, 1 :=
                Finset.sum_le_sum fun j _ => by rcases (mem_ternaryBox.mp hβ_mem) j with h0 | h0 | h0 <;> simp [h0]
            _ = mOut := by simp
        have hwo_pos : 1 ≤ l1Weight β := by
          by_contra h0; push Not at h0
          have hall0 : ∀ j : Fin mOut, β j = 0 := fun j =>
            Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp (by omega : l1Weight β = 0)) j (Finset.mem_univ _))
          exact hβ_ne0 (funext hall0)
        -- `zOf β` is a ternary relation of `v` with nonzero outer support -> `l1Weight (zOf β)` MUST be even!
        have hz_even : l1Weight (zOf β) % 2 = 0 := by
          by_contra hodd_par
          have hz_rel : zOf β ∈ ternaryRels v := by
            rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box β hβ_mem), by rw [hz_dot β]; exact hrel⟩
          have hsupp := (hodd (zOf β) hz_rel (Nat.odd_iff.mpr (by omega))).1
          apply hβ_ne0; funext k
          have := hsupp (eOut k).1 (eOut k).2
          rwa [hz_out β k] at this
        rw [hz_wt β] at hz_even
        by_cases hwt_par : wt % 2 = 0
        · have hwo_even : l1Weight β % 2 = 0 := by omega
          have hwo_ge : (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ l1Weight β := by split_ifs <;> omega
          have hcoeff := hEven hwt_par (l1Weight β) hwo_ge hwo_le hwo_even
          have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ l1Weight β := by
            have hev : Even (l1Weight β) := Nat.even_iff.mpr hwo_even
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hev.neg_one_pow, one_mul]
            positivity
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (mul_nonpos_of_nonpos_of_nonneg hcoeff hpow_nn)
        · have hwo_odd : l1Weight β % 2 = 1 := by omega
          have hcoeff := hOdd (by omega) (l1Weight β) hwo_pos hwo_le hwo_odd
          have hpow_np : (-1 / 2 : ℝ) ^ l1Weight β ≤ 0 := by
            have hod : Odd (l1Weight β) := Nat.odd_iff.mpr hwo_odd
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hod.neg_one_pow]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l1Weight β := by positivity
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (mul_nonpos_of_nonneg_of_nonpos hcoeff hpow_np)
      · exact le_rfl
    have h0_term :
        (if ε * dotH + ∑ j : Fin mOut, (0 : Fin mOut → ℤ) j * (vOut j : ℤ) = 0 then
          (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight (0 : Fin mOut → ℤ) : ℝ)) * (fh : ℝ)) *
            ((-1 / 2 : ℝ) ^ l1Weight (0 : Fin mOut → ℤ)))
        else 0) ≤
        (N : ℝ) * (if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) := by
      have hl1_0 : l1Weight (0 : Fin mOut → ℤ) = 0 := by simp [l1Weight]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hl1_0,
        Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      by_cases his : inSpan = true
      · have hdot0 : dotH = 0 := by
          have hkh0 : ∀ d : Fin dKer, (kerMulVecZ cert.ker h).getD d.1 0 = 0 := fun d => by
            have hall := List.all_eq_true.mp his
            have hd : d.1 < (kerMulVecZ cert.ker h).length := by rw [hkerMul_len]; exact d.2
            have hget : (kerMulVecZ cert.ker h).getD d.1 0 = (kerMulVecZ cert.ker h)[d.1] := by
              simp [List.getD_eq_getElem?_getD, hd]
            rw [hget]; simpa using hall _ (List.getElem_mem hd)
          have hQ : (dotH : ℚ) = 0 := by
            have h1 : (dotH : ℚ) = ∑ c : Fin a, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c := by
              dsimp only [dotH]; push_cast
              refine Finset.sum_congr rfl fun c _ => by have hc := hu0 c; push_cast at hc; rw [← hc]
            rw [h1]
            calc ∑ c : Fin a, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c
                = ∑ d : Fin dKer, u0 d * ∑ c : Fin a, K' d c * (h.getD c.1 0 : ℚ) := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
              _ = ∑ d : Fin dKer, u0 d * 0 := by
                    refine Finset.sum_congr rfl fun d _ => by
                      have hd0 := hkh0 d
                      rw [hkerMul_get h hh_len d] at hd0
                      have hdQ : (∑ c : Fin a, K' d c * (h.getD c.1 0 : ℚ)) = 0 := by
                        dsimp only [K']; exact_mod_cast hd0
                      rw [hdQ]
              _ = 0 := by simp
          exact_mod_cast hQ
        simp [his, hdot0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false his), mul_zero]
        by_cases hrel0 : ε * dotH = 0
        · simp only [hrel0, ↓reduceIte]
          have hwt_even : wt % 2 = 0 := by
            by_contra hwt_odd
            have hz0_rel : zOf 0 ∈ ternaryRels v := by
              rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box 0 h0_mem), by rw [hz_dot 0]; simp [hrel0]⟩
            have hz0_odd : Odd (l1Weight (zOf 0)) := by rw [hz_wt 0, hl1_0, add_zero]; exact Nat.odd_iff.mpr (by omega)
            have hmemH := (hodd (zOf 0) hz0_rel hz0_odd).2
            have hvec_eq : (fun c : Fin a => ((sg c * zOf 0 (S c) : ℤ) : ℚ)) =
                (ε : ℚ) • (fun c : Fin a => (h.getD c.1 0 : ℚ)) := by
              funext c; rw [hz_active 0 c, Pi.smul_apply, smul_eq_mul]
              rcases hsg c with hs | hs <;> simp [hs]
            rw [hvec_eq] at hmemH
            have hε_ne : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
            have hh_memH : (fun c : Fin a => (h.getD c.1 0 : ℚ)) ∈ Submodule.span ℚ (Set.range H) := by
              simpa [smul_smul, inv_mul_cancel₀ hε_ne] using Submodule.smul_mem _ (ε : ℚ)⁻¹ hmemH
            have hker0 := (hspanH (fun c : Fin a => (h.getD c.1 0 : ℚ))).mpr hh_memH
            apply his
            dsimp only [inSpan]
            rw [isZeroVecZ, List.all_eq_true]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
            have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget, hkerMul_get h hh_len ⟨idx, hidx_d⟩]
            have hQ := hker0 ⟨idx, hidx_d⟩
            have hZ : (∑ c : Fin a, (cert.ker.getD idx []).getD c.1 0 * h.getD c.1 0) = 0 := by
              have hQ' : (∑ c : Fin a, (((cert.ker.getD idx []).getD c.1 0 : ℤ) : ℚ) * (h.getD c.1 0 : ℚ)) = 0 := hQ
              exact_mod_cast hQ'
            rw [hZ]; simp
          have hwt_nz : wt ≠ 0 := by
            intro hw0; apply his
            dsimp only [inSpan]
            rw [isZeroVecZ, List.all_eq_true]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
            have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget, hkerMul_get h hh_len ⟨idx, hidx_d⟩]
            rw [hwt_eq] at hw0
            have hall0 : ∀ c : Fin a, h.getD c.1 0 = 0 := fun c =>
              Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hw0) c (Finset.mem_univ _))
            simp_rw [hall0]; simp
          have h0_le0 := hEven hwt_even 0 (by simp [hwt_nz, his]) (Nat.zero_le _) rfl
          simp only [Nat.cast_zero, mul_zero, sub_zero] at h0_le0
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) h0_le0
        · simp [hrel0]
    linarith
  -- STEP 3: Sum `hterm_grid` over `cert.fgTern` and conclude `0 ≤ N * mainObj < 0`!
  have hsum_phi_le :
      (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re ≤
        (N : ℝ) * (fgTernMainObjQ cert.ker mOut cert.tVal cert.fgTern : ℝ) := by
    suffices hlist : ∀ xs : List (List ℤ × ℚ × ℚ),
        checkFGTernAllQ a mOut cert.ker cert.tVal xs = true →
        (∑ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.1 (uOf t) * (P0 t : ℂ) +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).1 (uOf t) *
              ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)).re ≤
        (N : ℝ) * (fgTernMainObjQ cert.ker mOut cert.tVal xs : ℝ) from hlist cert.fgTern hfg_ok
    intro xs
    induction xs with
    | nil => intro _; simp [fgTernProjectQ, fgTernMainObjQ, evalTrigQ]
    | cons item rest ih =>
      intro hall
      rcases item with ⟨h, fh, gh⟩
      have hhead : checkFGTernAllQ a mOut cert.ker cert.tVal [(h, fh, gh)] = true := by
        unfold checkFGTernAllQ at hall ⊢; dsimp only at hall ⊢
        rw [List.all_cons, Bool.and_eq_true] at hall
        rw [List.all_cons, List.all_nil, Bool.and_true]; exact hall.1
      have htail : checkFGTernAllQ a mOut cert.ker cert.tVal rest = true := by
        unfold checkFGTernAllQ at hall ⊢; dsimp only at hall ⊢
        rw [List.all_cons, Bool.and_eq_true] at hall; exact hall.2
      have hih := ih htail
      unfold checkFGTernAllQ at hhead
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true] at hhead
      obtain ⟨⟨hh_len, htern_b⟩, hwo_ok⟩ := hhead
      have htern : ∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
        rcases htern_b x hx with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      set wt := (h.map Int.natAbs).sum
      set inSpan := isZeroVecZ (kerMulVecZ cert.ker h)
      have hEven : wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
          (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) ≤ 0 := by
        intro hpar wo hge hle hwo_ev
        simp only [hpar, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hwo_ok
        set wMin := if wt = 0 ∨ inSpan = true then 2 else 0
        set maxE := if mOut % 2 = 0 then mOut else mOut - 1
        have hwo_le_maxE : wo ≤ maxE := by dsimp only [maxE]; split_ifs <;> omega
        have hw1 : (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wMin : ℝ)) * (fh : ℝ) ≤ 0 := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.1 (le_trans hge hle)); push_cast at hq; exact hq
        have hw2 : (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (maxE : ℝ)) * (fh : ℝ) ≤ 0 := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.2 (by dsimp only [maxE]; split_ifs <;> omega))
          push_cast at hq; exact hq
        have hb := affine_le_zero_between_rc (c0 := (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ))
          (c1 := -2 * (fh : ℝ)) hge hwo_le_maxE (by linarith) (by linarith)
        linarith
      have hOdd : wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
          0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) := by
        intro hpar wo hge hle hwo_od
        have hpar_ne : wt % 2 ≠ 0 := by omega
        have hm1 : mOut ≥ 1 := by omega
        simp only [hpar_ne, ↓reduceIte, hm1, Bool.and_eq_true, decide_eq_true_eq] at hwo_ok
        set maxO := if mOut % 2 = 1 then mOut else mOut - 1
        have hwo_le_maxO : wo ≤ maxO := by dsimp only [maxO]; split_ifs <;> omega
        have hw1 : 0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (1 : ℝ)) * (fh : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).mpr hwo_ok.1; push_cast at hq; linarith
        have hw2 : 0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (maxO : ℝ)) * (fh : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.2 (by dsimp only [maxO]; split_ifs <;> omega))
          push_cast at hq; exact hq
        have hb := affine_le_zero_between_rc (c0 := -((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ)))
          (c1 := 2 * (fh : ℝ)) hge hwo_le_maxO (by push_cast; linarith) (by linarith)
        linarith
      have hpos_le := hterm_grid h fh gh 1 hh_len htern (Or.inl rfl) hEven hOdd
      have hneg_le := hterm_grid h fh gh (-1) hh_len htern (Or.inr rfl) hEven hOdd
      have hcExp_pos : ∀ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          cExpZ (kerMulVecZ cert.ker h) (uOf t) =
            Complex.exp ((((1 : ℤ) * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * t * Complex.I)) := fun k => by
        dsimp only; unfold cExpZ; rw [hfreq_h h hh_len]; congr 1; push_cast; ring
      have hcExp_neg : ∀ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          cExpZ (vecNegZ (kerMulVecZ cert.ker h)) (uOf t) =
            Complex.exp ((((-1 : ℤ) * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * t * Complex.I)) := fun k => by
        dsimp only; unfold cExpZ; rw [freqDotZ_neg (hkerMul_len h), hfreq_h h hh_len]; congr 1; push_cast; ring
      have hmain_cons : fgTernMainObjQ cert.ker mOut cert.tVal ((h, fh, gh) :: rest) =
          (if isZeroVecZ (kerMulVecZ cert.ker h) = true then
            (if h.all (· == 0) = true then (1 : ℚ) else 2) * (gh + ((mOut : ℚ) - cert.tVal) * fh)
          else 0) + fgTernMainObjQ cert.ker mOut cert.tVal rest := by
        simp [fgTernMainObjQ]
      have hproj1_cons : ∀ u : Fin dKer → ℝ,
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 u =
            (if h.all (· == 0) = true then ((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u
             else ((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u +
                  ((fh : ℝ) : ℂ) * cExpZ (vecNegZ (kerMulVecZ cert.ker h)) u) +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 u := fun u => by
        change evalTrigQ ((if h.all (· == 0) then [(kerMulVecZ cert.ker h, fh)]
          else [(kerMulVecZ cert.ker h, fh), (vecNegZ (kerMulVecZ cert.ker h), fh)]) ++
          (fgTernProjectQ cert.ker cert.tVal rest).1) u = _
        rw [evalTrigQ_append]; split_ifs <;> simp [evalTrigQ]
      have hproj2_cons : ∀ u : Fin dKer → ℝ,
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 u =
            (if h.all (· == 0) = true then ((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u
             else ((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u +
                  ((gh : ℝ) : ℂ) * cExpZ (vecNegZ (kerMulVecZ cert.ker h)) u) +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 u := fun u => by
        change evalTrigQ ((if h.all (· == 0) then [(kerMulVecZ cert.ker h, gh)]
          else [(kerMulVecZ cert.ker h, gh), (vecNegZ (kerMulVecZ cert.ker h), gh)]) ++
          (fgTernProjectQ cert.ker cert.tVal rest).2.1) u = _
        rw [evalTrigQ_append]; split_ifs <;> simp [evalTrigQ]
      rw [hmain_cons, Rat.cast_add, mul_add]
      have hsplit_sum : ∀ (f1 f2 : Fin N → ℂ),
          (∑ k : Fin N, (f1 k + f2 k)).re = (∑ k : Fin N, f1 k).re + (∑ k : Fin N, f2 k).re := fun f1 f2 => by
        rw [Finset.sum_add_distrib, Complex.add_re]
      by_cases hall0 : h.all (· == 0) = true
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
            ((((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) (uOf t)) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) +
            (evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) := fun k => by
          dsimp only; rw [hproj1_cons, hproj2_cons, ite_eq_left hall0, ite_eq_left hall0]; ring
        simp_rw [hrearr]
        rw [hsplit_sum]
        simp_rw [hcExp_pos]
        simp only [hall0, ↓reduceIte]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker h) = true
        · simp only [his, ↓reduceIte, one_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
            Rat.cast_natCast] at hpos_le ⊢
          linarith
        · simp only [his, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero] at hpos_le ⊢
          linarith
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            let kh := kerMulVecZ cert.ker h
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
            (((((gh : ℝ) : ℂ) * cExpZ kh (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ kh (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) +
             ((((gh : ℝ) : ℂ) * cExpZ (vecNegZ kh) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ (vecNegZ kh) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ))) +
            (evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) := fun k => by
          dsimp only; rw [hproj1_cons, hproj2_cons, ite_eq_right hall0, ite_eq_right hall0]; ring
        simp_rw [hrearr]
        rw [hsplit_sum, hsplit_sum]
        simp_rw [hcExp_pos, hcExp_neg]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker h) = true
        · simp only [his, hall0, Bool.false_eq_true, ↓reduceIte, Rat.cast_mul, Rat.cast_add,
            Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat] at hpos_le hneg_le ⊢
          linarith
        · simp only [his, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero] at hpos_le hneg_le ⊢
          linarith
  have hmain_lt0R : (fgTernMainObjQ cert.ker mOut cert.tVal cert.fgTern : ℝ) < 0 :=
    Rat.cast_lt_zero.mpr hmain_lt0
  nlinarith

end TheoremKMOut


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

/-! ### Full-Rank `n ≤ 20` Relation-Rank Checker (`section ProfileRR`) -/

section ProfileRR

/-- Scaling denominator `2^21` for `DP_SHIFT = 22` (`sc_caps.rs`). -/
def dpScale20 : ℕ := 2097152

/-- Scaled linear-form coefficient of `δ` (`2^(22 - s)` for `3 ≤ s ≤ 22`). -/
def wScaledA20 : ℕ → ℕ
  | 3 => 524288 | 4 => 262144 | 5 => 131072 | 6 => 65536
  | 7 => 32768  | 8 => 16384  | 9 => 8192   | 10 => 4096
  | 11 => 2048  | 12 => 1024  | 13 => 512   | 14 => 256
  | 15 => 128   | 16 => 64    | 17 => 32    | 18 => 16
  | 19 => 8     | 20 => 4     | 21 => 2     | 22 => 1
  | _ => 0

/-- Scaled constant term `s * 2^(22 - s)`. -/
def wScaledB20 (s : ℕ) : ℕ := s * wScaledA20 s

/-- Rational linear-form pass check `a * δ + b ≤ dpScale20 * δ` at `δ ≥ d_num / d_den`. -/
def lfPasses20 (a b d_num d_den : ℕ) : Bool :=
  Nat.ble a dpScale20 && Nat.ble (a * d_num + b * d_den) (dpScale20 * d_num)

/-- Odd integers in `[3, n]` for `n ≤ 20`. -/
def oddList20 (n : ℕ) : List ℕ := oddListGo n 3 10

/-- Even integers in `[4, hi]` for `hi ≤ 20`. -/
def evenList20 (hi : ℕ) : List ℕ := evenListGo hi 4 10

def buildNOdd20Go (seq : List ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | w :: ws, acc =>
    let kw := countLe seq w
    let nw :=
      if Nat.beq kw 0 then 0
      else if Nat.ble w 5 then 2 ^ (kw - 1)
      else
        let sPrev := sumOddBelow acc (w - 4)
        let mw := natMin (1 + sPrev) (2 ^ (kw - 1))
        2 ^ (kw - 1) * mw
    buildNOdd20Go seq ws ((w, nw) :: acc)

def buildNOdd20 (seq : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  buildNOdd20Go seq (oddList20 n) []

def sumLayersGo20 : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, aa, ab => (aa, ab)
  | sk :: xs, k, kLo, aa, ab =>
    if Nat.ble (kLo + 1) k then
      let numNew := if Nat.beq k 1 then 1 else 2 ^ (k - 2)
      sumLayersGo20 xs (k + 1) kLo (aa + numNew * wScaledA20 sk) (ab + numNew * wScaledB20 sk)
    else
      sumLayersGo20 xs (k + 1) kLo aa ab

def aCoeffGen20 (seq : List ℕ) (n j : ℕ) : ℕ × ℕ :=
  let s1 := listGetD seq 0 0
  let thresh := j + s1
  let kLo := countLe seq thresh
  let (baseA, baseB) :=
    if Nat.ble 1 kLo && Nat.ble thresh n then
      let m35 := countLeTake seq kLo 5
      let availLo := 2 ^ (kLo - 1) - m35
      (availLo * wScaledA20 thresh, availLo * wScaledB20 thresh)
    else (0, 0)
  sumLayersGo20 seq 1 kLo baseA baseB

def aCoeff333_20 (seq : List ℕ) (n j : ℕ) : ℕ × ℕ :=
  let thresh := j + 3
  let kLo := natMax 3 (countLe seq thresh)
  let (baseA, baseB) :=
    if Nat.ble thresh n then
      let availLo := 2 ^ (kLo - 1) - 4
      (availLo * wScaledA20 thresh, availLo * wScaledB20 thresh)
    else (0, 0)
  sumLayersGo20 seq 1 kLo baseA baseB

def cosetEntry20 (seq : List ℕ) (nOdd : List (ℕ × ℕ)) (s1 : ℕ) (gSet : List ℕ) (s : ℕ) : ℕ × ℕ :=
  let kw := countLe seq s
  if Nat.beq kw 0 then (0, 0)
  else
    let nonG := if Nat.ble (s1 + 4) s then sumNonG nOdd gSet s (evenList20 (s - s1)) 0 else 0
    let mk := natMin (1 + nonG) (2 ^ (kw - 1))
    (mk * wScaledA20 s, mk * wScaledB20 s)

def buildCosetTable20 (seq : List ℕ) (nOdd : List (ℕ × ℕ)) (n s1 : ℕ) (gSet : List ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (oddList20 n).map fun s =>
    let (a, b) := cosetEntry20 seq nOdd s1 gSet s
    (s, a, b)

def sumTail333_20 (tbl : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, ta, tb => (ta, tb)
  | sk :: xs, k, ta, tb =>
    if Nat.ble 4 k then
      let numNew := 2 ^ (k - 2)
      let (ba, bb) := bestCosetFromTable tbl sk
      sumTail333_20 tbl xs (k + 1) (ta + numNew * ba) (tb + numNew * bb)
    else
      sumTail333_20 tbl xs (k + 1) ta tb

def checkSeq333_20 (n : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  let R := seq.length
  if Nat.beq R 3 then
    lfPasses20 (5 * 262144) (7 * 524288) d_num d_den
  else if Nat.ble (listGetD seq 3 0) 9 then
    false
  else
    let nOdd := buildNOdd20 seq n
    let gSet := (evenList20 (n - 3)).filter fun j =>
      let (aa, ab) := aCoeff333_20 seq n j
      lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
    let tbl := buildCosetTable20 seq nOdd n 3 gSet
    let addE3 := fun (ta tb j cap : ℕ) =>
      if memNat gSet j then
        let (aa, ab) := aCoeff333_20 seq n j
        (ta + cap * aa, tb + cap * ab)
      else (ta, tb)
    let (e1a, e1b) := addE3 (5 * 262144) (7 * 524288) 4 3
    let (e2a, e2b) := addE3 e1a e1b 6 12
    let (e3a, e3b) := addE3 e2a e2b 8 12
    let (totA, totB) := sumTail333_20 tbl seq 1 e3a e3b
    lfPasses20 totA totB d_num d_den

def checkSeq335_20 (n : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  if Nat.ble n 6 then false
  else
    let R := seq.length
    if Nat.beq R 3 then
      lfPasses20 (37 * 32768) (125 * 32768) d_num d_den
    else if Nat.ble (listGetD seq 3 0) 11 then
      false
    else
      let nOdd := buildNOdd20 seq n
      let gSet := (evenList20 (n - 3)).filter fun j =>
        let (aa, ab) := aCoeff333_20 seq n j
        lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
      if memNat gSet 4 then
        let (a4, b4) := aCoeff333_20 seq n 4
        if lfLeDlo a4 b4 (5 * 32768) (13 * 32768) d_num d_den then
          let tbl := buildCosetTable20 seq nOdd n 3 gSet
          let (totA, totB) := sumTail333_20 tbl seq 1 (37 * 32768) (125 * 32768)
          lfPasses20 totA totB d_num d_den
        else false
      else false

/-- Scaling denominator `2^29` for `DP30_SHIFT = 30` support-deduplicated `[3,3,3,...]` / `[3,3,5,...]` checks. -/
def dpScale30 : ℕ := 536870912

/-- Scaled linear-form coefficient `2^(30 - s)` for `s ≤ 30` (`2 * δ / 2^s` scaled by `2^29`). -/
def wScaledA30 (s : ℕ) : ℕ :=
  if Nat.ble s 30 then 2 ^ (30 - s) else 0

/-- Scaled constant term `s * 2^(30 - s)`. -/
def wScaledB30 (s : ℕ) : ℕ := s * wScaledA30 s

/-- Rational linear-form pass check `a * δ + b ≤ dpScale30 * δ` at `δ ≥ d_num / d_den`. -/
def lfPasses30 (a b d_num d_den : ℕ) : Bool :=
  Nat.ble a dpScale30 && Nat.ble (a * d_num + b * d_den) (dpScale30 * d_num)

def sumDedup333Aux (a w3 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | [], _, ra, rb, sa, sb => (ra, rb, sa, sb)
  | sk :: xs, idx, ra, rb, sa, sb =>
    if Nat.ble 3 idx then
      let cnt := if Nat.beq idx 3 && Nat.ble w3 10 then 5 else 2 ^ (idx - 1)
      let ra' := ra + cnt * wScaledA30 sk
      let rb' := rb + cnt * wScaledB30 sk
      let addSh := fun (ta tb we ecap : ℕ) =>
        if Nat.ble (we + sk) a then
          (ta + ecap * cnt * wScaledA30 (we + sk), tb + ecap * cnt * wScaledB30 (we + sk))
        else (ta, tb)
      let (s1a, s1b) := addSh sa sb 4 3
      let (s2a, s2b) := addSh s1a s1b 6 12
      let (s3a, s3b) := addSh s2a s2b 8 12
      sumDedup333Aux a w3 xs (idx + 1) ra' rb' s3a s3b
    else
      sumDedup333Aux a w3 xs (idx + 1) ra rb sa sb

/-- Support-deduplicated `[3, 3, 3, w_3 ≥ 5, ...]` Riesz check matching `sc_caps.rs::check_seq_333_dedup`. -/
def checkSeq333_dedup_20 (a : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  if Nat.ble 4 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) &&
     (listGetD seq 2 0 == 3) && Nat.ble 5 (listGetD seq 3 0) then
    let w3 := listGetD seq 3 0
    let (ra, rb, sa, sb) := sumDedup333Aux a w3 seq 0 0 0 0 0
    lfPasses30 ra (rb + 3 * dpScale30) d_num d_den &&
    lfPasses30 (5 * 67108864 + ra + sa) (7 * 134217728 + rb + sb) d_num d_den
  else false

def sumDedup335Aux (a w3 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | [], _, ra, rb, sa, sb => (ra, rb, sa, sb)
  | sk :: xs, idx, ra, rb, sa, sb =>
    if Nat.ble 3 idx then
      let cntK := if Nat.beq idx 3 && Nat.ble w3 12 then 5 else 2 ^ (idx - 1)
      let cntO := if Nat.beq idx 3 then (if Nat.ble 13 w3 then 4 else if Nat.ble 7 w3 then 5 else 6) else 2 ^ (idx - 1)
      let ra' := ra + cntK * wScaledA30 sk
      let rb' := rb + cntK * wScaledB30 sk
      let (sa', sb') :=
        if Nat.ble (4 + sk) a then
          (sa + cntO * wScaledA30 (4 + sk), sb + cntO * wScaledB30 (4 + sk))
        else (sa, sb)
      sumDedup335Aux a w3 xs (idx + 1) ra' rb' sa' sb'
    else
      sumDedup335Aux a w3 xs (idx + 1) ra rb sa sb

/-- Support-deduplicated `[3, 3, 5, w_3 ≥ 5, ...]` Riesz check matching `sc_caps.rs::check_seq_335_dedup`. -/
def checkSeq335_dedup_20 (a : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  if Nat.ble 4 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) &&
     (listGetD seq 2 0 == 5) && Nat.ble 5 (listGetD seq 3 0) then
    let w3 := listGetD seq 3 0
    let (ra, rb, sa, sb) := sumDedup335Aux a w3 seq 0 0 0 0 0
    let ka := 5 * 67108864 + ra
    let kb := 9 * 134217728 + rb
    Nat.ble ka (2 * dpScale30) && Nat.ble (ka * d_num + kb * d_den) (2 * dpScale30 * d_num) &&
    lfPasses30 (37 * 8388608 + ra) (125 * 8388608 + rb) d_num d_den &&
    lfPasses30 (268435456 + ra + sa) (7 * 134217728 + rb + sb) d_num d_den
  else false

/-- Full-rank Schur killing predicate (`r = seq.length` only, matching fixed `sc_caps.rs`). -/
def schurKillsFull (seq : List ℕ) (T s1 W0 k t kw0 : ℕ) : Bool :=
  let R := seq.length
  let loR := natMax (natMax k kw0) 3
  if Nat.ble loR R then
    let pRest := prodSliceGo seq 0 (t + 1) R 1
    Nat.ble ((s1 * W0 - 1) ^ t * pRest) (T * s1 ^ (t - 1))
  else false

def schurCapKFull (seq : List ℕ) (T s1 W0 k kw0 : ℕ) : ℕ :=
  let qMax :=
    if Nat.ble 2 k then
      match findNatRange (fun t => schurKillsFull seq T s1 W0 k t kw0) 1 (k - 1) with
      | some t => 2 ^ (t - 1) - 1
      | none => 2 ^ (k - 1) - 1
    else 2 ^ (k - 1) - 1
  natMin (2 ^ (k - 1) - 1) (2 ^ (k - 2) + qMax)

def schurCollect20 (seq : List ℕ) (T s1 W0 kw0 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) : List ℕ → List (ℕ × ℕ) → ℕ →
    ℕ × ℕ × List ℕ × List ℕ × List ℕ
  | sk :: xs', (la, lb) :: vs', k =>
    let numNew := 2 ^ (k - 2)
    let forcedS := natMax sk (W0 + 2)
    let (ha, hb) := bestCosetFromTable tbl forcedS
    let cap := schurCapKFull seq T s1 W0 k kw0
    let (ra, rb, caps, das, dbs) := schurCollect20 seq T s1 W0 kw0 tbl xs' vs' (k + 1)
    (numNew * ha + ra, numNew * hb + rb, cap :: caps, (la - ha) :: das, (lb - hb) :: dbs)
  | _, _, _ => (0, 0, [], [], [])

def checkSeqSchurW0_20 (seq : List ℕ) (T d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 : ℕ) : Bool :=
  let kw0 := countLe seq W0
  match seq, vLo with
  | _ :: xs, (v1a, v1b) :: vs =>
    let (hiA, hiB, caps, dAs, dBs) := schurCollect20 seq T s1 W0 kw0 tbl xs vs 2
    let totA := v1a + hiA + abelCapSumAux caps (suffixMaxList dAs)
    let totB := v1b + hiB + abelCapSumAux caps (suffixMaxList dBs)
    lfPasses20 totA totB d_num d_den
  | _, _ => false

def sumBaseGen20 : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, aa, ab => (aa, ab)
  | (ba, bb) :: xs, k, aa, ab =>
    let numNew := if Nat.beq k 1 then 1 else 2 ^ (k - 2)
    sumBaseGen20 xs (k + 1) (aa + numNew * ba) (ab + numNew * bb)

def trySchurW0_20 (n : ℕ) (seq : List ℕ) (T d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.ble (W0 + 1) n then
      if checkSeqSchurW0_20 seq T d_num d_den s1 tbl vLo W0 then true
      else trySchurW0_20 n seq T d_num d_den s1 tbl vLo (W0 + 2) fuel
    else false

def checkSeqGen_20 (n : ℕ) (seq : List ℕ) (T d_num d_den : ℕ) : Bool :=
  let s1 := listGetD seq 0 0
  let nOdd := buildNOdd20 seq n
  let gSet := (evenList20 (n - s1)).filter fun j =>
    let (aa, ab) := aCoeffGen20 seq n j
    lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
  let tbl := buildCosetTable20 seq nOdd n s1 gSet
  let vLo := seq.map fun sk => bestCosetFromTable tbl sk
  let (baseA, baseB) := sumBaseGen20 vLo 1 0 0
  if lfPasses20 baseA baseB d_num d_den then true
  else if Nat.ble seq.length 1 then false
  else trySchurW0_20 n seq T d_num d_den s1 tbl vLo s1 10

/-- Full-rank `n ≤ 20` relation-rank sequence checker matching `tools/wbounds/src/sc_caps.rs::check_seq_rr`. -/
def checkSeqRR_20 (a T d_num d_den : ℕ) (s : List ℕ) : Bool :=
  if Nat.ble 3 a && Nat.ble a 20 then
    if Nat.ble 3 s.length && (listGetD s 0 0 == 3) && (listGetD s 1 0 == 3) && (listGetD s 2 0 == 3) then
      checkSeq333_20 a s d_num d_den || checkSeq333_dedup_20 a s d_num d_den
    else if Nat.ble 7 a && Nat.ble 3 s.length && (listGetD s 0 0 == 3) && (listGetD s 1 0 == 3) && (listGetD s 2 0 == 5) then
      checkSeq335_20 a s d_num d_den || checkSeq335_dedup_20 a s d_num d_den || checkSeqGen_20 a s T d_num d_den
    else
      checkSeqGen_20 a s T d_num d_den
  else false

private lemma wScaled20_eq {s : ℕ} (hs3 : 3 ≤ s) (hs20 : s ≤ 20) (δ : ℝ) :
    ((wScaledA20 s : ℝ) * δ + (wScaledB20 s : ℝ)) / (dpScale20 : ℝ) =
      2 * ((δ + (s : ℝ)) / (2 : ℝ) ^ s) := by
  interval_cases s <;> (simp [wScaledA20, wScaledB20, dpScale20]; ring)

private lemma wScaled20_anti_succ {s : ℕ} (hs3 : 3 ≤ s) (hs19 : s ≤ 19) :
    wScaledA20 (s + 1) ≤ wScaledA20 s ∧ wScaledB20 (s + 1) ≤ wScaledB20 s := by
  interval_cases s <;> decide

private lemma wScaled20_anti {s₁ s₂ : ℕ} (h3 : 3 ≤ s₁) (hle : s₁ ≤ s₂) (h20 : s₂ ≤ 20) :
    wScaledA20 s₂ ≤ wScaledA20 s₁ ∧ wScaledB20 s₂ ≤ wScaledB20 s₁ := by
  induction s₂, hle using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ k hk ih =>
    have hstep := wScaled20_anti_succ (le_trans h3 hk) (by omega)
    have ih' := ih (by omega)
    exact ⟨le_trans hstep.1 ih'.1, le_trans hstep.2 ih'.2⟩

private lemma lfPasses20_sound {a b d_num d_den : ℕ} {δ : ℝ}
    (hden : 0 < d_den) (hδ : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : lfPasses20 a b d_num d_den = true) :
    ((a : ℝ) * δ + (b : ℝ)) / (dpScale20 : ℝ) ≤ δ := by
  have hle : lfLeDlo a b dpScale20 0 d_num d_den = true := by
    unfold lfPasses20 at hchk; unfold lfLeDlo; simpa using hchk
  have h := lfLeDlo_sound hden hδ hle
  rw [div_le_iff₀ (by norm_num [dpScale20] : (0 : ℝ) < (dpScale20 : ℝ))]
  simp only [Nat.cast_zero, add_zero] at h
  linarith

private lemma mem_oddList20 {n : ℕ} (hn : n ≤ 20) (x : ℕ) :
    x ∈ oddList20 n ↔ Odd x ∧ 3 ≤ x ∧ x ≤ n := by
  have ⟨hmem, _, hcomp⟩ := oddListGo_spec n 3 10
  constructor
  · intro hx; obtain ⟨h1, h2, h3⟩ := hmem x hx; exact ⟨Nat.odd_iff.mpr h3, h1, h2⟩
  · rintro ⟨hodd, h1, h2⟩; exact hcomp x h1 h2 (Nat.odd_iff.mp hodd) (by omega)

private lemma nodup_oddList20 (n : ℕ) : (oddList20 n).Nodup := (oddListGo_spec n 3 10).2.1

private lemma mem_evenList20 {hi : ℕ} (hhi : hi ≤ 20) (x : ℕ) :
    x ∈ evenList20 hi ↔ Even x ∧ 4 ≤ x ∧ x ≤ hi := by
  have ⟨hmem, _, hcomp⟩ := evenListGo_spec hi 4 10
  constructor
  · intro hx; obtain ⟨h1, h2, h3⟩ := hmem x hx; exact ⟨Nat.even_iff.mpr h3, h1, h2⟩
  · rintro ⟨hev, h1, h2⟩; exact hcomp x h1 h2 (Nat.even_iff.mp hev) (by omega)

private lemma nodup_evenList20 (hi : ℕ) : (evenList20 hi).Nodup := (evenListGo_spec hi 4 10).2.1

private lemma trySchurW0_20_spec (n : ℕ) (seq : List ℕ) (T d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 fuel : ℕ)
    (hodd : Odd W0) (h : trySchurW0_20 n seq T d_num d_den s1 tbl vLo W0 fuel = true) :
    ∃ w0, Odd w0 ∧ W0 ≤ w0 ∧ w0 + 1 ≤ n ∧
      checkSeqSchurW0_20 seq T d_num d_den s1 tbl vLo w0 = true := by
  induction fuel generalizing W0 with
  | zero => simp [trySchurW0_20] at h
  | succ fuel ih =>
    unfold trySchurW0_20 at h
    cases hb : Nat.ble (W0 + 1) n
    · rw [hb] at h; simp at h
    · have hle : W0 + 1 ≤ n := (ble_iff (W0 + 1) n).mp hb
      rw [hb] at h; simp only [↓reduceIte] at h
      cases hc : checkSeqSchurW0_20 seq T d_num d_den s1 tbl vLo W0
      · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨w0, hwo, hwlo, hwn, hchk⟩ := ih (W0 + 2) (by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩) h
        exact ⟨w0, hwo, by omega, hwn, hchk⟩
      · exact ⟨W0, hodd, le_rfl, hle, hc⟩

private lemma sumLayersGo20_add (l : List ℕ) (k kLo aa ab : ℕ) :
    sumLayersGo20 l k kLo aa ab =
      (aa + (sumLayersGo20 l k kLo 0 0).1, ab + (sumLayersGo20 l k kLo 0 0).2) := by
  induction l generalizing k aa ab with
  | nil => simp [sumLayersGo20]
  | cons sk xs ih =>
    unfold sumLayersGo20
    cases Nat.ble (kLo + 1) k
    · exact ih (k + 1) aa ab
    · simp only [↓reduceIte]
      rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
      ext <;> dsimp <;> omega

private lemma sumLayersGo20_ofFn {R : ℕ} (f : Fin R → ℕ) (kLo : ℕ) :
    (sumLayersGo20 (List.ofFn f) 1 kLo 0 0).1 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
        (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (f a) ∧
    (sumLayersGo20 (List.ofFn f) 1 kLo 0 0).2 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
        (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (f a) := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      (sumLayersGo20 (List.ofFn g) (base + 1) kLo 0 0).1 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ base + a.1),
          (if base + a.1 = 0 then 1 else 2 ^ (base + a.1 - 1)) * wScaledA20 (g a) ∧
      (sumLayersGo20 (List.ofFn g) (base + 1) kLo 0 0).2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ base + a.1),
          (if base + a.1 = 0 then 1 else 2 ^ (base + a.1 - 1)) * wScaledB20 (g a) by
    simpa using this R f 0
  intro m
  induction m with
  | zero => intro g base; simp [sumLayersGo20]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (val : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => kLo ≤ base + a.1), val a =
          (if kLo ≤ base then val 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ (base + 1) + a.1), val a.succ := by
      intro val
      let S := Finset.univ.filter fun a : Fin (m + 1) => kLo ≤ base + a.1
      let S' := Finset.univ.filter fun a : Fin m => kLo ≤ (base + 1) + a.1
      have hbij : ∑ a ∈ S.erase 0, val a = ∑ a ∈ S', val a.succ := by
        refine Finset.sum_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have hcond := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hv : (a.pred ha0).1 + 1 = a.1 := by
            cases a using Fin.cases with
            | zero => exact absurd rfl ha0
            | succ b => simp
          omega
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          simpa [Fin.succ_pred, ha0, hb0] using congrArg Fin.succ heq
        · intro b hb
          have hcond := (Finset.mem_filter.mp hb).2
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, by simp⟩
        · intro a ha; simp [Fin.succ_pred]
      change ∑ a ∈ S, val a = (if kLo ≤ base then val 0 else 0) + ∑ a ∈ S', val a.succ
      by_cases h0 : kLo ≤ base
      · have hm : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        rw [← Finset.add_sum_erase S val hm, hbij]; simp [h0]
      · have hnot : (0 : Fin (m + 1)) ∉ S := fun hm => h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0]; exact hbij
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumLayersGo20]
    cases hb : Nat.ble (kLo + 1) (base + 1)
    · have hnot : ¬ kLo ≤ base := by have := (ble_iff (kLo + 1) (base + 1)).not.mp (by simp [hb]); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [hih.1, hsplit]; simp [hnot], by rw [hih.2, hsplit]; simp [hnot]⟩
    · have hle : kLo ≤ base := by have := (ble_iff (kLo + 1) (base + 1)).mp hb; omega
      simp only [↓reduceIte, zero_add]; rw [sumLayersGo20_add]
      exact ⟨by dsimp; rw [hih.1, hsplit]; simp [hle], by dsimp; rw [hih.2, hsplit]; simp [hle]⟩

private lemma sumTail333_20_add (tbl : List (ℕ × ℕ × ℕ)) (l : List ℕ) (k ta tb : ℕ) :
    sumTail333_20 tbl l k ta tb =
      (ta + (sumTail333_20 tbl l k 0 0).1, tb + (sumTail333_20 tbl l k 0 0).2) := by
  induction l generalizing k ta tb with
  | nil => simp [sumTail333_20]
  | cons sk xs ih =>
    unfold sumTail333_20
    cases Nat.ble 4 k
    · exact ih (k + 1) ta tb
    · simp only [↓reduceIte]
      rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
      ext <;> dsimp <;> omega

private lemma sumTail333_20_ofFn (tbl : List (ℕ × ℕ × ℕ)) {R : ℕ} (f : Fin R → ℕ) :
    (sumTail333_20 tbl (List.ofFn f) 1 0 0).1 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        2 ^ (a.1 - 1) * (bestCosetFromTable tbl (f a)).1 ∧
    (sumTail333_20 tbl (List.ofFn f) 1 0 0).2 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        2 ^ (a.1 - 1) * (bestCosetFromTable tbl (f a)).2 := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      (sumTail333_20 tbl (List.ofFn g) (base + 1) 0 0).1 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          2 ^ (base + a.1 - 1) * (bestCosetFromTable tbl (g a)).1 ∧
      (sumTail333_20 tbl (List.ofFn g) (base + 1) 0 0).2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          2 ^ (base + a.1 - 1) * (bestCosetFromTable tbl (g a)).2 by
    simpa using this R f 0
  intro m
  induction m with
  | zero => intro g base; simp [sumTail333_20]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (val : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => 3 ≤ base + a.1), val a =
          (if 3 ≤ base then val 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ (base + 1) + a.1), val a.succ := by
      intro val
      let S := Finset.univ.filter fun a : Fin (m + 1) => 3 ≤ base + a.1
      let S' := Finset.univ.filter fun a : Fin m => 3 ≤ (base + 1) + a.1
      have hbij : ∑ a ∈ S.erase 0, val a = ∑ a ∈ S', val a.succ := by
        refine Finset.sum_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have hcond := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hv : (a.pred ha0).1 + 1 = a.1 := by
            cases a using Fin.cases with
            | zero => exact absurd rfl ha0
            | succ b => simp
          omega
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          simpa [Fin.succ_pred, ha0, hb0] using congrArg Fin.succ heq
        · intro b hb
          have hcond := (Finset.mem_filter.mp hb).2
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, by simp⟩
        · intro a ha; simp [Fin.succ_pred]
      change ∑ a ∈ S, val a = (if 3 ≤ base then val 0 else 0) + ∑ a ∈ S', val a.succ
      by_cases h0 : 3 ≤ base
      · have hm : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        rw [← Finset.add_sum_erase S val hm, hbij]; simp [h0]
      · have hnot : (0 : Fin (m + 1)) ∉ S := fun hm => h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0]; exact hbij
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumTail333_20]
    cases hb : Nat.ble 4 (base + 1)
    · have hnot : ¬ 3 ≤ base := by have := (ble_iff 4 (base + 1)).not.mp (by simp [hb]); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [hih.1, hsplit]; simp [hnot], by rw [hih.2, hsplit]; simp [hnot]⟩
    · have hle : 3 ≤ base := by have := (ble_iff 4 (base + 1)).mp hb; omega
      simp only [↓reduceIte, zero_add]; rw [sumTail333_20_add]
      exact ⟨by dsimp; rw [hih.1, hsplit]; simp [hle], by dsimp; rw [hih.2, hsplit]; simp [hle]⟩

private lemma sumBaseGen20_add (l : List (ℕ × ℕ)) (k ta tb : ℕ) :
    sumBaseGen20 l k ta tb =
      (ta + (sumBaseGen20 l k 0 0).1, tb + (sumBaseGen20 l k 0 0).2) := by
  induction l generalizing k ta tb with
  | nil => simp [sumBaseGen20]
  | cons p xs ih =>
    rcases p with ⟨ba, bb⟩
    unfold sumBaseGen20
    rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
    ext <;> dsimp <;> omega

private lemma sumBaseGen20_ofFn {R : ℕ} (v : Fin R → ℕ × ℕ) :
    (sumBaseGen20 (List.ofFn v) 1 0 0).1 =
      ∑ a : Fin R, (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * (v a).1 ∧
    (sumBaseGen20 (List.ofFn v) 1 0 0).2 =
      ∑ a : Fin R, (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * (v a).2 := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ × ℕ) (base : ℕ),
      (sumBaseGen20 (List.ofFn g) (base + 1) 0 0).1 =
        ∑ a : Fin m, (if base + a.1 = 0 then 1 else 2 ^ (base + a.1 - 1)) * (g a).1 ∧
      (sumBaseGen20 (List.ofFn g) (base + 1) 0 0).2 =
        ∑ a : Fin m, (if base + a.1 = 0 then 1 else 2 ^ (base + a.1 - 1)) * (g a).2 by
    simpa using this R v 0
  intro m
  induction m with
  | zero => intro g base; simp [sumBaseGen20]
  | succ m ih =>
    intro g base
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumBaseGen20, sumBaseGen20_add]
    exact ⟨by dsimp; rw [hih.1, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm],
      by dsimp; rw [hih.2, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm]⟩

private lemma schurCollect20_spec (seq : List ℕ) (T s1 W0 kw0 : ℕ) (tbl : List (ℕ × ℕ × ℕ))
    {M : ℕ} (base : ℕ) (sFn : Fin M → ℕ) (vFn : Fin M → ℕ × ℕ) :
    let res := schurCollect20 seq T s1 W0 kw0 tbl (List.ofFn sFn) (List.ofFn vFn) base
    res.1 = ∑ i : Fin M, 2 ^ (base + i.1 - 2) * (bestCosetFromTable tbl (max (sFn i) (W0 + 2))).1 ∧
    res.2.1 = ∑ i : Fin M, 2 ^ (base + i.1 - 2) * (bestCosetFromTable tbl (max (sFn i) (W0 + 2))).2 ∧
    res.2.2.1 = List.ofFn (fun i : Fin M => schurCapKFull seq T s1 W0 (base + i.1) kw0) ∧
    res.2.2.2.1 = List.ofFn (fun i : Fin M => (vFn i).1 - (bestCosetFromTable tbl (max (sFn i) (W0 + 2))).1) ∧
    res.2.2.2.2 = List.ofFn (fun i : Fin M => (vFn i).2 - (bestCosetFromTable tbl (max (sFn i) (W0 + 2))).2) := by
  induction M generalizing base with
  | zero => simp [schurCollect20]
  | succ M ih =>
    have hih := ih (base + 1) (fun i => sFn i.succ) (fun i => vFn i.succ)
    dsimp only at hih
    rw [List.ofFn_succ, List.ofFn_succ]
    unfold schurCollect20
    simp only [natMax_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hih.1, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm]
    · rw [hih.2.1, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm]
    · rw [hih.2.2.1, List.ofFn_succ]; congr 1; congr 1; funext i; simp [Nat.add_comm, Nat.add_left_comm]
    · rw [hih.2.2.2.1, List.ofFn_succ]
    · rw [hih.2.2.2.2, List.ofFn_succ]

private lemma buildNOdd20_sound {R n : ℕ} (hn20 : n ≤ 20) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hRn : R ≤ n) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    ∀ w, Odd w → 3 ≤ w → w ≤ n →
      (O.filter fun x => l1Weight x = w).card ≤ 2 * lookupOdd (buildNOdd20 seq n) w := by
  classical
  intro O seq
  let Owt : ℕ → Finset (Fin n → ℤ) := fun w => O.filter fun x => l1Weight x = w
  have hstep : ∀ (ws : List ℕ) (acc : List (ℕ × ℕ)),
      ws.Nodup →
      (acc.map Prod.fst).Nodup →
      (∀ w ∈ ws, Odd w ∧ 3 ≤ w ∧ w ≤ n) →
      (∀ w ∈ ws, w ∉ acc.map Prod.fst) →
      (∀ w ∈ ws, ∀ u, Odd u → 3 ≤ u → u + 4 ≤ w → u ∈ acc.map Prod.fst ∨ (u ∈ ws ∧ u < w)) →
      (∀ p ∈ acc, (Owt p.1).card ≤ 2 * p.2) →
      (∀ w ∈ ws, ∀ u ∈ ws, u < w → (∃ ws1 ws2, ws = ws1 ++ u :: ws2 ∧ w ∈ ws2)) →
      ((buildNOdd20Go seq ws acc).map Prod.fst).Nodup ∧
      (∀ p ∈ buildNOdd20Go seq ws acc, (Owt p.1).card ≤ 2 * p.2) ∧
      (∀ w ∈ ws, ∃ c, (w, c) ∈ buildNOdd20Go seq ws acc) ∧
      (∀ p ∈ acc, p ∈ buildNOdd20Go seq ws acc) := by
    intro ws
    induction ws with
    | nil => intro acc _ hnd_acc _ _ _ hacc _; exact ⟨hnd_acc, hacc, by simp, fun p hp => hp⟩
    | cons w ws' ih =>
      intro acc hnd_ws hnd_acc hws_odd hws_disj hprev_cov hacc hord
      rw [List.nodup_cons] at hnd_ws
      have hw_odd : Odd w := (hws_odd w (List.mem_cons_self ..)).1
      have hw_ge3 : 3 ≤ w := (hws_odd w (List.mem_cons_self ..)).2.1
      have hw_le : w ≤ n := (hws_odd w (List.mem_cons_self ..)).2.2
      have hu_in_acc : ∀ u, Odd u → 3 ≤ u → u + 4 ≤ w → u ∈ acc.map Prod.fst := by
        intro u hu_odd hu3 hu4
        rcases hprev_cov w (List.mem_cons_self ..) u hu_odd hu3 hu4 with h1 | ⟨hmem, hlt⟩
        · exact h1
        · exfalso
          obtain ⟨ws1, ws2, hEq, hw2⟩ := hord w (List.mem_cons_self ..) u hmem hlt
          cases ws1 with
          | nil => simp only [List.nil_append, List.cons.injEq] at hEq; omega
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            have hw_in_ws' : w ∈ ws' := by rw [hEq.2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw2)
            exact hnd_ws.1 hw_in_ws'
      let kw := countLe seq w
      let nw :=
        if Nat.beq kw 0 then 0
        else if Nat.ble w 5 then 2 ^ (kw - 1)
        else
          let sPrev := sumOddBelow acc (w - 4)
          let mw := natMin (1 + sPrev) (2 ^ (kw - 1))
          2 ^ (kw - 1) * mw
      have hnw_bound : (Owt w).card ≤ 2 * nw := by
        have hkw_le_R : kw ≤ R := by
          dsimp only [kw, seq]; rw [countLe_ofFn]
          exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        by_cases hkw0 : kw = 0
        · have hbeq : Nat.beq kw 0 = true := (beq_iff kw 0).mpr hkw0
          have hnw0 : nw = 0 := by dsimp only [nw]; rw [hbeq]; simp
          rw [hnw0, mul_zero]
          have hemp : Owt w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
            have hxw : l1Weight x = w := (Finset.mem_filter.mp hx).2
            obtain ⟨_, hxV⟩ := mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)
            have hbot : Submodule.span ℚ (Set.range fun a : Fin kw => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
              rw [Set.range_eq_empty_iff.mpr ⟨fun a => Fin.elim0 (hkw0 ▸ a)⟩, Submodule.span_empty]
            rw [hbot] at hxV
            have hx0 : x = 0 := by
              funext i; have := congrFun hxV i; dsimp only [vecQ, Pi.zero_apply] at this; exact_mod_cast this
            have hodd0 := (Finset.mem_filter.mp hxO).2
            rw [hx0, l1Weight_zero] at hodd0; exact Nat.not_odd_zero hodd0
          rw [hemp, Finset.card_empty]
        · have hkw_pos : 1 ≤ kw := by omega
          have hbeq : Nat.beq kw 0 = false := by
            cases hb : Nat.beq kw 0; rfl; exact absurd ((beq_iff kw 0).mp hb) hkw0
          let hk : Fin kw → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
          have hk_li : LinearIndependent ℚ (fun a => vecQ (hk a)) :=
            hh_li.comp (fun a : Fin kw => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
          have hL_card : (oddCosets hk).card = 2 ^ (kw - 1) := by
            have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin kw => vecQ (hk a)) :=
              Submodule.subset_span ⟨⟨0, hkw_pos⟩, rfl⟩
            have h0_odd : mod2Parity (suppVec (h ⟨0, by omega⟩)) = 1 :=
              (mod2Parity_eq_one_iff_odd (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1)).mpr
                (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2
            exact card_oddCosets_eq hkw_pos (by omega) hk_li h0_mem h0_odd
          have hpart : (Owt w).card = ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
              · intro hx
                have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
                have hxw : l1Weight x = w := (Finset.mem_filter.mp hx).2
                obtain ⟨_, hxV⟩ := mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)
                have hbox : x ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
                refine ⟨suppVec x, mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV, rfl⟩,
                  (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, hx, rfl⟩
              · rintro ⟨_, _, hx, _⟩; exact hx
            · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          by_cases hw5 : w ≤ 5
          · have hble : Nat.ble w 5 = true := (ble_iff w 5).mpr hw5
            have hnw_eq : nw = 2 ^ (kw - 1) := by dsimp only [nw]; rw [hbeq, hble]; simp
            rw [hnw_eq, hpart]
            calc ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card
                ≤ ∑ _u ∈ oddCosets hk, 2 := Finset.sum_le_sum fun u _ =>
                  card_H_S_le_two_of_le_five hv_pos hv_inj u _
                    (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
                    (fun x hx => (Finset.mem_filter.mp hx).2)
                    (fun x hx => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2; omega)
              _ = 2 * 2 ^ (kw - 1) := by rw [Finset.sum_const, smul_eq_mul, hL_card, mul_comm]
          · have hble : Nat.ble w 5 = false := by
              cases hb : Nat.ble w 5; rfl; exact absurd ((ble_iff w 5).mp hb) hw5
            have hnw_eq : nw = 2 ^ (kw - 1) * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1)) := by
              dsimp only [nw]; rw [hbeq, hble]; simp [natMin_eq]
            rw [hnw_eq, hpart]
            have hfiber : ∀ u ∈ oddCosets hk,
                ((Owt w).filter fun x => suppVec x = u).card ≤
                  2 * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1)) := by
              intro u _
              let Hu := (Owt w).filter fun x => suppVec x = u
              have h1 : Hu.card ≤ 2 * 2 ^ (kw - 1) := by
                have hpiv := card_H_S_le_two_pow (fun a : Fin kw => vecQ (hk a)) u Hu
                  (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun x hx => by
                    have hxO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                    have hxw := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                    exact (mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)).2)
                have h2k : 2 ^ kw = 2 * 2 ^ (kw - 1) := by
                  have : kw = (kw - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ, mul_comm]
                omega
              have h2 : Hu.card ≤ 2 * (1 + sumOddBelow acc (w - 4)) := by
                have hsplit := card_H_S_split_bound hv_pos hv_inj u w 3 hw_odd
                  (fun x hx => by
                    have hxR := (Finset.mem_filter.mp hx).1
                    have hxOdd := (Finset.mem_filter.mp hx).2
                    have hx_ne : x ≠ 0 := by rintro rfl; rw [l1Weight_zero] at hxOdd; exact Nat.not_odd_zero hxOdd
                    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos hxR hx_ne)
                  Hu
                  (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
                  ∅
                dsimp only at hsplit
                simp only [Finset.notMem_empty, Finset.filter_false, Finset.sum_empty, add_zero,
                  not_false_eq_true, Finset.filter_true] at hsplit
                have hsum_le :
                    ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                      ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = w - j).card ≤
                    ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card := by
                  have hsub : ((Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w)).image (fun j => w - j) ⊆
                      (acc.map Prod.fst).toFinset.filter (· ≤ w - 4) := by
                    intro u' hu'
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
                    rcases (Finset.mem_filter.mp hj).2 with ⟨hj_ev, hj4, hjw⟩
                    have hu_odd : Odd (w - j) := by
                      rcases hw_odd with ⟨a, ha⟩; rcases hj_ev with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
                    rw [Finset.mem_filter, List.mem_toFinset]
                    exact ⟨hu_in_acc (w - j) hu_odd (by omega) (by omega), by omega⟩
                  have hinj : Set.InjOn (fun j => w - j)
                      ((Finset.range (w + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w) := by
                    intro a ha b hb heq
                    have ha' := (Finset.mem_filter.mp ha).2.2.2; have hb' := (Finset.mem_filter.mp hb).2.2.2
                    dsimp at heq; omega
                  calc ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                          ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = w - j).card
                      = ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                          (Owt (w - j)).card := Finset.sum_congr rfl fun j _ => by
                            congr 1; ext x; simp [Owt, O, and_assoc]
                    _ = ∑ u' ∈ ((Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w)).image (fun j => w - j),
                          (Owt u').card := (Finset.sum_image (f := fun u' => (Owt u').card) fun a ha b hb heq => hinj ha hb heq).symm
                    _ ≤ ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card :=
                        Finset.sum_le_sum_of_subset hsub
                have hacc_2 : ∀ p ∈ acc, ((Owt p.1).card + 1) / 2 ≤ p.2 := fun p hp => by have := hacc p hp; omega
                have hsob := sumOddBelow_ge_sum hnd_acc (fun u' => ((Owt u').card + 1) / 2) hacc_2 (w - 4)
                have h2x : ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card ≤
                    2 * ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), ((Owt u').card + 1) / 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
                omega
              by_cases hcmp : 1 + sumOddBelow acc (w - 4) ≤ 2 ^ (kw - 1)
              · rw [Nat.min_eq_left hcmp]; exact h2
              · rw [Nat.min_eq_right (by omega)]; exact h1
            calc ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card
                ≤ ∑ _u ∈ oddCosets hk, (2 * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1))) := Finset.sum_le_sum hfiber
              _ = 2 ^ (kw - 1) * (2 * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1))) := by
                  rw [Finset.sum_const, smul_eq_mul, hL_card]
              _ = 2 * (2 ^ (kw - 1) * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1))) := by ring
      have hih := ih ((w, nw) :: acc) hnd_ws.2
        (by rw [List.map_cons, List.nodup_cons]; exact ⟨hws_disj w (List.mem_cons_self ..), hnd_acc⟩)
        (fun x hx => hws_odd x (List.mem_cons_of_mem _ hx))
        (fun x hx hmem => by
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact hnd_ws.1 hx
          · exact hws_disj x (List.mem_cons_of_mem _ hx) hmem')
        (fun x hx u hu_odd hu3 hu4 => by
          rcases hprev_cov x (List.mem_cons_of_mem _ hx) u hu_odd hu3 hu4 with h1 | ⟨hmem, hlt⟩
          · exact Or.inl (by simp [h1])
          · simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact Or.inl (by simp)
            · exact Or.inr ⟨hmem', hlt⟩)
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hnw_bound
          · exact hacc p hp')
        (fun w' hw' u hu hlt => by
          obtain ⟨ws1, ws2, hEq, hw2⟩ := hord w' (List.mem_cons_of_mem _ hw') u (List.mem_cons_of_mem _ hu) hlt
          cases ws1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            exact absurd (hEq.1 ▸ hu) hnd_ws.1
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact ⟨as, ws2, hEq.2, hw2⟩)
      unfold buildNOdd20Go
      refine ⟨hih.1, hih.2.1, ?_, fun p hp => hih.2.2.2 p (List.mem_cons_of_mem _ hp)⟩
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨nw, hih.2.2.2 (x, nw) (List.mem_cons_self ..)⟩
      · exact hih.2.2.1 x hx'
  have hord_go : ∀ (s fuel : ℕ),
      ∀ w ∈ oddListGo n s fuel, ∀ u ∈ oddListGo n s fuel, u < w →
        ∃ ws1 ws2, oddListGo n s fuel = ws1 ++ u :: ws2 ∧ w ∈ ws2 := by
    intro s fuel
    induction fuel generalizing s with
    | zero => intro w hw; simp [oddListGo] at hw
    | succ fuel ih =>
      unfold oddListGo
      cases hb : Nat.ble s n
      · intro w hw; simp at hw
      · simp only [↓reduceIte]
        intro w hw u hu hlt
        simp only [List.mem_cons] at hw hu
        rcases hu with rfl | hu'
        · rcases hw with rfl | hw'
          · omega
          · exact ⟨[], oddListGo n (u + 2) fuel, rfl, hw'⟩
        · rcases hw with rfl | hw'
          · have := ((oddListGo_spec n (w + 2) fuel).1 u hu').1; omega
          · obtain ⟨ws1, ws2, hEq, hw2⟩ := ih (s + 2) w hw' u hu' hlt
            exact ⟨s :: ws1, ws2, by simp [hEq], hw2⟩
  have hmain := hstep (oddList20 n) [] (nodup_oddList20 n) (by simp)
    (fun w hw => (mem_oddList20 hn20 w).mp hw)
    (fun _ _ => by simp)
    (fun w hw u hu_odd hu3 hu4 => by
      have hw_le := ((mem_oddList20 hn20 w).mp hw).2.2
      exact Or.inr ⟨(mem_oddList20 hn20 u).mpr ⟨hu_odd, hu3, by omega⟩, by omega⟩)
    (by simp)
    (hord_go 3 10)
  intro w hw_odd hw3 hwn
  obtain ⟨c, hc⟩ := hmain.2.2.1 w ((mem_oddList20 hn20 w).mpr ⟨hw_odd, hw3, hwn⟩)
  unfold buildNOdd20
  rw [lookupOdd_spec hmain.1 hc]
  exact hmain.2.1 (w, c) hc

private lemma vecR_mem_spanR_of_vecQ_mem_spanQ {R n : ℕ} {h : Fin R → Fin n → ℤ} {z : Fin n → ℤ}
    (hz : vecQ z ∈ Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j))) :
    vecR z ∈ Submodule.span ℝ (Set.range fun j : Fin R => vecR (h j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hz ⊢
  obtain ⟨c, hc⟩ := hz
  refine ⟨fun j => (c j : ℝ), ?_⟩
  funext i
  have hqi := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, vecR] at hqi ⊢
  have hq : ((∑ j : Fin R, c j * (h j i : ℚ) : ℚ) : ℝ) = (((z i : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast hqi
  simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hq

private lemma spanR_eq_of_spanQ_le {R n : ℕ} {g h : Fin R → Fin n → ℤ}
    (hg_li : LinearIndependent ℚ (fun k => vecQ (g k)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hg_sub : ∀ k : Fin R, vecQ (g k) ∈ Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j))) :
    Submodule.span ℝ (Set.range fun k : Fin R => vecR (g k)) =
      Submodule.span ℝ (Set.range fun k : Fin R => vecR (h k)) := by
  have hleQ : Submodule.span ℚ (Set.range fun k : Fin R => vecQ (g k)) ≤
      Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j)) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hg_sub k
  have heqQ : Submodule.span ℚ (Set.range fun k : Fin R => vecQ (g k)) =
      Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j)) :=
    Submodule.eq_of_le_of_finrank_eq hleQ (by rw [finrank_span_eq_card hg_li, finrank_span_eq_card hh_li])
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact vecR_mem_spanR_of_vecQ_mem_spanQ (hg_sub k)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hjQ : vecQ (h j) ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (g k)) := by
      rw [heqQ]; exact Submodule.subset_span ⟨j, rfl⟩
    exact vecR_mem_spanR_of_vecQ_mem_spanQ hjQ

private lemma schur_m1_or_low_det_full {R n : ℕ} (hRn : R ≤ n) {v : Fin n → ℕ}
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (_hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (T : ℕ)
    (hno_det_full : ∀ (g : Fin R → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
      LinearIndependent ℝ (fun a => vecR (g a)) →
      Submodule.span ℝ (Set.range fun a => vecR (g a)) =
        Submodule.span ℝ (Set.range fun a => vecR (h a)) →
      (T : ℝ) < (gramMat (fun a => vecR (g a))).det)
    (W0 k : ℕ) (hk2 : 2 ≤ k) (hkR : k ≤ R) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, by omega⟩)
    let kw0 := countLe seq W0
    let Lk := oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
    (Lk.filter fun u => u ≠ suppVec (h ⟨0, by omega⟩) ∧
      ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0).card ≤
      schurCapKFull seq T s1 W0 k kw0 := by
  classical
  intro O seq s1 kw0 Lk
  let hk : Fin k → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hk_li : LinearIndependent ℚ (fun a => vecQ (hk a)) :=
    hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hh0_O := hh_O ⟨0, by omega⟩
  have hh0_rel : h ⟨0, by omega⟩ ∈ ternaryRels v := (Finset.mem_filter.mp hh0_O).1
  have hh0_box : h ⟨0, by omega⟩ ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp hh0_rel).1
  have hh0_odd : Odd (l1Weight (h ⟨0, by omega⟩)) := (Finset.mem_filter.mp hh0_O).2
  have hh0_in_k : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (hk a)) :=
    Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
  have hLk_card : Lk.card = 2 ^ (k - 1) :=
    card_oddCosets_eq (by omega) (by omega) hk_li hh0_in_k ((mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd)
  have hu0_mem : suppVec (h ⟨0, by omega⟩) ∈ Lk :=
    mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, by omega⟩, hh0_in_k, rfl⟩,
      (mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd⟩
  let S := Lk.filter fun u => u ≠ suppVec (h ⟨0, by omega⟩) ∧
    ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0
  have hS_le_tot : S.card ≤ 2 ^ (k - 1) - 1 := by
    have hsub : S ⊆ Lk.erase (suppVec (h ⟨0, by omega⟩)) := fun u hu => by
      have hf := Finset.mem_filter.mp hu; exact Finset.mem_erase.mpr ⟨hf.2.1, hf.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu0_mem, hLk_card] at hc
    exact hc
  let S0 := S.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 0
  let Q := S.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 1
  have hS_split : S.card = S0.card + Q.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u; simp only [S0, Q, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hu; rcases zmod2_cases (mod2Dot u (suppVec (h ⟨0, by omega⟩))) with hz | hz <;> simp [hu, hz]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · rw [Finset.disjoint_left]; intro u h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact absurd e2 (by decide)
  have hS0_le : S0.card ≤ 2 ^ (k - 2) := by
    have hsub : S0 ⊆ Lk.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 0 := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
    exact le_trans (Finset.card_le_card hsub)
      (card_oddCosets_dot_zero_le hk2 (by omega) hk_li hh0_box hh0_in_k hh0_odd)
  change S.card ≤ schurCapKFull seq T s1 W0 k kw0
  unfold schurCapKFull
  have hk2_ble : Nat.ble 2 k = true := (ble_iff 2 k).mpr hk2
  simp only [hk2_ble, ↓reduceIte, natMin_eq]
  cases hfind : findNatRange (fun t => schurKillsFull seq T s1 W0 k t kw0) 1 (k - 1) with
  | none =>
    dsimp only; exact le_min hS_le_tot (by omega)
  | some t =>
    dsimp only
    obtain ⟨ht1, htk, hkills⟩ := findNatRange_spec _ 1 (k - 1) t hfind
    have ht_lt : t < k := by omega
    refine le_min hS_le_tot ?_
    suffices hQ_le : Q.card ≤ 2 ^ (t - 1) - 1 by omega
    by_contra hQ_big; push Not at hQ_big
    have hQ_ge : 2 ^ (t - 1) ≤ Q.card := by
      have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by omega); omega
    unfold schurKillsFull at hkills
    have hlenR : seq.length = R := by simp [seq]
    rw [hlenR, natMax_eq, natMax_eq] at hkills
    set loR := max (max k kw0) 3
    cases hlo : Nat.ble loR R
    · simp [hlo] at hkills
    · have hloR : loR ≤ R := (ble_iff loR R).mp hlo
      simp only [hlo, ↓reduceIte] at hkills
      have hR3 : 3 ≤ R := le_trans (le_max_right _ _) hloR
      have hRk : k ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hloR
      have hRkw0 : kw0 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hloR
      have hdet_nat : (s1 * W0 - 1) ^ t * prodSliceGo seq 0 (t + 1) R 1 ≤ T * s1 ^ (t - 1) :=
        (ble_iff _ _).mp hkills
      have hrep_ex : ∀ u ∈ Q, ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0 := fun u hu =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
      have hpick_t : ∀ (m : ℕ), m ≤ t →
          ∃ b : Fin m → Fin n → ℤ,
            (∀ i : Fin m, b i ∈ O ∧ suppVec (b i) ∈ Q ∧ l1Weight (b i) ≤ W0) ∧
            LinearIndependent ℚ (fun a : Fin (m + 1) =>
              vecQ ((Fin.cons (h ⟨0, by omega⟩) b : Fin (m + 1) → Fin n → ℤ) a)) := by
        intro m; induction m with
        | zero =>
          intro _; refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc a
          have ha0 : a = 0 := Fin.eq_zero a; subst ha0
          rw [Fin.sum_univ_one] at hc
          have hne0 : vecQ (h ⟨0, by omega⟩) ≠ 0 := by
            intro h0
            have hz : h ⟨0, by omega⟩ = 0 := by funext i; have := congrFun h0 i; dsimp [vecQ] at this; exact_mod_cast this
            rw [hz, l1Weight_zero] at hh0_odd; exact Nat.not_odd_zero hh0_odd
          exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hne0
        | succ m ih =>
          intro hmt
          obtain ⟨b, hb_props, hb_li⟩ := ih (by omega)
          let w : Fin (m + 1) → Fin n → ℤ := Fin.cons (h ⟨0, by omega⟩) b
          have hw_card : (oddCosets w).card = 2 ^ m := by
            have h0m : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin (m + 1) => vecQ (w a)) :=
              Submodule.subset_span ⟨0, rfl⟩
            exact card_oddCosets_eq (by omega) (by omega) hb_li h0m
              ((mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd)
          have hu0_in_w : suppVec (h ⟨0, by omega⟩) ∈ oddCosets w :=
            mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, by omega⟩, Submodule.subset_span ⟨0, rfl⟩, rfl⟩,
              (mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd⟩
          have hu0_not_Q : suppVec (h ⟨0, by omega⟩) ∉ Q := fun hm =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 rfl
          have hQ_sdiff_pos : 0 < (Q \ oddCosets w).card := by
            have hsub : Q ∩ oddCosets w ⊆ (oddCosets w).erase (suppVec (h ⟨0, by omega⟩)) := fun u hu =>
              Finset.mem_erase.mpr ⟨fun heq => hu0_not_Q (heq ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
            have hcap : (Q ∩ oddCosets w).card ≤ 2 ^ m - 1 := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hu0_in_w, hw_card] at this; exact this
            have hpow_le : 2 ^ m ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
            have hcard_sdiff := Finset.card_sdiff_add_card_inter Q (oddCosets w)
            omega
          obtain ⟨u, hu_sdiff⟩ := Finset.card_pos.mp hQ_sdiff_pos
          have huQ : u ∈ Q := (Finset.mem_sdiff.mp hu_sdiff).1
          have hu_notW : u ∉ oddCosets w := (Finset.mem_sdiff.mp hu_sdiff).2
          obtain ⟨x, hxO, hxu, hxW0⟩ := hrep_ex u huQ
          have hx_notSpan : vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin (m + 1) => vecQ (w a)) := by
            intro hin; apply hu_notW
            have hbox : x ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
            exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
              hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
          let b' : Fin (m + 1) → Fin n → ℤ := Fin.snoc b x
          refine ⟨b', fun i => Fin.lastCases (by simpa [b'] using ⟨hxO, hxu.symm ▸ huQ, hxW0⟩)
            (fun j => by simpa [b'] using hb_props j) i, ?_⟩
          have hcons_eq : (Fin.cons (h ⟨0, by omega⟩) b' : Fin (m + 2) → Fin n → ℤ) =
              (Fin.snoc w x : Fin (m + 2) → Fin n → ℤ) := by
            funext a; refine Fin.cases (by simp [b', w]) (fun j => Fin.lastCases (by simp [b', w]) (fun j' => ?_) j) a
            dsimp only [b', w]
            rw [Fin.cons_succ, Fin.snoc_castSucc,
              show j'.castSucc.succ = j'.succ.castSucc from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.cons_succ]
          rw [hcons_eq, Fintype.linearIndependent_iff]; intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          have hlast : c (Fin.last (m + 1)) = 0 := by
            by_contra hcne; apply hx_notSpan
            have h1 : vecQ x = (-(c (Fin.last (m + 1)))⁻¹) • ∑ i : Fin (m + 1), c i.castSucc • vecQ (w i) := by
              have h2 : c (Fin.last (m + 1)) • vecQ x = -(∑ i : Fin (m + 1), c i.castSucc • vecQ (w i)) :=
                eq_neg_of_add_eq_zero_right (by simpa using hc)
              rw [← inv_smul_smul₀ hcne (vecQ x), h2, smul_neg, neg_smul]
            rw [h1]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          rw [hlast, zero_smul, add_zero] at hc
          have hinit : ∀ i : Fin (m + 1), c i.castSucc = 0 :=
            Fintype.linearIndependent_iff.mp hb_li _ (by simpa using hc)
          intro a; exact Fin.lastCases hlast hinit a
      obtain ⟨b, hb_props, hb_li⟩ := hpick_t t le_rfl
      have hw_in_Vh : ∀ a : Fin (t + 1),
          vecQ ((Fin.cons (h ⟨0, by omega⟩) b : Fin (t + 1) → Fin n → ℤ) a) ∈
            Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j)) := by
        intro a; refine Fin.cases (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩) (fun i => ?_) a
        exact hh_span (b i) (hb_props i).1
      obtain ⟨e, he_li, he_idx⟩ := exists_steinitz_extend (by omega : t + 1 ≤ R) hh_li hb_li hw_in_Vh
      let castEq : (t + 1) + (R - (t + 1)) = R := by omega
      let g : Fin R → Fin n → ℤ := fun a =>
        Fin.append (Fin.cons (h ⟨0, by omega⟩) b : Fin (t + 1) → Fin n → ℤ) (fun i => h (e i)) (Fin.cast castEq.symm a)
      have hg_rels : ∀ a : Fin R, g a ∈ ternaryRels v := by
        intro a; dsimp only [g]
        generalize hb' : Fin.cast castEq.symm a = idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · rw [Fin.append_left]; exact Fin.cases hh0_rel (fun i' => (Finset.mem_filter.mp (hb_props i').1).1) j
        · rw [Fin.append_right]; exact (Finset.mem_filter.mp (hh_O (e i))).1
      have hg_in_spanQ : ∀ a : Fin R, vecQ (g a) ∈ Submodule.span ℚ (Set.range fun j : Fin R => vecQ (h j)) := by
        intro a; dsimp only [g]
        generalize hb' : Fin.cast castEq.symm a = idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · rw [Fin.append_left]; exact hw_in_Vh j
        · rw [Fin.append_right]; exact Submodule.subset_span ⟨e i, rfl⟩
      have hg_liQ : LinearIndependent ℚ (fun a : Fin R => vecQ (g a)) :=
        he_li.comp (Fin.cast castEq.symm) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
      have hg_liR : LinearIndependent ℝ (fun a : Fin R => vecR (g a)) :=
        linearIndependent_real_of_rat hg_liQ
      have hg_spanR : Submodule.span ℝ (Set.range fun a : Fin R => vecR (g a)) =
          Submodule.span ℝ (Set.range fun a : Fin R => vecR (h a)) :=
        spanR_eq_of_spanQ_le hg_liQ hh_li hg_in_spanQ
      let g' : Fin ((R - 1) + 1) → Fin n → ℤ := fun a => g ⟨a.1, by omega⟩
      have hg'_0 : g' 0 = h ⟨0, by omega⟩ := by
        dsimp only [g', g]
        have heq : Fin.cast castEq.symm (⟨(0 : Fin ((R - 1) + 1)).1, by omega⟩ : Fin R) =
            Fin.castAdd (R - (t + 1)) 0 := Fin.ext rfl
        rw [heq, Fin.append_left]; rfl
      have hdet_eq : (gramMat (fun a : Fin R => vecR (g a))).det =
          (gramMat (fun a : Fin ((R - 1) + 1) => vecR (g' a))).det := by
        let eqR : Fin ((R - 1) + 1) ≃ Fin R := finCongr (by omega)
        have hre : gramMat (fun a : Fin ((R - 1) + 1) => vecR (g' a)) =
            Matrix.reindex eqR.symm eqR.symm (gramMat (fun a : Fin R => vecR (g a))) := by ext a b; rfl
        rw [hre, Matrix.det_reindex_self]
      have hg'0_ne : vecR (g' 0) ≠ 0 := by
        intro h0; rw [hg'_0] at h0
        have hz : h ⟨0, by omega⟩ = 0 := by funext i; have := congrFun h0 i; dsimp [vecR] at this; exact_mod_cast this
        rw [hz, l1Weight_zero] at hh0_odd; exact Nat.not_odd_zero hh0_odd
      have hschur := gramMat_det_le_schur_first (fun a : Fin ((R - 1) + 1) => vecR (g' a)) hg'0_ne
      rw [← hdet_eq, hg'_0, normSq_vecR_eq_l1Weight hh0_box] at hschur
      have hs1_ge1 : 1 ≤ s1 := by
        by_contra h0; push Not at h0
        have hs0 : l1Weight (h ⟨0, by omega⟩) = 0 := by omega
        rw [hs0] at hh0_odd; exact Nat.not_odd_zero hh0_odd
      have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1_ge1
      have hW0_ge1 : 1 ≤ W0 := by
        have h0_in_b := (hb_props ⟨0, by omega⟩).2.2
        have hb0_odd := (Finset.mem_filter.mp (hb_props ⟨0, by omega⟩).1).2
        have hb0_pos : 1 ≤ l1Weight (b ⟨0, by omega⟩) := by
          by_contra h0; push Not at h0
          have : l1Weight (b ⟨0, by omega⟩) = 0 := by omega
          rw [this] at hb0_odd; exact Nat.not_odd_zero hb0_odd
        omega
      have hprod_bound :
          ∏ j : Fin (R - 1), (normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ)) ≤
            (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t * ((prodSliceGo seq 0 (t + 1) R 1 : ℕ) : ℝ) := by
        let f : Fin (R - 1) → ℝ := fun j =>
          if j.1 < t then ((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ) else (l1Weight (h ⟨j.1 + 1, by omega⟩) : ℝ)
        have hfac_le : ∀ j : Fin (R - 1),
            normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) ≤ f j := by
          intro j; dsimp only [f]; split_ifs with hjt
          · have hgj : g' j.succ = b ⟨j.1, hjt⟩ := by
              dsimp only [g', g]
              have heq : Fin.cast castEq.symm (⟨j.succ.1, by omega⟩ : Fin R) =
                  Fin.castAdd (R - (t + 1)) (⟨j.1 + 1, by omega⟩ : Fin (t + 1)) := Fin.ext rfl
              rw [heq, Fin.append_left]; rfl
            rw [hgj]
            have hbp := hb_props ⟨j.1, hjt⟩
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hbp.1).1).1
            rw [normSq_vecR_eq_l1Weight hbox]
            have hdot1 : (1 : ℝ) ≤ (dotVec (vecR (b ⟨j.1, hjt⟩)) (vecR (h ⟨0, by omega⟩))) ^ 2 :=
              abs_dotVec_ge_one_of_mod2Dot_one (Finset.mem_filter.mp hbp.2.1).2
            have hW_le : (l1Weight (b ⟨j.1, hjt⟩) : ℝ) ≤ (W0 : ℝ) := by exact_mod_cast hbp.2.2
            have hdiv_ge : 1 / (s1 : ℝ) ≤ (dotVec (vecR (b ⟨j.1, hjt⟩)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) :=
              div_le_div_of_nonneg_right hdot1 (le_of_lt hs1_pos)
            have hsub_cast : ((s1 * W0 - 1 : ℕ) : ℝ) = (s1 : ℝ) * (W0 : ℝ) - 1 := by
              have h1 : 1 ≤ s1 * W0 := Nat.mul_le_mul hs1_ge1 hW0_ge1
              rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
            rw [hsub_cast, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hs1_pos)]
            linarith
          · have hgj : g' j.succ = h (e ⟨j.1 - t, by omega⟩) := by
              dsimp only [g', g]
              have heq : Fin.cast castEq.symm (⟨j.succ.1, by omega⟩ : Fin R) =
                  Fin.natAdd (t + 1) (⟨j.1 - t, by omega⟩ : Fin (R - (t + 1))) := Fin.ext (by simp; omega)
              rw [heq, Fin.append_right]
            rw [hgj]
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O (e ⟨j.1 - t, by omega⟩))).1).1
            rw [normSq_vecR_eq_l1Weight hbox]
            have hsq_nn : 0 ≤ (dotVec (vecR (h (e ⟨j.1 - t, by omega⟩))) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) := by positivity
            have hidx_le : (e ⟨j.1 - t, by omega⟩).1 ≤ j.1 + 1 := by
              have := he_idx ⟨j.1 - t, by omega⟩; dsimp at this; omega
            have hwt_le : l1Weight (h (e ⟨j.1 - t, by omega⟩)) ≤ l1Weight (h ⟨j.1 + 1, by omega⟩) :=
              hh_mono (e ⟨j.1 - t, by omega⟩) ⟨j.1 + 1, by omega⟩ (Fin.le_iff_val_le_val.mpr hidx_le)
            have hwt_leR : (l1Weight (h (e ⟨j.1 - t, by omega⟩)) : ℝ) ≤ (l1Weight (h ⟨j.1 + 1, by omega⟩) : ℝ) := by
              exact_mod_cast hwt_le
            linarith
        have hfac_nn : ∀ j : Fin (R - 1),
            0 ≤ normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) := by
          intro j
          have hcs := cauchy_schwarz_sq (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))
          rw [normSq_vecR_eq_l1Weight hh0_box] at hcs
          rw [sub_nonneg, div_le_iff₀ hs1_pos]; exact hcs
        have hprod1 := prod_le_prod_nonneg Finset.univ (fun j _ => hfac_nn j) (fun j _ => hfac_le j)
        have hf_eq : ∏ j : Fin (R - 1), f j =
            (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t * ((prodSliceGo seq 0 (t + 1) R 1 : ℕ) : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (R - 1) => j.1 < t)]
          congr 1
          · have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (R - 1) => j.1 < t), f j =
                ∏ _j ∈ Finset.univ.filter (fun j : Fin (R - 1) => j.1 < t), (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) :=
              Finset.prod_congr rfl fun j hj => by dsimp only [f]; simp [(Finset.mem_filter.mp hj).2]
            rw [h1, Finset.prod_const]
            have hcard : (Finset.univ.filter (fun j : Fin (R - 1) => j.1 < t)).card = t := by
              have hbij : (Finset.univ.filter (fun j : Fin (R - 1) => j.1 < t)).card = (Finset.univ : Finset (Fin t)).card :=
                Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                  (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              rw [hbij]; simp
            rw [hcard]
          · dsimp only [seq]; rw [prodSliceGo_ofFn, Nat.cast_prod]
            refine Finset.prod_bij (fun j hj => (⟨j.1 + 1, by omega⟩ : Fin R))
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
              (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
              (fun a ha => ⟨⟨a.1 - 1, by have := (Finset.mem_filter.mp ha).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp ha).2; dsimp; omega⟩,
                Fin.ext (by have := (Finset.mem_filter.mp ha).2; dsimp; omega)⟩)
              (fun j hj => by have hnot : ¬ j.1 < t := (Finset.mem_filter.mp hj).2; dsimp only [f]; simp [hnot])
        exact le_trans hprod1 (le_of_eq hf_eq)
      have hdet_le : (gramMat (fun a : Fin R => vecR (g a))).det ≤ (T : ℝ) := by
        have hstep1 := le_trans hschur (mul_le_mul_of_nonneg_left hprod_bound (le_of_lt hs1_pos))
        have hdet_R : (((s1 * W0 - 1 : ℕ) : ℝ) ^ t) * ((prodSliceGo seq 0 (t + 1) R 1 : ℕ) : ℝ) ≤
            (T : ℝ) * (s1 : ℝ) ^ (t - 1) := by exact_mod_cast hdet_nat
        have hpow_id : (s1 : ℝ) * ((((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t * ((prodSliceGo seq 0 (t + 1) R 1 : ℕ) : ℝ)) =
            (((s1 * W0 - 1 : ℕ) : ℝ) ^ t * ((prodSliceGo seq 0 (t + 1) R 1 : ℕ) : ℝ)) / (s1 : ℝ) ^ (t - 1) := by
          have hs1_ne : (s1 : ℝ) ≠ 0 := ne_of_gt hs1_pos
          have hpow_s1 : (s1 : ℝ) ^ t = (s1 : ℝ) * (s1 : ℝ) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
          rw [div_pow, hpow_s1]; field_simp [hs1_ne]
        rw [hpow_id] at hstep1
        exact le_trans hstep1 ((div_le_iff₀ (pow_pos hs1_pos _)).mpr hdet_R)
      have hgt := hno_det_full g hg_rels hg_liR hg_spanR
      linarith

private lemma cosetEntry20_sound {R n : ℕ} (hn20 : n ≤ 20) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR_pos : 1 ≤ R)
    (gSet : List ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : Fin n → ZMod 2) (s : ℕ) (hs_odd : Odd s) (hs3 : 3 ≤ s) (hsn : s ≤ n)
    (H : Finset (Fin n → ℤ))
    (hH_sub : ∀ x ∈ H, x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hH_supp : ∀ x ∈ H, suppVec x = u)
    (hH_wt : ∀ x ∈ H, l1Weight x = s) :
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, hR_pos⟩)
    let nOdd := buildNOdd20 seq n
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let E_wt : ℕ → Finset (Fin n → ℤ) := fun j =>
      (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
    let entry := cosetEntry20 seq nOdd s1 gSet s
    ∑ x ∈ H, wfn (l1Weight x) ≤
      (((entry.1 : ℝ) * δ + (entry.2 : ℝ)) / (dpScale20 : ℝ)) +
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet),
        ((E_wt j).card : ℝ) * wfn s := by
  classical
  intro seq s1 nOdd wfn E_wt entry
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  by_cases hne : H.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀O := hH_sub x₀ hx₀
    have hx₀_wt : l1Weight x₀ = s := hH_wt x₀ hx₀
    have hs1_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), s1 ≤ l1Weight x := by
      intro x hx
      apply hh_greedy ⟨0, hR_pos⟩ x hx
      have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hbot]; intro h0
      have hx0 : x = 0 := by funext i; have := congrFun h0 i; dsimp [vecQ] at this; exact_mod_cast this
      have hodd := (Finset.mem_filter.mp hx).2; rw [hx0, l1Weight_zero] at hodd; exact Nat.not_odd_zero hodd
    have hs1_le_s : s1 ≤ s := hx₀_wt ▸ hs1_le x₀ hx₀O
    have hkw_pos : 1 ≤ countLe seq s := by
      dsimp only [seq]; rw [countLe_ofFn]
      exact Finset.card_pos.mpr ⟨⟨0, hR_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_le_s⟩⟩
    have hkw_le_R : countLe seq s ≤ R := by
      dsimp only [seq]; rw [countLe_ofFn]
      exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    set kw := countLe seq s
    have hkw_beq : Nat.beq kw 0 = false := by
      cases hb : Nat.beq kw 0; rfl; have := (beq_iff kw 0).mp hb; omega
    let nonG := if Nat.ble (s1 + 4) s then sumNonG nOdd gSet s (evenList20 (s - s1)) 0 else 0
    have hentry_eq : entry = (min (1 + nonG) (2 ^ (kw - 1)) * wScaledA20 s,
        min (1 + nonG) (2 ^ (kw - 1)) * wScaledB20 s) := by
      dsimp only [entry, cosetEntry20]
      change (if Nat.beq kw 0 then (0, 0) else
        let mk := natMin (1 + nonG) (2 ^ (kw - 1))
        (mk * wScaledA20 s, mk * wScaledB20 s)) = _
      rw [hkw_beq]; simp [natMin_eq]
    have hpiv : H.card ≤ 2 * 2 ^ (kw - 1) := by
      have h1 := card_H_S_le_two_pow (fun a : Fin kw => vecQ (h ⟨a.1, by omega⟩)) u H
        (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hH_sub x hx)).1).1)
        hH_supp
        (fun x hx => (mem_span_countLe_of_greedy hh_mono hh_span hh_greedy (hH_sub x hx) (le_of_eq (hH_wt x hx))).2)
      have h2k : 2 ^ kw = 2 * 2 ^ (kw - 1) := by
        have : kw = (kw - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      omega
    let Gfin : Finset ℕ := gSet.toFinset
    let jsG : Finset ℕ := (Finset.range (n + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet
    have hsplit_card : H.card ≤ 2 * (1 + nonG) + ∑ j ∈ jsG, (E_wt j).card := by
      have hsp := card_H_S_split_bound hv_pos hv_inj u s s1 hs_odd hs1_le H
        (fun x hx => (Finset.mem_filter.mp (hH_sub x hx)).1) hH_supp hH_wt Gfin
      dsimp only at hsp
      set js := (Finset.range (s + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s
      have hG_eq : js.filter (fun j => j ∈ Gfin) = jsG := by
        ext j; simp only [js, jsG, Gfin, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
        constructor
        · rintro ⟨⟨_, hev, h4, hjs⟩, hg⟩; exact ⟨by omega, hev, h4, hjs, hg⟩
        · rintro ⟨_, hev, h4, hjs, hg⟩; exact ⟨⟨by omega, hev, h4, hjs⟩, hg⟩
      rw [hG_eq] at hsp
      have hnonG_le : ∑ j ∈ js.filter (fun j => j ∉ Gfin),
          ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card ≤ 2 * nonG := by
        by_cases h4s : s1 + 4 ≤ s
        · have hble : Nat.ble (s1 + 4) s = true := (ble_iff (s1 + 4) s).mpr h4s
          have hnonG_eq : nonG = sumNonG nOdd gSet s (evenList20 (s - s1)) 0 := by
            dsimp only [nonG]; rw [hble]; simp
          rw [hnonG_eq]
          have hsub : js.filter (fun j => j ∉ Gfin) ⊆
              (evenList20 (s - s1)).toFinset.filter (fun j => memNat gSet j = false) := by
            intro j hj
            have hj_js := (Finset.mem_filter.mp hj).1
            have hj_notG := (Finset.mem_filter.mp hj).2
            rcases (Finset.mem_filter.mp hj_js).2 with ⟨hj_ev, hj4, hj_ss1⟩
            rw [Finset.mem_filter, List.mem_toFinset, mem_evenList20 (by omega : s - s1 ≤ 20)]
            refine ⟨⟨hj_ev, hj4, by omega⟩, ?_⟩
            cases hm : memNat gSet j
            · rfl
            · exact absurd (List.mem_toFinset.mpr ((memNat_iff gSet j).mp hm)) hj_notG
          have hsub_sum := Finset.sum_le_sum_of_subset hsub
            (f := fun j => ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card)
          have hnb := buildNOdd20_sound hn20 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hRn
          have hs1_3 : 3 ≤ s1 := by
            have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1
            have h0o := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2
            have h0ne : h ⟨0, hR_pos⟩ ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
            exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
          have hsng := sumNonG_ge_sum nOdd gSet s (nodup_evenList20 (s - s1))
            (fun j => (((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card + 1) / 2)
            (fun j hj _ => by
              rw [mem_evenList20 (by omega : s - s1 ≤ 20)] at hj
              have hsj_odd : Odd (s - j) := by
                rcases hs_odd with ⟨a, ha⟩; rcases hj.1 with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
              have hb' := hnb (s - j) hsj_odd (by omega) (by omega)
              have hcard_eq : ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card =
                  (((ternaryRels v).filter fun z => Odd (l1Weight z)).filter fun x => l1Weight x = s - j).card := by
                congr 1; ext x; simp [and_assoc]
              dsimp only [nOdd, seq]; rw [hcard_eq]; omega)
          have h2x : ∑ j ∈ (evenList20 (s - s1)).toFinset.filter (fun j => memNat gSet j = false),
                ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card ≤
              ∑ j ∈ (evenList20 (s - s1)).toFinset.filter (fun j => memNat gSet j = false),
                2 * ((((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card + 1) / 2) :=
            Finset.sum_le_sum fun j _ => by omega
          rw [← Finset.mul_sum] at h2x; omega
        · have hemp : js.filter (fun j => j ∉ Gfin) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2; omega
          rw [hemp, Finset.sum_empty]; omega
      dsimp only [E_wt]; omega
    have hcard_comb : H.card ≤ 2 * min (1 + nonG) (2 ^ (kw - 1)) + ∑ j ∈ jsG, (E_wt j).card := by
      by_cases hcmp : 1 + nonG ≤ 2 ^ (kw - 1)
      · rw [Nat.min_eq_left hcmp]; exact hsplit_card
      · rw [Nat.min_eq_right (by omega)]; omega
    have hsum_H : ∑ x ∈ H, wfn (l1Weight x) = (H.card : ℝ) * wfn s := by
      calc ∑ x ∈ H, wfn (l1Weight x) = ∑ _x ∈ H, wfn s := Finset.sum_congr rfl fun x hx => by rw [hH_wt x hx]
        _ = (H.card : ℝ) * wfn s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (H.card : ℝ) ≤
        ((min (1 + nonG) (2 ^ (kw - 1)) : ℕ) : ℝ) * 2 + ∑ j ∈ jsG, ((E_wt j).card : ℝ) := by
      have h1 : (H.card : ℝ) ≤ ((2 * min (1 + nonG) (2 ^ (kw - 1)) + ∑ j ∈ jsG, (E_wt j).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_comb
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h1; linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right hcardR (hwfn_nn s)
    rw [add_mul, Finset.sum_mul, mul_assoc] at hmul
    rw [hsum_H, hentry_eq]
    have hscaled : (((min (1 + nonG) (2 ^ (kw - 1)) * wScaledA20 s : ℕ) : ℝ) * δ +
        ((min (1 + nonG) (2 ^ (kw - 1)) * wScaledB20 s : ℕ) : ℝ)) / (dpScale20 : ℝ) =
        ((min (1 + nonG) (2 ^ (kw - 1)) : ℕ) : ℝ) * (2 * wfn s) := by
      simp only [Nat.cast_mul]; rw [mul_assoc, ← mul_add, mul_div_assoc, wScaled20_eq hs3 (by omega) δ]
    rw [hscaled]; exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]
    have h1 : (0 : ℝ) ≤ ((entry.1 : ℝ) * δ + (entry.2 : ℝ)) / (dpScale20 : ℝ) := by
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      positivity
    have h2 : (0 : ℝ) ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet),
        ((E_wt j).card : ℝ) * wfn s := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hwfn_nn s)
    linarith only [h1, h2]

private lemma aCoeffGen20_sound {R n : ℕ} (hn20 : n ≤ 20) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR_pos : 1 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (hj4 : 4 ≤ j) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, hR_pos⟩)
    let LR := oddCosets h
    let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let ac := aCoeffGen20 seq n j
    ∑ u ∈ LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + s1 ≤ wt u),
        2 * wfn (wt u) ≤
      ((ac.1 : ℝ) * δ + (ac.2 : ℝ)) / (dpScale20 : ℝ) := by
  classical
  intro O seq s1 LR wt wfn ac
  have hs1_3 : 3 ≤ s1 := by
    have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1
    have h0o := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2
    have h0ne : h ⟨0, hR_pos⟩ ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
  have hwt_le_n : ∀ u : Fin n → ZMod 2, wt u ≤ n := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  set thresh := j + s1
  set kLo := countLe seq thresh
  have hkLo_le : kLo ≤ R := by
    dsimp only [kLo, seq]; rw [countLe_ofFn]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hs1_getD : listGetD seq 0 0 = s1 := listGetD_ofFn (fun a : Fin R => l1Weight (h a)) hR_pos
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, hR_pos⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2)
  have hLsub_0 : Lsub 0 (Nat.zero_le R) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    rcases (mem_oddCosets.mp hu) with ⟨hz, hp⟩
    obtain ⟨z, hz_in, rfl⟩ := mem_mod2Lattice.mp hz
    have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hz_in
    have hz0 : z = 0 := by funext i; have := congrFun hz_in i; dsimp [vecQ] at this; exact_mod_cast this
    rw [hz0, suppVec_zero] at hp; simp [mod2Parity] at hp
  let U := LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ thresh ≤ wt u)
  let U0 := U ∩ Lsub kLo hkLo_le
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    U ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hU_part : ∑ u ∈ U, 2 * wfn (wt u) =
      (∑ u ∈ U0, 2 * wfn (wt u)) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) := by
    have hcover : U = U0 ∪ (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay := by
      ext u; simp only [U0, Ulay, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; constructor
      · intro hu
        by_cases h0 : u ∈ Lsub kLo hkLo_le
        · exact Or.inl ⟨hu, h0⟩
        · right
          have huR : u ∈ Lsub R le_rfl := (Finset.mem_filter.mp hu).1
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
          set kmin := Nat.find hex
          obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
          have hkmin_gt : kLo < kmin := by
            by_contra hle; push Not at hle
            exact h0 (hLsub_mono kmin kLo hkmin_le hkLo_le hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
            Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]; exact hu_in
      · rintro (⟨hu, _⟩ | ⟨a, _, hu, _, _⟩) <;> exact hu
    have hdisj0 : Disjoint U0 ((Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay) := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have hu0 : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp h0).2
      obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp h1
      have ha_ge : kLo ≤ a.1 := (Finset.mem_filter.mp ha).2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2).2 (hLsub_mono kLo a.1 hkLo_le (by omega) ha_ge hu0)
    have hdisj_lay : Set.PairwiseDisjoint (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1) : Set (Fin R)) Ulay := by
      intro a _ b _ hab; change Disjoint (Ulay a) (Ulay b)
      rw [Finset.disjoint_left]; intro u hua hub
      have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
      have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
      · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
    rw [hcover, Finset.sum_union hdisj0, Finset.sum_biUnion hdisj_lay]
  let baseA := if Nat.ble 1 kLo && Nat.ble thresh n then (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledA20 thresh else 0
  let baseB := if Nat.ble 1 kLo && Nat.ble thresh n then (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledB20 thresh else 0
  have hU0_bound : ∑ u ∈ U0, 2 * wfn (wt u) ≤ ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) := by
    by_cases hcond : 1 ≤ kLo ∧ thresh ≤ n
    · have hble : (Nat.ble 1 kLo && Nat.ble thresh n) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hcond
      have hbA : baseA = (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledA20 thresh := by
        dsimp only [baseA]; rw [hble]; simp
      have hbB : baseB = (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledB20 thresh := by
        dsimp only [baseB]; rw [hble]; simp
      let m35 := countLeTake seq kLo 5
      let S35 := Finset.univ.filter fun a : Fin kLo => l1Weight (h ⟨a.1, by omega⟩) ≤ 5
      have hm35_card : S35.card = m35 := by dsimp only [m35, seq]; rw [countLeTake_ofFn _ hkLo_le 5]
      have hU0_card : U0.card ≤ 2 ^ (kLo - 1) - m35 := by
        let injS : S35 → Fin n → ZMod 2 := fun a => suppVec (h ⟨a.1.1, by omega⟩)
        let img35 := S35.attach.image injS
        have hinj : ∀ a b : S35, injS a = injS b → a = b := fun a b hab => by
          have ha5 : l1Weight (h ⟨a.1.1, by omega⟩) ≤ 5 := (Finset.mem_filter.mp a.2).2
          have heq := suppVec_inj_of_le_five hv_pos hv_inj (fun c => (Finset.mem_filter.mp (hh_O c)).1) hh_li ha5 hab
          exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val heq))
        have himg_card : img35.card = m35 := by
          rw [Finset.card_image_of_injective _ (fun a b hab => hinj a b hab), Finset.card_attach, hm35_card]
        have himg_sub : img35 ⊆ Lsub kLo hkLo_le := by
          intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
          have h0_mem : vecQ (h ⟨a.1.1, by omega⟩) ∈ Submodule.span ℚ (Set.range fun i : Fin kLo => vecQ (h ⟨i.1, by omega⟩)) :=
            Submodule.subset_span ⟨a.1, rfl⟩
          have ha_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨a.1.1, by omega⟩)).1).1
          exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨a.1.1, by omega⟩, h0_mem, rfl⟩,
            (mod2Parity_eq_one_iff_odd ha_box).mpr (Finset.mem_filter.mp (hh_O ⟨a.1.1, by omega⟩)).2⟩
        have hdisj_img : Disjoint U0 img35 := by
          rw [Finset.disjoint_left]; intro u hu0 huimg
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huimg
          have ha5 : l1Weight (h ⟨a.1.1, by omega⟩) ≤ 5 := (Finset.mem_filter.mp a.2).2
          have hwt_u : wt (suppVec (h ⟨a.1.1, by omega⟩)) = l1Weight (h ⟨a.1.1, by omega⟩) :=
            hwt_eq_l1 _ (hh_O ⟨a.1.1, by omega⟩)
          have hge_thresh : thresh ≤ wt (suppVec (h ⟨a.1.1, by omega⟩)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).2.2
          omega
        have hsub_tot : U0 ∪ img35 ⊆ Lsub kLo hkLo_le := Finset.union_subset Finset.inter_subset_right himg_sub
        have hc := Finset.card_le_card hsub_tot
        rw [Finset.card_union_of_disjoint hdisj_img, himg_card, hLsub_card kLo hcond.1 hkLo_le] at hc
        omega
      have hterm : ∀ u ∈ U0, 2 * wfn (wt u) ≤ ((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ) := by
        intro u hu
        have hge : thresh ≤ wt u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle20 : wt u ≤ 20 := le_trans (hwt_le_n u) hn20
        rw [← wScaled20_eq (by omega) hle20 δ]
        have ⟨hA, hB⟩ := wScaled20_anti (by omega) hge hle20
        have hAR : (wScaledA20 (wt u) : ℝ) ≤ (wScaledA20 thresh : ℝ) := by exact_mod_cast hA
        have hBR : (wScaledB20 (wt u) : ℝ) ≤ (wScaledB20 thresh : ℝ) := by exact_mod_cast hB
        have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
        exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
      calc ∑ u ∈ U0, 2 * wfn (wt u)
          ≤ ∑ _u ∈ U0, ((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ) := Finset.sum_le_sum hterm
        _ = (U0.card : ℝ) * (((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ (kLo - 1) - m35 : ℕ) : ℝ) * (((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hU0_card) ?_
            have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
            positivity
        _ = ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) := by rw [hbA, hbB]; push_cast; ring
    · have hU0_emp : U0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        by_cases hk0 : kLo = 0
        · have huL : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp hu).2
          have : Lsub kLo hkLo_le = ∅ := (hLsub_eq hkLo_le (Nat.zero_le R) hk0).trans hLsub_0
          rw [this] at huL; exact Finset.notMem_empty u huL
        · have hnt : n < thresh := by omega
          have hge := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
          have hle := hwt_le_n u; omega
      rw [hU0_emp, Finset.sum_empty]
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      positivity
  have hLay_bound : ∀ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
      ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
        ((((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
         (((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
    intro a _
    have hcard_lay : (Ulay a).card ≤ if a.1 = 0 then 1 else 2 ^ (a.1 - 1) := by
      have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
        hLsub_card (a.1 + 1) (by omega) (by omega)] at hc
      by_cases ha0 : a.1 = 0
      · have h0e : Lsub a.1 (by omega) = ∅ := (hLsub_eq (by omega) (Nat.zero_le R) ha0).trans hLsub_0
        rw [h0e, Finset.card_empty, ha0] at hc; simpa [ha0] using hc
      · rw [hLsub_card a.1 (by omega) (by omega)] at hc
        simp only [ha0, ↓reduceIte, Nat.add_sub_cancel] at hc ⊢
        have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
          have : a.1 = (a.1 - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        omega
    have ha_wt3 : 3 ≤ l1Weight (h a) := by
      have h0r := (Finset.mem_filter.mp (hh_O a)).1
      have h0o := (Finset.mem_filter.mp (hh_O a)).2
      have h0ne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
    have hterm : ∀ u ∈ Ulay a,
        2 * wfn (wt u) ≤ ((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ) := by
      intro u hu
      have huU := (Finset.mem_inter.mp hu).1
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2.1
      have hxO := (Finset.mem_filter.mp hx).1
      have hxu := (Finset.mem_filter.mp hx).2
      have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
        intro hin; apply hnot
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
          hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
      have hle20 : wt u ≤ 20 := le_trans (hwt_le_n u) hn20
      rw [← wScaled20_eq (by omega) hle20 δ]
      have ⟨hA, hB⟩ := wScaled20_anti ha_wt3 hwt_ge hle20
      have hAR : (wScaledA20 (wt u) : ℝ) ≤ (wScaledA20 (l1Weight (h a)) : ℝ) := by exact_mod_cast hA
      have hBR : (wScaledB20 (wt u) : ℝ) ≤ (wScaledB20 (l1Weight (h a)) : ℝ) := by exact_mod_cast hB
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
    calc ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ _u ∈ Ulay a, ((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Ulay a).card : ℝ) * (((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((if a.1 = 0 then 1 else 2 ^ (a.1 - 1) : ℕ) : ℝ) *
            (((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lay) ?_
          have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
          positivity
      _ = _ := by push_cast; ring
  have hac_eq : ac = (baseA + (sumLayersGo20 seq 1 kLo 0 0).1, baseB + (sumLayersGo20 seq 1 kLo 0 0).2) := by
    dsimp only [ac, aCoeffGen20]; rw [hs1_getD]
    have h1 : (if (Nat.ble 1 kLo && Nat.ble thresh n) = true then
        ((2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledA20 thresh,
         (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledB20 thresh) else (0, 0)).1 = baseA := by
      dsimp only [baseA]; split_ifs <;> rfl
    have h2 : (if (Nat.ble 1 kLo && Nat.ble thresh n) = true then
        ((2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledA20 thresh,
         (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledB20 thresh) else (0, 0)).2 = baseB := by
      dsimp only [baseB]; split_ifs <;> rfl
    change sumLayersGo20 seq 1 kLo _ _ = _; rw [h1, h2]; exact sumLayersGo20_add seq 1 kLo baseA baseB
  have hsumL := sumLayersGo20_ofFn (fun a : Fin R => l1Weight (h a)) kLo
  rw [hU_part, hac_eq]
  have hsum_lay : ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
      (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) := by
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
            ((((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
             (((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) :=
          Finset.sum_le_sum hLay_bound
      _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
           ((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
          simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
      _ = (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) := by
          dsimp only [seq]; rw [hsumL.1, hsumL.2]
  have hadd : ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) +
      (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) =
      (((baseA + (sumLayersGo20 seq 1 kLo 0 0).1 : ℕ) : ℝ) * δ +
       ((baseB + (sumLayersGo20 seq 1 kLo 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by push_cast; ring
  linarith only [hU0_bound, hsum_lay, hadd]

private lemma aCoeff333_20_sound {R n : ℕ} (hn20 : n ≤ 20) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR3 : 3 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (hj4 : 4 ≤ j) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let LR := oddCosets h
    let L3 := oddCosets (fun a : Fin 3 => h ⟨a.1, by omega⟩)
    let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let ac := aCoeff333_20 seq n j
    ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
        2 * wfn (wt u) ≤
      ((ac.1 : ℝ) * δ + (ac.2 : ℝ)) / (dpScale20 : ℝ) := by
  classical
  intro O seq LR L3 wt wfn ac
  have hwt_le_n : ∀ u : Fin n → ZMod 2, wt u ≤ n := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  set thresh := j + 3
  set kLo := natMax 3 (countLe seq thresh)
  have hkLo_eq : kLo = max 3 (countLe seq thresh) := natMax_eq 3 _
  have hkLo_ge3 : 3 ≤ kLo := by rw [hkLo_eq]; exact le_max_left _ _
  have hkLo_le : kLo ≤ R := by
    rw [hkLo_eq]; refine max_le hR3 ?_
    dsimp only [seq]; rw [countLe_ofFn]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
  let U := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ thresh ≤ wt u)
  let U0 := U ∩ Lsub kLo hkLo_le
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    U ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hU_part : ∑ u ∈ U, 2 * wfn (wt u) =
      (∑ u ∈ U0, 2 * wfn (wt u)) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) := by
    have hcover : U = U0 ∪ (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay := by
      ext u; simp only [U0, Ulay, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; constructor
      · intro hu
        by_cases h0 : u ∈ Lsub kLo hkLo_le
        · exact Or.inl ⟨hu, h0⟩
        · right
          have huR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
          set kmin := Nat.find hex
          obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
          have hkmin_gt : kLo < kmin := by
            by_contra hle; push Not at hle
            exact h0 (hLsub_mono kmin kLo hkmin_le hkLo_le hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
            Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]; exact hu_in
      · rintro (⟨hu, _⟩ | ⟨a, _, hu, _, _⟩) <;> exact hu
    have hdisj0 : Disjoint U0 ((Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay) := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have hu0 : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp h0).2
      obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp h1
      have ha_ge : kLo ≤ a.1 := (Finset.mem_filter.mp ha).2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2).2 (hLsub_mono kLo a.1 hkLo_le (by omega) ha_ge hu0)
    have hdisj_lay : Set.PairwiseDisjoint (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1) : Set (Fin R)) Ulay := by
      intro a _ b _ hab; change Disjoint (Ulay a) (Ulay b)
      rw [Finset.disjoint_left]; intro u hua hub
      have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
      have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
      · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
    rw [hcover, Finset.sum_union hdisj0, Finset.sum_biUnion hdisj_lay]
  let baseA := if Nat.ble thresh n then (2 ^ (kLo - 1) - 4) * wScaledA20 thresh else 0
  let baseB := if Nat.ble thresh n then (2 ^ (kLo - 1) - 4) * wScaledB20 thresh else 0
  have hU0_bound : ∑ u ∈ U0, 2 * wfn (wt u) ≤ ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) := by
    by_cases htn : thresh ≤ n
    · have hble : Nat.ble thresh n = true := (ble_iff thresh n).mpr htn
      have hbA : baseA = (2 ^ (kLo - 1) - 4) * wScaledA20 thresh := by dsimp only [baseA]; rw [hble]; simp
      have hbB : baseB = (2 ^ (kLo - 1) - 4) * wScaledB20 thresh := by dsimp only [baseB]; rw [hble]; simp
      have hL3_sub : L3 ⊆ Lsub kLo hkLo_le := hLsub_mono 3 kLo (by omega) hkLo_le hkLo_ge3
      have hU0_sub : U0 ⊆ Lsub kLo hkLo_le \ L3 := fun u hu =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1).2⟩
      have hU0_card : U0.card ≤ 2 ^ (kLo - 1) - 4 := by
        have hc := Finset.card_le_card hU0_sub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL3_sub,
          hLsub_card kLo (by omega) hkLo_le, hLsub_card 3 (by omega) (by omega)] at hc
        norm_num at hc; exact hc
      have hterm : ∀ u ∈ U0, 2 * wfn (wt u) ≤ ((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ) := by
        intro u hu
        have hge : thresh ≤ wt u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle20 : wt u ≤ 20 := le_trans (hwt_le_n u) hn20
        rw [← wScaled20_eq (by omega) hle20 δ]
        have ⟨hA, hB⟩ := wScaled20_anti (by omega) hge hle20
        have hAR : (wScaledA20 (wt u) : ℝ) ≤ (wScaledA20 thresh : ℝ) := by exact_mod_cast hA
        have hBR : (wScaledB20 (wt u) : ℝ) ≤ (wScaledB20 thresh : ℝ) := by exact_mod_cast hB
        have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
        exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
      calc ∑ u ∈ U0, 2 * wfn (wt u)
          ≤ ∑ _u ∈ U0, ((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ) := Finset.sum_le_sum hterm
        _ = (U0.card : ℝ) * (((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ (kLo - 1) - 4 : ℕ) : ℝ) * (((wScaledA20 thresh : ℝ) * δ + (wScaledB20 thresh : ℝ)) / (dpScale20 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hU0_card) ?_
            have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
            positivity
        _ = ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) := by rw [hbA, hbB]; push_cast; ring
    · have hU0_emp : U0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hge := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle := hwt_le_n u; omega
      rw [hU0_emp, Finset.sum_empty]
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      positivity
  have hLay_bound : ∀ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
      ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
        ((((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
         (((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
    intro a ha
    have ha3 : 3 ≤ a.1 := le_trans hkLo_ge3 (Finset.mem_filter.mp ha).2
    have hcard_lay : (Ulay a).card ≤ if a.1 = 0 then 1 else 2 ^ (a.1 - 1) := by
      have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
        hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
      have ha0 : a.1 ≠ 0 := by omega
      simp only [ha0, ↓reduceIte, Nat.add_sub_cancel] at hc ⊢
      have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
        have : a.1 = (a.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      omega
    have ha_wt3 : 3 ≤ l1Weight (h a) := by
      have h0r := (Finset.mem_filter.mp (hh_O a)).1
      have h0o := (Finset.mem_filter.mp (hh_O a)).2
      have h0ne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
    have hterm : ∀ u ∈ Ulay a,
        2 * wfn (wt u) ≤ ((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ) := by
      intro u hu
      have huU := (Finset.mem_inter.mp hu).1
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2.1
      have hxO := (Finset.mem_filter.mp hx).1
      have hxu := (Finset.mem_filter.mp hx).2
      have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
        intro hin; apply hnot
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
          hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
      have hle20 : wt u ≤ 20 := le_trans (hwt_le_n u) hn20
      rw [← wScaled20_eq (by omega) hle20 δ]
      have ⟨hA, hB⟩ := wScaled20_anti ha_wt3 hwt_ge hle20
      have hAR : (wScaledA20 (wt u) : ℝ) ≤ (wScaledA20 (l1Weight (h a)) : ℝ) := by exact_mod_cast hA
      have hBR : (wScaledB20 (wt u) : ℝ) ≤ (wScaledB20 (l1Weight (h a)) : ℝ) := by exact_mod_cast hB
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
    calc ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ _u ∈ Ulay a, ((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Ulay a).card : ℝ) * (((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((if a.1 = 0 then 1 else 2 ^ (a.1 - 1) : ℕ) : ℝ) *
            (((wScaledA20 (l1Weight (h a)) : ℝ) * δ + (wScaledB20 (l1Weight (h a)) : ℝ)) / (dpScale20 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lay) ?_
          have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
          positivity
      _ = _ := by push_cast; ring
  have hac_eq : ac = (baseA + (sumLayersGo20 seq 1 kLo 0 0).1, baseB + (sumLayersGo20 seq 1 kLo 0 0).2) := by
    dsimp only [ac, aCoeff333_20]
    have h1 : (if Nat.ble thresh n = true then
        ((2 ^ (kLo - 1) - 4) * wScaledA20 thresh, (2 ^ (kLo - 1) - 4) * wScaledB20 thresh) else (0, 0)).1 = baseA := by
      dsimp only [baseA]; split_ifs <;> rfl
    have h2 : (if Nat.ble thresh n = true then
        ((2 ^ (kLo - 1) - 4) * wScaledA20 thresh, (2 ^ (kLo - 1) - 4) * wScaledB20 thresh) else (0, 0)).2 = baseB := by
      dsimp only [baseB]; split_ifs <;> rfl
    change sumLayersGo20 seq 1 kLo _ _ = _; rw [h1, h2]; exact sumLayersGo20_add seq 1 kLo baseA baseB
  have hsumL := sumLayersGo20_ofFn (fun a : Fin R => l1Weight (h a)) kLo
  rw [hU_part, hac_eq]
  have hsum_lay : ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
      (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) := by
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
            ((((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
             (((if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) :=
          Finset.sum_le_sum hLay_bound
      _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledA20 (l1Weight (h a)) : ℕ) : ℝ) * δ +
           ((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * wScaledB20 (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
          simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
      _ = (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) := by
          dsimp only [seq]; rw [hsumL.1, hsumL.2]
  have hadd : ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale20 : ℝ) +
      (((sumLayersGo20 seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo20 seq 1 kLo 0 0).2 : ℝ)) / (dpScale20 : ℝ) =
      (((baseA + (sumLayersGo20 seq 1 kLo 0 0).1 : ℕ) : ℝ) * δ +
       ((baseB + (sumLayersGo20 seq 1 kLo 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by push_cast; ring
  linarith only [hU0_bound, hsum_lay, hadd]

private lemma checkSeq333_20_sound {R n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) (hR3 : 3 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h333 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 3)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq333_20 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_wt : ∀ a : Fin 3, l1Weight (h3 a) = 3 := fun a => by
    fin_cases a; exact h333.1; exact h333.2.1; exact h333.2.2
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hT3 := riesz_T3_bound hn3 hv_pos hv_inj hh3_rels hh3_wt hh3_li hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := T3.filter fun x => Odd (l1Weight x)
  let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  have hO3_sub : O3 ⊆ O := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_sub : E3 ⊆ E := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hlenR : seq.length = R := by simp [seq]
  unfold checkSeq333_20 at hchk
  change (if Nat.beq seq.length 3 then _ else _) = true at hchk
  rw [hlenR] at hchk
  by_cases hR_eq3 : R = 3
  · have hbeq : Nat.beq R 3 = true := (beq_iff R 3).mpr hR_eq3
    rw [hbeq] at hchk; simp only [↓reduceIte] at hchk
    have hO_eq : O = O3 := by
      refine Finset.Subset.antisymm (fun x hx => ?_) hO3_sub
      have hxsp := hh_span x hx
      have hxV3 : vecQ x ∈ V3 := by
        convert hxsp using 2; ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxV3⟩,
        (Finset.mem_filter.mp hx).2⟩
    have hE_ge : ∑ x ∈ E3, wfn (l1Weight x) ≤ ∑ x ∈ E, wfn (l1Weight x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE3_sub (fun _ _ _ => hwfn_nn _)
    have hpass := lfPasses20_sound hden hδ_ge hchk
    have hid : ((5 * 262144 : ℕ) * δ + (7 * 524288 : ℕ)) / (dpScale20 : ℝ) = (5 / 8 : ℝ) * δ + 7 / 4 := by
      norm_num [dpScale20]; ring
    change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
    rw [hO_eq]; linarith only [hT3.1, hE_ge, hpass, hid]
  · have hR4 : 4 ≤ R := by omega
    have hbeq : Nat.beq R 3 = false := by cases hb : Nat.beq R 3; rfl; have := (beq_iff R 3).mp hb; omega
    rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hs3_get : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
    change (if Nat.ble (listGetD seq 3 0) 9 then false else _) = true at hchk
    cases hble9 : Nat.ble (listGetD seq 3 0) 9
    · rw [hble9] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hs3_ge10 : 10 ≤ l1Weight (h ⟨3, by omega⟩) := by
        rw [hs3_get] at hble9
        have hnot := (ble_iff (l1Weight (h ⟨3, by omega⟩)) 9).not.mp (by rw [hble9]; decide)
        omega
      have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
      have hE_split : ∑ x ∈ E, wfn (l1Weight x) = (∑ x ∈ E3, wfn (l1Weight x)) + ∑ x ∈ E \ E3, wfn (l1Weight x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3_sub]
      let LR := oddCosets h; let L3 := oddCosets h3
      let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
      have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
        rw [← supp_card_eq_l1Weight hbox]
        dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact suppVec_ne_zero_iff_mem_supp hbox i
      have hL3_wt_le9 : ∀ u ∈ L3, wt u ≤ 9 := by
        intro u hu
        obtain ⟨z, hzV, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
        have hsub : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
          intro i hi
          have hzi_ne : z i ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
          rw [Submodule.mem_span_range_iff_exists_fun] at hzV
          obtain ⟨c, hc⟩ := hzV
          have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
          rw [← congrFun hc i] at hqi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
          by_contra hnot
          simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
        have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1), hh3_wt 0]
        have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1), hh3_wt 1]
        have hc2 : (supp (h3 2)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1), hh3_wt 2]
        calc wt (suppVec z) ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsub
          _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
          _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = 9 := by omega
      have hOrem_supp : ∀ x ∈ O \ O3, suppVec x ∈ LR \ L3 := by
        intro x hx
        have hxO := (Finset.mem_sdiff.mp hx).1
        have hx_not3 := (Finset.mem_sdiff.mp hx).2
        have hx_notV3 : vecQ x ∉ V3 := fun hv3 =>
          hx_not3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hv3⟩,
            (Finset.mem_filter.mp hxO).2⟩)
        have hwt10 : 10 ≤ l1Weight x := le_trans hs3_ge10 (hh_greedy ⟨3, by omega⟩ x hxO hx_notV3)
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        refine Finset.mem_sdiff.mpr ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hxO, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, fun hL3 => ?_⟩
        have hle9 := hL3_wt_le9 (suppVec x) hL3; rw [hwt_eq_l1 x hxO] at hle9; omega
      have hHu_eq : ∀ u ∈ LR \ L3, (O \ O3).filter (fun x => suppVec x = u) = O.filter (fun x => suppVec x = u) := by
        intro u hu; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hxO, _⟩, hxu⟩; exact ⟨hxO, hxu⟩
        · rintro ⟨hxO, hxu⟩; refine ⟨⟨hxO, fun hx3 => ?_⟩, hxu⟩
          have hxV3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
          exact (Finset.mem_sdiff.mp hu).2 (mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV3, hxu⟩,
            hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩)
      let nOdd := buildNOdd20 seq n
      let gSet := (evenList20 (n - 3)).filter fun j =>
        let (aa, ab) := aCoeff333_20 seq n j
        lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
      let tbl := buildCosetTable20 seq nOdd n 3 gSet
      let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
      let E3_wt : ℕ → Finset (Fin n → ℤ) := fun j => E3.filter fun x => l1Weight x = j
      let Erem_wt : ℕ → Finset (Fin n → ℤ) := fun j => (E \ E3).filter fun x => l1Weight x = j
      have hEwt_split : ∀ j, Even j → (E_wt j).card = (E3_wt j).card + (Erem_wt j).card := fun j hj => by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [E_wt, E3_wt, Erem_wt, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxR, hx0, hxw⟩
            have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxR, hx0, hxw.symm ▸ hj⟩
            by_cases hx3 : x ∈ E3
            · exact Or.inl ⟨hx3, hxw⟩
            · exact Or.inr ⟨⟨hxE, hx3⟩, hxw⟩
          · rintro (⟨hx3, hxw⟩ | ⟨⟨hxE, _⟩, hxw⟩)
            · exact ⟨(Finset.mem_filter.mp (hE3_sub hx3)).1, (Finset.mem_filter.mp (hE3_sub hx3)).2.1, hxw⟩
            · exact ⟨(Finset.mem_filter.mp hxE).1, (Finset.mem_filter.mp hxE).2.1, hxw⟩
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      let Une := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
      have hOrem_part : ∑ x ∈ O \ O3, wfn (l1Weight x) =
          ∑ u ∈ Une, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext x; simp only [Une, Finset.mem_biUnion, Finset.mem_filter]; constructor
          · intro hx; have hxO := (Finset.mem_sdiff.mp hx).1
            exact ⟨suppVec x, ⟨hOrem_supp x hx, ⟨x, Finset.mem_filter.mpr ⟨hxO, rfl⟩⟩⟩, hxO, rfl⟩
          · rintro ⟨u, ⟨hu, _⟩, hxO, hxu⟩
            have hx' := (hHu_eq u hu).symm ▸ Finset.mem_filter.mpr ⟨hxO, hxu⟩
            exact (Finset.mem_filter.mp hx').1
        · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcoset_all : ∀ u ∈ Une,
          ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
            (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
             ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) +
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
              ((E_wt j).card : ℝ) * wfn (wt u) := by
        intro u hu
        obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
        have hx₀O := (Finset.mem_filter.mp hx₀).1
        have hwt_u : wt u = l1Weight x₀ := by rw [← (Finset.mem_filter.mp hx₀).2, hwt_eq_l1 x₀ hx₀O]
        have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
        have hs3 : 3 ≤ wt u := by
          rw [hwt_u]
          have hne0 : x₀ ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hx₀O).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
          exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
        have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        have hcs := cosetEntry20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
          (by omega) gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
          (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
        dsimp only at hcs; rw [h333.1] at hcs; exact hcs
      let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
      have hG_cancel : ∀ j ∈ Gfin,
          ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤ wfn j ∧
          ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), 2 * wfn (wt u) ≤
            (((aCoeff333_20 seq n j).1 : ℝ) * δ + ((aCoeff333_20 seq n j).2 : ℝ)) / (dpScale20 : ℝ) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj4, hjg⟩
        have hj_mem := List.mem_filter.mp hjg
        have hj_le : j ≤ n - 3 := ((mem_evenList20 (by omega : n - 3 ≤ 20) j).mp hj_mem.1).2.2
        have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
        have ha333 := aCoeff333_20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_greedy hR3 hδ_nn j hj4
        dsimp only at ha333
        have hset_eq : Une.filter (fun u => j + 3 ≤ wt u) =
            (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u) := by
          ext u; simp [Une, and_assoc]
        rw [hset_eq]
        have h2le : ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
            2 * wfn (wt u) ≤ 2 * wfn j := by
          have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
          have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
          rw [wScaled20_eq (by omega) (by omega) δ] at hdiv
          exact le_trans ha333 hdiv
        refine ⟨?_, ha333⟩
        rw [← Finset.mul_sum] at h2le; linarith only [h2le]
      have hErem_lb : ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j ≤ ∑ x ∈ E \ E3, wfn (l1Weight x) := by
        have hsub : Gfin.biUnion Erem_wt ⊆ E \ E3 := by
          intro x hx; obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxj).1
        have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) Erem_wt := by
          intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j
            = ∑ j ∈ Gfin, ∑ x ∈ Erem_wt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
          _ = ∑ x ∈ Gfin.biUnion Erem_wt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ x ∈ E \ E3, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hwfn_nn _)
      have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
            ((E_wt j).card : ℝ) * wfn (wt u) =
          ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
        have h1 : ∀ u ∈ Une,
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
              ((E_wt j).card : ℝ) * wfn (wt u) =
            ∑ j ∈ Gfin, if j + 3 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
      let addE3 := fun (ta tb j cap : ℕ) =>
        if memNat gSet j then let (aa, ab) := aCoeff333_20 seq n j; (ta + cap * aa, tb + cap * ab)
        else (ta, tb)
      let e1 := addE3 (5 * 262144) (7 * 524288) 4 3
      let e2 := addE3 e1.1 e1.2 6 12
      let e3 := addE3 e2.1 e2.2 8 12
      have hE3_term_le : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
          (((e3.1 - 5 * 262144 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 524288 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
        have hE3_zero : ∀ j ∈ Gfin, j ≠ 4 → j ≠ 6 → j ≠ 8 → (E3_wt j).card = 0 := by
          intro j hj h4 h6 h8
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
          have hxT3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hxw := (Finset.mem_filter.mp hx).2
          have hle9 := hT3.2.2.2.2 x hxT3
          rcases (Finset.mem_filter.mp hj).2.1 with ⟨m, hm⟩
          have hj4 := (Finset.mem_filter.mp hj).2.2.1; omega
        have hterm_j : ∀ j (cap : ℕ), j ∈ ({4, 6, 8} : Finset ℕ) → (E3_wt j).card ≤ 2 * cap →
            (if j ∈ Gfin then ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) else 0) ≤
            if memNat gSet j then
              (((cap * (aCoeff333_20 seq n j).1 : ℕ) : ℝ) * δ + ((cap * (aCoeff333_20 seq n j).2 : ℕ) : ℝ)) / (dpScale20 : ℝ)
            else 0 := by
          intro j cap _ hcap
          by_cases hjG : j ∈ Gfin
          · have hmem : memNat gSet j = true := (memNat_iff gSet j).mpr (Finset.mem_filter.mp hjG).2.2.2
            simp only [hjG, hmem, ↓reduceIte]
            have h2sum := (hG_cancel j hjG).2; rw [← Finset.mul_sum] at h2sum
            have hcardR : ((E3_wt j).card : ℝ) ≤ (cap : ℝ) * 2 := by
              have : ((E3_wt j).card : ℝ) ≤ ((2 * cap : ℕ) : ℝ) := by exact_mod_cast hcap
              push_cast at this; linarith only [this]
            have hsnn : 0 ≤ ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := Finset.sum_nonneg fun _ _ => hwfn_nn _
            calc ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)
                ≤ (cap : ℝ) * (2 * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) := by nlinarith only [hcardR, hsnn]
              _ ≤ (cap : ℝ) * ((((aCoeff333_20 seq n j).1 : ℝ) * δ + ((aCoeff333_20 seq n j).2 : ℝ)) / (dpScale20 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2sum (Nat.cast_nonneg cap)
              _ = (((cap * (aCoeff333_20 seq n j).1 : ℕ) : ℝ) * δ + ((cap * (aCoeff333_20 seq n j).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
                  push_cast; ring
          · simp only [hjG, ↓reduceIte]; split_ifs
            · have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
              positivity
            · exact le_rfl
        have hsum_468 : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
            (if 4 ∈ Gfin then ((E3_wt 4).card : ℝ) * ∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u) else 0) +
            (if 6 ∈ Gfin then ((E3_wt 6).card : ℝ) * ∑ u ∈ Une.filter (fun u => 6 + 3 ≤ wt u), wfn (wt u) else 0) +
            (if 8 ∈ Gfin then ((E3_wt 8).card : ℝ) * ∑ u ∈ Une.filter (fun u => 8 + 3 ≤ wt u), wfn (wt u) else 0) := by
          have hfilt : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
              ∑ j ∈ ({4, 6, 8} : Finset ℕ),
                if j ∈ Gfin then ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) else 0 := by
            rw [← Finset.sum_filter]
            refine (Finset.sum_subset_zero_on_sdiff (fun j hj => (Finset.mem_filter.mp hj).2) (fun j hj => ?_) (fun _ _ => rfl)).symm
            have hjG := (Finset.mem_sdiff.mp hj).1; have hnot := (Finset.mem_sdiff.mp hj).2
            have hne468 : j ≠ 4 ∧ j ≠ 6 ∧ j ≠ 8 :=
              ⟨fun h => hnot (Finset.mem_filter.mpr ⟨by simp [h], hjG⟩),
               fun h => hnot (Finset.mem_filter.mpr ⟨by simp [h], hjG⟩),
               fun h => hnot (Finset.mem_filter.mpr ⟨by simp [h], hjG⟩)⟩
            rw [hE3_zero j hjG hne468.1 hne468.2.1 hne468.2.2]; simp
          rw [hfilt]; simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({6, 8} : Finset ℕ)),
            Finset.sum_insert (by decide : (6 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]; ring
        have hb4 := hterm_j 4 3 (by decide) hT3.2.1
        have hb6 := hterm_j 6 12 (by decide) hT3.2.2.1
        have hb8 := hterm_j 8 12 (by decide) hT3.2.2.2.1
        have he3_eq :
            (((e3.1 - 5 * 262144 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 524288 : ℕ) : ℝ)) / (dpScale20 : ℝ) =
            (if memNat gSet 4 then (((3 * (aCoeff333_20 seq n 4).1 : ℕ) : ℝ) * δ + ((3 * (aCoeff333_20 seq n 4).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) else 0) +
            (if memNat gSet 6 then (((12 * (aCoeff333_20 seq n 6).1 : ℕ) : ℝ) * δ + ((12 * (aCoeff333_20 seq n 6).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) else 0) +
            (if memNat gSet 8 then (((12 * (aCoeff333_20 seq n 8).1 : ℕ) : ℝ) * δ + ((12 * (aCoeff333_20 seq n 8).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) else 0) := by
          dsimp only [e3, e2, e1, addE3]
          cases memNat gSet 4 <;> cases memNat gSet 6 <;> cases memNat gSet 8 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self] <;>
            (push_cast; ring)
        rw [hsum_468, he3_eq]; linarith only [hb4, hb6, hb8]
      let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
        oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
      have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
        intro k₁ k₂ h1 h2 hle u hu; rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
        rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩; refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
        rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
      have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
        intro k hk1 hkR
        have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
          hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
          Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
        have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
        exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
          ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
      let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
        Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
      have hUne_cover : Une = (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1)).biUnion Ulay := by
        ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, Finset.mem_sdiff]; constructor
        · intro hu
          have huLR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
          have hu_notL3 : u ∉ Lsub 3 (by omega) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huLR⟩
          set kmin := Nat.find hex
          obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
          have hkmin_gt3 : 3 < kmin := by
            by_contra hle; push Not at hle
            exact hu_notL3 (hLsub_mono kmin 3 hkmin_le (by omega) hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
            Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]; exact hu_in
        · rintro ⟨a, _, hu, _, _⟩; exact hu
      have hdisj_lay : Set.PairwiseDisjoint (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1) : Set (Fin R)) Ulay := by
        intro a _ b _ hab; change Disjoint (Ulay a) (Ulay b)
        rw [Finset.disjoint_left]; intro u hua hub
        have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
        have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
        · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
      have hUlay_card : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), (Ulay a).card ≤ 2 ^ (a.1 - 1) := by
        intro a ha; have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
        have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
          hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
        simp only [Nat.add_sub_cancel] at hc
        have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
          have : a.1 = (a.1 - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        omega
      have hUlay_entry : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), ∀ u ∈ Ulay a,
          (cosetEntry20 seq nOdd 3 gSet (wt u)).1 ≤ (bestCosetFromTable tbl (l1Weight (h a))).1 ∧
          (cosetEntry20 seq nOdd 3 gSet (wt u)).2 ≤ (bestCosetFromTable tbl (l1Weight (h a))).2 := by
        intro a _ u hu
        have huU := (Finset.mem_inter.mp hu).1
        have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2
        have hxO := (Finset.mem_filter.mp hx).1
        have hxu := (Finset.mem_filter.mp hx).2
        have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
          intro hin; apply hnot
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
          exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
            hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
        have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
        have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
        have hwt3 : 3 ≤ wt u := by
          rw [← hxu, hwt_eq_l1 x hxO]
          have hne0 : x ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hxO).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
          exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
        have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        have hmem_tbl : (wt u, (cosetEntry20 seq nOdd 3 gSet (wt u)).1, (cosetEntry20 seq nOdd 3 gSet (wt u)).2) ∈ tbl :=
          List.mem_map.mpr ⟨wt u, (mem_oddList20 hn20 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
        exact bestCosetGo_mem_le (l1Weight (h a)) tbl 0 0 hmem_tbl hwt_ge
      have htail_eq := sumTail333_20_ofFn tbl (fun a : Fin R => l1Weight (h a))
      have hcoset_tail : ∑ u ∈ Une,
          (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
           ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) ≤
          ((((sumTail333_20 tbl seq 1 0 0).1 : ℕ) : ℝ) * δ +
           (((sumTail333_20 tbl seq 1 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
        have h1 : ∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 ≤ (sumTail333_20 tbl seq 1 0 0).1 := by
          rw [hUne_cover, Finset.sum_biUnion hdisj_lay]; dsimp only [seq]; rw [htail_eq.1]
          refine Finset.sum_le_sum fun a ha => ?_
          calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd 3 gSet (wt u)).1
              ≤ ∑ _u ∈ Ulay a, (bestCosetFromTable tbl (l1Weight (h a))).1 :=
                Finset.sum_le_sum fun u hu => (hUlay_entry a ha u hu).1
            _ = (Ulay a).card * (bestCosetFromTable tbl (l1Weight (h a))).1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 :=
                Nat.mul_le_mul_right _ (hUlay_card a ha)
        have h2 : ∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 ≤ (sumTail333_20 tbl seq 1 0 0).2 := by
          rw [hUne_cover, Finset.sum_biUnion hdisj_lay]; dsimp only [seq]; rw [htail_eq.2]
          refine Finset.sum_le_sum fun a ha => ?_
          calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd 3 gSet (wt u)).2
              ≤ ∑ _u ∈ Ulay a, (bestCosetFromTable tbl (l1Weight (h a))).2 :=
                Finset.sum_le_sum fun u hu => (hUlay_entry a ha u hu).2
            _ = (Ulay a).card * (bestCosetFromTable tbl (l1Weight (h a))).2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 :=
                Nat.mul_le_mul_right _ (hUlay_card a ha)
        have h1R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℕ) : ℝ) ≤ ((sumTail333_20 tbl seq 1 0 0).1 : ℝ) := by exact_mod_cast h1
        have h2R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℕ) : ℝ) ≤ ((sumTail333_20 tbl seq 1 0 0).2 : ℝ) := by exact_mod_cast h2
        have hsum_id : ∑ u ∈ Une,
            (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) =
            (((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℕ) : ℝ) * δ +
             ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
          simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
        rw [hsum_id]
        have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
        exact div_le_div_of_nonneg_right (by nlinarith only [h1R, h2R, hδ_nn]) (le_of_lt hS)
      have htot_eq : sumTail333_20 tbl seq 1 e3.1 e3.2 =
          (e3.1 + (sumTail333_20 tbl seq 1 0 0).1, e3.2 + (sumTail333_20 tbl seq 1 0 0).2) :=
        sumTail333_20_add tbl seq 1 e3.1 e3.2
      change lfPasses20 (sumTail333_20 tbl seq 1 e3.1 e3.2).1 (sumTail333_20 tbl seq 1 e3.1 e3.2).2 d_num d_den = true at hchk
      have hpass' := lfPasses20_sound hden hδ_ge hchk
      rw [htot_eq] at hpass'; dsimp only at hpass'
      have he3_ge1 : 5 * 262144 ≤ e3.1 := by
        dsimp only [e3, e2, e1, addE3]; cases memNat gSet 4 <;> cases memNat gSet 6 <;> cases memNat gSet 8 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have he3_ge2 : 7 * 524288 ≤ e3.2 := by
        dsimp only [e3, e2, e1, addE3]; cases memNat gSet 4 <;> cases memNat gSet 6 <;> cases memNat gSet 8 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hsplit_e3 :
          (((5 * 262144 : ℕ) : ℝ) * δ + ((7 * 524288 : ℕ) : ℝ)) / (dpScale20 : ℝ) +
          (((e3.1 - 5 * 262144 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 524288 : ℕ) : ℝ)) / (dpScale20 : ℝ) +
          (((sumTail333_20 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333_20 tbl seq 1 0 0).2 : ℝ)) / (dpScale20 : ℝ) =
          (((e3.1 + (sumTail333_20 tbl seq 1 0 0).1 : ℕ) : ℝ) * δ +
           ((e3.2 + (sumTail333_20 tbl seq 1 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
        rw [Nat.cast_sub he3_ge1, Nat.cast_sub he3_ge2]; push_cast; ring
      have hid : (((5 * 262144 : ℕ) : ℝ) * δ + ((7 * 524288 : ℕ) : ℝ)) / (dpScale20 : ℝ) = (5 / 8 : ℝ) * δ + 7 / 4 := by
        norm_num [dpScale20]; ring
      have hOrem_le := Finset.sum_le_sum hcoset_all
      rw [Finset.sum_add_distrib, hswap] at hOrem_le
      have hE_ge_split : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) -
          ∑ x ∈ E \ E3, wfn (l1Weight x) ≤
          ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
        have h1 : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
            ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) +
            ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
          rw [hEwt_split j (Finset.mem_filter.mp hj).2.1]; push_cast; ring
        have h2 : ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
            ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG_cancel j hj).1 (Nat.cast_nonneg _)
        linarith only [h1, h2, hErem_lb]
      have hE3_nn : 0 ≤ ∑ x ∈ E3, wfn (l1Weight x) := Finset.sum_nonneg fun _ _ => hwfn_nn _
      change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
      linarith only [hO_split, hE_split, hOrem_part, hOrem_le, hE_ge_split, hE3_term_le, hcoset_tail, hT3.1, hE3_nn, hsplit_e3, hid, hpass']
    · rw [hble9] at hchk; cases hchk

private lemma checkSeq335_20_sound {R n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) (hR3 : 3 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h335 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 5)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq335_20 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_wt : l1Weight (h3 0) = 3 ∧ l1Weight (h3 1) = 3 ∧ l1Weight (h3 2) = 5 := h335
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hh3_greedy2 : ∀ x ∈ O,
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin 2 => vecQ (h3 ⟨a.1, by omega⟩)) →
      5 ≤ l1Weight x := by
    intro x hx hxnot
    have hgre := hh_greedy ⟨2, by omega⟩ x hx (by convert hxnot using 2)
    rw [h335.2.2] at hgre; exact hgre
  have hT3 := riesz_335_V3_bound hn3 hv_pos hv_inj hh3_rels h335 hh3_li hh3_greedy2 hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := T3.filter fun x => Odd (l1Weight x)
  let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  let E3_4 := T3.filter fun x => x ≠ 0 ∧ l1Weight x = 4
  have hO3_sub : O3 ⊆ O := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_sub : E3 ⊆ E := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_4_sub : E3_4 ⊆ E3 := fun x hx => by
    have hf := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, by rw [hf.2.2]; decide⟩
  have hlenR : seq.length = R := by simp [seq]
  unfold checkSeq335_20 at hchk
  cases hn6 : Nat.ble n 6
  · rw [hn6] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    change (if Nat.beq seq.length 3 then _ else _) = true at hchk
    rw [hlenR] at hchk
    by_cases hR_eq3 : R = 3
    · have hbeq : Nat.beq R 3 = true := (beq_iff R 3).mpr hR_eq3
      rw [hbeq] at hchk; simp only [↓reduceIte] at hchk
      have hO_eq : O = O3 := by
        refine Finset.Subset.antisymm (fun x hx => ?_) hO3_sub
        have hxsp := hh_span x hx
        have hxV3 : vecQ x ∈ V3 := by
          convert hxsp using 2; ext y; simp only [Set.mem_range]
          exact ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxV3⟩,
          (Finset.mem_filter.mp hx).2⟩
      have hpass := lfPasses20_sound hden hδ_ge hchk
      have hid : (((37 * 32768 : ℕ) : ℝ) * δ + ((125 * 32768 : ℕ) : ℝ)) / (dpScale20 : ℝ) =
          (37 / 64 : ℝ) * δ + 125 / 64 := by norm_num [dpScale20]; ring
      rw [hid] at hpass
      change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
      rw [hO_eq]
      by_cases hE4 : E3_4 = ∅
      · have hO3_le := hT3.1 hE4
        have hE_nn : 0 ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_nonneg fun _ _ => hwfn_nn _
        linarith only [hO3_le, hE_nn, hpass]
      · obtain ⟨hO3_le, hcard2⟩ := hT3.2 hE4
        have hE_lb : 2 * wfn 4 ≤ ∑ x ∈ E, wfn (l1Weight x) := by
          have hsub := Finset.Subset.trans hE3_4_sub hE3_sub
          calc 2 * wfn 4
              ≤ (E3_4.card : ℝ) * wfn 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (hwfn_nn 4)
            _ = ∑ x ∈ E3_4, wfn (l1Weight x) := by
                rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2], Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwfn_nn _
        have hw4 : 2 * wfn 4 = (8 / 64 : ℝ) * δ + 32 / 64 := by dsimp only [wfn]; norm_num; ring
        linarith only [hO3_le, hE_lb, hw4, hpass, hδ_nn]
    · have hR4 : 4 ≤ R := by omega
      have hbeq : Nat.beq R 3 = false := by cases hb : Nat.beq R 3; rfl; have := (beq_iff R 3).mp hb; omega
      rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hs3_get : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
      change (if Nat.ble (listGetD seq 3 0) 11 then false else _) = true at hchk
      cases hble11 : Nat.ble (listGetD seq 3 0) 11
      · rw [hble11] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        have hs3_ge12 : 12 ≤ l1Weight (h ⟨3, by omega⟩) := by
          rw [hs3_get] at hble11
          have hnot := (ble_iff (l1Weight (h ⟨3, by omega⟩)) 11).not.mp (by rw [hble11]; decide)
          omega
        let nOdd := buildNOdd20 seq n
        let gSet := (evenList20 (n - 3)).filter fun j =>
          let (aa, ab) := aCoeff333_20 seq n j
          lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
        change (if memNat gSet 4 then _ else false) = true at hchk
        cases hmem4 : memNat gSet 4
        · simp [hmem4] at hchk
        · simp only [hmem4, ↓reduceIte] at hchk
          have h4_gSet : 4 ∈ gSet := (memNat_iff gSet 4).mp hmem4
          change (if lfLeDlo (aCoeff333_20 seq n 4).1 (aCoeff333_20 seq n 4).2 (5 * 32768) (13 * 32768) d_num d_den then _ else false) = true at hchk
          cases ha4 : lfLeDlo (aCoeff333_20 seq n 4).1 (aCoeff333_20 seq n 4).2 (5 * 32768) (13 * 32768) d_num d_den
          · rw [ha4] at hchk; cases hchk
          · rw [ha4] at hchk; simp only [↓reduceIte] at hchk
            have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
            have hE_split : ∑ x ∈ E, wfn (l1Weight x) = (∑ x ∈ E3, wfn (l1Weight x)) + ∑ x ∈ E \ E3, wfn (l1Weight x) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3_sub]
            let LR := oddCosets h; let L3 := oddCosets h3
            let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
            have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
              have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
              rw [← supp_card_eq_l1Weight hbox]
              dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact suppVec_ne_zero_iff_mem_supp hbox i
            have hL3_wt_le11 : ∀ u ∈ L3, wt u ≤ 11 := by
              intro u hu
              obtain ⟨z, hzV, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
              have hsub : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
                intro i hi
                have hzi_ne : z i ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
                rw [Submodule.mem_span_range_iff_exists_fun] at hzV
                obtain ⟨c, hc⟩ := hzV
                have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
                rw [← congrFun hc i] at hqi
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
                by_contra hnot
                simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
              have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1)]; exact h335.1
              have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1)]; exact h335.2.1
              have hc2 : (supp (h3 2)).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1)]; exact h335.2.2
              calc wt (suppVec z) ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsub
                _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
                _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
                _ = 11 := by omega
            have hOrem_supp : ∀ x ∈ O \ O3, suppVec x ∈ LR \ L3 := by
              intro x hx
              have hxO := (Finset.mem_sdiff.mp hx).1; have hx_not3 := (Finset.mem_sdiff.mp hx).2
              have hx_notV3 : vecQ x ∉ V3 := fun hv3 =>
                hx_not3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hv3⟩, (Finset.mem_filter.mp hxO).2⟩)
              have hwt12 : 12 ≤ l1Weight x := le_trans hs3_ge12 (hh_greedy ⟨3, by omega⟩ x hxO hx_notV3)
              have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
              refine Finset.mem_sdiff.mpr ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hxO, rfl⟩,
                (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, fun hL3 => ?_⟩
              have hle11 := hL3_wt_le11 (suppVec x) hL3; rw [hwt_eq_l1 x hxO] at hle11; omega
            have hHu_eq : ∀ u ∈ LR \ L3, (O \ O3).filter (fun x => suppVec x = u) = O.filter (fun x => suppVec x = u) := by
              intro u hu; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; constructor
              · rintro ⟨⟨hxO, _⟩, hxu⟩; exact ⟨hxO, hxu⟩
              · rintro ⟨hxO, hxu⟩; refine ⟨⟨hxO, fun hx3 => ?_⟩, hxu⟩
                have hxV3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2
                have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
                exact (Finset.mem_sdiff.mp hu).2 (mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV3, hxu⟩,
                  hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩)
            let tbl := buildCosetTable20 seq nOdd n 3 gSet
            let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
            let E3_wt : ℕ → Finset (Fin n → ℤ) := fun j => E3.filter fun x => l1Weight x = j
            let Erem_wt : ℕ → Finset (Fin n → ℤ) := fun j => (E \ E3).filter fun x => l1Weight x = j
            have hEwt_split : ∀ j, Even j → (E_wt j).card = (E3_wt j).card + (Erem_wt j).card := fun j hj => by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext x; simp only [E_wt, E3_wt, Erem_wt, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]; constructor
                · rintro ⟨hxR, hx0, hxw⟩; have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxR, hx0, hxw.symm ▸ hj⟩
                  by_cases hx3 : x ∈ E3; exact Or.inl ⟨hx3, hxw⟩; exact Or.inr ⟨⟨hxE, hx3⟩, hxw⟩
                · rintro (⟨hx3, hxw⟩ | ⟨⟨hxE, _⟩, hxw⟩)
                  · exact ⟨(Finset.mem_filter.mp (hE3_sub hx3)).1, (Finset.mem_filter.mp (hE3_sub hx3)).2.1, hxw⟩
                  · exact ⟨(Finset.mem_filter.mp hxE).1, (Finset.mem_filter.mp hxE).2.1, hxw⟩
              · rw [Finset.disjoint_left]; intro x h1 h2
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            let Une := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
            have hOrem_part : ∑ x ∈ O \ O3, wfn (l1Weight x) =
                ∑ u ∈ Une, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext x; simp only [Une, Finset.mem_biUnion, Finset.mem_filter]; constructor
                · intro hx; have hxO := (Finset.mem_sdiff.mp hx).1
                  exact ⟨suppVec x, ⟨hOrem_supp x hx, ⟨x, Finset.mem_filter.mpr ⟨hxO, rfl⟩⟩⟩, hxO, rfl⟩
                · rintro ⟨u, ⟨hu, _⟩, hxO, hxu⟩
                  exact (Finset.mem_filter.mp ((hHu_eq u hu).symm ▸ Finset.mem_filter.mpr ⟨hxO, hxu⟩)).1
              · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hcoset_all : ∀ u ∈ Une,
                ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
                  (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
                   ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) +
                  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                    ((E_wt j).card : ℝ) * wfn (wt u) := by
              intro u hu
              obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
              have hx₀O := (Finset.mem_filter.mp hx₀).1
              have hwt_u : wt u = l1Weight x₀ := by rw [← (Finset.mem_filter.mp hx₀).2, hwt_eq_l1 x₀ hx₀O]
              have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
              have hs3 : 3 ≤ wt u := by
                rw [hwt_u]
                have hne0 : x₀ ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hx₀O).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
                exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
              have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
              have hcs := cosetEntry20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                (by omega) gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
                (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
                (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
              dsimp only at hcs; rw [h335.1] at hcs; exact hcs
            let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
            have hG_cancel : ∀ j ∈ Gfin,
                ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤ wfn j ∧
                ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), 2 * wfn (wt u) ≤
                  (((aCoeff333_20 seq n j).1 : ℝ) * δ + ((aCoeff333_20 seq n j).2 : ℝ)) / (dpScale20 : ℝ) := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj4, hjg⟩
              have hj_mem := List.mem_filter.mp hjg
              have hj_le : j ≤ n - 3 := ((mem_evenList20 (by omega : n - 3 ≤ 20) j).mp hj_mem.1).2.2
              have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
              have ha333 := aCoeff333_20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_greedy hR3 hδ_nn j hj4
              dsimp only at ha333
              have hset_eq : Une.filter (fun u => j + 3 ≤ wt u) =
                  (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u) := by
                ext u; simp [Une, and_assoc]
              rw [hset_eq]
              have h2le : ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
                  2 * wfn (wt u) ≤ 2 * wfn j := by
                have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
                have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
                rw [wScaled20_eq (by omega) (by omega) δ] at hdiv; exact le_trans ha333 hdiv
              refine ⟨?_, ha333⟩; rw [← Finset.mul_sum] at h2le; linarith only [h2le]
            have hE_lb_all : ∀ (S : Finset (Fin n → ℤ)) (Swt : ℕ → Finset (Fin n → ℤ)),
                (∀ j, Swt j = S.filter fun x => l1Weight x = j) →
                ∑ j ∈ Gfin, ((Swt j).card : ℝ) * wfn j ≤ ∑ x ∈ S, wfn (l1Weight x) := by
              intro S Swt hdef
              have hsub : Gfin.biUnion Swt ⊆ S := fun x hx => by
                obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx; rw [hdef] at hxj; exact (Finset.mem_filter.mp hxj).1
              have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) Swt := fun j₁ _ j₂ _ hne => by
                change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2; rw [hdef] at h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              calc ∑ j ∈ Gfin, ((Swt j).card : ℝ) * wfn j
                  = ∑ j ∈ Gfin, ∑ x ∈ Swt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
                    symm; calc ∑ x ∈ Swt j, wfn (l1Weight x)
                        = ∑ _x ∈ Swt j, wfn j := Finset.sum_congr rfl fun x hx => by rw [hdef] at hx; rw [(Finset.mem_filter.mp hx).2]
                      _ = ((Swt j).card : ℝ) * wfn j := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = ∑ x ∈ Gfin.biUnion Swt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
                _ ≤ ∑ x ∈ S, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwfn_nn _
            have hErem_lb := hE_lb_all (E \ E3) Erem_wt (fun _ => rfl)
            have hE3_lb := hE_lb_all E3 E3_wt (fun _ => rfl)
            have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                  ((E_wt j).card : ℝ) * wfn (wt u) =
                ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
              have h1 : ∀ u ∈ Une,
                  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                    ((E_wt j).card : ℝ) * wfn (wt u) =
                  ∑ j ∈ Gfin, if j + 3 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
                rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
            have hV3_net :
                (∑ x ∈ O3, wfn (l1Weight x)) +
                (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) -
                (∑ x ∈ E3, wfn (l1Weight x)) ≤ (37 / 64 : ℝ) * δ + 125 / 64 := by
              have hdiff_le :
                  (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) -
                  (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * wfn j) =
                  ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
              have h4_Gfin : 4 ∈ Gfin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by omega, h4_gSet⟩
              have hE3_4_eq : E3_wt 4 = E3_4 := by
                ext x; simp only [E3_wt, E3_4, E3, Finset.mem_filter]; constructor
                · rintro ⟨⟨hxT, hx0, _⟩, hw4⟩; exact ⟨hxT, hx0, hw4⟩
                · rintro ⟨hxT, hx0, hw4⟩; exact ⟨⟨hxT, hx0, by rw [hw4]; decide⟩, hw4⟩
              have hterm_nonpos : ∀ j ∈ Gfin,
                  ((E3_wt j).card : ℝ) * ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 := fun j hj =>
                mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hG_cancel j hj).1)
              by_cases hE4 : E3_4 = ∅
              · have hsum_nonpos : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) *
                    ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 :=
                  Finset.sum_nonpos hterm_nonpos
                have hO3_le := hT3.1 hE4
                linarith only [hO3_le, hE3_lb, hdiff_le, hsum_nonpos]
              · obtain ⟨hO3_le, hcard2⟩ := hT3.2 hE4
                have hsum_le4 : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) *
                    ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤
                    ((E3_wt 4).card : ℝ) * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) := by
                  rw [← Finset.add_sum_erase _ _ h4_Gfin]
                  have her : ∑ j ∈ Gfin.erase 4, ((E3_wt j).card : ℝ) *
                      ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 :=
                    Finset.sum_nonpos fun j hj => hterm_nonpos j (Finset.mem_of_mem_erase hj)
                  linarith only [her]
                have h4_le2 : ((E3_wt 4).card : ℝ) * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) ≤
                    2 * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) := by
                  have hneg := sub_nonpos.mpr (hG_cancel 4 h4_Gfin).1
                  have hc2R : (2 : ℝ) ≤ ((E3_wt 4).card : ℝ) := by rw [hE3_4_eq]; exact_mod_cast hcard2
                  nlinarith only [hneg, hc2R]
                have hA4_le : 2 * (∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) ≤ (5 / 64 : ℝ) * δ + 13 / 64 := by
                  have h1 := (hG_cancel 4 h4_Gfin).2; rw [← Finset.mul_sum] at h1
                  have hlf := lfLeDlo_sound hden hδ_ge ha4
                  have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
                  have h2 := div_le_div_of_nonneg_right hlf (le_of_lt hS)
                  have h3 : (((5 * 32768 : ℕ) : ℝ) * δ + ((13 * 32768 : ℕ) : ℝ)) / (dpScale20 : ℝ) =
                      (5 / 64 : ℝ) * δ + 13 / 64 := by norm_num [dpScale20]; ring
                  linarith only [h1, h2, h3]
                have hw4 : 2 * wfn 4 = (8 / 64 : ℝ) * δ + 32 / 64 := by dsimp only [wfn]; norm_num; ring
                linarith only [hO3_le, hE3_lb, hdiff_le, hsum_le4, h4_le2, hA4_le, hw4]
            let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
              oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
            have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
              rintro _ _ _ _ rfl; rfl
            have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
              intro k₁ k₂ h1 h2 hle u hu; rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
              rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩; refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
              rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
            have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
              intro k hk1 hkR
              have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
                hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
              have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
                Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
              have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
              exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
                ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
            let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
              Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
            have hUne_cover : Une = (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1)).biUnion Ulay := by
              ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_inter, Finset.mem_sdiff]; constructor
              · intro hu
                have huLR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
                have hu_notL3 : u ∉ Lsub 3 (by omega) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
                have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huLR⟩
                set kmin := Nat.find hex
                obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
                have hkmin_gt3 : 3 < kmin := by
                  by_contra hle; push Not at hle
                  exact hu_notL3 (hLsub_mono kmin 3 hkmin_le (by omega) hle hu_in)
                have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
                  Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
                refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
                rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]; exact hu_in
              · rintro ⟨a, _, hu, _, _⟩; exact hu
            have hdisj_lay : Set.PairwiseDisjoint (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1) : Set (Fin R)) Ulay := by
              intro a _ b _ hab; change Disjoint (Ulay a) (Ulay b)
              rw [Finset.disjoint_left]; intro u hua hub
              have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
              have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
              · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
              · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
            have hUlay_card : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), (Ulay a).card ≤ 2 ^ (a.1 - 1) := by
              intro a ha; have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
              have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
              have hc := Finset.card_le_card hsub
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
                hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
              simp only [Nat.add_sub_cancel] at hc
              have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
                have : a.1 = (a.1 - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ, mul_comm]
              omega
            have hUlay_entry : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), ∀ u ∈ Ulay a,
                (cosetEntry20 seq nOdd 3 gSet (wt u)).1 ≤ (bestCosetFromTable tbl (l1Weight (h a))).1 ∧
                (cosetEntry20 seq nOdd 3 gSet (wt u)).2 ≤ (bestCosetFromTable tbl (l1Weight (h a))).2 := by
              intro a _ u hu
              have huU := (Finset.mem_inter.mp hu).1; have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
              obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2
              have hxO := (Finset.mem_filter.mp hx).1; have hxu := (Finset.mem_filter.mp hx).2
              have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
                intro hin; apply hnot
                have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
                exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
                  hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
              have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
              have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
              have hwt3 : 3 ≤ wt u := by
                rw [← hxu, hwt_eq_l1 x hxO]
                have hne0 : x ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hxO).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
                exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
              have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
              have hmem_tbl : (wt u, (cosetEntry20 seq nOdd 3 gSet (wt u)).1, (cosetEntry20 seq nOdd 3 gSet (wt u)).2) ∈ tbl :=
                List.mem_map.mpr ⟨wt u, (mem_oddList20 hn20 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
              exact bestCosetGo_mem_le (l1Weight (h a)) tbl 0 0 hmem_tbl hwt_ge
            have htail_eq := sumTail333_20_ofFn tbl (fun a : Fin R => l1Weight (h a))
            have hcoset_tail : ∑ u ∈ Une,
                (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) ≤
                ((((sumTail333_20 tbl seq 1 0 0).1 : ℕ) : ℝ) * δ + (((sumTail333_20 tbl seq 1 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
              have h1 : ∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 ≤ (sumTail333_20 tbl seq 1 0 0).1 := by
                rw [hUne_cover, Finset.sum_biUnion hdisj_lay]; dsimp only [seq]; rw [htail_eq.1]
                refine Finset.sum_le_sum fun a ha => ?_
                calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd 3 gSet (wt u)).1
                    ≤ ∑ _u ∈ Ulay a, (bestCosetFromTable tbl (l1Weight (h a))).1 :=
                      Finset.sum_le_sum fun u hu => (hUlay_entry a ha u hu).1
                  _ = (Ulay a).card * (bestCosetFromTable tbl (l1Weight (h a))).1 := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 2 ^ (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 :=
                      Nat.mul_le_mul_right _ (hUlay_card a ha)
              have h2 : ∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 ≤ (sumTail333_20 tbl seq 1 0 0).2 := by
                rw [hUne_cover, Finset.sum_biUnion hdisj_lay]; dsimp only [seq]; rw [htail_eq.2]
                refine Finset.sum_le_sum fun a ha => ?_
                calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd 3 gSet (wt u)).2
                    ≤ ∑ _u ∈ Ulay a, (bestCosetFromTable tbl (l1Weight (h a))).2 :=
                      Finset.sum_le_sum fun u hu => (hUlay_entry a ha u hu).2
                  _ = (Ulay a).card * (bestCosetFromTable tbl (l1Weight (h a))).2 := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 2 ^ (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 :=
                      Nat.mul_le_mul_right _ (hUlay_card a ha)
              have h1R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℕ) : ℝ) ≤ ((sumTail333_20 tbl seq 1 0 0).1 : ℝ) := by exact_mod_cast h1
              have h2R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℕ) : ℝ) ≤ ((sumTail333_20 tbl seq 1 0 0).2 : ℝ) := by exact_mod_cast h2
              have hsum_id : ∑ u ∈ Une,
                  (((cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) =
                  (((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).1 : ℕ) : ℝ) * δ +
                   ((∑ u ∈ Une, (cosetEntry20 seq nOdd 3 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
                simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
              rw [hsum_id]
              have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
              exact div_le_div_of_nonneg_right (by nlinarith only [h1R, h2R, hδ_nn]) (le_of_lt hS)
            have htot_eq : sumTail333_20 tbl seq 1 (37 * 32768) (125 * 32768) =
                (37 * 32768 + (sumTail333_20 tbl seq 1 0 0).1, 125 * 32768 + (sumTail333_20 tbl seq 1 0 0).2) :=
              sumTail333_20_add tbl seq 1 (37 * 32768) (125 * 32768)
            change lfPasses20 (sumTail333_20 tbl seq 1 (37 * 32768) (125 * 32768)).1
              (sumTail333_20 tbl seq 1 (37 * 32768) (125 * 32768)).2 d_num d_den = true at hchk
            have hpass := lfPasses20_sound hden hδ_ge hchk
            rw [htot_eq] at hpass; dsimp only at hpass
            have hsplit_e3 :
                (((37 * 32768 : ℕ) : ℝ) * δ + ((125 * 32768 : ℕ) : ℝ)) / (dpScale20 : ℝ) +
                (((sumTail333_20 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333_20 tbl seq 1 0 0).2 : ℝ)) / (dpScale20 : ℝ) =
                (((37 * 32768 + (sumTail333_20 tbl seq 1 0 0).1 : ℕ) : ℝ) * δ +
                 ((125 * 32768 + (sumTail333_20 tbl seq 1 0 0).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by push_cast; ring
            have hid : (((37 * 32768 : ℕ) : ℝ) * δ + ((125 * 32768 : ℕ) : ℝ)) / (dpScale20 : ℝ) =
                (37 / 64 : ℝ) * δ + 125 / 64 := by norm_num [dpScale20]; ring
            have hOrem_le := Finset.sum_le_sum hcoset_all
            rw [Finset.sum_add_distrib, hswap] at hOrem_le
            have hE_ge_split : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) -
                ∑ x ∈ E \ E3, wfn (l1Weight x) ≤
                ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
              have h1 : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
                  ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) +
                  ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
                rw [hEwt_split j (Finset.mem_filter.mp hj).2.1]; push_cast; ring
              have h2 : ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
                  ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG_cancel j hj).1 (Nat.cast_nonneg _)
              linarith only [h1, h2, hErem_lb]
            change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
            linarith only [hO_split, hE_split, hOrem_part, hOrem_le, hE_ge_split, hV3_net, hcoset_tail, hsplit_e3, hid, hpass]
      · rw [hble11] at hchk; cases hchk
  · rw [hn6] at hchk; cases hchk

private lemma wScaled30_eq {s : ℕ} (hs30 : s ≤ 30) (δ : ℝ) :
    ((wScaledA30 s : ℝ) * δ + (wScaledB30 s : ℝ)) / (dpScale30 : ℝ) =
      2 * ((δ + (s : ℝ)) / (2 : ℝ) ^ s) := by
  have hble : Nat.ble s 30 = true := (ble_iff s 30).mpr hs30
  have hA : wScaledA30 s = 2 ^ (30 - s) := by unfold wScaledA30; simp [hble]
  have hB : wScaledB30 s = s * 2 ^ (30 - s) := by unfold wScaledB30; rw [hA]
  rw [hA, hB]
  have h2pow : (2 : ℝ) ^ (30 - s) * (2 : ℝ) ^ s = 2 * (dpScale30 : ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel hs30]; norm_num [dpScale30]
  have hpos1 : (0 : ℝ) < (dpScale30 : ℝ) := by norm_num [dpScale30]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [div_eq_iff hpos1.ne']
  push_cast
  have h1 : (2 : ℝ) * ((δ + (s : ℝ)) / (2 : ℝ) ^ s) * (dpScale30 : ℝ) =
      (δ + (s : ℝ)) * (2 * (dpScale30 : ℝ)) / (2 : ℝ) ^ s := by ring
  rw [h1, ← h2pow]
  field_simp [hpos2.ne']

private lemma lfPasses30_sound {a b d_num d_den : ℕ} {δ : ℝ}
    (hden : 0 < d_den) (hδ : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : lfPasses30 a b d_num d_den = true) :
    ((a : ℝ) * δ + (b : ℝ)) / (dpScale30 : ℝ) ≤ δ := by
  unfold lfPasses30 at hchk
  rw [Bool.and_eq_true, ble_iff, ble_iff] at hchk
  have h1 : (a : ℝ) ≤ (dpScale30 : ℝ) := by exact_mod_cast hchk.1
  have h2 : (a : ℝ) * (d_num : ℝ) + (b : ℝ) * (d_den : ℝ) ≤ (dpScale30 : ℝ) * (d_num : ℝ) := by
    exact_mod_cast hchk.2
  have hdenR : (0 : ℝ) < (d_den : ℝ) := Nat.cast_pos.mpr hden
  have hδ' : (d_num : ℝ) ≤ δ * (d_den : ℝ) := (div_le_iff₀ hdenR).mp hδ
  have hmul : ((dpScale30 : ℝ) - (a : ℝ)) * (d_num : ℝ) ≤ ((dpScale30 : ℝ) - (a : ℝ)) * (δ * (d_den : ℝ)) :=
    mul_le_mul_of_nonneg_left hδ' (by linarith)
  have hlin : ((a : ℝ) * δ + (b : ℝ)) * (d_den : ℝ) ≤ (dpScale30 : ℝ) * δ * (d_den : ℝ) := by linarith
  have hlin' : (a : ℝ) * δ + (b : ℝ) ≤ (dpScale30 : ℝ) * δ := le_of_mul_le_mul_right hlin hdenR
  rw [div_le_iff₀ (by norm_num [dpScale30] : (0 : ℝ) < (dpScale30 : ℝ))]
  linarith

private lemma lf2Scale30_sound {a b d_num d_den : ℕ} {δ : ℝ}
    (hden : 0 < d_den) (hδ : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (h1 : a ≤ 2 * dpScale30) (h2 : a * d_num + b * d_den ≤ 2 * dpScale30 * d_num) :
    ((a : ℝ) * δ + (b : ℝ)) / (dpScale30 : ℝ) ≤ 2 * δ := by
  have h1R : (a : ℝ) ≤ 2 * (dpScale30 : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) * (d_num : ℝ) + (b : ℝ) * (d_den : ℝ) ≤ 2 * (dpScale30 : ℝ) * (d_num : ℝ) := by
    exact_mod_cast h2
  have hdenR : (0 : ℝ) < (d_den : ℝ) := Nat.cast_pos.mpr hden
  have hδ' : (d_num : ℝ) ≤ δ * (d_den : ℝ) := (div_le_iff₀ hdenR).mp hδ
  have hmul : (2 * (dpScale30 : ℝ) - (a : ℝ)) * (d_num : ℝ) ≤
      (2 * (dpScale30 : ℝ) - (a : ℝ)) * (δ * (d_den : ℝ)) :=
    mul_le_mul_of_nonneg_left hδ' (by linarith)
  have hlin : ((a : ℝ) * δ + (b : ℝ)) * (d_den : ℝ) ≤ 2 * (dpScale30 : ℝ) * δ * (d_den : ℝ) := by linarith
  have hlin' : (a : ℝ) * δ + (b : ℝ) ≤ 2 * (dpScale30 : ℝ) * δ := le_of_mul_le_mul_right hlin hdenR
  rw [div_le_iff₀ (by norm_num [dpScale30] : (0 : ℝ) < (dpScale30 : ℝ))]
  linarith

private lemma wfn_anti_ge_one {δ : ℝ} (hδ : 0 ≤ δ) {w1 w2 : ℕ} (hw1 : 1 ≤ w1) (hle : w1 ≤ w2) :
    (δ + (w2 : ℝ)) / (2 : ℝ) ^ w2 ≤ (δ + (w1 : ℝ)) / (2 : ℝ) ^ w1 := by
  induction w2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hw1 hk)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [pow_succ, div_le_div_iff₀ (by positivity) hpow]
    push_cast; nlinarith

open Classical in
/-- Shared support-deduplication split relative to a subspace `V3` and a negation-invariant
spent subset `E3_spent ⊆ E ∩ V3`: if `rep` chooses representatives inside `O3` whenever available
and `∑_{x ∈ K} wR(x) ≤ 2δ`, then every `e ∈ E \ E3_spent` cancels its entire fiber in `O \ O3`,
leaving only `K \ O3` plus shifts of `supp(O \ O3)` by positive pairs in `E3_spent`. -/
private lemma support_dedup_split_V3 {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (V3 : Submodule ℚ (Fin n → ℚ))
    (E3_spent : Finset (Fin n → ℤ))
    (hE3_sub_E : E3_spent ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)))
    (hE3_in_V3 : ∀ e ∈ E3_spent, vecQ e ∈ V3)
    (hE3_neg : ∀ e ∈ E3_spent, -e ∈ E3_spent) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    let O3 := O.filter (fun z => vecQ z ∈ V3)
    let Orem := O \ O3
    let Erem := E \ E3_spent
    let wR : ℕ → ℝ := fun w => (δ + (w : ℝ)) / (2 : ℝ) ^ w
    ∃ (K K3 Krem : Finset (Fin n → ℤ)) (E3pos : Finset (Fin n → ℤ)),
      K = K3 ∪ Krem ∧ Disjoint K3 Krem ∧ K3 ⊆ O3 ∧ Krem ⊆ Orem ∧
      (∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → y = x ∨ y = -x) ∧
      (∀ S ∈ Krem.image supp, S ∉ O3.image supp) ∧
      (∀ S ∈ O3.image supp, ∃ x ∈ K3, supp x = S) ∧
      (∀ g : ℕ → ℝ, ∑ x ∈ Krem, g (l1Weight x) = ∑ S ∈ Krem.image supp, 2 * g S.card) ∧
      (∀ j, 2 * (E3pos.filter fun e => l1Weight e = j).card = (E3_spent.filter fun e => l1Weight e = j).card) ∧
      (E3pos ⊆ E3_spent) ∧
      ((∑ x ∈ K, wR (l1Weight x) ≤ 2 * δ) →
        (∑ x ∈ Orem, wR (l1Weight x)) - (∑ e ∈ Erem, wR (l1Weight e)) ≤
          (∑ x ∈ Krem, wR (l1Weight x)) +
          ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n),
            2 * wR (l1Weight e + S.card)) := by
  classical
  intro O E O3 Orem Erem wR
  have hwR_nn : ∀ w, 0 ≤ wR w := fun w => by dsimp only [wR]; positivity
  have hO3_sub : O3 ⊆ O := Finset.filter_subset _ _
  have hneg_rel : ∀ {z : Fin n → ℤ}, z ∈ ternaryRels v → -z ∈ ternaryRels v := fun {z} hz => by
    refine mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩
    · rcases (mem_ternaryRels.mp hz).1 i with h | h | h <;> simp [h]
    · have ho := (mem_ternaryRels.mp hz).2
      have hsum : ∑ i : Fin n, (-z) i * (v i : ℤ) = -(∑ i : Fin n, z i * (v i : ℤ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, ho, neg_zero]
  have hwt_neg : ∀ z : Fin n → ℤ, l1Weight (-z) = l1Weight z := fun z => by
    unfold l1Weight; simp [Int.natAbs_neg]
  have hsupp_neg : ∀ z : Fin n → ℤ, supp (-z) = supp z := fun z => by ext i; simp [supp]
  have hvecQ_neg : ∀ z : Fin n → ℤ, vecQ (-z) = -vecQ z := fun z => by
    funext i; simp [vecQ]
  have hO_neg : ∀ x ∈ O, -x ∈ O := fun x hx =>
    Finset.mem_filter.mpr ⟨hneg_rel (Finset.mem_filter.mp hx).1, hwt_neg x ▸ (Finset.mem_filter.mp hx).2⟩
  have hO3_neg : ∀ x ∈ O3, -x ∈ O3 := fun x hx =>
    Finset.mem_filter.mpr ⟨hO_neg x (Finset.mem_filter.mp hx).1, by
      rw [hvecQ_neg]; exact V3.neg_mem (Finset.mem_filter.mp hx).2⟩
  have hE_neg : ∀ e ∈ E, -e ∈ E := fun e he => by
    obtain ⟨hr, hne, hev⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hneg_rel hr, neg_ne_zero.mpr hne, hwt_neg e ▸ hev⟩
  let supps : Finset (Finset (Fin n)) := O.image supp
  let supps3 : Finset (Finset (Fin n)) := O3.image supp
  have hrep3_ex : ∀ S ∈ supps3, ∃ x ∈ O3, supp x = S := fun S hS => Finset.mem_image.mp hS
  have hrep_ex : ∀ S ∈ supps, ∃ x ∈ O, supp x = S := fun S hS => Finset.mem_image.mp hS
  let rep : Finset (Fin n) → (Fin n → ℤ) := fun S =>
    if h3 : S ∈ supps3 then (hrep3_ex S h3).choose
    else if hS : S ∈ supps then (hrep_ex S hS).choose
    else 0
  have hrep_spec3 : ∀ {S}, S ∈ supps3 → rep S ∈ O3 ∧ supp (rep S) = S := fun {S} h3 => by
    simp only [rep, h3, ↓reduceDIte]; exact (hrep3_ex S h3).choose_spec
  have hrep_spec : ∀ {S}, S ∈ supps → rep S ∈ O ∧ supp (rep S) = S := fun {S} hS => by
    by_cases h3 : S ∈ supps3
    · obtain ⟨h1, h2⟩ := hrep_spec3 h3; exact ⟨hO3_sub h1, h2⟩
    · simp only [rep, h3, hS, ↓reduceDIte]; exact (hrep_ex S hS).choose_spec
  have hrep_not3 : ∀ {S}, S ∈ supps → S ∉ supps3 → rep S ∈ Orem := fun {S} hS hn3 => by
    obtain ⟨hO, hsupp⟩ := hrep_spec hS
    refine Finset.mem_sdiff.mpr ⟨hO, fun h3 => hn3 (Finset.mem_image.mpr ⟨rep S, h3, hsupp⟩)⟩
  let K : Finset (Fin n → ℤ) := O.filter fun x => x = rep (supp x) ∨ x = -rep (supp x)
  let K3 : Finset (Fin n → ℤ) := K.filter fun x => x ∈ O3
  let Krem : Finset (Fin n → ℤ) := K \ K3
  have hK_sub : K ⊆ O := Finset.filter_subset _ _
  have hK3_sub_K : K3 ⊆ K := Finset.filter_subset _ _
  have hK3_sub_O3 : K3 ⊆ O3 := fun x hx => (Finset.mem_filter.mp hx).2
  have hKrem_sub_Orem : Krem ⊆ Orem := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hK_sub (Finset.mem_sdiff.mp hx).1, fun hx3 =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx3⟩)⟩
  have hK_eq_union : K = K3 ∪ Krem := (Finset.union_sdiff_of_subset hK3_sub_K).symm
  have hK_disj : Disjoint K3 Krem := disjoint_sdiff_self_right
  have hternary_suppVec_scalar : ∀ a b : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
      ((a : ZMod 2) = (b : ZMod 2) ↔ (a ≠ 0 ↔ b ≠ 0)) := by
    intro a b ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  have hsupp_iff_suppVec : ∀ {x y : Fin n → ℤ},
      (∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) → (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) →
      (suppVec x = suppVec y ↔ supp x = supp y) := fun {x y} hx hy => by
    constructor
    · intro h; ext i; have hi : ((x i : ℤ) : ZMod 2) = ((y i : ℤ) : ZMod 2) := congrFun h i
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hternary_suppVec_scalar (x i) (y i) (hx i) (hy i)).mp hi
    · intro h; funext i; have hi : i ∈ supp x ↔ i ∈ supp y := by rw [h]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (hternary_suppVec_scalar (x i) (y i) (hx i) (hy i)).mpr hi
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → y = x ∨ y = -x := by
    intro x hx y hy hsv
    have hs : supp x = supp y := (hsupp_iff_suppVec (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1
      (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1).mp hsv
    have hrx := (Finset.mem_filter.mp hx).2; have hry := (Finset.mem_filter.mp hy).2
    rw [← hs] at hry
    rcases hrx with h1 | h1 <;> rcases hry with h2 | h2
    · exact Or.inl (h2.trans h1.symm)
    · exact Or.inr (h2.trans (congrArg Neg.neg h1).symm)
    · exact Or.inr (by rw [h2, ← neg_neg (rep (supp x)), ← h1])
    · exact Or.inl (h2.trans h1.symm)
  have hKrem_supp_not3 : ∀ S ∈ Krem.image supp, S ∉ supps3 := by
    intro S hS h3
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    have hxK := (Finset.mem_sdiff.mp hx).1
    have hx_not3 : x ∉ O3 := (Finset.mem_sdiff.mp (hKrem_sub_Orem hx)).2
    have hrx := (Finset.mem_filter.mp hxK).2
    obtain ⟨hro3, _⟩ := hrep_spec3 h3
    rcases hrx with h1 | h1
    · rw [h1] at hx_not3; exact hx_not3 hro3
    · rw [h1] at hx_not3; exact hx_not3 (hO3_neg _ hro3)
  have hK3_covers : ∀ S ∈ supps3, ∃ x ∈ K3, supp x = S := by
    intro S hS
    obtain ⟨hro3, hrs⟩ := hrep_spec3 hS
    refine ⟨rep S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hO3_sub hro3, Or.inl (congrArg rep hrs).symm⟩, hro3⟩, hrs⟩
  have hKrem_sum_double : ∀ g : ℕ → ℝ, ∑ x ∈ Krem, g (l1Weight x) = ∑ S ∈ Krem.image supp, 2 * g S.card := by
    intro g
    have hpart : Krem = (Krem.image supp).biUnion fun S => Krem.filter fun x => supp x = S := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx => ⟨supp x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint (Krem.image supp : Set (Finset (Fin n))) fun S => Krem.filter fun x => supp x = S := by
      intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hn3 := hKrem_supp_not3 S hS
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hS
    have hSs : supp x0 ∈ supps := Finset.mem_image.mpr ⟨x0, hK_sub (Finset.mem_sdiff.mp hx0).1, rfl⟩
    obtain ⟨hro, hrs⟩ := hrep_spec hSs
    have hr_rem : rep (supp x0) ∈ Orem := hrep_not3 hSs hn3
    have hr_ne0 : rep (supp x0) ≠ 0 := fun h0 => by
      have ho := (Finset.mem_filter.mp hro).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hr_neg : rep (supp x0) ≠ -rep (supp x0) := fun h => hr_ne0 (funext fun i => by
      have hi := congrFun h i; simp only [Pi.neg_apply] at hi; rw [Pi.zero_apply]; omega)
    have hfib : Krem.filter (fun x => supp x = supp x0) = {rep (supp x0), -rep (supp x0)} := by
      ext x; simp only [Krem, K3, K, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hxr⟩, _⟩, hxs⟩
        rcases hxr with h1 | h1 <;> [left; right] <;> rw [h1, hxs]
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨hro, Or.inl (congrArg rep hrs).symm⟩, fun h => (Finset.mem_sdiff.mp hr_rem).2 h.2⟩, hrs⟩
        · have hnO : -rep (supp x0) ∈ O := hO_neg _ hro
          have hnO3 : -rep (supp x0) ∉ O3 := fun h => (Finset.mem_sdiff.mp hr_rem).2 (by simpa using hO3_neg _ h)
          exact ⟨⟨⟨hnO, Or.inr (by rw [hsupp_neg, hrs])⟩, fun h => hnO3 h.2⟩, by rw [hsupp_neg, hrs]⟩
    rw [hfib, Finset.sum_pair hr_neg]
    have hwt1 : l1Weight (rep (supp x0)) = (supp x0).card := by
      conv_rhs => rw [← hrs]
      exact (supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hro).1).1)).symm
    rw [hwt_neg, hwt1]; ring
  let isPos : (Fin n → ℤ) → Prop := fun z => ∃ i0 : Fin n, (∀ t < i0, z t = 0) ∧ 0 < z i0
  let Epos : Finset (Fin n → ℤ) := E.filter isPos
  let E3pos : Finset (Fin n → ℤ) := E3_spent.filter isPos
  let EremPos : Finset (Fin n → ℤ) := Erem.filter isPos
  have hE_split : ∀ e ∈ E, (e ∈ Epos ∧ -e ∉ Epos) ∨ (-e ∈ Epos ∧ e ∉ Epos) := by
    intro e he
    have hne : e ≠ 0 := (Finset.mem_filter.mp he).2.1
    have hex : ∃ i, e i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    let S := Finset.univ.filter fun i : Fin n => e i ≠ 0
    have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := S.min' hSne
    have hi0 : e i0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt0 : ∀ t < i0, e t = 0 := fun t ht => by
      by_contra hnt; exact not_le_of_gt ht (Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnt⟩))
    have hneg_not : ∀ z : Fin n → ℤ, isPos z → ¬ isPos (-z) := by
      rintro z ⟨j1, hj1, hp1⟩ ⟨j2, hj2, hp2⟩
      rcases lt_trichotomy j1 j2 with h | rfl | h
      · have := hj2 j1 h; simp only [Pi.neg_apply] at this; linarith
      · simp only [Pi.neg_apply] at hp2; linarith
      · have := hj1 j2 h; simp only [Pi.neg_apply] at hp2; linarith
    rcases lt_trichotomy (e i0) 0 with hneg | h0 | hpos
    · right
      have hpe : isPos (-e) := ⟨i0, fun t ht => by simp [hlt0 t ht], by simp; omega⟩
      exact ⟨Finset.mem_filter.mpr ⟨hE_neg e he, hpe⟩, fun hm => hneg_not (-e) hpe (by rw [neg_neg]; exact (Finset.mem_filter.mp hm).2)⟩
    · exact absurd h0 hi0
    · left
      have hpe : isPos e := ⟨i0, hlt0, hpos⟩
      exact ⟨Finset.mem_filter.mpr ⟨he, hpe⟩, fun hm => hneg_not e hpe (Finset.mem_filter.mp hm).2⟩
  have hE3pos_card : ∀ j, 2 * (E3pos.filter fun e => l1Weight e = j).card =
      (E3_spent.filter fun e => l1Weight e = j).card := by
    intro j
    let A := E3pos.filter fun e => l1Weight e = j
    let B := A.image (- ·)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      have he3 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      rcases hE_split e (hE3_sub_E he3) with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn (Finset.mem_filter.mpr ⟨hE3_sub_E (hE3_neg e he3), (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2⟩)
      · exact hn (Finset.mem_filter.mpr ⟨hE3_sub_E he3, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
    have hunion : E3_spent.filter (fun e => l1Weight e = j) = A ∪ B := by
      ext z; simp only [A, B, E3pos, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hz3, hzj⟩
        rcases hE_split z (hE3_sub_E hz3) with ⟨hp, _⟩ | ⟨hn, _⟩
        · exact Or.inl ⟨⟨hz3, (Finset.mem_filter.mp hp).2⟩, hzj⟩
        · exact Or.inr ⟨-z, ⟨⟨hE3_neg z hz3, (Finset.mem_filter.mp hn).2⟩, by rw [hwt_neg, hzj]⟩, by simp⟩
      · rintro (⟨⟨hz3, _⟩, hzj⟩ | ⟨e, ⟨⟨he3, _⟩, hej⟩, rfl⟩)
        · exact ⟨hz3, hzj⟩
        · exact ⟨hE3_neg e he3, by rw [hwt_neg, hej]⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective]
    change 2 * A.card = A.card + A.card; omega
  refine ⟨K, K3, Krem, E3pos, hK_eq_union, hK_disj, hK3_sub_O3, hKrem_sub_Orem,
    hK_uniq, hKrem_supp_not3, hK3_covers, hKrem_sum_double, hE3pos_card, Finset.filter_subset _ _, fun hK_le => ?_⟩
  have hErem_sum : ∑ e ∈ Erem, wR (l1Weight e) = ∑ e ∈ EremPos, 2 * wR (l1Weight e) := by
    let Eneg := EremPos.image (- ·)
    have hErem_neg : ∀ e ∈ Erem, -e ∈ Erem := fun e he =>
      Finset.mem_sdiff.mpr ⟨hE_neg e (Finset.mem_sdiff.mp he).1,
        fun h => (Finset.mem_sdiff.mp he).2 (by simpa using hE3_neg (-e) h)⟩
    have hdisj : Disjoint EremPos Eneg := Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      have heE := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      rcases hE_split e heE with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn (Finset.mem_filter.mpr ⟨hE_neg e heE, (Finset.mem_filter.mp h1).2⟩)
      · exact hn (Finset.mem_filter.mpr ⟨heE, (Finset.mem_filter.mp he).2⟩)
    have heq : Erem = EremPos ∪ Eneg := by
      ext z; simp only [EremPos, Eneg, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hz
        rcases hE_split z (Finset.mem_sdiff.mp hz).1 with ⟨hp, _⟩ | ⟨hn, _⟩
        · exact Or.inl ⟨hz, (Finset.mem_filter.mp hp).2⟩
        · exact Or.inr ⟨-z, ⟨hErem_neg z hz, (Finset.mem_filter.mp hn).2⟩, by simp⟩
      · rintro (⟨hz, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
        · exact hz
        · exact hErem_neg e he
    rw [heq, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [hwt_neg]; ring
  let K_supps : Finset (Finset (Fin n)) := K.image supp
  have hK_supps_eq : K_supps = supps := by
    ext S; simp only [K_supps, supps, Finset.mem_image]; constructor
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
    have hdisj : Set.PairwiseDisjoint (K_supps : Set (Finset (Fin n))) fun S => K.filter fun x => supp x = S := by
      intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hro, hrs⟩ := hrep_spec (hK_supps_eq ▸ hS)
    have hr_ne0 : rep S ≠ 0 := fun h0 => by
      have ho := (Finset.mem_filter.mp hro).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hr_neg : rep S ≠ -rep S := fun h => hr_ne0 (funext fun i => by
      have hi := congrFun h i; simp only [Pi.neg_apply] at hi; rw [Pi.zero_apply]; omega)
    have hfib : K.filter (fun x => supp x = S) = {rep S, -rep S} := by
      ext x; simp only [K, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro ⟨⟨_, hx_r⟩, hxs⟩; rcases hx_r with h | h <;> [left; right] <;> rw [h, hxs]
      · rintro (rfl | rfl)
        · exact ⟨⟨hro, Or.inl (congrArg rep hrs).symm⟩, hrs⟩
        · exact ⟨⟨hO_neg _ hro, Or.inr (by rw [hsupp_neg, hrs])⟩, by rw [hsupp_neg, hrs]⟩
    rw [hfib, Finset.sum_pair hr_neg]
    have hwt1 : l1Weight (rep S) = S.card := by
      conv_rhs => rw [← hrs]
      exact (supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hro).1).1)).symm
    rw [hwt_neg, hwt1]; ring
  let Drop := Orem \ Krem
  have hOrem_split : ∑ x ∈ Orem, wR (l1Weight x) = (∑ x ∈ Krem, wR (l1Weight x)) + ∑ y ∈ Drop, wR (l1Weight y) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hKrem_sub_Orem]
  let matchSign : (Fin n → ℤ) → (Fin n → ℤ) → Prop := fun e x0 =>
    if h : (Finset.univ.filter fun i : Fin n => e i ≠ 0).Nonempty then
      e ((Finset.univ.filter fun i : Fin n => e i ≠ 0).min' h) = x0 ((Finset.univ.filter fun i : Fin n => e i ≠ 0).min' h)
    else True
  have hdrop_split : ∀ y ∈ Drop,
      ∃ (e : Fin n → ℤ) (S_odd : Finset (Fin n)) (b : Bool),
        e ∈ Epos ∧ S_odd ∈ K_supps ∧ l1Weight y = l1Weight e + S_odd.card ∧
        Disjoint (supp e) S_odd ∧ supp y = supp e ∪ S_odd ∧
        (e ∈ E3_spent → S_odd ∈ Orem.image supp) ∧
        let x0 := rep (supp y)
        let eSigned := if matchSign e x0 then e else -e
        y = if b then x0 - 2 • eSigned else 2 • eSigned - x0 := by
    intro y hy
    have hyOrem := (Finset.mem_sdiff.mp hy).1
    have hyNKrem := (Finset.mem_sdiff.mp hy).2
    have hyO := (Finset.mem_sdiff.mp hyOrem).1
    have hyNotO3 := (Finset.mem_sdiff.mp hyOrem).2
    have hyNotV3 : vecQ y ∉ V3 := fun h => hyNotO3 (Finset.mem_filter.mpr ⟨hyO, h⟩)
    have hyNK : y ∉ K := fun hyK => hyNKrem (Finset.mem_sdiff.mpr ⟨hyK, fun h => hyNotO3 (Finset.mem_filter.mp h).2⟩)
    have hyS : supp y ∈ supps := Finset.mem_image.mpr ⟨y, hyO, rfl⟩
    obtain ⟨hx0O, hx0_supp⟩ := hrep_spec hyS
    set x0 := rep (supp y)
    have hne1 : x0 ≠ y := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inl h.symm⟩)
    have hne2 : x0 ≠ -y := fun h => hyNK (Finset.mem_filter.mpr ⟨hyO, Or.inr (neg_eq_iff_eq_neg.mp h.symm)⟩)
    obtain ⟨he1_r, he2_r, he1_ne, he2_ne, hwt_sum, hdisj12, hsupp_u, hx_eq, hy_eq⟩ :=
      ternaryRel_mod2_split_rc (Finset.mem_filter.mp hx0O).1 (Finset.mem_filter.mp hyO).1 hx0_supp hne1 hne2
    have hwt_y_odd : Odd (l1Weight y) := (Finset.mem_filter.mp hyO).2
    have hwt_x0_eq_y : l1Weight x0 = l1Weight y := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1),
          hx0_supp, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1)]
    rw [hwt_x0_eq_y] at hwt_sum
    have hpar_cases : (Even (l1Weight (fun i => (x0 i - y i) / 2)) ∧ Odd (l1Weight (fun i => (x0 i + y i) / 2))) ∨
        (Even (l1Weight (fun i => (x0 i + y i) / 2)) ∧ Odd (l1Weight (fun i => (x0 i - y i) / 2))) := by
      rcases Nat.even_or_odd (l1Weight fun i => (x0 i - y i) / 2) with h1 | h1 <;>
        rcases Nat.even_or_odd (l1Weight fun i => (x0 i + y i) / 2) with h2 | h2
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hwt_y_odd; omega
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨k, hk⟩ := hwt_y_odd; omega
    let mkTuple : ∀ (e0 o0 : Fin n → ℤ), e0 ∈ E → o0 ∈ O →
        l1Weight e0 + l1Weight o0 = l1Weight y → Disjoint (supp e0) (supp o0) → supp e0 ∪ supp o0 = supp y →
        (∀ i ∈ supp e0, e0 i = x0 i) →
        ((∀ i, x0 i = e0 i + o0 i) ∧ ((∀ i, y i = x0 i - 2 * e0 i) ∨ (∀ i, y i = 2 * e0 i - x0 i))) →
        ∃ (e : Fin n → ℤ) (S_odd : Finset (Fin n)) (b : Bool),
          e ∈ Epos ∧ S_odd ∈ K_supps ∧ l1Weight y = l1Weight e + S_odd.card ∧
          Disjoint (supp e) S_odd ∧ supp y = supp e ∪ S_odd ∧
          (e ∈ E3_spent → S_odd ∈ Orem.image supp) ∧
          y = if b then x0 - 2 • (if matchSign e x0 then e else -e) else 2 • (if matchSign e x0 then e else -e) - x0 :=
      fun e0 o0 he0E ho0O hsum_eo hdisj_eo hsupp_eo he_sgn ⟨hx_sum, hy_form⟩ => by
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
        supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp ho0O).1).1)
      have ho0_rem_of_e3 : eStar ∈ E3_spent → supp o0 ∈ Orem.image supp := by
        intro he3
        have he0_V3 : vecQ e0 ∈ V3 := by
          have h1 := hE3_in_V3 eStar he3
          dsimp only [eStar] at h1; split_ifs at h1
          · exact h1
          · rw [hvecQ_neg] at h1; simpa using V3.neg_mem h1
        have hx0_notV3 : vecQ x0 ∉ V3 := by
          intro hx0V
          have h2e : vecQ (2 • e0) ∈ V3 := by
            have : vecQ (2 • e0) = (2 : ℚ) • vecQ e0 := by funext i; simp [vecQ]
            rw [this]; exact V3.smul_mem 2 he0_V3
          rcases hy_form with hyf | hyf
          · have hyV : vecQ y = vecQ x0 - vecQ (2 • e0) := by funext i; simp [vecQ, hyf i]
            exact hyNotV3 (hyV ▸ V3.sub_mem hx0V h2e)
          · have hyV : vecQ y = vecQ (2 • e0) - vecQ x0 := by funext i; simp [vecQ, hyf i]
            exact hyNotV3 (hyV ▸ V3.sub_mem h2e hx0V)
        have ho0_notV3 : vecQ o0 ∉ V3 := by
          intro ho0V
          have hx0V : vecQ x0 = vecQ e0 + vecQ o0 := by funext i; simp [vecQ, hx_sum i]
          exact hx0_notV3 (hx0V ▸ V3.add_mem he0_V3 ho0V)
        exact Finset.mem_image.mpr ⟨o0, Finset.mem_sdiff.mpr ⟨ho0O, fun h => ho0_notV3 (Finset.mem_filter.mp h).2⟩, rfl⟩
      let b : Bool := decide (y = x0 - 2 • e0)
      refine ⟨eStar, supp o0, b, heStar_pos, ho0_supp, by omega, hsupp_eStar ▸ hdisj_eo,
        by rw [hsupp_eStar, hsupp_eo], ho0_rem_of_e3, ?_⟩
      have hne_e : (Finset.univ.filter fun i : Fin n => eStar i ≠ 0).Nonempty := by
        obtain ⟨i, _, hp⟩ := (Finset.mem_filter.mp heStar_pos).2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      let i0 := (Finset.univ.filter fun i : Fin n => eStar i ≠ 0).min' hne_e
      have hi0_supp : i0 ∈ supp eStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.min'_mem _ hne_e)).2⟩
      have hi0_e0 : i0 ∈ supp e0 := hsupp_eStar ▸ hi0_supp
      have hx0_eq_e0 : e0 i0 = x0 i0 := he_sgn i0 hi0_e0
      have he0_ne0 : e0 i0 ≠ 0 := (Finset.mem_filter.mp hi0_e0).2
      have hms_iff : matchSign eStar x0 ↔ eStar i0 = x0 i0 := by dsimp only [matchSign]; simp only [hne_e, ↓reduceDIte]; rfl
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
    have hs_eq : ∀ i : Fin n, x0 i ≠ 0 ↔ y i ≠ 0 := fun i => by
      simpa [supp] using congrArg (i ∈ ·) hx0_supp
    rcases hpar_cases with ⟨he_ev, ho_od⟩ | ⟨he_ev, ho_od⟩
    · exact mkTuple _ _ (Finset.mem_filter.mpr ⟨he1_r, he1_ne, he_ev⟩) (Finset.mem_filter.mpr ⟨he2_r, ho_od⟩)
        hwt_sum hdisj12 (by rw [hsupp_u, hx0_supp])
        (fun i hi => by
          have hi0 : (x0 i - y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi).2; have hsi := hs_eq i
          rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
            rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
            (rw [hx, hy'] at hsi hi0 ⊢; first | exact absurd hsi (by decide) | exact absurd hi0 (by decide) | rfl))
        ⟨fun i => by have h1 := hx_eq i; linarith, Or.inl fun i => by have h1 := hx_eq i; have h2 := hy_eq i; linarith⟩
    · exact mkTuple _ _ (Finset.mem_filter.mpr ⟨he2_r, he2_ne, he_ev⟩) (Finset.mem_filter.mpr ⟨he1_r, ho_od⟩)
        (by omega) hdisj12.symm (by rw [Finset.union_comm, hsupp_u, hx0_supp])
        (fun i hi => by
          have hi0 : (x0 i + y i) / 2 ≠ 0 := (Finset.mem_filter.mp hi).2; have hsi := hs_eq i
          rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hx0O).1).1 i with hx | hx | hx <;>
            rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1 i with hy' | hy' | hy' <;>
            (rw [hx, hy'] at hsi hi0 ⊢; first | exact absurd hsi (by decide) | exact absurd hi0 (by decide) | rfl))
        ⟨fun i => by have h1 := hx_eq i; linarith, Or.inr fun i => by have h1 := hx_eq i; have h2 := hy_eq i; linarith⟩
  choose eOf sOf bOf heOf_mem hsOf_mem hwtOf _ hsuppOf hremOf hrecOf using hdrop_split
  let fDrop : {y // y ∈ Drop} → (Fin n → ℤ) × Finset (Fin n) × Bool := fun y =>
    (eOf y.1 y.2, sOf y.1 y.2, bOf y.1 y.2)
  have hfDrop_inj : Function.Injective fDrop := by
    intro y1 y2 heq
    have he12 : eOf y1.1 y1.2 = eOf y2.1 y2.2 := congrArg Prod.fst heq
    have hs12 : sOf y1.1 y1.2 = sOf y2.1 y2.2 := congrArg (fun p => p.2.1) heq
    have hb12 : bOf y1.1 y1.2 = bOf y2.1 y2.2 := congrArg (fun p => p.2.2) heq
    have hsupp12 : supp y1.1 = supp y2.1 := by rw [hsuppOf y1.1 y1.2, hsuppOf y2.1 y2.2, he12, hs12]
    apply Subtype.ext; rw [hrecOf y1.1 y1.2, hrecOf y2.1 y2.2, he12, hb12, hsupp12]
  let Dfree := Drop.attach.filter fun y => eOf y.1 y.2 ∉ E3_spent
  let Dspent := Drop.attach.filter fun y => eOf y.1 y.2 ∈ E3_spent
  have hDrop_part : ∑ y ∈ Drop, wR (l1Weight y) =
      (∑ y ∈ Dfree, wR (l1Weight y.1)) + ∑ y ∈ Dspent, wR (l1Weight y.1) := by
    rw [← Finset.sum_attach Drop (fun y => wR (l1Weight y))]
    have hdisj : Disjoint Dfree Dspent := Finset.disjoint_left.mpr fun y h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Dfree ∪ Dspent = Drop.attach := by
      ext y; simp [Dfree, Dspent]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hDfree_le : ∑ y ∈ Dfree, wR (l1Weight y.1) ≤ ∑ e ∈ Erem, wR (l1Weight e) := by
    have hmem : ∀ y ∈ Dfree, fDrop y ∈ EremPos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)) := fun y hy => by
      have he := heOf_mem y.1 y.2
      have hne3 := (Finset.mem_filter.mp hy).2
      simp only [fDrop, EremPos, Erem, Finset.mem_product, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨⟨⟨(Finset.mem_filter.mp he).1, hne3⟩, (Finset.mem_filter.mp he).2⟩, hsOf_mem y.1 y.2, by cases bOf y.1 y.2 <;> simp⟩
    have h1 : ∑ y ∈ Dfree, wR (l1Weight y.1) ≤
        ∑ p ∈ EremPos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)), wR (l1Weight p.1 + p.2.1.card) := by
      have hrew : ∑ y ∈ Dfree, wR (l1Weight y.1) =
          ∑ y ∈ Dfree, wR (l1Weight (fDrop y).1 + (fDrop y).2.1.card) :=
        Finset.sum_congr rfl fun y _ => by rw [hwtOf y.1 y.2]
      rw [hrew, ← Finset.sum_image (f := fun p => wR (l1Weight p.1 + p.2.1.card)) (g := fDrop) (s := Dfree)
        (fun y1 _ y2 _ h => hfDrop_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmem) (fun _ _ _ => hwR_nn _)
    have hprod_sum : ∑ p ∈ EremPos ×ˢ (K_supps ×ˢ ({false, true} : Finset Bool)), wR (l1Weight p.1 + p.2.1.card) =
        ∑ e ∈ EremPos, (1 / (2 : ℝ) ^ l1Weight e) *
          (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_pair (by decide : false ≠ true)]; dsimp only [wR]; push_cast; rw [pow_add]; ring
    have hinner : ∀ e ∈ EremPos,
        ∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card ≤ 2 * (δ + (l1Weight e : ℝ)) := by
      intro e _
      have hK_rew : (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) =
          ∑ x ∈ K, (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        rw [hK_sum_double (fun w => (δ + (l1Weight e : ℝ) + (w : ℝ)) / (2 : ℝ) ^ w)]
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
            (δ + (l1Weight x : ℝ)) * (δ + (l1Weight e : ℝ) + 3) := by nlinarith only [hδ0, hwe, hx3]
        nlinarith only [hnum, hden1]
      have hsum_ratio : ∑ x ∈ K, (δ + (l1Weight e : ℝ) + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤
          ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * ∑ x ∈ K, wR (l1Weight x) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      have hscale : ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * ∑ x ∈ K, wR (l1Weight x) ≤
          ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * (2 * δ) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
      have hquad : ((δ + (l1Weight e : ℝ) + 3) / (δ + 3)) * (2 * δ) ≤ 2 * (δ + (l1Weight e : ℝ)) := by
        have hden : (0 : ℝ) < δ + 3 := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have hwe : (0 : ℝ) ≤ (l1Weight e : ℝ) := Nat.cast_nonneg _
        nlinarith only [hδ0, hwe]
      linarith
    rw [hErem_sum]
    calc ∑ y ∈ Dfree, wR (l1Weight y.1)
        ≤ ∑ e ∈ EremPos, (1 / (2 : ℝ) ^ l1Weight e) *
            (∑ S ∈ K_supps, 2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) := by rw [← hprod_sum]; exact h1
      _ ≤ ∑ e ∈ EremPos, (1 / (2 : ℝ) ^ l1Weight e) * (2 * (δ + (l1Weight e : ℝ))) :=
            Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hinner e he) (by positivity)
      _ = ∑ e ∈ EremPos, 2 * wR (l1Weight e) := Finset.sum_congr rfl fun e _ => by dsimp only [wR]; ring
  have hDspent_le : ∑ y ∈ Dspent, wR (l1Weight y.1) ≤
      ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card) := by
    let Tgt := E3pos.biUnion fun e =>
      (((Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n)) ×ˢ ({false, true} : Finset Bool)).image
        (fun p => (e, p))
    have hmem : ∀ y ∈ Dspent, fDrop y ∈ Tgt := fun y hy => by
      have hePos := heOf_mem y.1 y.2
      have he3 := (Finset.mem_filter.mp hy).2
      have he3p : eOf y.1 y.2 ∈ E3pos := Finset.mem_filter.mpr ⟨he3, (Finset.mem_filter.mp hePos).2⟩
      have hsRem : sOf y.1 y.2 ∈ Orem.image supp := hremOf y.1 y.2 he3
      have hle_n : l1Weight (eOf y.1 y.2) + (sOf y.1 y.2).card ≤ n := by
        rw [← hwtOf y.1 y.2]
        have hyO := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).1
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hyO).1).1)]
        simpa using Finset.card_le_card (Finset.subset_univ (supp y.1))
      exact Finset.mem_biUnion.mpr ⟨eOf y.1 y.2, he3p, Finset.mem_image.mpr
        ⟨(sOf y.1 y.2, bOf y.1 y.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsRem, hle_n⟩,
          by cases bOf y.1 y.2 <;> simp⟩, rfl⟩⟩
    have h1 : ∑ y ∈ Dspent, wR (l1Weight y.1) ≤ ∑ p ∈ Tgt, wR (l1Weight p.1 + p.2.1.card) := by
      have hrew : ∑ y ∈ Dspent, wR (l1Weight y.1) = ∑ y ∈ Dspent, wR (l1Weight (fDrop y).1 + (fDrop y).2.1.card) :=
        Finset.sum_congr rfl fun y _ => by rw [hwtOf y.1 y.2]
      rw [hrew, ← Finset.sum_image (f := fun p => wR (l1Weight p.1 + p.2.1.card)) (g := fDrop) (s := Dspent)
        (fun y1 _ y2 _ h => hfDrop_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem) (fun _ _ _ => hwR_nn _)
    have hTgt_sum : ∑ p ∈ Tgt, wR (l1Weight p.1 + p.2.1.card) =
        ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card) := by
      dsimp only [Tgt]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_pair (by decide : false ≠ true)]; ring
      · intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [← hTgt_sum]; exact h1
  linarith

open Classical in
/-- Layering bound for any subset `Sset ⊆ Orem.image supp` relative to a greedy odd basis `h`
of rank `R ≥ 4`: bounds `∑_{S ∈ Sset, sh + |S| ≤ n} 2 * wR (sh + |S|)` using `cnt3` at layer `idx = 3`
and `2^(idx - 1)` at layers `idx ≥ 4`. -/
private lemma dedup_layer_sum_le {R n : ℕ} (hR4 : 4 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (sh : ℕ)
    (Sset : Finset (Finset (Fin n)))
    (hSset_sub : Sset ⊆ ((ternaryRels v).filter (fun z => Odd (l1Weight z)) \
      ((ternaryRels v).filter (fun z => Odd (l1Weight z))).filter
        (fun z => vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h ⟨a.1, by omega⟩)))).image supp)
    (cnt3 : ℕ)
    (hcnt3 : (Sset.filter fun S => (fun i => if i ∈ S then (1 : ZMod 2) else 0) ∈
        oddCosets (fun a : Fin 4 => h ⟨a.1, by omega⟩)).card ≤ cnt3) :
    let wR : ℕ → ℝ := fun w => (δ + (w : ℝ)) / (2 : ℝ) ^ w
    ∑ S ∈ Sset.filter (fun S => sh + S.card ≤ n), 2 * wR (sh + S.card) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        if sh + l1Weight (h a) ≤ n then
          ((if a.1 = 3 then cnt3 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (sh + l1Weight (h a)))
        else 0 := by
  classical
  intro wR
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h ⟨a.1, by omega⟩))
  let O3 := O.filter (fun z => vecQ z ∈ V3)
  let Orem := O \ O3
  let ind : Finset (Fin n) → (Fin n → ZMod 2) := fun S i => if i ∈ S then 1 else 0
  have hind_inj : Function.Injective ind := by
    intro S1 S2 heq; ext i
    have hi := congrFun heq i; simp only [ind] at hi
    by_cases h1 : i ∈ S1 <;> by_cases h2 : i ∈ S2 <;> simp_all
  have hind_supp : ∀ x ∈ O, ind (supp x) = suppVec x := fun x hx => by
    funext i; have hter := (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1 i
    simp only [ind, supp, suppVec, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hter with h1 | h1 | h1 <;> simp [h1]
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu; rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩; refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
  let Sfil := Sset.filter (fun S => sh + S.card ≤ n)
  let Slay : Fin R → Finset (Finset (Fin n)) := fun a =>
    if a.1 = 3 then Sfil.filter (fun S => ind S ∈ Lsub 4 (by omega))
    else Sfil.filter (fun S => ind S ∈ Lsub (a.1 + 1) (by omega) ∧ ind S ∉ Lsub a.1 (by omega))
  have hSfil_cover : Sfil = (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1)).biUnion Slay := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hS
      have hS_rem := hSset_sub (Finset.mem_filter.mp hS).1
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS_rem
      have hxO := (Finset.mem_sdiff.mp hx).1
      have hind_mem : ind (supp x) ∈ Lsub R le_rfl := by
        rw [hind_supp x hxO]
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hxO, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      by_cases h4 : ind (supp x) ∈ Lsub 4 (by omega)
      · refine ⟨⟨3, by omega⟩, le_rfl, ?_⟩; dsimp only [Slay]; simp [hS, h4]
      · have hex : ∃ k : ℕ, ∃ hk : k ≤ R, ind (supp x) ∈ Lsub k hk := ⟨R, le_rfl, hind_mem⟩
        set kmin := Nat.find hex
        obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
        have hkmin_gt4 : 4 < kmin := by
          by_contra hle; push Not at hle
          exact h4 (hLsub_mono kmin 4 hkmin_le (by omega) hle hu_in)
        have hnot_prev : ind (supp x) ∉ Lsub (kmin - 1) (by omega) := fun hp =>
          Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
        refine ⟨⟨kmin - 1, by omega⟩, by change 3 ≤ kmin - 1; omega, ?_⟩
        dsimp only [Slay]
        simp only [show kmin - 1 ≠ 3 by omega, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨hS, ?_, hnot_prev⟩
        rw [hLsub_eq (by omega) hkmin_le (by omega)]; exact hu_in
    · rintro ⟨a, _, hSa⟩; dsimp only [Slay] at hSa; split_ifs at hSa <;> exact (Finset.mem_filter.mp hSa).1
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1) : Set (Fin R)) Slay := by
    intro a ha b hb hab; change Disjoint (Slay a) (Slay b)
    have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
    have hb3 : 3 ≤ b.1 := (Finset.mem_filter.mp hb).2
    rw [Finset.disjoint_left]; intro S hSa hSb
    dsimp only [Slay] at hSa hSb
    by_cases ha_eq : a.1 = 3
    · have hb_ne : b.1 ≠ 3 := fun h => hab (Fin.ext (by omega))
      simp only [ha_eq, ↓reduceIte] at hSa; simp only [hb_ne, ↓reduceIte] at hSb
      exact (Finset.mem_filter.mp hSb).2.2 (hLsub_mono 4 b.1 (by omega) (by omega) (by omega) (Finset.mem_filter.mp hSa).2)
    · simp only [ha_eq, ↓reduceIte] at hSa
      by_cases hb_eq : b.1 = 3
      · simp only [hb_eq, ↓reduceIte] at hSb
        exact (Finset.mem_filter.mp hSa).2.2 (hLsub_mono 4 a.1 (by omega) (by omega) (by omega) (Finset.mem_filter.mp hSb).2)
      · simp only [hb_eq, ↓reduceIte] at hSb
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact (Finset.mem_filter.mp hSb).2.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) (Finset.mem_filter.mp hSa).2.1)
        · exact (Finset.mem_filter.mp hSa).2.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) (Finset.mem_filter.mp hSb).2.1)
  change ∑ S ∈ Sfil, 2 * wR (sh + S.card) ≤ _
  rw [hSfil_cover, Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
  have hwt_ge : ∀ S ∈ Slay a, l1Weight (h a) ≤ S.card := by
    intro S hSa
    have hSfil : S ∈ Sfil := by dsimp only [Slay] at hSa; split_ifs at hSa <;> exact (Finset.mem_filter.mp hSa).1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSset_sub (Finset.mem_filter.mp hSfil).1)
    have hxO := (Finset.mem_sdiff.mp hx).1
    have hcard_x : (supp x).card = l1Weight x :=
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)
    rw [hcard_x]
    refine hh_greedy a x hxO ?_
    intro hxVa
    by_cases ha_eq : a.1 = 3
    · apply (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxO, ?_⟩
      convert hxVa using 2; ext y; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩⟩
    · dsimp only [Slay] at hSa; simp only [ha_eq, ↓reduceIte] at hSa
      apply (Finset.mem_filter.mp hSa).2.2
      rw [hind_supp x hxO]
      have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
      exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxVa, rfl⟩,
        (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
  have hcard_lay : (Slay a).card ≤ if a.1 = 3 then cnt3 else 2 ^ (a.1 - 1) := by
    by_cases ha_eq : a.1 = 3
    · simp only [ha_eq, ↓reduceIte, Slay]
      refine le_trans (Finset.card_le_card fun S hS => ?_) hcnt3
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1, (Finset.mem_filter.mp hS).2⟩
    · simp only [ha_eq, ↓reduceIte, Slay]
      have hsub : (Sfil.filter fun S => ind S ∈ Lsub (a.1 + 1) (by omega) ∧ ind S ∉ Lsub a.1 (by omega)).image ind ⊆
          Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_sdiff.mpr (Finset.mem_filter.mp hS).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj,
          Finset.card_sdiff_of_subset (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
          hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at h1
      simp only [Nat.add_sub_cancel] at h1
      have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
        conv_lhs => rw [show a.1 = (a.1 - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  by_cases hsh : sh + l1Weight (h a) ≤ n
  · simp only [hsh, ↓reduceIte]
    have hha1 : 1 ≤ sh + l1Weight (h a) := by
      have ho := (Finset.mem_filter.mp (hh_O a)).2; obtain ⟨m, hm⟩ := ho; omega
    calc ∑ S ∈ Slay a, 2 * wR (sh + S.card)
        ≤ ∑ _S ∈ Slay a, 2 * wR (sh + l1Weight (h a)) :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
            (wfn_anti_ge_one hδ0 hha1 (Nat.add_le_add_left (hwt_ge S hS) sh)) (by norm_num)
      _ = ((Slay a).card : ℝ) * (2 * wR (sh + l1Weight (h a))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((if a.1 = 3 then cnt3 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (sh + l1Weight (h a))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lay) (by dsimp only [wR]; positivity)
  · simp only [hsh, ↓reduceIte]
    have hemp : Slay a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      have hSfil : S ∈ Sfil := by dsimp only [Slay] at hS; split_ifs at hS <;> exact (Finset.mem_filter.mp hS).1
      have hle_n := (Finset.mem_filter.mp hSfil).2
      have hge := hwt_ge S hS
      omega
    rw [hemp, Finset.sum_empty]

private lemma sumDedup333Aux_ofFn (n w3 : ℕ) {R : ℕ} (f : Fin R → ℕ) :
    let res := sumDedup333Aux n w3 (List.ofFn f) 0 0 0 0 0
    res.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (f a) ∧
    res.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (f a) ∧
    res.2.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        ((if 4 + f a ≤ n then 3 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (4 + f a) else 0) +
         (if 6 + f a ≤ n then 12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (6 + f a) else 0) +
         (if 8 + f a ≤ n then 12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (8 + f a) else 0)) ∧
    res.2.2.2 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        ((if 4 + f a ≤ n then 3 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (4 + f a) else 0) +
         (if 6 + f a ≤ n then 12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (6 + f a) else 0) +
         (if 8 + f a ≤ n then 12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (8 + f a) else 0)) := by
  have hadd : ∀ (l : List ℕ) (idx ra rb sa sb : ℕ),
      sumDedup333Aux n w3 l idx ra rb sa sb =
        (ra + (sumDedup333Aux n w3 l idx 0 0 0 0).1,
         rb + (sumDedup333Aux n w3 l idx 0 0 0 0).2.1,
         sa + (sumDedup333Aux n w3 l idx 0 0 0 0).2.2.1,
         sb + (sumDedup333Aux n w3 l idx 0 0 0 0).2.2.2) := by
    intro l; induction l with
    | nil => intro idx ra rb sa sb; simp [sumDedup333Aux]
    | cons sk xs ih =>
      intro idx ra rb sa sb; unfold sumDedup333Aux
      by_cases h3 : Nat.ble 3 idx = true
      · simp only [h3, ↓reduceIte]
        rw [ih, ih (idx + 1) (0 + _) (0 + _)]
        refine Prod.ext (by simp only []; omega) (Prod.ext (by simp only []; omega) (Prod.ext ?_ ?_)) <;>
          · split_ifs <;> simp only [] <;> omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      let res := sumDedup333Aux n w3 (List.ofFn g) base 0 0 0 0
      res.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledA30 (g a) ∧
      res.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledB30 (g a) ∧
      res.2.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          ((if 4 + g a ≤ n then 3 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledA30 (4 + g a) else 0) +
           (if 6 + g a ≤ n then 12 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledA30 (6 + g a) else 0) +
           (if 8 + g a ≤ n then 12 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledA30 (8 + g a) else 0)) ∧
      res.2.2.2 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          ((if 4 + g a ≤ n then 3 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledB30 (4 + g a) else 0) +
           (if 6 + g a ≤ n then 12 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledB30 (6 + g a) else 0) +
           (if 8 + g a ≤ n then 12 * (if base + a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base + a.1 - 1)) * wScaledB30 (8 + g a) else 0)) by
    simpa using this R f 0
  intro m; induction m with
  | zero => intro g base; simp [sumDedup333Aux]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (F : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => 3 ≤ base + a.1), F a =
          (if 3 ≤ base then F 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ (base + 1) + a.1), F a.succ := by
      intro F
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext a; simp; omega) fun a _ => rfl
    have hidx_eq : ∀ a : Fin m, base + a.succ.1 = (base + 1) + a.1 := fun a => by simp [Fin.val_succ]; omega
    rw [List.ofFn_succ]; unfold sumDedup333Aux
    have ih' := ih (fun a : Fin m => g a.succ) (base + 1)
    by_cases hb3 : 3 ≤ base
    · have hble : Nat.ble 3 base = true := (ble_iff 3 base).mpr hb3
      simp only [hble, ↓reduceIte]
      rw [hadd]
      have hcnt : (if (Nat.beq base 3 && Nat.ble w3 10) = true then 5 else 2 ^ (base - 1)) =
          (if base = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (base - 1)) := by
        by_cases h1 : base = 3 <;> by_cases h2 : w3 ≤ 10 <;>
          simp [h1, h2, Nat.beq_eq, Nat.ble_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.1, hcnt]
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.1, hcnt]
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.2.1, hcnt, Nat.ble_eq]
        split_ifs <;> simp only [] <;> omega
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.2.2, hcnt, Nat.ble_eq]
        split_ifs <;> simp only [] <;> omega
    · have hble : Nat.ble 3 base = false := by cases h : Nat.ble 3 base; rfl; exact absurd ((ble_iff 3 base).mp h) hb3
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.2.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.2.2

private lemma sumDedup335Aux_ofFn (n w3 : ℕ) {R : ℕ} (f : Fin R → ℕ) :
    let res := sumDedup335Aux n w3 (List.ofFn f) 0 0 0 0 0
    res.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (f a) ∧
    res.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (f a) ∧
    res.2.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if 4 + f a ≤ n then (if a.1 = 3 then (if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6) else 2 ^ (a.1 - 1)) * wScaledA30 (4 + f a) else 0) ∧
    res.2.2.2 = ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        (if 4 + f a ≤ n then (if a.1 = 3 then (if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6) else 2 ^ (a.1 - 1)) * wScaledB30 (4 + f a) else 0) := by
  have hadd : ∀ (l : List ℕ) (idx ra rb sa sb : ℕ),
      sumDedup335Aux n w3 l idx ra rb sa sb =
        (ra + (sumDedup335Aux n w3 l idx 0 0 0 0).1,
         rb + (sumDedup335Aux n w3 l idx 0 0 0 0).2.1,
         sa + (sumDedup335Aux n w3 l idx 0 0 0 0).2.2.1,
         sb + (sumDedup335Aux n w3 l idx 0 0 0 0).2.2.2) := by
    intro l; induction l with
    | nil => intro idx ra rb sa sb; simp [sumDedup335Aux]
    | cons sk xs ih =>
      intro idx ra rb sa sb; unfold sumDedup335Aux
      by_cases h3 : Nat.ble 3 idx = true
      · simp only [h3, ↓reduceIte]
        rw [ih, ih (idx + 1) (0 + _) (0 + _)]
        refine Prod.ext (by simp only []; omega) (Prod.ext (by simp only []; omega) (Prod.ext ?_ ?_)) <;>
          · split_ifs <;> simp only [] <;> omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      let res := sumDedup335Aux n w3 (List.ofFn g) base 0 0 0 0
      res.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if base + a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (base + a.1 - 1)) * wScaledA30 (g a) ∧
      res.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if base + a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (base + a.1 - 1)) * wScaledB30 (g a) ∧
      res.2.2.1 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if 4 + g a ≤ n then (if base + a.1 = 3 then (if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6) else 2 ^ (base + a.1 - 1)) * wScaledA30 (4 + g a) else 0) ∧
      res.2.2.2 = ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          (if 4 + g a ≤ n then (if base + a.1 = 3 then (if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6) else 2 ^ (base + a.1 - 1)) * wScaledB30 (4 + g a) else 0) by
    simpa using this R f 0
  intro m; induction m with
  | zero => intro g base; simp [sumDedup335Aux]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (F : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => 3 ≤ base + a.1), F a =
          (if 3 ≤ base then F 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ (base + 1) + a.1), F a.succ := by
      intro F
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext a; simp; omega) fun a _ => rfl
    have hidx_eq : ∀ a : Fin m, base + a.succ.1 = (base + 1) + a.1 := fun a => by simp [Fin.val_succ]; omega
    rw [List.ofFn_succ]; unfold sumDedup335Aux
    have ih' := ih (fun a : Fin m => g a.succ) (base + 1)
    by_cases hb3 : 3 ≤ base
    · have hble : Nat.ble 3 base = true := (ble_iff 3 base).mpr hb3
      simp only [hble, ↓reduceIte]
      rw [hadd]
      have hcntK : (if (Nat.beq base 3 && Nat.ble w3 12) = true then 5 else 2 ^ (base - 1)) =
          (if base = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (base - 1)) := by
        by_cases h1 : base = 3 <;> by_cases h2 : w3 ≤ 12 <;> simp [h1, h2, Nat.beq_eq, Nat.ble_eq]
      have hcntO : (if Nat.beq base 3 = true then if Nat.ble 13 w3 = true then 4 else if Nat.ble 7 w3 = true then 5 else 6 else 2 ^ (base - 1)) =
          (if base = 3 then if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6 else 2 ^ (base - 1)) := by
        by_cases h1 : base = 3 <;> by_cases h2 : 13 ≤ w3 <;> by_cases h3 : 7 ≤ w3 <;>
          simp [h1, h2, h3, Nat.beq_eq, Nat.ble_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.1, hcntK]
      · rw [hsplit]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.1, hcntK]
      · rw [hsplit, hcntO]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.2.1, Nat.ble_eq]
        split_ifs <;> simp only []
      · rw [hsplit, hcntO]; simp only [hb3, ↓reduceIte, Fin.val_zero, add_zero, zero_add, hidx_eq, ih'.2.2.2, Nat.ble_eq]
        split_ifs <;> simp only []
    · have hble : Nat.ble 3 base = false := by cases h : Nat.ble 3 base; rfl; exact absurd ((ble_iff 3 base).mp h) hb3
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.2.1
      · rw [hsplit]; simp only [hb3, ↓reduceIte, zero_add, hidx_eq]; exact ih'.2.2.2

private lemma checkSeq333_dedup_20_sound {R n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) (hR3 : 3 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h333 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 3)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq333_dedup_20 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wR : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwR_nn : ∀ k, 0 ≤ wR k := fun k => by dsimp only [wR]; positivity
  change checkSeq333_dedup_20 n seq d_num d_den = true at hchk
  unfold checkSeq333_dedup_20 at hchk
  have hguard : (Nat.ble 4 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) &&
      (listGetD seq 2 0 == 3) && Nat.ble 5 (listGetD seq 3 0)) = true := by
    by_contra hf; simp [Bool.eq_false_iff.mpr hf] at hchk
  simp only [hguard, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hchkK, hchkTot⟩
  simp only [seq, Bool.and_eq_true, ble_iff, beq_iff_eq, List.length_ofFn] at hguard
  have hR4 : 4 ≤ R := hguard.1.1.1.1
  have hw3_eq : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
  have hw3_ge5 : 5 ≤ l1Weight (h ⟨3, by omega⟩) := by rw [← hw3_eq]; exact hguard.2
  set w3 := l1Weight (h ⟨3, by omega⟩)
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_wt : ∀ a : Fin 3, l1Weight (h3 a) = 3 := fun a => by
    fin_cases a; exact h333.1; exact h333.2.1; exact h333.2.2
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hT3 := riesz_T3_bound hn3 hv_pos hv_inj hh3_rels hh3_wt hh3_li hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := O.filter fun x => vecQ x ∈ V3
  let E3 := E.filter fun x => vecQ x ∈ V3
  have hO3_eq : O3 = T3.filter (fun x => Odd (l1Weight x)) := by ext x; simp [O3, T3, O]; tauto
  have hE3_eq : E3 = T3.filter (fun x => x ≠ 0 ∧ Even (l1Weight x)) := by ext x; simp [E3, T3, E]; tauto
  have hE3_neg : ∀ e ∈ E3, -e ∈ E3 := fun e he => by
    have h1 := Finset.mem_filter.mp he
    have h2 := Finset.mem_filter.mp h1.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, neg_ne_zero.mpr h2.2.1, ?_⟩, ?_⟩
    · refine mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩
      · rcases (mem_ternaryRels.mp h2.1).1 i with h | h | h <;> simp [h]
      · have ho := (mem_ternaryRels.mp h2.1).2
        have hsum : ∑ i : Fin n, (-e) i * (v i : ℤ) = -(∑ i : Fin n, e i * (v i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
        rw [hsum, ho, neg_zero]
    · have : l1Weight (-e) = l1Weight e := by unfold l1Weight; simp [Int.natAbs_neg]
      rw [this]; exact h2.2.2
    · have : vecQ (-e) = -vecQ e := by funext i; simp [vecQ]
      rw [this]; exact V3.neg_mem h1.2
  obtain ⟨K, K3, Krem, E3pos, hK_eq, hK_disj, hK3_sub, hKrem_sub, hK_uniq, _, _, hKrem_dbl, hE3pos_card, hE3pos_sub, hsplit_ineq⟩ :=
    support_dedup_split_V3 hv_pos hv_inj hδ_nn V3 E3 (Finset.filter_subset _ _)
      (fun e he => (Finset.mem_filter.mp he).2) hE3_neg
  dsimp only at hK_eq hK_disj hK3_sub hKrem_sub hK_uniq hKrem_dbl hE3pos_card hE3pos_sub hsplit_ineq
  let Orem := O \ O3
  let ind : Finset (Fin n) → (Fin n → ZMod 2) := fun S i => if i ∈ S then 1 else 0
  have hind_inj : Function.Injective ind := by
    intro S1 S2 heq; ext i; have hi := congrFun heq i; simp only [ind] at hi
    by_cases h1 : i ∈ S1 <;> by_cases h2 : i ∈ S2 <;> simp_all
  have hind_supp : ∀ x ∈ O, ind (supp x) = suppVec x := fun x hx => by
    funext i; have hter := (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1 i
    simp only [ind, supp, suppVec, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hter with h1 | h1 | h1 <;> simp [h1]
  -- Bound layer 3 count for ANY `Sset ⊆ Orem.image supp`:
  let cnt3 := if w3 ≤ 10 then 5 else 4
  have hcnt3_any : ∀ Sset : Finset (Finset (Fin n)), Sset ⊆ Orem.image supp →
      (Sset.filter fun S => ind S ∈ oddCosets (fun a : Fin 4 => h ⟨a.1, by omega⟩)).card ≤ cnt3 := by
    intro Sset hSsub
    let L4 := oddCosets (fun a : Fin 4 => h ⟨a.1, by omega⟩)
    let L3 := oddCosets h3
    have hL4_card : L4.card = 8 := by
      have hli4 : LinearIndependent ℚ (fun a : Fin 4 => vecQ (h ⟨a.1, by omega⟩)) :=
        hh_li.comp (fun a : Fin 4 => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
      have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin 4 => vecQ (h ⟨a.1, by omega⟩)) :=
        Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
      simpa using card_oddCosets_eq (by omega : 1 ≤ 4) (by omega : 4 ≤ n) hli4 h0_mem
        ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
    have hL3_sub : L3 ⊆ L4 := fun u hu => by
      rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
      rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
      refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
      rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
    by_cases hw3_le10 : w3 ≤ 10
    · dsimp only [cnt3]; simp only [hw3_le10, ↓reduceIte]
      let u0 := suppVec (h3 0); let u1 := suppVec (h3 1); let u2 := suppVec (h3 2)
      have hu_in_L4 : ({u0, u1, u2} : Finset _) ⊆ L4 := by
        intro u hu
        have hmem3 : ∀ a : Fin 3, suppVec (h3 a) ∈ L4 := fun a => hL3_sub (mem_oddCosets.mpr
          ⟨mem_mod2Lattice.mpr ⟨h3 a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩,
            (mod2Parity_eq_one_iff_odd (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1)).mpr
              (by rw [hh3_wt a]; decide)⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hmem3 0
        · exact hmem3 1
        · exact hmem3 2
      have hu_ne : ∀ a b : Fin 3, a ≠ b → suppVec (h3 a) ≠ suppVec (h3 b) := fun a b hab heq => by
        have hprops := halfSum_halfDiff_props (hh3_rels a) (hh3_rels b) heq.symm
        have h0or : halfSum (h3 a) (h3 b) = 0 ∨ halfDiff (h3 a) (h3 b) = 0 := by
          by_contra hb; push Not at hb
          have w1 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hb.1
          have w2 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hb.2
          have ws := hprops.2.2.1; rw [hh3_wt a] at ws; omega
        have hli := Fintype.linearIndependent_iff.mp hh3_li
        rcases h0or with hs0 | hd0
        · have hba : h3 b = -h3 a := hprops.2.2.2.1.mp hs0
          have hsum0 : vecQ (h3 a) + vecQ (h3 b) = 0 := by
            funext idx; have hidx := congrFun hba idx
            simp only [Pi.add_apply, Pi.neg_apply, vecQ, Pi.zero_apply] at hidx ⊢
            rw [hidx]; push_cast; ring
          have hdep := hli (fun i => (if i = a then (1 : ℚ) else 0) + (if i = b then 1 else 0)) (by
            simp [add_smul, Finset.sum_add_distrib, ite_smul, hsum0]) a
          simp [hab] at hdep
        · have hba : h3 b = h3 a := hprops.2.2.2.2.1.mp hd0
          have hsum0 : vecQ (h3 a) + -vecQ (h3 b) = 0 := by
            funext idx; have hidx := congrFun hba idx
            simp only [Pi.add_apply, Pi.neg_apply, vecQ, Pi.zero_apply] at hidx ⊢
            rw [hidx]; ring
          have hdep := hli (fun i => (if i = a then (1 : ℚ) else 0) + (if i = b then -1 else 0)) (by
            simp [add_smul, Finset.sum_add_distrib, ite_smul, hsum0]) a
          simp [hab] at hdep
      have hcard3 : ({u0, u1, u2} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (hu_ne 1 2 (by decide))]
        simp [u0, u1, u2, hu_ne 0 1 (by decide), hu_ne 0 2 (by decide)]
      have hsub : (Sset.filter fun S => ind S ∈ L4).image ind ⊆ L4 \ {u0, u1, u2} := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        have hSL4 := (Finset.mem_filter.mp hS).2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSsub (Finset.mem_filter.mp hS).1)
        have hxO := (Finset.mem_sdiff.mp hx).1
        have hwt5 : 5 ≤ l1Weight x := le_trans hw3_ge5 (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
        have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
          congr 1; ext i; simp [ind, supp]
        refine Finset.mem_sdiff.mpr ⟨hSL4, fun hmem => ?_⟩
        have hwt_u : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin n => suppVec (h3 a) i ≠ 0).card = 3 := fun a => by
          have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1
          rw [← hh3_wt a, ← supp_card_eq_l1Weight hb]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact suppVec_ne_zero_iff_mem_supp hb i
        simp only [Finset.mem_insert, Finset.mem_singleton, u0, u1, u2] at hmem
        rcases hmem with heq | heq | heq <;> [have h := hwt_u 0; have h := hwt_u 1; have h := hwt_u 2] <;>
          (rw [← heq, hwt_ind] at h; omega)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hu_in_L4, hL4_card, hcard3] at hc
      omega
    · dsimp only [cnt3]; simp only [hw3_le10, ↓reduceIte]
      have hL3_card : L3.card = 4 := by
        have h0_mem : vecQ (h3 0) ∈ V3 := Submodule.subset_span ⟨0, rfl⟩
        have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1
        simpa using card_oddCosets_eq (by omega : 1 ≤ 3) hn3 hh3_li h0_mem
          ((mod2Parity_eq_one_iff_odd h0_box).mpr (by rw [hh3_wt 0]; decide))
      have hsub : (Sset.filter fun S => ind S ∈ L4).image ind ⊆ L4 \ L3 := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        have hSL4 := (Finset.mem_filter.mp hS).2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSsub (Finset.mem_filter.mp hS).1)
        have hxO := (Finset.mem_sdiff.mp hx).1
        have hwt11 : 11 ≤ l1Weight x := le_trans (by omega : 11 ≤ w3) (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
        refine Finset.mem_sdiff.mpr ⟨hSL4, fun huL3 => ?_⟩
        obtain ⟨z, hzV, hzu⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp huL3).1
        have hle9 : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0).card ≤ 9 := by
          have hsb : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
            intro i hi
            have hzi_ne : z i ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
            rw [Submodule.mem_span_range_iff_exists_fun] at hzV; obtain ⟨c, hc⟩ := hzV
            have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
            rw [← congrFun hc i] at hqi
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
            by_contra hnot
            simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
          have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1), hh3_wt 0]
          have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1), hh3_wt 1]
          have hc2 : (supp (h3 2)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1), hh3_wt 2]
          calc _ ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsb
            _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
            _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ = 9 := by omega
        rw [hzu] at hle9
        have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
          congr 1; ext i; simp [ind, supp]
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hL3_sub, hL4_card, hL3_card] at hc
      omega
  -- Apply `dedup_layer_sum_le` to `Krem.image supp` (with `sh = 0`) and `Orem.image supp` (with `sh = 4, 6, 8`):
  have hKrem_sub_img : Krem.image supp ⊆ Orem.image supp := Finset.image_subset_image hKrem_sub
  have hKrem_bd := dedup_layer_sum_le hR4 hRn hh_O hh_li hh_span hh_greedy hδ_nn 0 (Krem.image supp) hKrem_sub_img cnt3
    (hcnt3_any (Krem.image supp) hKrem_sub_img)
  have hKrem_fil_eq : (Krem.image supp).filter (fun S => 0 + S.card ≤ n) = Krem.image supp :=
    Finset.filter_true_of_mem fun S _ => by simpa using Finset.card_le_card (Finset.subset_univ S)
  rw [hKrem_fil_eq] at hKrem_bd
  simp only [zero_add] at hKrem_bd
  have haux := sumDedup333Aux_ofFn n w3 (fun a : Fin R => l1Weight (h a))
  set res := sumDedup333Aux n w3 seq 0 0 0 0 0
  have hres_ra : ∑ x ∈ Krem, wR (l1Weight x) ≤ ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
    rw [hKrem_dbl wR]
    refine le_trans hKrem_bd ?_
    have heq_rhs : ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          ((if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (l1Weight (h a))) := by
      change (((sumDedup333Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).1 : ℝ) * δ +
        ((sumDedup333Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.1 : ℝ)) / (dpScale30 : ℝ) = _
      rw [haux.1, haux.2.1]
      simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hha_le : l1Weight (h a) ≤ 30 := by
        have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
        rw [← supp_card_eq_l1Weight hb]; have := Finset.card_le_card (Finset.subset_univ (supp (h a))); simp at this; omega
      have hws := wScaled30_eq hha_le δ
      push_cast; rw [← hws]; ring
    rw [heq_rhs]
    refine Finset.sum_le_sum fun a _ => ?_
    have hha_le : l1Weight (h a) ≤ n := by
      have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
      rw [← supp_card_eq_l1Weight hb]; simpa using Finset.card_le_card (Finset.subset_univ (supp (h a)))
    simp only [hha_le, ↓reduceIte]
    have hcnt_eq : (if a.1 = 3 then cnt3 else 2 ^ (a.1 - 1)) = (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) := by
      dsimp only [cnt3]; by_cases h1 : a.1 = 3 <;> by_cases h2 : w3 ≤ 10 <;> simp [h1, h2]
    rw [hcnt_eq]
  -- Check `∑ x ∈ K, wR (l1Weight x) ≤ 2 * δ`:
  have hK3_card : K3.card ≤ 8 := by
    have h3_orth : ∀ k : Fin 3, ∑ i : Fin n, h3 k i * (v i : ℤ) = 0 := fun k => (mem_ternaryRels.mp (hh3_rels k)).2
    have h := odd_ternary_in_span_card_le_two_pow (by omega : 1 ≤ 3) hh3_li h3_orth K3
      (fun x hx => let hxO := (Finset.mem_filter.mp (hK3_sub hx)).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
      (fun x hx => (Finset.mem_filter.mp (hK3_sub hx)).2)
      (fun x hx y hy hsv => by
        rcases hK_uniq x (hK_eq ▸ Finset.mem_union_left _ hx) y (hK_eq ▸ Finset.mem_union_left _ hy) hsv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp))
    simpa using h
  have hK3_sum : ∑ x ∈ K3, wR (l1Weight x) ≤ δ + 3 := by
    have hle : ∀ x ∈ K3, wR (l1Weight x) ≤ wR 3 := fun x hx => by
      have hxO := (Finset.mem_filter.mp (hK3_sub hx)).1
      have hne0 : x ≠ 0 := fun h0 => by have ho := (Finset.mem_filter.mp hxO).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      exact wfn_anti_ge_one hδ_nn (by omega) (l1Weight_ge_three_rc hv_pos hv_inj (Finset.mem_filter.mp hxO).1 hne0)
    calc ∑ x ∈ K3, wR (l1Weight x)
        ≤ ∑ _x ∈ K3, wR 3 := Finset.sum_le_sum hle
      _ = (K3.card : ℝ) * wR 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * wR 3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hK3_card) (hwR_nn 3)
      _ = δ + 3 := by dsimp only [wR]; norm_num; ring
  have hK_le_2d : ∑ x ∈ K, wR (l1Weight x) ≤ 2 * δ := by
    rw [hK_eq, Finset.sum_union hK_disj]
    rw [hw3_eq] at hchkK
    have hpK := lfPasses30_sound hden hδ_ge hchkK
    have hid : ((res.1 : ℝ) * δ + ((res.2.1 + 3 * dpScale30 : ℕ) : ℝ)) / (dpScale30 : ℝ) =
        ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) + 3 := by
      have hS : (dpScale30 : ℝ) ≠ 0 := by norm_num [dpScale30]
      push_cast; field_simp [hS]; ring
    rw [hid] at hpK
    linarith
  have hsplit := hsplit_ineq hK_le_2d
  -- Bound the `E3pos` shift term using `hT3` (`|E3_4| ≤ 6`, `|E3_6| ≤ 24`, `|E3_8| ≤ 24`, all weights in `{4, 6, 8}`):
  have hE3pos_wt : ∀ e ∈ E3pos, l1Weight e = 4 ∨ l1Weight e = 6 ∨ l1Weight e = 8 := by
    intro e he
    have he3 := hE3pos_sub he
    have heT3 : e ∈ T3 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he3).1).1, (Finset.mem_filter.mp he3).2⟩
    have hle9 := hT3.2.2.2.2 e heT3
    have hne0 := (Finset.mem_filter.mp (Finset.mem_filter.mp he3).1).2.1
    have hge3 := l1Weight_ge_three_rc hv_pos hv_inj (Finset.mem_filter.mp (Finset.mem_filter.mp he3).1).1 hne0
    have hev := (Finset.mem_filter.mp (Finset.mem_filter.mp he3).1).2.2
    obtain ⟨m, hm⟩ := hev; omega
  have hE3p_cards :
      (E3pos.filter fun e => l1Weight e = 4).card ≤ 3 ∧
      (E3pos.filter fun e => l1Weight e = 6).card ≤ 12 ∧
      (E3pos.filter fun e => l1Weight e = 8).card ≤ 12 := by
    have h4 := hE3pos_card 4; have h6 := hE3pos_card 6; have h8 := hE3pos_card 8
    rw [hE3_eq] at h4 h6 h8
    have h4' : (T3.filter (fun x => x ≠ 0 ∧ Even (l1Weight x)) |>.filter (fun e => l1Weight e = 4)).card ≤ 6 := hT3.2.1
    have h6' : (T3.filter (fun x => x ≠ 0 ∧ Even (l1Weight x)) |>.filter (fun e => l1Weight e = 6)).card ≤ 24 := hT3.2.2.1
    have h8' : (T3.filter (fun x => x ≠ 0 ∧ Even (l1Weight x)) |>.filter (fun e => l1Weight e = 8)).card ≤ 24 := hT3.2.2.2.1
    omega
  have hsh_bd : ∀ we : ℕ,
      ∑ S ∈ (Orem.image supp).filter (fun S => we + S.card ≤ n), 2 * wR (we + S.card) ≤
        ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          if we + l1Weight (h a) ≤ n then
            ((if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (we + l1Weight (h a)))
          else 0 := fun we => by
    have h1 := dedup_layer_sum_le hR4 hRn hh_O hh_li hh_span hh_greedy hδ_nn we (Orem.image supp) le_rfl cnt3
      (hcnt3_any (Orem.image supp) le_rfl)
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    have hcnt_eq : (if a.1 = 3 then cnt3 else 2 ^ (a.1 - 1)) = (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) := by
      dsimp only [cnt3]; by_cases h1 : a.1 = 3 <;> by_cases h2 : w3 ≤ 10 <;> simp [h1, h2]
    rw [hcnt_eq]
  have hE3_shift_le :
      ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card) ≤
        ((res.2.2.1 : ℝ) * δ + (res.2.2.2 : ℝ)) / (dpScale30 : ℝ) := by
    let g_sh : ℕ → ℝ := fun we => ∑ S ∈ (Orem.image supp).filter (fun S => we + S.card ≤ n), 2 * wR (we + S.card)
    have hpart : E3pos = (E3pos.filter fun e => l1Weight e = 4) ∪
        ((E3pos.filter fun e => l1Weight e = 6) ∪ (E3pos.filter fun e => l1Weight e = 8)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro he; rcases hE3pos_wt e he with h | h | h
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr (Or.inl ⟨he, h⟩)
        · exact Or.inr (Or.inr ⟨he, h⟩)
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint (E3pos.filter fun e => l1Weight e = 4)
        ((E3pos.filter fun e => l1Weight e = 6) ∪ (E3pos.filter fun e => l1Weight e = 8)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h6 | h8 <;> [have e2 := (Finset.mem_filter.mp h6).2; have e2 := (Finset.mem_filter.mp h8).2] <;> omega
    have hd2 : Disjoint (E3pos.filter fun e => l1Weight e = 6) (E3pos.filter fun e => l1Weight e = 8) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    have hsum_eq : ∑ e ∈ E3pos, g_sh (l1Weight e) =
        ((E3pos.filter fun e => l1Weight e = 4).card : ℝ) * g_sh 4 +
        ((E3pos.filter fun e => l1Weight e = 6).card : ℝ) * g_sh 6 +
        ((E3pos.filter fun e => l1Weight e = 8).card : ℝ) * g_sh 8 := by
      conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      have hrew : ∀ w, ∑ e ∈ E3pos.filter (fun e => l1Weight e = w), g_sh (l1Weight e) =
          ((E3pos.filter fun e => l1Weight e = w).card : ℝ) * g_sh w := fun w => by
        calc ∑ e ∈ E3pos.filter (fun e => l1Weight e = w), g_sh (l1Weight e)
            = ∑ _e ∈ E3pos.filter (fun e => l1Weight e = w), g_sh w :=
              Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
          _ = ((E3pos.filter fun e => l1Weight e = w).card : ℝ) * g_sh w := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hrew 4, hrew 6, hrew 8]; ring
    have hg_nn : ∀ we, 0 ≤ g_sh we := fun we => Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hwR_nn _)
    have h312 : ∑ e ∈ E3pos, g_sh (l1Weight e) ≤ 3 * g_sh 4 + 12 * g_sh 6 + 12 * g_sh 8 := by
      rw [hsum_eq]
      have c4 : ((E3pos.filter fun e => l1Weight e = 4).card : ℝ) ≤ 3 := by exact_mod_cast hE3p_cards.1
      have c6 : ((E3pos.filter fun e => l1Weight e = 6).card : ℝ) ≤ 12 := by exact_mod_cast hE3p_cards.2.1
      have c8 : ((E3pos.filter fun e => l1Weight e = 8).card : ℝ) ≤ 12 := by exact_mod_cast hE3p_cards.2.2
      nlinarith [hg_nn 4, hg_nn 6, hg_nn 8]
    refine le_trans h312 ?_
    have hterm : ∀ (we cap : ℕ),
        (cap : ℝ) * g_sh we ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          if we + l1Weight (h a) ≤ n then
            (((cap * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (we + l1Weight (h a)) : ℕ) : ℝ) * δ +
             ((cap * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (we + l1Weight (h a)) : ℕ) : ℝ)) / (dpScale30 : ℝ)
          else 0 := fun we cap => by
      have h1 := mul_le_mul_of_nonneg_left (hsh_bd we) (Nat.cast_nonneg cap)
      conv_rhs at h1 => rw [Finset.mul_sum]
      refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      by_cases hle : we + l1Weight (h a) ≤ n
      · simp only [hle, ↓reduceIte]
        have hws := wScaled30_eq (by omega : we + l1Weight (h a) ≤ 30) δ
        push_cast; rw [← hws]; ring
      · simp only [hle, ↓reduceIte, mul_zero]
    have h4 := hterm 4 3; have h6 := hterm 6 12; have h8 := hterm 8 12
    have hcomb : ((res.2.2.1 : ℝ) * δ + (res.2.2.2 : ℝ)) / (dpScale30 : ℝ) =
        (∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          if 4 + l1Weight (h a) ≤ n then
            (((3 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (4 + l1Weight (h a)) : ℕ) : ℝ) * δ +
             ((3 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (4 + l1Weight (h a)) : ℕ) : ℝ)) / (dpScale30 : ℝ)
          else 0) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          if 6 + l1Weight (h a) ≤ n then
            (((12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (6 + l1Weight (h a)) : ℕ) : ℝ) * δ +
             ((12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (6 + l1Weight (h a)) : ℕ) : ℝ)) / (dpScale30 : ℝ)
          else 0) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
          if 8 + l1Weight (h a) ≤ n then
            (((12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledA30 (8 + l1Weight (h a)) : ℕ) : ℝ) * δ +
             ((12 * (if a.1 = 3 ∧ w3 ≤ 10 then 5 else 2 ^ (a.1 - 1)) * wScaledB30 (8 + l1Weight (h a)) : ℕ) : ℝ)) / (dpScale30 : ℝ)
          else 0) := by
      change (((sumDedup333Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.2.1 : ℝ) * δ +
        ((sumDedup333Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.2.2 : ℝ)) / (dpScale30 : ℝ) = _
      rw [haux.2.2.1, haux.2.2.2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h4' : 4 + l1Weight (h a) ≤ n <;> by_cases h6' : 6 + l1Weight (h a) ≤ n <;>
        by_cases h8' : 8 + l1Weight (h a) ≤ n <;>
        simp only [h4', h6', h8', ↓reduceIte, Nat.cast_add, Nat.cast_zero, zero_add, add_zero] <;> ring
    rw [hcomb]; norm_cast at h4 h6 h8; linarith
  have hO_split : ∑ x ∈ O, wR (l1Weight x) = (∑ x ∈ O3, wR (l1Weight x)) + ∑ x ∈ O \ O3, wR (l1Weight x) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hE_split : ∑ x ∈ E, wR (l1Weight x) = (∑ x ∈ E3, wR (l1Weight x)) + ∑ x ∈ E \ E3, wR (l1Weight x) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  rw [hw3_eq] at hchkTot
  have hpTot := lfPasses30_sound hden hδ_ge hchkTot
  have hbase_id : ((5 * 67108864 + res.1 + res.2.2.1 : ℕ) : ℝ) * δ / (dpScale30 : ℝ) +
      ((7 * 134217728 + res.2.1 + res.2.2.2 : ℕ) : ℝ) / (dpScale30 : ℝ) =
      ((5 / 8 : ℝ) * δ + 7 / 4) + ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) +
      ((res.2.2.1 : ℝ) * δ + (res.2.2.2 : ℝ)) / (dpScale30 : ℝ) := by
    push_cast; norm_num [dpScale30]; ring
  have hT3_1 : (∑ x ∈ O3, wR (l1Weight x)) - (∑ x ∈ E3, wR (l1Weight x)) ≤ (5 / 8 : ℝ) * δ + 7 / 4 := by
    rw [hO3_eq, hE3_eq]; exact hT3.1
  change (∑ x ∈ O, wR (l1Weight x)) - (∑ x ∈ E, wR (l1Weight x)) ≤ δ
  have hpTot' : (((5 * 67108864 + res.1 + res.2.2.1 : ℕ) : ℝ) * δ +
      ((7 * 134217728 + res.2.1 + res.2.2.2 : ℕ) : ℝ)) / (dpScale30 : ℝ) ≤ δ := hpTot
  rw [add_div] at hpTot'
  linarith [hO_split, hE_split, hT3_1, hsplit, hres_ra, hE3_shift_le, hbase_id, hpTot']

private lemma checkSeq335_dedup_20_sound {R n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) (hR3 : 3 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h335 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 5)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq335_dedup_20 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wR : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwR_nn : ∀ k, 0 ≤ wR k := fun k => by dsimp only [wR]; positivity
  change checkSeq335_dedup_20 n seq d_num d_den = true at hchk
  unfold checkSeq335_dedup_20 at hchk
  have hguard : (Nat.ble 4 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) &&
      (listGetD seq 2 0 == 5) && Nat.ble 5 (listGetD seq 3 0)) = true := by
    by_contra hf; simp [Bool.eq_false_iff.mpr hf] at hchk
  simp only [hguard, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hka, hkb⟩, hchk1⟩, hchk2⟩
  simp only [seq, Bool.and_eq_true, ble_iff, beq_iff_eq, List.length_ofFn] at hguard
  have hR4 : 4 ≤ R := hguard.1.1.1.1
  have hw3_eq : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
  have hw3_ge5 : 5 ≤ l1Weight (h ⟨3, by omega⟩) := by rw [← hw3_eq]; exact hguard.2
  set w3 := l1Weight (h ⟨3, by omega⟩)
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_wt : l1Weight (h3 0) = 3 ∧ l1Weight (h3 1) = 3 ∧ l1Weight (h3 2) = 5 := h335
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hh3_greedy2 : ∀ x ∈ O,
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin 2 => vecQ (h3 ⟨a.1, by omega⟩)) → 5 ≤ l1Weight x := by
    intro x hx hxnot; have hgre := hh_greedy ⟨2, by omega⟩ x hx (by convert hxnot using 2)
    rw [h335.2.2] at hgre; exact hgre
  have hT3 := riesz_335_V3_bound hn3 hv_pos hv_inj hh3_rels h335 hh3_li hh3_greedy2 hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := O.filter fun x => vecQ x ∈ V3
  let Orem := O \ O3
  let E3_4 := T3.filter fun x => x ≠ 0 ∧ l1Weight x = 4
  have hO3_eq : O3 = T3.filter (fun x => Odd (l1Weight x)) := by ext x; simp [O3, T3, O]; tauto
  have hO3_le_upper : ∑ x ∈ O3, wR (l1Weight x) ≤ (5 / 8 : ℝ) * δ + 9 / 4 := by
    rw [hO3_eq]
    by_cases hE4 : E3_4 = ∅
    · have h1 := hT3.1 hE4; linarith
    · have h1 := (hT3.2 hE4).1; linarith
  let ind : Finset (Fin n) → (Fin n → ZMod 2) := fun S i => if i ∈ S then 1 else 0
  have hind_inj : Function.Injective ind := by
    intro S1 S2 heq; ext i; have hi := congrFun heq i; simp only [ind] at hi
    by_cases h1 : i ∈ S1 <;> by_cases h2 : i ∈ S2 <;> simp_all
  let L4 := oddCosets (fun a : Fin 4 => h ⟨a.1, by omega⟩)
  let L3 := oddCosets h3
  have hL4_card : L4.card = 8 := by
    have hli4 : LinearIndependent ℚ (fun a : Fin 4 => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin 4 => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin 4 => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
    simpa using card_oddCosets_eq (by omega : 1 ≤ 4) (by omega : 4 ≤ n) hli4 h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
  have hL3_sub : L3 ⊆ L4 := fun u hu => by
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hL3_card : L3.card = 4 := by
    have h0_mem : vecQ (h3 0) ∈ V3 := Submodule.subset_span ⟨0, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1
    simpa using card_oddCosets_eq (by omega : 1 ≤ 3) hn3 hh3_li h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (by rw [hh3_wt.1]; decide))
  have hL3_wt_le11 : ∀ u ∈ L3, (Finset.univ.filter fun i : Fin n => u i ≠ 0).card ≤ 11 := by
    intro u hu; obtain ⟨z, hzV, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
    have hsb : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
      intro i hi
      have hzi_ne : z i ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
      rw [Submodule.mem_span_range_iff_exists_fun] at hzV; obtain ⟨c, hc⟩ := hzV
      have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
      rw [← congrFun hc i] at hqi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
      by_contra hnot
      simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
    have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1), hh3_wt.1]
    have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1), hh3_wt.2.1]
    have hc2 : (supp (h3 2)).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1), hh3_wt.2.2]
    calc _ ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsb
      _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
      _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 11 := by omega
  have hu01_ne : suppVec (h3 0) ≠ suppVec (h3 1) := by
    intro heq
    have hprops := halfSum_halfDiff_props (hh3_rels 0) (hh3_rels 1) heq.symm
    have h0or : halfSum (h3 0) (h3 1) = 0 ∨ halfDiff (h3 0) (h3 1) = 0 := by
      by_contra hb; push Not at hb
      have w1 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hb.1
      have w2 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hb.2
      have ws := hprops.2.2.1; rw [hh3_wt.1] at ws; omega
    have hli := Fintype.linearIndependent_iff.mp hh3_li
    rcases h0or with hs0 | hd0
    · have h10 : h3 1 = -h3 0 := hprops.2.2.2.1.mp hs0
      have hdep := hli (fun i => if i = 0 then (1 : ℚ) else if i = 1 then 1 else 0) (by
        rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, add_zero]
        funext idx; have hidx := congrFun h10 idx
        simp only [Pi.add_apply, Pi.neg_apply, vecQ, Pi.zero_apply] at hidx ⊢
        rw [hidx]; push_cast; ring) 0
      simp at hdep
    · have h10 : h3 1 = h3 0 := hprops.2.2.2.2.1.mp hd0
      have hdep := hli (fun i => if i = 0 then (1 : ℚ) else if i = 1 then -1 else 0) (by
        rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_smul, neg_smul, zero_smul, add_zero]
        funext idx; have hidx := congrFun h10 idx
        simp only [Pi.add_apply, Pi.neg_apply, vecQ, Pi.zero_apply] at hidx ⊢
        rw [hidx]; ring) 0
      simp at hdep
  have hwt_u : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin n => suppVec (h3 a) i ≠ 0).card = l1Weight (h3 a) := fun a => by
    have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1
    rw [← supp_card_eq_l1Weight hb]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact suppVec_ne_zero_iff_mem_supp hb i
  have hu02_ne : suppVec (h3 0) ≠ suppVec (h3 2) := fun heq => by
    have h0 := hwt_u 0; have h2 := hwt_u 2; rw [heq, hh3_wt.1] at h0; rw [hh3_wt.2.2] at h2; omega
  have hu12_ne : suppVec (h3 1) ≠ suppVec (h3 2) := fun heq => by
    have h1 := hwt_u 1; have h2 := hwt_u 2; rw [heq, hh3_wt.2.1] at h1; rw [hh3_wt.2.2] at h2; omega
  have hu_mem_L4 : ∀ a : Fin 3, suppVec (h3 a) ∈ L4 := fun a => hL3_sub (mem_oddCosets.mpr
    ⟨mem_mod2Lattice.mpr ⟨h3 a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩,
      (mod2Parity_eq_one_iff_odd (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1)).mpr
        (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).2⟩)
  let cntK3 := if w3 ≤ 12 then 5 else 4
  let cntO3 := if 13 ≤ w3 then 4 else if 7 ≤ w3 then 5 else 6
  have hcnt_K : ∀ Sset : Finset (Finset (Fin n)), Sset ⊆ Orem.image supp → (∀ S ∈ Sset, S ∉ O3.image supp) →
      (Sset.filter fun S => ind S ∈ L4).card ≤ cntK3 := by
    intro Sset hSsub hnotO3
    by_cases hw12 : w3 ≤ 12
    · dsimp only [cntK3]; simp only [hw12, ↓reduceIte]
      let U3 : Finset (Fin n → ZMod 2) := {suppVec (h3 0), suppVec (h3 1), suppVec (h3 2)}
      have hU3_sub : U3 ⊆ L4 := by
        intro u hu; simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact hu_mem_L4 _
      have hU3_card : U3.card = 3 := by
        dsimp only [U3]; rw [Finset.card_insert_of_notMem, Finset.card_pair hu12_ne]; simp [hu01_ne, hu02_ne]
      have hsub : (Sset.filter fun S => ind S ∈ L4).image ind ⊆ L4 \ U3 := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).2, fun hmem => ?_⟩
        have hSnot := hnotO3 S (Finset.mem_filter.mp hS).1
        have hS_eq : ∀ a : Fin 3, ind S = suppVec (h3 a) → S = supp (h3 a) := fun a heq => by
          ext i; have hi := congrFun heq i
          have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1
          have hiff := suppVec_ne_zero_iff_mem_supp hb i
          simp only [ind] at hi; by_cases h1 : i ∈ S <;> simp only [h1, ↓reduceIte] at hi
          · simp only [h1, true_iff]; exact hiff.mp (by rw [← hi]; decide)
          · simp only [h1, false_iff]; intro hm; exact (hiff.mpr hm) hi.symm
        simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with heq | heq | heq
        · exact hSnot (Finset.mem_image.mpr ⟨h3 0, Finset.mem_filter.mpr ⟨hh_O ⟨0, by omega⟩, Submodule.subset_span ⟨0, rfl⟩⟩, (hS_eq 0 heq).symm⟩)
        · exact hSnot (Finset.mem_image.mpr ⟨h3 1, Finset.mem_filter.mpr ⟨hh_O ⟨1, by omega⟩, Submodule.subset_span ⟨1, rfl⟩⟩, (hS_eq 1 heq).symm⟩)
        · exact hSnot (Finset.mem_image.mpr ⟨h3 2, Finset.mem_filter.mpr ⟨hh_O ⟨2, by omega⟩, Submodule.subset_span ⟨2, rfl⟩⟩, (hS_eq 2 heq).symm⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hU3_sub, hL4_card, hU3_card] at hc; omega
    · dsimp only [cntK3]; simp only [hw12, ↓reduceIte]
      have hsub : (Sset.filter fun S => ind S ∈ L4).image ind ⊆ L4 \ L3 := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSsub (Finset.mem_filter.mp hS).1)
        have hxO := (Finset.mem_sdiff.mp hx).1
        have hwt13 : 13 ≤ l1Weight x := le_trans (by omega : 13 ≤ w3) (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).2, fun hL3 => ?_⟩
        have hle11 := hL3_wt_le11 _ hL3
        have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
          congr 1; ext i; simp [ind, supp]
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hL3_sub, hL4_card, hL3_card] at hc; omega
  have hcnt_O : ((Orem.image supp).filter fun S => ind S ∈ L4).card ≤ cntO3 := by
    dsimp only [cntO3]
    by_cases hw13 : 13 ≤ w3
    · simp only [hw13, ↓reduceIte]
      have hsub : ((Orem.image supp).filter fun S => ind S ∈ L4).image ind ⊆ L4 \ L3 := by
        intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
        have hxO := (Finset.mem_sdiff.mp hx).1
        have hwt13 : 13 ≤ l1Weight x := le_trans hw13 (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).2, fun hL3 => ?_⟩
        have hle11 := hL3_wt_le11 _ hL3
        have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
          congr 1; ext i; simp [ind, supp]
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hL3_sub, hL4_card, hL3_card] at hc; omega
    · simp only [hw13, ↓reduceIte]
      by_cases hw7 : 7 ≤ w3
      · simp only [hw7, ↓reduceIte]
        let U3 : Finset (Fin n → ZMod 2) := {suppVec (h3 0), suppVec (h3 1), suppVec (h3 2)}
        have hU3_sub : U3 ⊆ L4 := by
          intro u hu; simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> exact hu_mem_L4 _
        have hU3_card : U3.card = 3 := by
          dsimp only [U3]; rw [Finset.card_insert_of_notMem, Finset.card_pair hu12_ne]; simp [hu01_ne, hu02_ne]
        have hsub : ((Orem.image supp).filter fun S => ind S ∈ L4).image ind ⊆ L4 \ U3 := by
          intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
          have hxO := (Finset.mem_sdiff.mp hx).1
          have hwt7 : 7 ≤ l1Weight x := le_trans hw7 (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
          have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
            rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
            congr 1; ext i; simp [ind, supp]
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).2, fun hmem => ?_⟩
          simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with heq | heq | heq
          · have h := hwt_u 0; rw [← heq, hwt_ind, hh3_wt.1] at h; omega
          · have h := hwt_u 1; rw [← heq, hwt_ind, hh3_wt.2.1] at h; omega
          · have h := hwt_u 2; rw [← heq, hwt_ind, hh3_wt.2.2] at h; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hU3_sub, hL4_card, hU3_card] at hc; omega
      · simp only [hw7, ↓reduceIte]
        let U2 : Finset (Fin n → ZMod 2) := {suppVec (h3 0), suppVec (h3 1)}
        have hU2_sub : U2 ⊆ L4 := by
          intro u hu; simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact hu_mem_L4 _
        have hU2_card : U2.card = 2 := Finset.card_pair hu01_ne
        have hsub : ((Orem.image supp).filter fun S => ind S ∈ L4).image ind ⊆ L4 \ U2 := by
          intro u hu; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
          have hxO := (Finset.mem_sdiff.mp hx).1
          have hwt5 : 5 ≤ l1Weight x := le_trans hw3_ge5 (hh_greedy ⟨3, by omega⟩ x hxO fun hv =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxO, hv⟩))
          have hwt_ind : (Finset.univ.filter fun i : Fin n => ind (supp x) i ≠ 0).card = l1Weight x := by
            rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
            congr 1; ext i; simp [ind, supp]
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).2, fun hmem => ?_⟩
          simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with heq | heq
          · have h := hwt_u 0; rw [← heq, hwt_ind, hh3_wt.1] at h; omega
          · have h := hwt_u 1; rw [← heq, hwt_ind, hh3_wt.2.1] at h; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hind_inj, Finset.card_sdiff_of_subset hU2_sub, hL4_card, hU2_card] at hc; omega
  have haux := sumDedup335Aux_ofFn n w3 (fun a : Fin R => l1Weight (h a))
  set res := sumDedup335Aux n w3 seq 0 0 0 0 0
  rw [hw3_eq] at hka hkb hchk1 hchk2
  have hka' : 5 * 67108864 + res.1 ≤ 2 * dpScale30 := (ble_iff _ _).mp hka
  have hkb' : (5 * 67108864 + res.1) * d_num + (9 * 134217728 + res.2.1) * d_den ≤ 2 * dpScale30 * d_num :=
    (ble_iff _ _).mp hkb
  have hK_2d_num := lf2Scale30_sound hden hδ_ge hka' hkb'
  have hO_split : ∑ x ∈ O, wR (l1Weight x) = (∑ x ∈ O3, wR (l1Weight x)) + ∑ x ∈ Orem, wR (l1Weight x) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  change (∑ x ∈ O, wR (l1Weight x)) - (∑ x ∈ E, wR (l1Weight x)) ≤ δ
  by_cases hE4 : E3_4 = ∅
  · -- Case 1: `E3_4 = ∅`, ZERO `E` pairs spent on `O3` (`E3_spent = ∅`).
    obtain ⟨K, K3, Krem, E3pos, hK_eq, hK_disj, hK3_sub, hKrem_sub, _, hKrem_not3, _, hKrem_dbl, _, hE3pos_sub, hsplit_ineq⟩ :=
      support_dedup_split_V3 hv_pos hv_inj hδ_nn V3 ∅ (Finset.empty_subset _) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only at hK_eq hK_disj hK3_sub hKrem_sub hKrem_not3 hKrem_dbl hE3pos_sub hsplit_ineq
    have hKrem_bd : ∑ x ∈ Krem, wR (l1Weight x) ≤ ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
      rw [hKrem_dbl wR]
      have h1 := dedup_layer_sum_le hR4 hRn hh_O hh_li hh_span hh_greedy hδ_nn 0 (Krem.image supp)
        (Finset.image_subset_image hKrem_sub) cntK3 (hcnt_K _ (Finset.image_subset_image hKrem_sub) hKrem_not3)
      have hfil : (Krem.image supp).filter (fun S => 0 + S.card ≤ n) = Krem.image supp :=
        Finset.filter_true_of_mem fun S _ => by simpa using Finset.card_le_card (Finset.subset_univ S)
      rw [hfil] at h1; simp only [zero_add] at h1; refine le_trans h1 ?_
      have heq_rhs : ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
            ((if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (l1Weight (h a))) := by
        change (((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).1 : ℝ) * δ +
          ((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.1 : ℝ)) / (dpScale30 : ℝ) = _
        rw [haux.1, haux.2.1]
        simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hha_le : l1Weight (h a) ≤ 30 := by
          have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
          rw [← supp_card_eq_l1Weight hb]; have := Finset.card_le_card (Finset.subset_univ (supp (h a))); simp at this; omega
        have hws := wScaled30_eq hha_le δ; push_cast; rw [← hws]; ring
      rw [heq_rhs]; refine Finset.sum_le_sum fun a _ => ?_
      have hha_le : l1Weight (h a) ≤ n := by
        have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
        rw [← supp_card_eq_l1Weight hb]; simpa using Finset.card_le_card (Finset.subset_univ (supp (h a)))
      simp only [hha_le, ↓reduceIte]
      have hcnt_eq : (if a.1 = 3 then cntK3 else 2 ^ (a.1 - 1)) = (if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1)) := by
        dsimp only [cntK3]; by_cases h1 : a.1 = 3 <;> by_cases h2 : w3 ≤ 12 <;> simp [h1, h2]
      rw [hcnt_eq]
    have hK_le : ∑ x ∈ K, wR (l1Weight x) ≤ 2 * δ := by
      rw [hK_eq, Finset.sum_union hK_disj]
      have hK3_le : ∑ x ∈ K3, wR (l1Weight x) ≤ (5 / 8 : ℝ) * δ + 9 / 4 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hK3_sub fun _ _ _ => hwR_nn _) hO3_le_upper
      have hid : (((5 * 67108864 + res.1 : ℕ) : ℝ) * δ + ((9 * 134217728 + res.2.1 : ℕ) : ℝ)) / (dpScale30 : ℝ) =
          ((5 / 8 : ℝ) * δ + 9 / 4) + ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
        push_cast; norm_num [dpScale30]; ring
      linarith
    have hsp := hsplit_ineq hK_le
    have hE3p_emp : E3pos = ∅ := Finset.subset_empty.mp hE3pos_sub
    rw [hE3p_emp, Finset.sum_empty, add_zero, Finset.sdiff_empty] at hsp
    have hp1 := lfPasses30_sound hden hδ_ge hchk1
    have hid1 : (((37 * 8388608 + res.1 : ℕ) : ℝ) * δ + ((125 * 8388608 + res.2.1 : ℕ) : ℝ)) / (dpScale30 : ℝ) =
        ((37 / 64 : ℝ) * δ + 125 / 64) + ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
      push_cast; norm_num [dpScale30]; ring
    have hO3_le1 : ∑ x ∈ O3, wR (l1Weight x) ≤ (37 / 64 : ℝ) * δ + 125 / 64 := by rw [hO3_eq]; exact hT3.1 hE4
    linarith
  · -- Case 2: `E3_4 ≠ ∅`, spend ONE pair `{e0, -e0} ⊆ E3_4` of weight 4.
    obtain ⟨e0, he0⟩ := Finset.ne_empty_iff_nonempty.mp hE4
    have he0_T3 := (Finset.mem_filter.mp he0).1
    have he0_ne0 := (Finset.mem_filter.mp he0).2.1
    have he0_wt4 := (Finset.mem_filter.mp he0).2.2
    have he0_E : e0 ∈ E := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0_T3).1, he0_ne0, by rw [he0_wt4]; decide⟩
    have he0_neg : e0 ≠ -e0 := fun h => he0_ne0 (funext fun i => by
      have hi := congrFun h i; simp only [Pi.neg_apply] at hi; rw [Pi.zero_apply]; omega)
    have hneg_E : -e0 ∈ E := by
      have h1 := Finset.mem_filter.mp he0_E
      refine Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩, neg_ne_zero.mpr he0_ne0, ?_⟩
      · rcases (mem_ternaryRels.mp h1.1).1 i with h | h | h <;> simp [h]
      · have ho := (mem_ternaryRels.mp h1.1).2
        have hsum : ∑ i : Fin n, (-e0) i * (v i : ℤ) = -(∑ i : Fin n, e0 i * (v i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
        rw [hsum, ho, neg_zero]
      · have : l1Weight (-e0) = l1Weight e0 := by unfold l1Weight; simp [Int.natAbs_neg]
        rw [this]; exact h1.2.2
    let E3sp : Finset (Fin n → ℤ) := {e0, -e0}
    have hE3sp_sub : E3sp ⊆ E := by
      intro x hx; simp only [E3sp, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact he0_E; exact hneg_E
    have hE3sp_V3 : ∀ e ∈ E3sp, vecQ e ∈ V3 := fun e he => by
      simp only [E3sp, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Finset.mem_filter.mp he0_T3).2
      · have : vecQ (-e0) = -vecQ e0 := by funext i; simp [vecQ]
        rw [this]; exact V3.neg_mem (Finset.mem_filter.mp he0_T3).2
    have hE3sp_neg : ∀ e ∈ E3sp, -e ∈ E3sp := fun e he => by
      simp only [E3sp, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl; exact Or.inr rfl; exact Or.inl (neg_neg e0)
    obtain ⟨K, K3, Krem, E3pos, hK_eq, hK_disj, hK3_sub, hKrem_sub, _, hKrem_not3, _, hKrem_dbl, hE3pos_card, hE3pos_sub, hsplit_ineq⟩ :=
      support_dedup_split_V3 hv_pos hv_inj hδ_nn V3 E3sp hE3sp_sub hE3sp_V3 hE3sp_neg
    dsimp only at hK_eq hK_disj hK3_sub hKrem_sub hKrem_not3 hKrem_dbl hE3pos_card hE3pos_sub hsplit_ineq
    have hKrem_bd : ∑ x ∈ Krem, wR (l1Weight x) ≤ ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
      rw [hKrem_dbl wR]
      have h1 := dedup_layer_sum_le hR4 hRn hh_O hh_li hh_span hh_greedy hδ_nn 0 (Krem.image supp)
        (Finset.image_subset_image hKrem_sub) cntK3 (hcnt_K _ (Finset.image_subset_image hKrem_sub) hKrem_not3)
      have hfil : (Krem.image supp).filter (fun S => 0 + S.card ≤ n) = Krem.image supp :=
        Finset.filter_true_of_mem fun S _ => by simpa using Finset.card_le_card (Finset.subset_univ S)
      rw [hfil] at h1; simp only [zero_add] at h1; refine le_trans h1 ?_
      have heq_rhs : ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
            ((if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1) : ℕ) : ℝ) * (2 * wR (l1Weight (h a))) := by
        change (((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).1 : ℝ) * δ +
          ((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.1 : ℝ)) / (dpScale30 : ℝ) = _
        rw [haux.1, haux.2.1]
        simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hha_le : l1Weight (h a) ≤ 30 := by
          have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
          rw [← supp_card_eq_l1Weight hb]; have := Finset.card_le_card (Finset.subset_univ (supp (h a))); simp at this; omega
        have hws := wScaled30_eq hha_le δ; push_cast; rw [← hws]; ring
      rw [heq_rhs]; refine Finset.sum_le_sum fun a _ => ?_
      have hha_le : l1Weight (h a) ≤ n := by
        have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
        rw [← supp_card_eq_l1Weight hb]; simpa using Finset.card_le_card (Finset.subset_univ (supp (h a)))
      simp only [hha_le, ↓reduceIte]
      have hcnt_eq : (if a.1 = 3 then cntK3 else 2 ^ (a.1 - 1)) = (if a.1 = 3 ∧ w3 ≤ 12 then 5 else 2 ^ (a.1 - 1)) := by
        dsimp only [cntK3]; by_cases h1 : a.1 = 3 <;> by_cases h2 : w3 ≤ 12 <;> simp [h1, h2]
      rw [hcnt_eq]
    have hK_le : ∑ x ∈ K, wR (l1Weight x) ≤ 2 * δ := by
      rw [hK_eq, Finset.sum_union hK_disj]
      have hK3_le : ∑ x ∈ K3, wR (l1Weight x) ≤ (5 / 8 : ℝ) * δ + 9 / 4 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hK3_sub fun _ _ _ => hwR_nn _) hO3_le_upper
      have hid : (((5 * 67108864 + res.1 : ℕ) : ℝ) * δ + ((9 * 134217728 + res.2.1 : ℕ) : ℝ)) / (dpScale30 : ℝ) =
          ((5 / 8 : ℝ) * δ + 9 / 4) + ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) := by
        push_cast; norm_num [dpScale30]; ring
      linarith
    have hsp := hsplit_ineq hK_le
    have hE3sp_wt4 : ∀ e ∈ E3sp, l1Weight e = 4 := fun e he => by
      simp only [E3sp, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact he0_wt4
      · unfold l1Weight; simp [Int.natAbs_neg]; exact he0_wt4
    have hE3sp_sum : ∑ e ∈ E3sp, wR (l1Weight e) = 2 * wR 4 := by
      dsimp only [E3sp]; rw [Finset.sum_pair he0_neg, he0_wt4]
      have : l1Weight (-e0) = 4 := by unfold l1Weight; simp [Int.natAbs_neg]; exact he0_wt4
      rw [this]; ring
    have hE3pos_card1 : E3pos.card = 1 := by
      have h4 := hE3pos_card 4
      have hfil1 : E3pos.filter (fun e => l1Weight e = 4) = E3pos :=
        Finset.filter_true_of_mem fun e he => hE3sp_wt4 e (hE3pos_sub he)
      have hfil2 : E3sp.filter (fun e => l1Weight e = 4) = E3sp := Finset.filter_true_of_mem hE3sp_wt4
      rw [hfil1, hfil2, Finset.card_pair he0_neg] at h4; omega
    have hsh4_le :
        ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card) ≤
          ((res.2.2.1 : ℝ) * δ + (res.2.2.2 : ℝ)) / (dpScale30 : ℝ) := by
      have hrew : ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card) =
          ∑ S ∈ (Orem.image supp).filter (fun S => 4 + S.card ≤ n), 2 * wR (4 + S.card) := by
        calc ∑ e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => l1Weight e + S.card ≤ n), 2 * wR (l1Weight e + S.card)
            = ∑ _e ∈ E3pos, ∑ S ∈ (Orem.image supp).filter (fun S => 4 + S.card ≤ n), 2 * wR (4 + S.card) :=
              Finset.sum_congr rfl fun e he => by rw [hE3sp_wt4 e (hE3pos_sub he)]
          _ = ∑ S ∈ (Orem.image supp).filter (fun S => 4 + S.card ≤ n), 2 * wR (4 + S.card) := by
              rw [Finset.sum_const, hE3pos_card1, one_smul]
      rw [hrew]
      have h1 := dedup_layer_sum_le hR4 hRn hh_O hh_li hh_span hh_greedy hδ_nn 4 (Orem.image supp) le_rfl cntO3 hcnt_O
      refine le_trans h1 (le_of_eq ?_)
      change _ = (((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.2.1 : ℝ) * δ +
        ((sumDedup335Aux n w3 (List.ofFn fun a : Fin R => l1Weight (h a)) 0 0 0 0 0).2.2.2 : ℝ)) / (dpScale30 : ℝ)
      rw [haux.2.2.1, haux.2.2.2]
      simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hle : 4 + l1Weight (h a) ≤ n
      · simp only [hle, ↓reduceIte]
        have hws := wScaled30_eq (by omega : 4 + l1Weight (h a) ≤ 30) δ
        dsimp only [cntO3]; rw [← hws]; push_cast; ring
      · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, zero_div]
    have hE_split : ∑ e ∈ E, wR (l1Weight e) = (∑ e ∈ E3sp, wR (l1Weight e)) + ∑ e ∈ E \ E3sp, wR (l1Weight e) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3sp_sub]
    have hO3_le2 : ∑ x ∈ O3, wR (l1Weight x) ≤ (40 / 64 : ℝ) * δ + 144 / 64 := by rw [hO3_eq]; exact (hT3.2 hE4).1
    have hw4_eq : 2 * wR 4 = (8 / 64 : ℝ) * δ + 32 / 64 := by dsimp only [wR]; norm_num; ring
    have hp2 := lfPasses30_sound hden hδ_ge hchk2
    have hid2 : (((268435456 + res.1 + res.2.2.1 : ℕ) : ℝ) * δ + ((7 * 134217728 + res.2.1 + res.2.2.2 : ℕ) : ℝ)) / (dpScale30 : ℝ) =
        ((1 / 2 : ℝ) * δ + 7 / 4) + ((res.1 : ℝ) * δ + (res.2.1 : ℝ)) / (dpScale30 : ℝ) +
        ((res.2.2.1 : ℝ) * δ + (res.2.2.2 : ℝ)) / (dpScale30 : ℝ) := by
      push_cast; norm_num [dpScale30]; ring
    linarith

private lemma checkSeqGen_20_sound {R n : ℕ} (hn20 : n ≤ 20) (hR1 : 1 ≤ R) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (T : ℕ)
    (hno_det_full : ∀ (g : Fin R → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
      LinearIndependent ℝ (fun a => vecR (g a)) →
      Submodule.span ℝ (Set.range fun a => vecR (g a)) =
        Submodule.span ℝ (Set.range fun a => vecR (h a)) →
      (T : ℝ) < (gramMat (fun a => vecR (g a))).det)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeqGen_20 n (List.ofFn fun a : Fin R => l1Weight (h a)) T d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let s1 := l1Weight (h ⟨0, hR1⟩)
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  have hs1_odd : Odd s1 := (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).2
  have hs1_ge3 : 3 ≤ s1 := by
    have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1
    have h0ne : h ⟨0, hR1⟩ ≠ 0 := by
      rintro h0'; have ho := hs1_odd; simp [s1, h0', l1Weight_zero] at ho
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
  have hs1_le_n : s1 ≤ n := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1).1)
  have hs1_getD : listGetD seq 0 0 = s1 := listGetD_ofFn (fun a : Fin R => l1Weight (h a)) hR1
  let LR := oddCosets h
  let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  let nOdd := buildNOdd20 seq n
  let gSet := (evenList20 (n - s1)).filter fun j =>
    let (aa, ab) := aCoeffGen20 seq n j
    lfLeDlo aa ab (wScaledA20 j) (wScaledB20 j) d_num d_den
  let tbl := buildCosetTable20 seq nOdd n s1 gSet
  let Une := LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
  let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
  have hO_part : ∑ x ∈ O, wfn (l1Weight x) =
      ∑ u ∈ Une, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp only [Une, Finset.mem_biUnion, Finset.mem_filter]; constructor
      · intro hx
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
        refine ⟨suppVec x, ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hx, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hx).2⟩,
          ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩, hx, rfl⟩
      · rintro ⟨u, ⟨_, _⟩, hxO, _⟩; exact hxO
    · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcoset_all : ∀ u ∈ Une,
      ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
        (((cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℝ) * δ +
         ((cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) +
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
          ((E_wt j).card : ℝ) * wfn (wt u) := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
    have hx₀O := (Finset.mem_filter.mp hx₀).1
    have hwt_u : wt u = l1Weight x₀ := by rw [← (Finset.mem_filter.mp hx₀).2, hwt_eq_l1 x₀ hx₀O]
    have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
    have hs3 : 3 ≤ wt u := by
      rw [hwt_u]
      have hne0 : x₀ ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hx₀O).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
    have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    exact cosetEntry20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
      hR1 gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
      (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
  let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
  have hG_cancel : ∀ j ∈ Gfin, ∑ u ∈ Une.filter (fun u => j + s1 ≤ wt u), wfn (wt u) ≤ wfn j := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj4, hjg⟩
    have hj_mem := List.mem_filter.mp hjg
    have hj_le : j ≤ n - s1 := ((mem_evenList20 (by omega : n - s1 ≤ 20) j).mp hj_mem.1).2.2
    have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
    have haGen := aCoeffGen20_sound hn20 hRn hv_pos hv_inj hh_O hh_li hh_greedy hR1 hδ_nn j hj4
    dsimp only at haGen
    have hset_eq : Une.filter (fun u => j + s1 ≤ wt u) =
        LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + s1 ≤ wt u) := by
      ext u; simp [Une, and_assoc]
    rw [hset_eq]
    have h2le : ∑ u ∈ LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + s1 ≤ wt u),
        2 * wfn (wt u) ≤ 2 * wfn j := by
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
      rw [wScaled20_eq (by omega) (by omega) δ] at hdiv; exact le_trans haGen hdiv
    rw [← Finset.mul_sum] at h2le; linarith only [h2le]
  have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
        ((E_wt j).card : ℝ) * wfn (wt u) =
      ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + s1 ≤ wt u), wfn (wt u) := by
    have h1 : ∀ u ∈ Une,
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
          ((E_wt j).card : ℝ) * wfn (wt u) =
        ∑ j ∈ Gfin, if j + s1 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
  have hE_lb : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j ≤ ∑ x ∈ E, wfn (l1Weight x) := by
    let E_gwt : ℕ → Finset (Fin n → ℤ) := fun j => E.filter fun x => l1Weight x = j
    have hEq_card : ∀ j ∈ Gfin, (E_wt j).card = (E_gwt j).card := fun j hj => by
      congr 1; ext x; simp only [E_wt, E_gwt, E, Finset.mem_filter]; constructor
      · rintro ⟨hxR, hx0, hxw⟩; exact ⟨⟨hxR, hx0, hxw.symm ▸ (Finset.mem_filter.mp hj).2.1⟩, hxw⟩
      · rintro ⟨⟨hxR, hx0, _⟩, hxw⟩; exact ⟨hxR, hx0, hxw⟩
    have hsub : Gfin.biUnion E_gwt ⊆ E := fun x hx => by
      obtain ⟨_, _, hxj⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxj).1
    have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) E_gwt := fun j₁ _ j₂ _ hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j
        = ∑ j ∈ Gfin, ((E_gwt j).card : ℝ) * wfn j := Finset.sum_congr rfl fun j hj => by rw [hEq_card j hj]
      _ = ∑ j ∈ Gfin, ∑ x ∈ E_gwt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
          symm; calc ∑ x ∈ E_gwt j, wfn (l1Weight x)
              = ∑ _x ∈ E_gwt j, wfn j := Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
            _ = ((E_gwt j).card : ℝ) * wfn j := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ Gfin.biUnion E_gwt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwfn_nn _
  have hmaster : (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤
      ∑ u ∈ Une, (((cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℝ) * δ +
        ((cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) := by
    have h1 := Finset.sum_le_sum hcoset_all
    rw [← hO_part, Finset.sum_add_distrib, hswap] at h1
    have h2 : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + s1 ≤ wt u), wfn (wt u) ≤
        ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG_cancel j hj) (Nat.cast_nonneg _)
    linarith only [h1, h2, hE_lb]
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu; rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩; refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
  have hLsub_0 : Lsub 0 (Nat.zero_le R) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    rcases (mem_oddCosets.mp hu) with ⟨hz, hp⟩; obtain ⟨z, hz_in, rfl⟩ := mem_mod2Lattice.mp hz
    have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hz_in
    have hz0 : z = 0 := by funext i; have := congrFun hz_in i; dsimp [vecQ] at this; exact_mod_cast this
    rw [hz0, suppVec_zero] at hp; simp [mod2Parity] at hp
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hUne_part : Une = (Finset.univ : Finset (Fin R)).biUnion Ulay := by
    ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_sdiff]; constructor
    · intro hu
      have huLR : u ∈ Lsub R le_rfl := (Finset.mem_filter.mp hu).1
      have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huLR⟩
      set kmin := Nat.find hex
      obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
      have hkmin_pos : 0 < kmin := by
        by_contra h0; push Not at h0
        have heq0 : kmin = 0 := by omega
        have : Lsub kmin hkmin_le = ∅ := (hLsub_eq hkmin_le (Nat.zero_le R) heq0).trans hLsub_0
        rw [this] at hu_in; exact Finset.notMem_empty u hu_in
      have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
        Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
      refine ⟨⟨kmin - 1, by omega⟩, hu, ?_, hnot_prev⟩
      rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]; exact hu_in
    · rintro ⟨a, hu, _, _⟩; exact hu
  have hdisj_lay : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R)) Ulay := by
    intro a _ b _ hab; change Disjoint (Ulay a) (Ulay b)
    rw [Finset.disjoint_left]; intro u hua hub
    have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
    have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
    · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
  have hUlay_card : ∀ a : Fin R, (Ulay a).card ≤ if a.1 = 0 then 1 else 2 ^ (a.1 - 1) := by
    intro a; have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
      hLsub_card (a.1 + 1) (by omega) (by omega)] at hc
    by_cases ha0 : a.1 = 0
    · have h0e : Lsub a.1 (by omega) = ∅ := (hLsub_eq (by omega) (Nat.zero_le R) ha0).trans hLsub_0
      rw [h0e, Finset.card_empty, ha0] at hc; simpa [ha0] using hc
    · rw [hLsub_card a.1 (by omega) (by omega)] at hc
      simp only [ha0, ↓reduceIte, Nat.add_sub_cancel] at hc ⊢
      have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
        have : a.1 = (a.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      omega
  have hUlay_entry_le : ∀ (a : Fin R) (u : Fin n → ZMod 2), u ∈ Ulay a → ∀ loS, loS ≤ wt u →
      (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤ (bestCosetFromTable tbl loS).1 ∧
      (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤ (bestCosetFromTable tbl loS).2 := by
    intro a u hu loS hlo
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hxO := (Finset.mem_filter.mp hx).1; have hxu := (Finset.mem_filter.mp hx).2
    have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
    have hwt3 : 3 ≤ wt u := by
      rw [← hxu, hwt_eq_l1 x hxO]
      have hne0 : x ≠ 0 := by rintro rfl; have ho := (Finset.mem_filter.mp hxO).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
    have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    have hmem_tbl : (wt u, (cosetEntry20 seq nOdd s1 gSet (wt u)).1, (cosetEntry20 seq nOdd s1 gSet (wt u)).2) ∈ tbl :=
      List.mem_map.mpr ⟨wt u, (mem_oddList20 hn20 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
    exact bestCosetGo_mem_le loS tbl 0 0 hmem_tbl hlo
  have hUlay_wt_ge : ∀ (a : Fin R) (u : Fin n → ZMod 2), u ∈ Ulay a → l1Weight (h a) ≤ wt u := by
    intro a u hu
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hxO := (Finset.mem_filter.mp hx).1; have hxu := (Finset.mem_filter.mp hx).2
    have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
    have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
      intro hin; apply hnot
      have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
      exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
        hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
    rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
  unfold checkSeqGen_20 at hchk
  change (let s1' := listGetD seq 0 0; _) = true at hchk
  dsimp only at hchk; rw [hs1_getD] at hchk
  let vLoFn : Fin R → ℕ × ℕ := fun a => bestCosetFromTable tbl (l1Weight (h a))
  have hvLo_eq : seq.map (fun sk => bestCosetFromTable tbl sk) = List.ofFn vLoFn := by
    dsimp only [seq, vLoFn]; rw [List.map_ofFn]; rfl
  change (if lfPasses20 (sumBaseGen20 (seq.map fun sk => bestCosetFromTable tbl sk) 1 0 0).1
            (sumBaseGen20 (seq.map fun sk => bestCosetFromTable tbl sk) 1 0 0).2 d_num d_den then true
          else if Nat.ble seq.length 1 then false
          else trySchurW0_20 n seq T d_num d_den s1 tbl (seq.map fun sk => bestCosetFromTable tbl sk) s1 10) = true at hchk
  rw [hvLo_eq] at hchk
  cases hbase : lfPasses20 (sumBaseGen20 (List.ofFn vLoFn) 1 0 0).1 (sumBaseGen20 (List.ofFn vLoFn) 1 0 0).2 d_num d_den
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hchk
    have hlenR : seq.length = R := by simp [seq]
    rw [hlenR] at hchk
    cases hRle1 : Nat.ble R 1
    · simp only [hRle1, Bool.false_eq_true, ↓reduceIte] at hchk
      have hR2 : 2 ≤ R := by have := (ble_iff R 1).not.mp (by simp [hRle1]); omega
      obtain ⟨W0, hW0_odd, _, _, hschur_chk⟩ := trySchurW0_20_spec n seq T d_num d_den s1 tbl (List.ofFn vLoFn) s1 10 hs1_odd hchk
      unfold checkSeqSchurW0_20 at hschur_chk
      have hseq_cons : seq = s1 :: List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)) := by
        apply List.ext_getElem; · simp [seq]; omega
        · intro idx h1 h2; cases idx with | zero => simp [seq, s1] | succ m => simp [seq]
      have hvLo_cons : List.ofFn vLoFn = vLoFn ⟨0, hR1⟩ :: List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩) := by
        apply List.ext_getElem; · simp; omega
        · intro idx h1 h2; cases idx with | zero => simp | succ m => simp
      set kw0 := countLe seq W0
      dsimp only at hschur_chk
      have hchk' : lfPasses20
          ((vLoFn ⟨0, hR1⟩).1 +
            (schurCollect20 seq T s1 W0 kw0 tbl
              (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
              (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).1 +
            abelCapSumAux
              (schurCollect20 seq T s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.1
              (suffixMaxList (schurCollect20 seq T s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.2.1))
          ((vLoFn ⟨0, hR1⟩).2 +
            (schurCollect20 seq T s1 W0 kw0 tbl
              (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
              (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.1 +
            abelCapSumAux
              (schurCollect20 seq T s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.1
              (suffixMaxList (schurCollect20 seq T s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.2.2))
          d_num d_den = true := by
        have h1 := hschur_chk; rw [hseq_cons, hvLo_cons] at h1; dsimp only at h1; rw [← hseq_cons] at h1; exact h1
      have hpass := lfPasses20_sound hden hδ_ge hchk'
      have hsc := schurCollect20_spec seq T s1 W0 kw0 tbl 2
        (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩))
        (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)
      dsimp only at hsc
      let Pfn : Fin (R - 1) → ℕ := fun i => ((Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0).card
      let Plist := List.ofFn Pfn
      let capsList := List.ofFn (fun i : Fin (R - 1) => schurCapKFull seq T s1 W0 (2 + i.1) kw0)
      let dAList := List.ofFn (fun i : Fin (R - 1) =>
        (vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1)
      let dBList := List.ofFn (fun i : Fin (R - 1) =>
        (vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2)
      have hP_prefix : ∀ m (hm : m < capsList.length), (Plist.take (m + 1)).sum ≤ capsList[m] := by
        intro m hm
        have hmR : m < R - 1 := by simpa [capsList] using hm
        have htake_sum : (Plist.take (m + 1)).sum = ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩ := by
          have htk : Plist.take (m + 1) = List.ofFn (fun i : Fin (m + 1) => Pfn ⟨i.1, by omega⟩) := by
            apply List.ext_getElem; · simp [Plist]; omega
            · intro j h1 h2; simp only [Plist, List.getElem_take, List.getElem_ofFn]
          rw [htk, List.sum_ofFn]
        rw [htake_sum]
        have hcap_val : capsList[m] = schurCapKFull seq T s1 W0 (2 + m) kw0 := by simp [capsList]
        rw [hcap_val]
        let S_m := (Lsub (2 + m) (by omega)).filter fun u =>
          u ≠ suppVec (h ⟨0, hR1⟩) ∧ ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0
        have hL1_eq : Lsub 1 hR1 = {suppVec (h ⟨0, hR1⟩)} := by
          have hmem : suppVec (h ⟨0, hR1⟩) ∈ Lsub 1 hR1 := by
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1).1
            exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, hR1⟩, Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩, rfl⟩,
              (mod2Parity_eq_one_iff_odd hbox).mpr hs1_odd⟩
          exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
            (by rw [Finset.card_singleton, hLsub_card 1 le_rfl hR1]; norm_num)).symm
        have hsub_union : (Finset.univ : Finset (Fin (m + 1))).biUnion
            (fun i => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0) ⊆ S_m := by
          intro u hu
          obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
          have hu_lay := (Finset.mem_filter.mp hui).1; have hu_W0 := (Finset.mem_filter.mp hui).2
          have hu_Une := (Finset.mem_inter.mp hu_lay).1; have hu_sdiff := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu_lay).2
          have hu_in_m : u ∈ Lsub (2 + m) (by omega) :=
            hLsub_mono (i.1 + 2) (2 + m) (by omega) (by omega) (by omega) hu_sdiff.1
          have hu_ne_u0 : u ≠ suppVec (h ⟨0, hR1⟩) := by
            intro heq; apply hu_sdiff.2
            have hu1 : u ∈ Lsub 1 hR1 := by rw [hL1_eq, heq]; exact Finset.mem_singleton_self _
            exact hLsub_mono 1 (i.1 + 1) hR1 (by omega) (by omega) hu1
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu_Une).2
          have hxO := (Finset.mem_filter.mp hx).1; have hxu := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨hu_in_m, hu_ne_u0, x, hxO, hxu, ?_⟩
          rwa [← hwt_eq_l1 x hxO, hxu]
        have hdisj_i : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1)))
            (fun i : Fin (m + 1) => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0) := by
          intro i₁ _ i₂ _ hne; change Disjoint _ _
          have hd := hdisj_lay (Finset.mem_univ ⟨i₁.1 + 1, by omega⟩) (Finset.mem_univ ⟨i₂.1 + 1, by omega⟩)
            (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
        have hcard_le : ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩ ≤ S_m.card := by
          calc ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩
              = ((Finset.univ : Finset (Fin (m + 1))).biUnion
                  (fun i => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0)).card := (Finset.card_biUnion hdisj_i).symm
            _ ≤ S_m.card := Finset.card_le_card hsub_union
        exact le_trans hcard_le
          (schur_m1_or_low_det_full hRn hh_O hh_li hh_mono hh_span hh_greedy T hno_det_full W0 (2 + m) (by omega) (by omega))
      have hA_bound : ∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤
          (vLoFn ⟨0, hR1⟩).1 +
          (∑ i : Fin (R - 1), 2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) +
          abelCapSumAux capsList (suffixMaxList dAList) := by
        rw [hUne_part, Finset.sum_biUnion hdisj_lay]
        have h0_le : ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤ (vLoFn ⟨0, hR1⟩).1 := by
          calc ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).1
              ≤ ∑ _u ∈ Ulay ⟨0, hR1⟩, (vLoFn ⟨0, hR1⟩).1 := Finset.sum_le_sum fun u hu =>
                (hUlay_entry_le ⟨0, hR1⟩ u hu _ (hUlay_wt_ge ⟨0, hR1⟩ u hu)).1
            _ = (Ulay ⟨0, hR1⟩).card * (vLoFn ⟨0, hR1⟩).1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * (vLoFn ⟨0, hR1⟩).1 := Nat.mul_le_mul_right _ (by simpa using hUlay_card ⟨0, hR1⟩)
            _ = (vLoFn ⟨0, hR1⟩).1 := one_mul _
        have hsucc_le : ∀ i : Fin (R - 1),
            ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤
              2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1 +
              Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) := by
          intro i
          let a : Fin R := ⟨i.1 + 1, by omega⟩
          let lo := (vLoFn a).1
          let hi := (bestCosetFromTable tbl (max (l1Weight (h a)) (W0 + 2))).1
          have hhi_le : hi ≤ lo := (bestCosetFromTable_anti tbl (le_max_left (l1Weight (h a)) (W0 + 2))).1
          rw [← Finset.sum_filter_add_sum_filter_not (Ulay a) (fun u => wt u ≤ W0)]
          have h1 : ∑ u ∈ (Ulay a).filter (fun u => wt u ≤ W0), (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤ Pfn i * lo := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => wt u ≤ W0), lo := Finset.sum_le_sum fun u hu =>
                  (hUlay_entry_le a u (Finset.mem_filter.mp hu).1 _ (hUlay_wt_ge a u (Finset.mem_filter.mp hu).1)).1
              _ = Pfn i * lo := by rw [Finset.sum_const, smul_eq_mul]
          have h2 : ∑ u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤
              ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), hi := Finset.sum_le_sum fun u hu => by
                  have hua := (Finset.mem_filter.mp hu).1
                  have hgt : W0 < wt u := by have := (Finset.mem_filter.mp hu).2; omega
                  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hua).1).2
                  have hodd_u : Odd (wt u) := by
                    rw [← (Finset.mem_filter.mp hx).2, hwt_eq_l1 x (Finset.mem_filter.mp hx).1]
                    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                  have hW2 : W0 + 2 ≤ wt u := by rcases hW0_odd with ⟨m1, hm1⟩; rcases hodd_u with ⟨m2, hm2⟩; omega
                  exact (hUlay_entry_le a u hua _ (max_le (hUlay_wt_ge a u hua) hW2)).1
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          have hc_eq : (Ulay a).card = Pfn i + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card :=
            (Finset.card_filter_add_card_filter_not (s := Ulay a) (fun u => wt u ≤ W0)).symm
          have hca := hUlay_card a
          have hca' : (Ulay a).card ≤ 2 ^ (2 + i.1 - 2) := by
            simpa [a, eq_false (Nat.succ_ne_zero i.1), show 2 + i.1 - 2 = i.1 from by omega] using hca
          have hm1 : Pfn i * lo + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi ≤
              2 ^ (2 + i.1 - 2) * hi + Pfn i * (lo - hi) := by
            have hstep : ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card ≤ 2 ^ (2 + i.1 - 2) - Pfn i := by omega
            have hle_p : Pfn i ≤ 2 ^ (2 + i.1 - 2) := by omega
            calc Pfn i * lo + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi
                ≤ Pfn i * lo + (2 ^ (2 + i.1 - 2) - Pfn i) * hi := by
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right hi hstep) _
              _ = 2 ^ (2 + i.1 - 2) * hi + Pfn i * (lo - hi) := by
                  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
                  have : Pfn i * hi ≤ Pfn i * lo := Nat.mul_le_mul_left _ hhi_le
                  have : Pfn i * hi ≤ 2 ^ (2 + i.1 - 2) * hi := Nat.mul_le_mul_right _ hle_p
                  omega
          exact le_trans (Nat.add_le_add h1 h2) hm1
        have hpart_sum : (∑ a : Fin R, ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd s1 gSet (wt u)).1) =
            (∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).1) +
            ∑ i : Fin (R - 1), ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hR1⟩)]
          congr 1
          refine Finset.sum_bij (fun a ha => (⟨a.1 - 1, by
              have hne := (Finset.mem_erase.mp ha).1; have hne0 : a.1 ≠ 0 := fun h0 => hne (Fin.ext h0); omega⟩ : Fin (R - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb heq => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              have hb0 : b.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
              have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun i _ => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩, Fin.ext rfl⟩)
            (fun a ha => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              exact congrArg (fun x : Fin R => ∑ u ∈ Ulay x, (cosetEntry20 seq nOdd s1 gSet (wt u)).1) (Fin.ext (by dsimp; omega)))
        have hzip_eq : (List.zipWith (· * ·) Plist dAList).sum =
            ∑ i : Fin (R - 1), Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) := by
          have hz : List.zipWith (· * ·) Plist dAList =
              List.ofFn (fun i : Fin (R - 1) => Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1)) := by
            apply List.ext_getElem; · simp [Plist, dAList]
            · intro j h1 h2; simp [Plist, dAList]
          rw [hz, List.sum_ofFn]
        have habel := abel_sum_cap Plist capsList dAList (by simp [Plist, capsList]) (by simp [dAList, capsList]) hP_prefix
        have hsum_succ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (R - 1)))) fun i _ => hsucc_le i
        rw [Finset.sum_add_distrib, ← hzip_eq] at hsum_succ; omega
      have hB_bound : ∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤
          (vLoFn ⟨0, hR1⟩).2 +
          (∑ i : Fin (R - 1), 2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) +
          abelCapSumAux capsList (suffixMaxList dBList) := by
        rw [hUne_part, Finset.sum_biUnion hdisj_lay]
        have h0_le : ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤ (vLoFn ⟨0, hR1⟩).2 := by
          calc ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).2
              ≤ ∑ _u ∈ Ulay ⟨0, hR1⟩, (vLoFn ⟨0, hR1⟩).2 := Finset.sum_le_sum fun u hu =>
                (hUlay_entry_le ⟨0, hR1⟩ u hu _ (hUlay_wt_ge ⟨0, hR1⟩ u hu)).2
            _ = (Ulay ⟨0, hR1⟩).card * (vLoFn ⟨0, hR1⟩).2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * (vLoFn ⟨0, hR1⟩).2 := Nat.mul_le_mul_right _ (by simpa using hUlay_card ⟨0, hR1⟩)
            _ = (vLoFn ⟨0, hR1⟩).2 := one_mul _
        have hsucc_le : ∀ i : Fin (R - 1),
            ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤
              2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2 +
              Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) := by
          intro i
          let a : Fin R := ⟨i.1 + 1, by omega⟩
          let lo := (vLoFn a).2
          let hi := (bestCosetFromTable tbl (max (l1Weight (h a)) (W0 + 2))).2
          have hhi_le : hi ≤ lo := (bestCosetFromTable_anti tbl (le_max_left (l1Weight (h a)) (W0 + 2))).2
          rw [← Finset.sum_filter_add_sum_filter_not (Ulay a) (fun u => wt u ≤ W0)]
          have h1 : ∑ u ∈ (Ulay a).filter (fun u => wt u ≤ W0), (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤ Pfn i * lo := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => wt u ≤ W0), lo := Finset.sum_le_sum fun u hu =>
                  (hUlay_entry_le a u (Finset.mem_filter.mp hu).1 _ (hUlay_wt_ge a u (Finset.mem_filter.mp hu).1)).2
              _ = Pfn i * lo := by rw [Finset.sum_const, smul_eq_mul]
          have h2 : ∑ u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤
              ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), hi := Finset.sum_le_sum fun u hu => by
                  have hua := (Finset.mem_filter.mp hu).1
                  have hgt : W0 < wt u := by have := (Finset.mem_filter.mp hu).2; omega
                  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hua).1).2
                  have hodd_u : Odd (wt u) := by
                    rw [← (Finset.mem_filter.mp hx).2, hwt_eq_l1 x (Finset.mem_filter.mp hx).1]
                    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                  have hW2 : W0 + 2 ≤ wt u := by rcases hW0_odd with ⟨m1, hm1⟩; rcases hodd_u with ⟨m2, hm2⟩; omega
                  exact (hUlay_entry_le a u hua _ (max_le (hUlay_wt_ge a u hua) hW2)).2
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          have hc_eq : (Ulay a).card = Pfn i + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card :=
            (Finset.card_filter_add_card_filter_not (s := Ulay a) (fun u => wt u ≤ W0)).symm
          have hca := hUlay_card a
          have hca' : (Ulay a).card ≤ 2 ^ (2 + i.1 - 2) := by
            simpa [a, eq_false (Nat.succ_ne_zero i.1), show 2 + i.1 - 2 = i.1 from by omega] using hca
          have hm1 : Pfn i * lo + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi ≤
              2 ^ (2 + i.1 - 2) * hi + Pfn i * (lo - hi) := by
            have hstep : ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card ≤ 2 ^ (2 + i.1 - 2) - Pfn i := by omega
            have hle_p : Pfn i ≤ 2 ^ (2 + i.1 - 2) := by omega
            calc Pfn i * lo + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi
                ≤ Pfn i * lo + (2 ^ (2 + i.1 - 2) - Pfn i) * hi := by
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right hi hstep) _
              _ = 2 ^ (2 + i.1 - 2) * hi + Pfn i * (lo - hi) := by
                  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
                  have : Pfn i * hi ≤ Pfn i * lo := Nat.mul_le_mul_left _ hhi_le
                  have : Pfn i * hi ≤ 2 ^ (2 + i.1 - 2) * hi := Nat.mul_le_mul_right _ hle_p
                  omega
          exact le_trans (Nat.add_le_add h1 h2) hm1
        have hpart_sum : (∑ a : Fin R, ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd s1 gSet (wt u)).2) =
            (∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).2) +
            ∑ i : Fin (R - 1), ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hR1⟩)]
          congr 1
          refine Finset.sum_bij (fun a ha => (⟨a.1 - 1, by
              have hne := (Finset.mem_erase.mp ha).1; have hne0 : a.1 ≠ 0 := fun h0 => hne (Fin.ext h0); omega⟩ : Fin (R - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb heq => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              have hb0 : b.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
              have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun i _ => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩, Fin.ext rfl⟩)
            (fun a ha => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              exact congrArg (fun x : Fin R => ∑ u ∈ Ulay x, (cosetEntry20 seq nOdd s1 gSet (wt u)).2) (Fin.ext (by dsimp; omega)))
        have hzip_eq : (List.zipWith (· * ·) Plist dBList).sum =
            ∑ i : Fin (R - 1), Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) := by
          have hz : List.zipWith (· * ·) Plist dBList =
              List.ofFn (fun i : Fin (R - 1) => Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2)) := by
            apply List.ext_getElem; · simp [Plist, dBList]
            · intro j h1 h2; simp [Plist, dBList]
          rw [hz, List.sum_ofFn]
        have habel := abel_sum_cap Plist capsList dBList (by simp [Plist, capsList]) (by simp [dBList, capsList]) hP_prefix
        have hsum_succ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (R - 1)))) fun i _ => hsucc_le i
        rw [Finset.sum_add_distrib, ← hzip_eq] at hsum_succ; omega
      rw [hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2] at hpass
      have hA_R := (Nat.cast_le (α := ℝ)).mpr hA_bound
      have hB_R := (Nat.cast_le (α := ℝ)).mpr hB_bound
      have hsum_id : ∑ u ∈ Une,
          (((cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) =
          (((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
           ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
        simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
      have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
      have hdiv_le : (((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
          ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) ≤
          ((((vLoFn ⟨0, hR1⟩).1 +
            (∑ i : Fin (R - 1), 2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) +
            abelCapSumAux capsList (suffixMaxList dAList) : ℕ) : ℝ) * δ +
           (((vLoFn ⟨0, hR1⟩).2 +
            (∑ i : Fin (R - 1), 2 ^ (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) +
            abelCapSumAux capsList (suffixMaxList dBList) : ℕ) : ℝ)) / (dpScale20 : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hA_R, hB_R, hδ_nn]) (le_of_lt hS)
      change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
      dsimp only [capsList, dAList, dBList] at hdiv_le
      linarith only [hmaster, hsum_id, hdiv_le, hpass]
    · simp [hRle1] at hchk
  · have hpass := lfPasses20_sound hden hδ_ge hbase
    have hsb := sumBaseGen20_ofFn vLoFn
    have hA_bound : ∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 ≤ (sumBaseGen20 (List.ofFn vLoFn) 1 0 0).1 := by
      rw [hUne_part, Finset.sum_biUnion hdisj_lay, hsb.1]
      refine Finset.sum_le_sum fun a _ => ?_
      calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd s1 gSet (wt u)).1
          ≤ ∑ _u ∈ Ulay a, (vLoFn a).1 := Finset.sum_le_sum fun u hu =>
            (hUlay_entry_le a u hu _ (hUlay_wt_ge a u hu)).1
        _ = (Ulay a).card * (vLoFn a).1 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * (vLoFn a).1 := Nat.mul_le_mul_right _ (hUlay_card a)
    have hB_bound : ∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 ≤ (sumBaseGen20 (List.ofFn vLoFn) 1 0 0).2 := by
      rw [hUne_part, Finset.sum_biUnion hdisj_lay, hsb.2]
      refine Finset.sum_le_sum fun a _ => ?_
      calc ∑ u ∈ Ulay a, (cosetEntry20 seq nOdd s1 gSet (wt u)).2
          ≤ ∑ _u ∈ Ulay a, (vLoFn a).2 := Finset.sum_le_sum fun u hu =>
            (hUlay_entry_le a u hu _ (hUlay_wt_ge a u hu)).2
        _ = (Ulay a).card * (vLoFn a).2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (if a.1 = 0 then 1 else 2 ^ (a.1 - 1)) * (vLoFn a).2 := Nat.mul_le_mul_right _ (hUlay_card a)
    have hA_R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) ≤
        ((sumBaseGen20 (List.ofFn vLoFn) 1 0 0).1 : ℝ) := by exact_mod_cast hA_bound
    have hB_R : ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ) ≤
        ((sumBaseGen20 (List.ofFn vLoFn) 1 0 0).2 : ℝ) := by exact_mod_cast hB_bound
    have hsum_id : ∑ u ∈ Une,
        (((cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale20 : ℝ) =
        (((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
         ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) := by
      simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]; simp only [Nat.cast_sum]
    have hS : (0 : ℝ) < (dpScale20 : ℝ) := by norm_num [dpScale20]
    have hdiv_le : (((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
        ((∑ u ∈ Une, (cosetEntry20 seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale20 : ℝ) ≤
        (((sumBaseGen20 (List.ofFn vLoFn) 1 0 0).1 : ℝ) * δ +
         ((sumBaseGen20 (List.ofFn vLoFn) 1 0 0).2 : ℝ)) / (dpScale20 : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [hA_R, hB_R, hδ_nn]) (le_of_lt hS)
    change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
    linarith only [hmaster, hsum_id, hdiv_le, hpass]

/-- Soundness of `checkSeqRR_20`: if `checkSeqRR_20 a T d_num d_den seq = true`, then either
there exists a full-rank `ternaryRels v` basis `g` of `span_ℝ h` with `det Gram(g) ≤ T`,
or `Riesz(O) - Riesz(E) ≤ δ`. -/
theorem checkSeqRR_20_sound {R a : ℕ} (hR1 : 1 ≤ R) (hRa : R ≤ a)
    {d_num d_den T : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ) (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin a → ℤ}
    (hh_O : ∀ k : Fin R, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin R, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hno_det_full : ∀ (g : Fin R → Fin a → ℤ), (∀ k, g k ∈ ternaryRels v) →
      LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) →
      (T : ℝ) < (gramMat (fun k => vecR (g k))).det)
    (hchk : checkSeqRR_20 a T d_num d_den (List.ofFn fun k : Fin R => l1Weight (h k)) = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  let seq := List.ofFn (fun k : Fin R => l1Weight (h k))
  unfold checkSeqRR_20 at hchk
  change (if (Nat.ble 3 a && Nat.ble a 20) = true then _ else false) = true at hchk
  by_cases ha_rng : (Nat.ble 3 a && Nat.ble a 20) = true
  · simp only [ha_rng, ↓reduceIte] at hchk
    rw [Bool.and_eq_true, ble_iff, ble_iff] at ha_rng
    obtain ⟨ha3, ha20⟩ := ha_rng
    change (if (Nat.ble 3 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 3)) = true
      then checkSeq333_20 a seq d_num d_den || checkSeq333_dedup_20 a seq d_num d_den
      else if (Nat.ble 7 a && Nat.ble 3 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 5)) = true
      then checkSeq335_20 a seq d_num d_den || checkSeq335_dedup_20 a seq d_num d_den || checkSeqGen_20 a seq T d_num d_den
      else checkSeqGen_20 a seq T d_num d_den) = true at hchk
    by_cases h333 : (Nat.ble 3 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 3)) = true
    · simp only [h333, ↓reduceIte, Bool.or_eq_true] at hchk
      simp only [seq, Bool.and_eq_true, ble_iff, beq_iff_eq, List.length_ofFn] at h333
      obtain ⟨⟨⟨hR3, hs0⟩, hs1⟩, hs2⟩ := h333
      have hwt333 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 3 := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [seq, listGetD_ofFn _ (by omega : 0 < R)] using hs0
        · simpa [seq, listGetD_ofFn _ (by omega : 1 < R)] using hs1
        · simpa [seq, listGetD_ofFn _ (by omega : 2 < R)] using hs2
      rcases hchk with hchk333 | hchkDed
      · exact checkSeq333_20_sound ha3 ha20 hR3 hRa hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
          hwt333 hden hδ_nn hδ_ge hchk333
      · exact checkSeq333_dedup_20_sound ha3 ha20 hR3 hRa hv_pos hv_inj hh_O hh_li hh_span hh_greedy
          hwt333 hden hδ_nn hδ_ge hchkDed
    · simp only [h333, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h335 : (Nat.ble 7 a && Nat.ble 3 seq.length && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 5)) = true
      · simp only [h335, ↓reduceIte, Bool.or_eq_true] at hchk
        simp only [seq, Bool.and_eq_true, ble_iff, beq_iff_eq, List.length_ofFn] at h335
        obtain ⟨⟨⟨⟨_, hR3⟩, hs0⟩, hs1⟩, hs2⟩ := h335
        have hwt335 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 5 := by
          refine ⟨?_, ?_, ?_⟩
          · simpa [seq, listGetD_ofFn _ (by omega : 0 < R)] using hs0
          · simpa [seq, listGetD_ofFn _ (by omega : 1 < R)] using hs1
          · simpa [seq, listGetD_ofFn _ (by omega : 2 < R)] using hs2
        rcases hchk with (hchk335 | hchkDed) | hchkGen
        · exact checkSeq335_20_sound ha3 ha20 hR3 hRa hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
            hwt335 hden hδ_nn hδ_ge hchk335
        · exact checkSeq335_dedup_20_sound ha3 ha20 hR3 hRa hv_pos hv_inj hh_O hh_li hh_span hh_greedy
            hwt335 hden hδ_nn hδ_ge hchkDed
        · exact checkSeqGen_20_sound ha20 hR1 hRa hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
            T hno_det_full hden hδ_nn hδ_ge hchkGen
      · simp only [h335, Bool.false_eq_true, ↓reduceIte] at hchk
        exact checkSeqGen_20_sound ha20 hR1 hRa hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
          T hno_det_full hden hδ_nn hδ_ge hchk
  · simp [ha_rng] at hchk

end ProfileRR

/-! ### Generalized `checkProfileSC` Verifier and Soundness -/

/-- Exact `codim = 1` weight-`w` count inside a hyperplane orthogonal to a weight-`k` vector in `F_2^a`. -/
def codim1Sum (a w k : ℕ) : ℕ :=
  ((List.range (min k w / 2 + 1)).map fun i =>
    Nat.choose k (2 * i) * Nat.choose (a - k) (w - 2 * i)).sum

/-- Maximum of `codim1Sum a w k` over `1 ≤ k ≤ a - 1`. -/
def maxWtCodim1 (a w : ℕ) : ℕ :=
  if a ≤ 1 || w > a then 0
  else ((List.range (a - 1)).map fun i => codim1Sum a w (i + 1)).foldl max 0

/-- Hyperplane-counting upper bound on the number of weight-`w` supports in an `F_2`-subspace
of `Fin a → ZMod 2` of codimension `≥ codim` containing an odd-weight vector (`1 ∉ W^⊥`),
given `b0 = Nat.choose a w` and `b1 = min (maxWtCodim1 a w) b0`. -/
def hyperplaneCapFromB01 (codim b0 b1 : ℕ) : ℕ :=
  if codim == 0 then b0
  else
    let c := min codim 20
    let p2c := 2 ^ c
    let p2cm1 := 2 ^ (c - 1)
    min b1 (((p2c - 1) * b1 - (p2cm1 - 1) * b0) / p2cm1)

/-- Hyperplane-counting upper bound on the number of weight-`w` supports in an `F_2`-subspace
of `Fin a → ZMod 2` of codimension `≥ codim` containing an odd-weight vector (`1 ∉ W^⊥`). -/
def hyperplaneOddWtCap (a codim w : ℕ) : ℕ :=
  let b0 := Nat.choose a w
  let b1 := min (maxWtCodim1 a w) b0
  hyperplaneCapFromB01 codim b0 b1

/-- Exact cumulative `K` capacity (`M_K(w)`) matching `tools/wbounds/src/sc_caps.rs::cum_k_bounds`. -/
def cumKBound (a : ℕ) (s : List ℕ) (w : ℕ) : ℕ :=
  let jw := (s.filter (· ≤ w)).length
  if jw == 0 then 0
  else
    let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
    let supAcc := ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0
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
    else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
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
      decide (r6AbelSum nOdd dNum dDen Md1 ≤ rhs) || checkSeqRR_20 a T dNum dDen s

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

private lemma foldl_max_ge_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hge : ∀ (xs : List ℕ) (z : ℕ), z ≤ xs.foldl max z := by
        intro xs; induction xs with
        | nil => intro z; exact le_rfl
        | cons a as iha => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left z a) (iha _)
      exact le_trans (le_max_right init x) (hge ys _)
    · exact ih hmem

private lemma hyperplane_div_mono {b0 b1 c1 c2 q : ℕ}
    (hb : b1 ≤ b0) (hc2 : 1 ≤ c2) (hc12 : c2 ≤ c1)
    (hq : q * 2 ^ (c1 - 1) + (2 ^ (c1 - 1) - 1) * b0 ≤ (2 ^ c1 - 1) * b1) :
    q * 2 ^ (c2 - 1) + (2 ^ (c2 - 1) - 1) * b0 ≤ (2 ^ c2 - 1) * b1 := by
  set m := 2 ^ (c1 - c2)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
  have hp1 : 2 ^ (c1 - 1) = m * 2 ^ (c2 - 1) := by
    dsimp only [m]; rw [← pow_add]; congr 1; omega
  have hp2 : 2 ^ c1 = 2 * 2 ^ (c1 - 1) := by
    conv_lhs => rw [show c1 = (c1 - 1) + 1 by omega, pow_succ, mul_comm]
  have hp2' : 2 ^ c2 = 2 * 2 ^ (c2 - 1) := by
    conv_lhs => rw [show c2 = (c2 - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hp2] at hq
  rw [hp2']
  have hp_pos1 : 1 ≤ 2 ^ (c1 - 1) := Nat.one_le_pow _ 2 (by omega)
  have hp_pos2 : 1 ≤ 2 ^ (c2 - 1) := Nat.one_le_pow _ 2 (by omega)
  zify [hp_pos1, hp_pos2, show 1 ≤ 2 * 2 ^ (c1 - 1) by omega, show 1 ≤ 2 * 2 ^ (c2 - 1) by omega] at hq ⊢
  have hp1z : (2 : ℤ) ^ (c1 - 1) = (m : ℤ) * (2 : ℤ) ^ (c2 - 1) := by exact_mod_cast hp1
  rw [hp1z] at hq
  have hbz : (b1 : ℤ) ≤ (b0 : ℤ) := by exact_mod_cast hb
  have hm1z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hd : (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) ≤ (b0 : ℤ) - (b1 : ℤ) := by linarith
  by_cases hneg : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤ 0
  · linarith
  · push Not at hneg
    have h1 : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
        2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤
        (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
          2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) := by nlinarith
    linarith

private lemma hyperplaneCapFromB01_mono {b0 b1 c1 c2 : ℕ} (hb : b1 ≤ b0) (hle : c2 ≤ c1) :
    hyperplaneCapFromB01 c1 b0 b1 ≤ hyperplaneCapFromB01 c2 b0 b1 := by
  unfold hyperplaneCapFromB01
  by_cases hc2 : c2 = 0
  · subst hc2
    by_cases hc1 : c1 = 0
    · subst hc1; simp
    · simp only [beq_self_eq_true, ↓reduceIte, hc1, beq_iff_eq]
      exact le_trans (min_le_left _ _) hb
  · have hc1 : c1 ≠ 0 := by omega
    simp only [hc1, hc2, beq_iff_eq, ↓reduceIte]
    refine le_min (min_le_left _ _) ?_
    set d1 := min c1 20
    set d2 := min c2 20
    have hd2 : 1 ≤ d2 := by omega
    have hd12 : d2 ≤ d1 := by omega
    set q := ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) / 2 ^ (d1 - 1)
    by_cases hsub : (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1
    · have hq_mul : q * 2 ^ (d1 - 1) ≤ (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 :=
        Nat.div_mul_le_self ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) (2 ^ (d1 - 1))
      have hq_ineq : q * 2 ^ (d1 - 1) + (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1 := by omega
      have hq2 := hyperplane_div_mono hb hd2 hd12 hq_ineq
      have hq2' : q * 2 ^ (d2 - 1) ≤ (2 ^ d2 - 1) * b1 - (2 ^ (d2 - 1) - 1) * b0 := by omega
      have hdiv := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (d2 - 1) ≠ 0))).mpr hq2'
      exact le_trans (min_le_right _ _) hdiv
    · have hq0 : q = 0 := by
        dsimp only [q]
        have hzero : (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 = 0 := by omega
        rw [hzero]; simp
      exact le_trans (min_le_right _ _) (by rw [hq0]; exact Nat.zero_le _)

private lemma card_powersetCard_even_inter {a u : ℕ} (T : Finset (Fin a)) :
    ((Finset.univ : Finset (Fin a)).powersetCard u |>.filter
      fun S => Even (S ∩ T).card).card = codim1Sum a u T.card := by
  classical
  set k := T.card
  let A := ((Finset.univ : Finset (Fin a)).powersetCard u).filter fun S => Even (S ∩ T).card
  let fib : ℕ → Finset (Finset (Fin a)) := fun i =>
    A.filter fun S => (S ∩ T).card = 2 * i
  have hpart : A = (Finset.range (min k u / 2 + 1)).biUnion fib := by
    ext S; simp only [A, fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hSu, hEv⟩
      obtain ⟨m, hm⟩ := hEv
      have hle_k : (S ∩ T).card ≤ k := Finset.card_le_card Finset.inter_subset_right
      have hle_u : (S ∩ T).card ≤ u := hSu ▸ Finset.card_le_card Finset.inter_subset_left
      refine ⟨m, by omega, ⟨hSu, ⟨m, hm⟩⟩, by omega⟩
    · rintro ⟨_, _, ⟨hSu, hEv⟩, _⟩; exact ⟨hSu, hEv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (min k u / 2 + 1) : Set ℕ) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]; intro S h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hfib_card : ∀ i ∈ Finset.range (min k u / 2 + 1),
      (fib i).card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
    intro i hi
    have hi_le : 2 * i ≤ u := by
      have := Finset.mem_range.mp hi; omega
    let B := T.powersetCard (2 * i) ×ˢ (Finset.univ \ T).powersetCard (u - 2 * i)
    have hcardB : B.card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      have hc : (Finset.univ \ T).card = a - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
      rw [hc]
    rw [← hcardB]
    have hsplit_union : ∀ S : Finset (Fin a), (S ∩ T) ∪ (S \ T) = S := fun S => by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
    · intro S hS
      have hSA := (Finset.mem_filter.mp hS).1
      have hSt := (Finset.mem_filter.mp hS).2
      have hSu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hSt⟩, ⟨fun x hx => by
        rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩, ?_⟩⟩
      have hdisjST : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hsum := Finset.card_union_of_disjoint hdisjST
      rw [hsplit_union S, hSu, hSt] at hsum; dsimp only; omega
    · intro S1 _ S2 _ heq
      have h1 : S1 ∩ T = S2 ∩ T := congrArg Prod.fst heq
      have h2 : S1 \ T = S2 \ T := congrArg Prod.snd heq
      rw [← hsplit_union S1, ← hsplit_union S2, h1, h2]
    · rintro ⟨P, Q⟩ hPQ
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hPQ
      rcases hPQ with ⟨⟨hPT, hPcard⟩, ⟨hQT, hQcard⟩⟩
      have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ =>
        (Finset.mem_sdiff.mp (hQT hxQ)).2 (hPT hxP)
      have hint : (P ∪ Q) ∩ T = P := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact hxP
          · exact absurd hxT (Finset.mem_sdiff.mp (hQT hxQ)).2
        · intro hxP; exact ⟨Or.inl hxP, hPT hxP⟩
      have hsdiff : (P ∪ Q) \ T = Q := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact absurd (hPT hxP) hxT
          · exact hxQ
        · intro hxQ; exact ⟨Or.inr hxQ, (Finset.mem_sdiff.mp (hQT hxQ)).2⟩
      refine ⟨P ∪ Q, ?_, Prod.ext hint hsdiff⟩
      simp only [fib, A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisjPQ, hPcard, hQcard]; omega
      · rw [hint, hPcard]; exact ⟨i, by omega⟩
      · rw [hint, hPcard]
  change A.card = codim1Sum a u k
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card]
  unfold codim1Sum
  induction (min k u / 2 + 1) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma card_supps_le_hyperplaneOddWtCap {a r j u : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) (hja : j ≤ a) (hu_odd : Odd u)
    (Ku : Finset (Fin a → ℤ))
    (hKu_ter : ∀ x ∈ Ku, x ∈ ternaryRels v ∧ l1Weight x = u)
    (hKu_span : ∀ x ∈ Ku, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    (Ku.image supp).card ≤ hyperplaneOddWtCap a (a - j) u := by
  classical
  set supps := Ku.image supp
  set b0 := Nat.choose a u
  set b1 := min (maxWtCodim1 a u) b0
  have hsupps_sub : supps ⊆ (Finset.univ : Finset (Fin a)).powersetCard u := by
    intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x hx).1).1)]
    exact (hKu_ter x hx).2
  have hsupps_le_b0 : supps.card ≤ b0 := by simpa [b0] using Finset.card_le_card hsupps_sub
  by_cases hcod0 : a - j = 0
  · unfold hyperplaneOddWtCap hyperplaneCapFromB01
    simp [hcod0]; exact hsupps_le_b0
  by_cases hemp : supps = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hne : supps.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
  obtain ⟨S0, hS0⟩ := hne
  obtain ⟨x0, hx0, hS0_eq⟩ := Finset.mem_image.mp hS0
  have hua : u ≤ a := by
    have := (Finset.mem_powersetCard.mp (hsupps_sub hS0)).2
    have hle := Finset.card_le_card (Finset.subset_univ S0)
    simpa [this] using hle
  have ha2 : 2 ≤ a := by omega
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a1 b1 hab => Fin.ext (by simpa using congrArg Fin.val hab))
  obtain ⟨b, _, _, _, _, _, _, hsat, _, _⟩ := exists_saturated_basis_with_index hja hjf_li
    (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩)
  let L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin j → ZMod 2) :=
    { toFun := fun w k => ∑ i : Fin a, w i * (b k i : ZMod 2)
      map_add' := fun w1 w2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let Kperp : Submodule (ZMod 2) (Fin a → ZMod 2) := LinearMap.ker L
  set C := Module.finrank (ZMod 2) Kperp
  have hC_ge : a - j ≤ C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ j := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      simpa using h1
    have hker : Module.finrank (ZMod 2) (LinearMap.ker L) = C := rfl
    omega
  have hC_pos : 1 ≤ C := by omega
  let U : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ Kperp
  have hU_card : U.card = 2 ^ C := by
    have h1 : U.card = Fintype.card Kperp := by
      rw [Fintype.card_subtype]
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Kperp)]
    simp [C]
  have h0_mem_U : (0 : Fin a → ZMod 2) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kperp.zero_mem⟩
  have hU_erase_card : (U.erase 0).card = 2 ^ C - 1 := by
    rw [Finset.card_erase_of_mem h0_mem_U, hU_card]
  have horth_supp : ∀ x ∈ Ku, ∀ w ∈ U, ∑ i ∈ supp x, w i = 0 := by
    intro x hx w hw
    have hwK : w ∈ Kperp := (Finset.mem_filter.mp hw).2
    obtain ⟨c, hc⟩ := hsat x (hKu_span x hx)
    have hsum1 : ∑ i ∈ supp x, w i = ∑ i : Fin a, w i * (x i : ZMod 2) := by
      unfold supp
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hter := (mem_ternaryRels.mp (hKu_ter x hx).1).1 i
      rcases hter with h1 | h1 | h1 <;> simp [h1]
    rw [hsum1]
    have hsum2 : ∑ i : Fin a, w i * (x i : ZMod 2) =
        ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) := by
      have hxi : ∀ i : Fin a, (x i : ZMod 2) = ∑ k : Fin j, (c k : ZMod 2) * (b k i : ZMod 2) := fun i => by
        have h1 := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; push_cast; rfl
      calc ∑ i : Fin a, w i * (x i : ZMod 2)
          = ∑ i : Fin a, ∑ k : Fin j, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun i _ => by
              rw [hxi i, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin j, ∑ i : Fin a, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) := Finset.sum_comm
        _ = ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 : L w k = 0 := congrFun (LinearMap.mem_ker.mp hwK) k
    change (c k : ZMod 2) * L w k = 0
    rw [hk0, mul_zero]
  have h1_not_U : (fun _ : Fin a => (1 : ZMod 2)) ∉ U := by
    intro h1U
    have h0 := horth_supp x0 hx0 (fun _ => 1) h1U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    have hcard0 : (supp x0).card = u := by
      rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x0 hx0).1).1)]
      exact (hKu_ter x0 hx0).2
    rw [hcard0] at h0
    obtain ⟨m, rfl⟩ := hu_odd
    push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0
    exact one_ne_zero h0
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd2 : ∀ z : ZMod 2, z + z = 0 := by decide
  let AllU := (Finset.univ : Finset (Fin a)).powersetCard u
  have hH_le_b1 : ∀ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card ≤ b1 := by
    intro w hw
    have hwU := (Finset.mem_erase.mp hw).2
    have hw0 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ fun _ => 1 := fun heq => h1_not_U (heq ▸ hwU)
    let Tw := Finset.univ.filter fun i : Fin a => w i ≠ 0
    have hk_pos : 1 ≤ Tw.card := by
      have hex : ∃ i, w i ≠ 0 := by by_contra hno; push Not at hno; exact hw0 (funext hno)
      obtain ⟨i, hi⟩ := hex
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hk_lt : Tw.card < a := by
      have hex : ∃ i, w i = 0 := by
        by_contra hno; push Not at hno
        apply hw1; funext i
        rcases hz2 (w i) with h0 | h1
        · exact absurd h0 (hno i)
        · exact h1
      obtain ⟨i, hi⟩ := hex
      have hss : Tw ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by
          have : i ∈ Tw := heq.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2 hi⟩
      simpa using Finset.card_lt_card hss
    have heq_fil : (AllU.filter fun S => ∑ i ∈ S, w i = 0) =
        AllU.filter fun S => Even (S ∩ Tw).card := by
      ext S; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hS, hcond⟩ <;> refine ⟨hS, ?_⟩
      · have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
          have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hwi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
              rcases hz2 (w i) with h0 | h1
              · exact absurd h0 hwi
              · exact h1
            · intro i hi hnot
              by_contra hne0
              exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hcond
        exact even_iff_two_dvd.mpr hcond
      · have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
          have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hwi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
              rcases hz2 (w i) with h0 | h1
              · exact absurd h0 hwi
              · exact h1
            · intro i hi hnot
              by_contra hne0
              exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp hcond
    refine le_min ?_ (by simpa [AllU, b0] using Finset.card_le_card (Finset.filter_subset _ AllU))
    rw [heq_fil, card_powersetCard_even_inter Tw]
    unfold maxWtCodim1
    have hcond_f : (a ≤ 1 || u > a) = false := by
      have h1 : decide (a ≤ 1) = false := decide_eq_false (by omega)
      have h2 : decide (u > a) = false := decide_eq_false (by omega)
      simp [h1, h2]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have hmem : codim1Sum a u Tw.card ∈ ((List.range (a - 1)).map fun i => codim1Sum a u (i + 1)) := by
      rw [List.mem_map]
      exact ⟨Tw.card - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    exact foldl_max_ge_mem hmem
  have hsupps_le_b1 : supps.card ≤ b1 := by
    have hUne : (U.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hU_erase_card]; have : 2 ≤ 2 ^ C := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hC_pos); omega)
    obtain ⟨w, hw⟩ := hUne
    have hsub : supps ⊆ AllU.filter fun S => ∑ i ∈ S, w i = 0 := fun S hS => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨hsupps_sub hS, horth_supp x hx w (Finset.mem_erase.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub) (hH_le_b1 w hw)
  -- Double-count `(w, S) ∈ (U.erase 0) ×ˢ AllU` with `∑ i ∈ S, w i = 0`:
  let P := ((U.erase 0) ×ˢ AllU).filter fun p => ∑ i ∈ p.2, p.1 i = 0
  have hP_upper : P.card ≤ (2 ^ C - 1) * b1 := by
    have h1 : P.card = ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = (U.erase 0).biUnion fun w => (AllU.filter fun S => ∑ i ∈ S, w i = 0).image (fun S => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
      · intro w1 _ w2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [h1]
    calc ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card
        ≤ ∑ _w ∈ U.erase 0, b1 := Finset.sum_le_sum hH_le_b1
      _ = (2 ^ C - 1) * b1 := by rw [Finset.sum_const, smul_eq_mul, hU_erase_card]
  have hP_lower : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ P.card := by
    have h1 : P.card = ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = AllU.biUnion fun S => ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).image (fun w => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
      · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd heq).symm
    have hfib_in : ∀ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card = 2 ^ C - 1 := by
      intro S hS
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      have heq : (U.erase 0).filter (fun w => ∑ i ∈ supp x, w i = 0) = U.erase 0 :=
        Finset.filter_true_of_mem fun w hw => horth_supp x hx w (Finset.mem_erase.mp hw).2
      rw [heq, hU_erase_card]
    have hfib_any : ∀ S ∈ AllU, 2 ^ (C - 1) - 1 ≤ ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      intro S _
      by_cases hall : ∀ w ∈ U, ∑ i ∈ S, w i = 0
      · have heq : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U.erase 0 :=
          Finset.filter_true_of_mem fun w hw => hall w (Finset.mem_erase.mp hw).2
        rw [heq, hU_erase_card]
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : C - 1 ≤ C)
        omega
      · push Not at hall
        obtain ⟨w0, hw0U, hw0ne⟩ := hall
        have hw0_1 : ∑ i ∈ S, w0 i = 1 := by
          rcases hz2 (∑ i ∈ S, w0 i) with h | h
          · exact absurd h hw0ne
          · exact h
        let U0 := U.filter fun w => ∑ i ∈ S, w i = 0
        let U1 := U.filter fun w => ∑ i ∈ S, w i = 1
        have hdisj01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun w h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact zero_ne_one e2
        have hunion01 : U0 ∪ U1 = U := by
          ext w; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases hz2 (∑ i ∈ S, w i) with hs | hs
            · exact Or.inl ⟨h, hs⟩
            · exact Or.inr ⟨h, hs⟩
        have hcard_eq : U0.card = U1.card := by
          refine Finset.card_bij (fun w _ => w + w0) ?_ ?_ ?_
          · intro w hw
            have hwU := (Finset.mem_filter.mp hw).1
            have hw0s := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp hwU).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩
            simp only [Pi.add_apply, Finset.sum_add_distrib, hw0s, hw0_1, zero_add]
          · intro w1 _ w2 _ heq; exact add_right_cancel heq
          · intro w hw
            have hwU := (Finset.mem_filter.mp hw).1
            have hw1s := (Finset.mem_filter.mp hw).2
            refine ⟨w + w0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp hwU).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩, ?_⟩
            · simp only [Pi.add_apply, Finset.sum_add_distrib, hw1s, hw0_1]; decide
            · funext i; simp only [Pi.add_apply]; rw [add_assoc, hadd2 (w0 i), add_zero]
        have hU0_card : U0.card = 2 ^ (C - 1) := by
          have hsum := Finset.card_union_of_disjoint hdisj01
          rw [hunion01, hU_card, hcard_eq] at hsum
          have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by
            conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have h0_U0 : (0 : Fin a → ZMod 2) ∈ U0 := Finset.mem_filter.mpr ⟨h0_mem_U, by simp⟩
        have heq_er : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U0.erase 0 := by
          ext w; simp only [U0, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq_er, Finset.card_erase_of_mem h0_U0, hU0_card]
    have hsubA : supps ⊆ AllU := hsupps_sub
    rw [h1]
    conv_rhs => rw [← Finset.union_sdiff_of_subset hsubA, Finset.sum_union Finset.disjoint_sdiff]
    have hAllU_card : AllU.card = b0 := by
      dsimp only [AllU, b0]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsdiff_card : (AllU \ supps).card = b0 - supps.card := by
      rw [Finset.card_sdiff_of_subset hsubA, hAllU_card]
    have hsum1 : ∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        supps.card * (2 ^ C - 1) := by
      rw [Finset.sum_congr rfl hfib_in, Finset.sum_const, smul_eq_mul]
    have hsum2 : (b0 - supps.card) * (2 ^ (C - 1) - 1) ≤
        ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      calc (b0 - supps.card) * (2 ^ (C - 1) - 1)
          = ∑ _S ∈ AllU \ supps, (2 ^ (C - 1) - 1) := by rw [Finset.sum_const, smul_eq_mul, hsdiff_card]
        _ ≤ ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card :=
            Finset.sum_le_sum fun S hS => hfib_any S (Finset.mem_sdiff.mp hS).1
    have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by
      conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
    have hp_pos : 1 ≤ 2 ^ (C - 1) := Nat.one_le_pow _ 2 (by omega)
    have hstep : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 =
        supps.card * (2 ^ C - 1) + (b0 - supps.card) * (2 ^ (C - 1) - 1) := by
      rw [hp2]
      zify [hsupps_le_b0, hp_pos, show 1 ≤ 2 * 2 ^ (C - 1) by omega]
      ring
    omega
  have hmain : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ (2 ^ C - 1) * b1 :=
    le_trans hP_lower hP_upper
  unfold hyperplaneOddWtCap hyperplaneCapFromB01
  simp only [hcod0, beq_iff_eq, ↓reduceIte]
  refine le_min hsupps_le_b1 ?_
  set c := min (a - j) 20
  have hc1 : 1 ≤ c := by omega
  have hcC : c ≤ C := by omega
  have hred : supps.card * 2 ^ (c - 1) + (2 ^ (c - 1) - 1) * b0 ≤ (2 ^ c - 1) * b1 :=
    hyperplane_div_mono (min_le_right _ _ : b1 ≤ b0) hc1 hcC hmain
  have hred' : supps.card * 2 ^ (c - 1) ≤ (2 ^ c - 1) * b1 - (2 ^ (c - 1) - 1) * b0 := by omega
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (c - 1) ≠ 0))).mpr hred'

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
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hfold_eq : ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 =
      (ws.map layerFn).sum := by
    have heq_f : (fun acc u =>
        let ju := (s.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
        (fun acc u => acc + layerFn u) := by
      funext acc u; dsimp only [layerFn]; split_ifs <;> omega
    rw [heq_f, hfold_add, zero_add]
  have hlayer_bd : ∀ i ∈ Finset.range ((w - 1) / 2),
      (K.filter fun x => l1Weight x = 2 * i + 3).card ≤ layerFn (2 * i + 3) := by
    intro i _
    let u := 2 * i + 3
    let Ku := K.filter fun x => l1Weight x = u
    set ju := (s.filter (· ≤ u)).length with hju_eq
    change Ku.card ≤ if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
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
    have hra : r ≤ a := by
      have h1 := hh_li.fintype_card_le_finrank
      simp at h1; exact h1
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
      have hsupps_le : supps.card ≤ hyperplaneOddWtCap a (a - ju) u :=
        card_supps_le_hyperplaneOddWtCap hh_li hh_orth hju_pos hju_le (le_trans hju_le hra)
          ⟨i + 1, by dsimp [u]; omega⟩ Ku
          (fun x hx => ⟨(Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
            (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
      calc Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := hpart
        _ ≤ ∑ _S ∈ supps, 2 := Finset.sum_le_sum hfib
        _ = 2 * supps.card := by simp [mul_comm]
        _ ≤ 2 * hyperplaneOddWtCap a (a - ju) u := Nat.mul_le_mul_left 2 hsupps_le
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
  by_cases hex_full : ∃ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) ∧
      LinearIndependent ℝ (fun k => vecR (g k)) ∧
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (g k))).det ≤ (T : ℝ)
  · obtain ⟨g, hg_rels, hg_liR, hg_spanR, hg_det⟩ := hex_full
    exact ⟨g, hg_liR, fun k => (mem_ternaryRels.mp (hg_rels k)).2, hg_spanR, hg_det⟩
  have hno_det_full : ∀ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) →
      LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) →
      (T : ℝ) < (gramMat (fun k => vecR (g k))).det := by
    intro g hg1 hg2 hg3
    by_contra hle; exact hex_full ⟨g, hg1, hg2, hg3, not_lt.mp hle⟩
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
    else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
    else _) = true at hchk_seq
  by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
  · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
    linarith
  simp only [hcum, ↓reduceIte] at hchk_seq
  by_cases hrr : checkSeqRR_20 a T dNum dDen s = true
  · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
      hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hno_det_full hrr
    linarith
  by_cases h4T : 4 * T < p
  · simp [h4T, hrr] at hchk_seq
  simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hchk_seq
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

/-- Precomputed Pascal triangle rows `0..a` for fast kernel binomial lookups. -/
def pascalTable (a : ℕ) : List (List ℕ) :=
  (List.range (a + 1)).map pascalRow

private lemma pascalTable_getD (a n k : ℕ) (hn : n ≤ a) :
    ((pascalTable a).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTable
  have hlt : n < ((List.range (a + 1)).map pascalRow).length := by simp; omega
  have hget : ((List.range (a + 1)).map pascalRow).getD n [] = pascalRow n := by
    simp [List.getD_eq_getElem?_getD, show n < a + 1 by omega]
  rw [hget, pascalRow_getD]

def codim1SumFast (pt : List (List ℕ)) (a w k : ℕ) : ℕ :=
  let rowK := pt.getD k []
  let rowAK := pt.getD (a - k) []
  ((List.range (min k w / 2 + 1)).map fun i =>
    rowK.getD (2 * i) 0 * rowAK.getD (w - 2 * i) 0).sum

def maxWtCodim1Fast (pt : List (List ℕ)) (a w : ℕ) : ℕ :=
  if a ≤ 1 || w > a then 0
  else ((List.range (a - 1)).map fun i => codim1SumFast pt a w (i + 1)).foldl max 0

private lemma maxWtCodim1Fast_eq (a w : ℕ) :
    maxWtCodim1Fast (pascalTable a) a w = maxWtCodim1 a w := by
  unfold maxWtCodim1Fast maxWtCodim1
  split_ifs with h
  · rfl
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < a - 1 := List.mem_range.mp hi
    unfold codim1SumFast codim1Sum
    dsimp only
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [pascalTable_getD a (i + 1) (2 * j) (by omega),
        pascalTable_getD a (a - (i + 1)) (w - 2 * j) (by omega)]

def mkOddPrecomp (a nOdd dNum dDen : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let pt := pascalTable a
  let comb := pt.getD a []
  (List.range ((nOdd - 1) / 2)).map fun i =>
    let w := 2 * i + 3
    let b0 := comb.getD w 0
    let b1 := min (maxWtCodim1Fast pt a w) b0
    (w, b0, b1, abelWeightCoeff nOdd dNum dDen w)

def abelPureKFastAux (a : ℕ) (s : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, abelAcc => abelAcc
  | (w, b0, b1, coeff) :: rest, supAcc, abelAcc =>
    let ju := countLe w s
    if ju == 0 then
      abelPureKFastAux a s rest supAcc abelAcc
    else
      let twoC := 2 * hyperplaneCapFromB01 (a - ju) b0 b1
      let supAcc' := supAcc + min (2 ^ ju) twoC
      let mw := min (2 ^ ju) supAcc'
      abelPureKFastAux a s rest supAcc' (abelAcc + mw * coeff)

def abelSCFastAux (a : ℕ) (s Ls : List ℕ) (T p : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, abelAcc => abelAcc
  | (w, b0, b1, coeff) :: rest, supAcc, abelAcc =>
    let ju := countLe w s
    if ju == 0 then
      abelSCFastAux a s Ls T p rest supAcc abelAcc
    else
      let twoC := 2 * hyperplaneCapFromB01 (a - ju) b0 b1
      let supAcc' := supAcc + min (2 ^ ju) twoC
      let cu := min (2 ^ ju) supAcc'
      let L := Ls.getD ju 0
      let mw := if L == 0 then cu else min cu (r6CountOddAux (s.take ju) L (1000 * w) w T p false)
      abelSCFastAux a s Ls T p rest supAcc' (abelAcc + mw * coeff)

def checkSeqProfileSCFast (a T dNum dDen rhs p : ℕ)
    (pre : List (ℕ × ℕ × ℕ × ℕ)) (s : List ℕ) : Bool :=
  if p ≤ T then true
  else if abelPureKFastAux a s pre 0 0 ≤ rhs then true
  else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
  else
    let r := s.length
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    decide (abelSCFastAux a s Ls T p pre 0 0 ≤ rhs) || checkSeqRR_20 a T dNum dDen s

def checkProfileSCAuxFast (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCFast a T dNum dDen rhs prodSf pre acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && decide (abelPureKFastAux a (List.replicate (rem + 1) 3 ++ acc) pre 0 0 ≤ rhs) then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkProfileSCAuxFast r a T dNum dDen rhs pre rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Fast kernel-verified profile verifier equivalent to `checkProfileSC`. -/
def checkProfileSCFast (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecomp a nOdd dNum dDen
  checkProfileSCAuxFast r a T dNum dDen rhs pre r nOdd 0 1 []

private def supSumPrefix (a : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    let u := 2 * i + 3
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)).sum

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
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have heq : (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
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
    abelPureKFastAux a s (mkOddPrecomp a nOdd dNum dDen) 0 0 =
      r6AbelSum nOdd dNum dDen (cumKBound a s) := by
  have hgen : ∀ m k supAcc abelAcc, k + m = (nOdd - 1) / 2 →
      supAcc = supSumPrefix a s k →
      abelPureKFastAux a s ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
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
          (2 * k + 3,
            ((pascalTable a).getD a []).getD (2 * k + 3) 0,
            min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]
        rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]
      dsimp only [abelPureKFastAux]
      have hju_eq : countLe (2 * k + 3) s = (s.filter (· ≤ 2 * k + 3)).length := countLe_eq _ s
      have hch_eq : ((pascalTable a).getD a []).getD (2 * k + 3) 0 = Nat.choose a (2 * k + 3) :=
        pascalTable_getD a a (2 * k + 3) le_rfl
      have hm1_eq : maxWtCodim1Fast (pascalTable a) a (2 * k + 3) = maxWtCodim1 a (2 * k + 3) :=
        maxWtCodim1Fast_eq a (2 * k + 3)
      have hcap_eq : hyperplaneCapFromB01 (a - countLe (2 * k + 3) s)
            (((pascalTable a).getD a []).getD (2 * k + 3) 0)
            (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)) =
          hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3) := by
        rw [hju_eq, hch_eq, hm1_eq]; rfl
      have hsup_succ :
          (if countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ countLe (2 * k + 3) s)
             (2 * hyperplaneCapFromB01 (a - countLe (2 * k + 3) s)
               (((pascalTable a).getD a []).getD (2 * k + 3) 0)
               (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) =
            supSumPrefix a s (k + 1) := by
        rw [hsup, hcap_eq, hju_eq]
        unfold supSumPrefix
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju)
            (2 * hyperplaneCapFromB01 (a - ju)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) := by
        dsimp only
        rw [cumKBound_eq_supSum, hcap_eq, hju_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefix a s (k + 1) =
              supSumPrefix a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) := by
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
    abelSCFastAux a s Ls T p (mkOddPrecomp a nOdd dNum dDen) 0 0 =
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
      abelSCFastAux a s Ls T p ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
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
          (2 * k + 3,
            ((pascalTable a).getD a []).getD (2 * k + 3) 0,
            min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]
        rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]
      dsimp only [abelSCFastAux]
      have hju_eq : countLe (2 * k + 3) s = (s.filter (· ≤ 2 * k + 3)).length := countLe_eq _ s
      have hch_eq : ((pascalTable a).getD a []).getD (2 * k + 3) 0 = Nat.choose a (2 * k + 3) :=
        pascalTable_getD a a (2 * k + 3) le_rfl
      have hm1_eq : maxWtCodim1Fast (pascalTable a) a (2 * k + 3) = maxWtCodim1 a (2 * k + 3) :=
        maxWtCodim1Fast_eq a (2 * k + 3)
      have hcap_eq : hyperplaneCapFromB01 (a - countLe (2 * k + 3) s)
            (((pascalTable a).getD a []).getD (2 * k + 3) 0)
            (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)) =
          hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3) := by
        rw [hju_eq, hch_eq, hm1_eq]; rfl
      have hsup_succ :
          (if countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ countLe (2 * k + 3) s)
             (2 * hyperplaneCapFromB01 (a - countLe (2 * k + 3) s)
               (((pascalTable a).getD a []).getD (2 * k + 3) 0)
               (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) =
            supSumPrefix a s (k + 1) := by
        rw [hsup, hcap_eq, hju_eq]
        unfold supSumPrefix
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju)
            (2 * hyperplaneCapFromB01 (a - ju)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) := by
        dsimp only
        rw [cumKBound_eq_supSum, hcap_eq, hju_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefix a s (k + 1) =
              supSumPrefix a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) := by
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
            let cu := min (2 ^ ju) (supAcc + min (2 ^ ju)
              (2 * hyperplaneCapFromB01 (a - ju)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0))))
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
    let ju := (s1.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  let f2 : ℕ → ℕ := fun u =>
    let ju := (s2.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hf : ∀ u, f1 u ≤ f2 u := fun u => by
    dsimp only [f1, f2]
    have hu := hs u
    by_cases h1 : (s1.filter (· ≤ u)).length = 0
    · simp [h1]
    · have h2 : (s2.filter (· ≤ u)).length ≠ 0 := by omega
      simp only [h1, h2, beq_iff_eq, ↓reduceIte]
      refine min_le_min (Nat.pow_le_pow_right (by omega) hu) (Nat.mul_le_mul_left 2 ?_)
      exact hyperplaneCapFromB01_mono (min_le_right _ _) (Nat.sub_le_sub_left hu a)
  have hsup1 : ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
      let ju := (s1.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 ≤
      ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
        let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 := by
    have he1 : (fun acc u => let ju := (s1.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f1 u := by
      funext acc u; dsimp only [f1]; split_ifs <;> omega
    have he2 : (fun acc u => let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f2 u := by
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
      checkProfileSCAuxFast r a T dNum dDen (dNum * 2 ^ nOdd)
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
            decide (abelPureKFastAux a (List.replicate (rem + 1) 3 ++ acc)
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
computed by `lr-wbounds sc-caps` at `rieszDelta 17 ≥ 7581/1000`. -/
def scCap17 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 169), (7, 253), (8, 253), (9, 253), (10, 253), (11, 253), (12, 253), (13, 253), (14, 253), (15, 253), (16, 253), (17, 253)]
  | 5 => lookupCap a [(6, 1125), (7, 1933), (8, 2667), (9, 2667), (10, 2667), (11, 2779), (12, 2779), (13, 3284), (14, 3284), (15, 3790), (16, 3790), (17, 4295)]
  | 6 => lookupCap a [(7, 13528), (8, 18666), (9, 36220), (10, 56178), (11, 56178), (12, 56178), (13, 56178), (14, 56178), (15, 56178), (16, 56838), (17, 64416)]
  | 7 => lookupCap a [(8, 130658), (9, 325975), (10, 660861), (11, 807719), (12, 807719), (13, 807719), (14, 807719), (15, 842666), (16, 852564), (17, 966240)]
  | 8 => lookupCap a [(9, 2293313), (10, 5947748), (11, 7269470), (12, 27163265), (13, 27163265), (14, 27163265), (15, 27163265), (16, 27163265), (17, 27163265)]
  | 9 => lookupCap a [(10, 53529732), (11, 65425228), (12, 298795913), (13, 353122442), (14, 363507819), (15, 407448972), (16, 407448972), (17, 461775501)]
  | 10 => lookupCap a [(11, 588827046), (12, 3286755036), (13, 3884346861), (14, 4725601647), (15, 16470692177), (16, 16470692177), (17, 16470692177)]
  | 11 => lookupCap a [(12, 36154305391), (13, 42727815462), (14, 61432821403), (15, 247060382649), (16, 247060382649), (17, 280001767002)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 18`, `r = 4..11`, `a = r+1..18`),
computed by `lr-wbounds sc-caps` at `rieszDelta 18 ≥ 8956/1000`. -/
def scCap18 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 169), (7, 253), (8, 253), (9, 253), (10, 253), (11, 253), (12, 253), (13, 253), (14, 253), (15, 253), (16, 253), (17, 253), (18, 253)]
  | 5 => lookupCap a [(6, 854), (7, 1933), (8, 1933), (9, 2667), (10, 2667), (11, 2779), (12, 2779), (13, 3284), (14, 3284), (15, 3790), (16, 3790), (17, 4295), (18, 4295)]
  | 6 => lookupCap a [(7, 13528), (8, 13528), (9, 27910), (10, 40127), (11, 40127), (12, 40127), (13, 40127), (14, 42692), (15, 49260), (16, 56838), (17, 64416), (18, 73005)]
  | 7 => lookupCap a [(8, 94696), (9, 254813), (10, 517270), (11, 660861), (12, 660861), (13, 660861), (14, 660861), (15, 660861), (16, 852564), (17, 966240), (18, 1241081)]
  | 8 => lookupCap a [(9, 2293313), (10, 4655428), (11, 7269470), (12, 15090703), (13, 27163265), (14, 27163265), (15, 27163265), (16, 27163265), (17, 27163265), (18, 27163265)]
  | 9 => lookupCap a [(10, 41898852), (11, 65425228), (12, 190815726), (13, 353122442), (14, 353122442), (15, 407448972), (16, 407448972), (17, 461775501), (18, 461775501)]
  | 10 => lookupCap a [(11, 588827046), (12, 2214165572), (13, 3884346861), (14, 4590591744), (15, 16470692177), (16, 16470692177), (17, 16470692177), (18, 16470692177)]
  | 11 => lookupCap a [(12, 24355821283), (13, 42727815462), (14, 59677692670), (15, 247060382649), (16, 247060382649), (17, 280001767002), (18, 280001767002)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 19`, `r = 4..11`, `a = r+1..19`),
computed by `lr-wbounds sc-caps` at `rieszDelta 19 ≥ 10431/1000`. -/
def scCap19 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 169), (7, 169), (8, 169), (9, 169), (10, 169), (11, 169), (12, 169), (13, 169), (14, 169), (15, 169), (16, 169), (17, 0), (18, 0), (19, 0)]
  | 5 => lookupCap a [(6, 854), (7, 1933), (8, 1933), (9, 2575), (10, 2575), (11, 2575), (12, 2575), (13, 2575), (14, 2575), (15, 2575), (16, 2575), (17, 2872), (18, 2872), (19, 3210)]
  | 6 => lookupCap a [(7, 13528), (8, 13528), (9, 25871), (10, 36220), (11, 36220), (12, 36220), (13, 36220), (14, 36220), (15, 38611), (16, 38611), (17, 43759), (18, 48818), (19, 54561)]
  | 7 => lookupCap a [(8, 94696), (9, 232839), (10, 517270), (11, 660861), (12, 660861), (13, 660861), (14, 660861), (15, 660861), (16, 660861), (17, 722925), (18, 829900), (19, 927536)]
  | 8 => lookupCap a [(9, 1790234), (10, 4655428), (11, 7269470), (12, 10657678), (13, 15090703), (14, 15090703), (15, 15090703), (16, 15090703), (17, 15090703), (18, 15785469), (19, 15785469)]
  | 9 => lookupCap a [(10, 41898852), (11, 65425228), (12, 136296948), (13, 298795913), (14, 353122442), (15, 353122442), (16, 353122442), (17, 353122442), (18, 353122442), (19, 353122442)]
  | 10 => lookupCap a [(11, 588827046), (12, 2214165572), (13, 3884346861), (14, 4590591744), (15, 11209239359), (16, 11209239359), (17, 11209239359), (18, 11209239359), (19, 11209239359)]
  | 11 => lookupCap a [(12, 24355821283), (13, 42727815462), (14, 59677692670), (15, 214118998296), (16, 247060382649), (17, 266387915133), (18, 266387915133), (19, 266387915133)]
  | _ => 0

/-- Exact profile Gram-determinant caps (`n = 20`, `r = 4..11`, `a = r+1..20`),
computed by `lr-wbounds sc-caps` at `rieszDelta 20 ≥ 12008/1000`. -/
def scCap20 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 135), (7, 169), (8, 169), (9, 169), (10, 169), (11, 169), (12, 169), (13, 169), (14, 169), (15, 169), (16, 169), (17, 0), (18, 0), (19, 0), (20, 0)]
  | 5 => lookupCap a [(6, 854), (7, 1933), (8, 1933), (9, 1933), (10, 1933), (11, 1933), (12, 1933), (13, 2196), (14, 2196), (15, 2534), (16, 2534), (17, 2872), (18, 2872), (19, 3210), (20, 3210)]
  | 6 => lookupCap a [(7, 13528), (8, 13528), (9, 23167), (10, 36220), (11, 36220), (12, 36220), (13, 36220), (14, 36220), (15, 36220), (16, 38007), (17, 43075), (18, 48818), (19, 54561), (20, 60980)]
  | 7 => lookupCap a [(8, 94696), (9, 197993), (10, 517270), (11, 660861), (12, 660861), (13, 660861), (14, 660861), (15, 660861), (16, 660861), (17, 660861), (18, 829900), (19, 927536), (20, 1158617)]
  | 8 => lookupCap a [(9, 1790234), (10, 4655428), (11, 7269470), (12, 10657678), (13, 10657678), (14, 10657678), (15, 10657678), (16, 10657678), (17, 11234635), (18, 14108296), (19, 15768096), (20, 22013712)]
  | 9 => lookupCap a [(10, 41898852), (11, 65425228), (12, 117234448), (13, 245334505), (14, 298795913), (15, 298795913), (16, 298795913), (17, 298795913), (18, 298795913), (19, 298795913), (20, 418260521)]
  | 10 => lookupCap a [(11, 588827046), (12, 1411720090), (13, 3189348563), (14, 3884346861), (15, 7486678263), (16, 7486678263), (17, 7486678263), (18, 7486678263), (19, 7486678263), (20, 7946949897)]
  | 11 => lookupCap a [(12, 19972382008), (13, 35082834191), (14, 50496509182), (15, 181585763755), (16, 214118998296), (17, 214118998296), (18, 214118998296), (19, 214118998296), (20, 214118998296)]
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
