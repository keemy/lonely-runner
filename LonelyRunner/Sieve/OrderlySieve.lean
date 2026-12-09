module

public meta import FastSieveOrderly
public import LonelyRunner.Sieve.Orderly
public import LonelyRunner.Sieve.FastCertChecker
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# Orderly Cover DFS Invariants & O3/O4/LEAF Soundness Bridges (`OrderlySieve`)

Formalizes the DFS invariants left as the trust boundary in `LonelyRunner/Sieve/Orderly.lean`
and proves the soundness bridges for every computational primitive in `FastSieveOrderly.lean`:

1. **Pure-`Init` arithmetic bridges:** `fastFoldP = foldP`, `fastModPow = a^e % m`,
   `invTable`, `ratioTable`, `mulRTable`, `bitSetOfList`.
2. **Rank tables & `Nodup` coverer lists:** `rankInListAux` exact index, non-membership, and
   prefix-exclusion lower bounds.
3. **Sorting & lexicographic tail:** `sortListNat` produces the unique sorted permutation of
   a list; `sortedTail` is permutation-invariant; `listLexLt` agrees with `<` on `List ℕ`.
4. **Permutation invariance of `orderlyKey` & `KeyMinimal`:** `keyMinimal_comp_perm`.
5. **DFS invariants:**
   - **Sibling-forbid completeness:** `allCandsIdxForb_sound` (finds the *first* hit in the
     candidate list, preserves `hforb`, and excludes all earlier candidates).
   - **Root-rank invariant:** `rhoK_eq_of_root_branch` (`ρ(a) = rootRank(acc[1])`).
   - **Depth-2 rank invariant:** `sigmaK_eq_of_depth2_branch` (`σ(a) = rank1 ρ (acc[2])`).
6. **O3 / O4 / LEAF soundness:** `forbPropTable_sound`, `allCandsForbO3_sound`,
   `o4CutCheck_eq_false`, `leafIsCanonical_eq_true`.

Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Pure-`Init` Arithmetic & Table Bridges -/

theorem fastFoldP_eq (p x : ℕ) : fastFoldP p x = foldP p x := rfl

theorem fastModPow_eq (a e m : ℕ) : fastModPow a e m = a ^ e % m := by
  induction e with
  | zero => simp [fastModPow]
  | succ e ih =>
    simp only [fastModPow, ih, pow_succ']
    rw [Nat.mul_mod_mod]

theorem invTable_getD {p half x : ℕ} (hx : x ≤ half) :
    (invTable p half).getD x 0 = modInvP p x := by
  have hlt : x < half + 1 := by omega
  simp [invTable, modInvP, Array.getD, hlt, fastModPow_eq]

theorem ratioGet_ratioTable {p half a b : ℕ} (ha : a ≤ half) (hb : b ≤ half) :
    ratioGet (ratioTable p half (invTable p half)) (half + 1) a b = foldP p (a * modInvP p b) := by
  have h1 : a * (half + 1) + b < (a + 1) * (half + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (a + 1) * (half + 1) ≤ (half + 1) * (half + 1) := Nat.mul_le_mul_right _ (by omega)
  have hlt : a * (half + 1) + b < (half + 1) * (half + 1) := Nat.lt_of_lt_of_le h1 h2
  have hdiv : (a * (half + 1) + b) / (half + 1) = a := by
    rw [Nat.mul_comm a (half + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (a * (half + 1) + b) % (half + 1) = b := by
    rw [Nat.mul_comm a (half + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold ratioGet ratioTable
  rw [Array.getD_eq_getD_getElem?]
  simp only [Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hdiv, hmod,
    invTable_getD hb, fastFoldP_eq]

theorem mulRTable_getD {p half r_rho s : ℕ} (hs : s ≤ half) :
    (mulRTable p half r_rho).getD s 0 = foldP p (s * r_rho) := by
  have hlt : s < half + 1 := by omega
  simp [mulRTable, Array.getD, hlt, fastFoldP_eq]

theorem bitSetOfList_test_iff {l : List ℕ} {x : ℕ} (hl : ∀ y ∈ l, y < 256) (hx : x < 256) :
    (bitSetOfList l).test x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitSetOfList, BitSet4.test_zero]
  | cons y ys ih =>
    have hy : y < 256 := hl y (List.mem_cons_self ..)
    have hys : ∀ z ∈ ys, z < 256 := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    simp only [bitSetOfList, BitSet4.test_set _ hy hx, Bool.or_eq_true, decide_eq_true_eq,
      ih hys, List.mem_cons]
    constructor
    · rintro (h | rfl)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h

/-! ### Section 2: Rank-Table & `Nodup` Coverer-List Lemmas -/

theorem rankInListAux_eq_of_getElem {l : List ℕ} (hnodup : l.Nodup) {i : ℕ} (hi : i < l.length)
    (base dflt : ℕ) :
    rankInListAux l[i] base l dflt = base + i := by
  induction l generalizing i base with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero => simp [rankInListAux]
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      simp only [List.getElem_cons_succ, rankInListAux]
      have hne : x ≠ xs[i'] := fun h => hnodup.1 (h ▸ List.getElem_mem hi')
      have hbeq : (x == xs[i']) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnodup.2 hi' (base + 1)]
      omega

theorem rankInListAux_of_not_mem {v base dflt : ℕ} {l : List ℕ} (h : v ∉ l) :
    rankInListAux v base l dflt = dflt := by
  induction l generalizing base with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [rankInListAux, beq_false_of_ne (Ne.symm h.1), Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

theorem rankInListAux_ge_of_not_mem_prefix {v base dflt i : ℕ} {l : List ℕ}
    (h : ∀ (j : ℕ) (hj : j < l.length), j < i → l[j] ≠ v) (hd : base + i ≤ dflt) :
    base + i ≤ rankInListAux v base l dflt := by
  induction l generalizing base i with
  | nil => simpa [rankInListAux] using hd
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [add_zero]
      clear h
      suffices ∀ (b : ℕ) (m : List ℕ), b ≤ dflt → b ≤ rankInListAux v b m dflt from
        this base (x :: xs) hd
      intro b m
      induction m generalizing b with
      | nil => intro hb; simpa [rankInListAux] using hb
      | cons y ys ihy =>
        intro hb
        simp only [rankInListAux]
        split_ifs
        · exact le_refl _
        · by_cases hbd : b + 1 ≤ dflt
          · exact le_trans (Nat.le_succ b) (ihy (b + 1) hbd)
          · have hbeq : b = dflt := by omega
            subst hbeq
            -- Actually if `b = dflt`, `rankInListAux v (b+1) ys b ≥ b`!
            suffices ∀ (k : ℕ) (ms : List ℕ), b ≤ k → b ≤ rankInListAux v k ms b from
              this (b + 1) ys (Nat.le_succ b)
            intro k ms
            induction ms generalizing k with
            | nil => intro _; simp [rankInListAux]
            | cons z zs ihz =>
              intro hbk
              simp only [rankInListAux]
              split_ifs
              · exact hbk
              · exact ihz (k + 1) (by omega)
    | succ i' =>
      have h0 : x ≠ v := h 0 (by simp) (Nat.zero_lt_succ _)
      simp only [rankInListAux, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hrec : ∀ (j : ℕ) (hj : j < xs.length), j < i' → xs[j] ≠ v := fun j hj hji =>
        h (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji)
      have := ih hrec (base := base + 1) (by omega)
      omega

theorem rankTableFromList_getD {half v : ℕ} (l : List ℕ) (hv : v ≤ half) :
    (rankTableFromList half l).getD v (half + 1) = rankInListAux v 0 l (half + 1) := by
  have hlt : v < half + 1 := by omega
  simp [rankTableFromList, Array.getD, hlt]

theorem coverersList_nodup (n p half t : ℕ) : (coverersList n p half t).Nodup :=
  (List.nodup_range' (s := 1) (n := half)).filter _

theorem coverersList_length_le (n p half t : ℕ) : (coverersList n p half t).length ≤ half := by
  unfold coverersList
  calc ((List.range' 1 half).filter _).length
      ≤ (List.range' 1 half).length := List.length_filter_le _ _
    _ = half := List.length_range'

theorem coverersTable_nodup (n p half t : ℕ) :
    ((coverersTable n p half)[t]?.getD []).Nodup := by
  unfold coverersTable
  by_cases ht : t < half
  · simp [ht, coverersList_nodup]
  · simp [ht]

theorem coverersTable_length_le (n p half t : ℕ) :
    ((coverersTable n p half)[t]?.getD []).length ≤ half := by
  unfold coverersTable
  by_cases ht : t < half
  · simp [ht, coverersList_length_le]
  · simp [ht]

theorem coverersTable_mem_le {n p half t w : ℕ}
    (hw : w ∈ (coverersTable n p half)[t]?.getD []) : w ≤ half := by
  unfold coverersTable at hw
  by_cases ht : t < half
  · simp only [ht, Array.getElem?_ofFn, ↓reduceDIte, Option.getD_some, coverersList,
      List.mem_filter, List.mem_range'] at hw
    omega
  · simp [ht] at hw

theorem not_mem_coverersTable_of_not_bad {n p half t v : ℕ}
    (hnb : isBadTime n p (t + 1) v = false) :
    v ∉ (coverersTable n p half)[t]?.getD [] := by
  unfold coverersTable
  by_cases ht : t < half
  · simp only [ht, Array.getElem?_ofFn, ↓reduceDIte, Option.getD_some, coverersList,
      List.mem_filter, not_and]
    intro _ hb
    rw [hnb] at hb
    cases hb
  · simp [ht]

/-! ### Section 3: Sorting, Lexicographic Tail, and Permutation Invariance -/

theorem listInsertSort_perm (x : ℕ) (l : List ℕ) : (listInsertSort x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [listInsertSort]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortListNat_perm (l : List ℕ) : (sortListNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (listInsertSort_perm x (sortListNat xs)).trans (ih.cons x)

theorem listInsertSort_pairwise (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    (listInsertSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listInsertSort]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    simp only [listInsertSort]
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy
      · exact le_trans hxy (h.1 z hz)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih h.2⟩
      have hz' := (listInsertSort_perm x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · omega
      · exact h.1 z hz'

theorem sortListNat_pairwise (l : List ℕ) : (sortListNat l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortListNat]
  | cons x xs ih => exact listInsertSort_pairwise x ih

theorem sortListNat_eq_of_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    sortListNat l₁ = sortListNat l₂ := by
  have hp' : (sortListNat l₁).Perm (sortListNat l₂) :=
    (sortListNat_perm l₁).trans (hp.trans (sortListNat_perm l₂).symm)
  exact hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortListNat_pairwise l₁) (sortListNat_pairwise l₂)

theorem listLexLt_iff (l₁ l₂ : List ℕ) :
    listLexLt l₁ l₂ = true ↔ l₁ < l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [listLexLt]
    | cons y ys =>
      simp only [listLexLt, true_iff]
      exact List.Lex.nil
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp only [listLexLt, Bool.false_eq_true, false_iff]
      intro h
      cases h
    | cons y ys =>
      simp only [listLexLt]
      split_ifs with hxy hyx
      · simp only [true_iff]
        exact List.Lex.rel hxy
      · simp only [false_iff]
        intro h
        cases h with
        | rel hlt => omega
        | cons _ => omega
      · have heq : x = y := by omega
        subst heq
        rw [ih ys]
        constructor
        · intro h; exact List.Lex.cons h
        · intro h
          cases h with
          | rel hlt => omega
          | cons hrest => exact hrest

/-- The sorted-tuple tail key (as `List ℕ` with lexicographic `LinearOrder`), matching Rust
`leaf_is_canonical`. Uses `List.mergeSort` so it is independent of `meta`-imported code. -/
def sortedTail {n : ℕ} (a : Fin n → ℕ) : List ℕ :=
  (List.ofFn a).mergeSort (· ≤ ·)

theorem sortListNat_eq_mergeSort (l : List ℕ) :
    sortListNat l = l.mergeSort (· ≤ ·) := by
  have hp : (sortListNat l).Perm (l.mergeSort (· ≤ ·)) :=
    (sortListNat_perm l).trans (List.mergeSort_perm l _).symm
  have hpw : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp_all; omega)
      (fun a b => by simp; omega)
      l
    exact h1.imp (by simp)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (sortListNat_pairwise l) hpw

theorem listOfFn_comp_perm {n : ℕ} (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (a ∘ σ)).Perm (List.ofFn a) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  apply List.Perm.map
  exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr (fun x => by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm x, by simp⟩)

theorem sortedTail_comp_perm {n : ℕ} (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    sortedTail (a ∘ σ) = sortedTail a := by
  unfold sortedTail
  rw [← sortListNat_eq_mergeSort, ← sortListNat_eq_mergeSort]
  exact sortListNat_eq_of_perm (listOfFn_comp_perm a σ)

theorem rhoK_comp_perm {n : ℕ} (rootRank : ℕ → ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    rhoK rootRank (a ∘ σ) = rhoK rootRank a := by
  unfold rhoK
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

theorem sigmaK_comp_perm {n : ℕ} (rootRank : ℕ → ℕ) (rank1 : WithTop ℕ → ℕ → ℕ)
    (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    sigmaK rootRank rank1 (a ∘ σ) = sigmaK rootRank rank1 a := by
  unfold sigmaK
  rw [rhoK_comp_perm]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

theorem orderlyKey_comp_perm {n : ℕ} (rootRank : ℕ → ℕ) (rank1 : WithTop ℕ → ℕ → ℕ)
    (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    orderlyKey rootRank rank1 sortedTail (a ∘ σ) = orderlyKey rootRank rank1 sortedTail a := by
  unfold orderlyKey
  rw [rhoK_comp_perm, sigmaK_comp_perm, sortedTail_comp_perm]

theorem copyAt_comp_perm {n : ℕ} (p : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    copyAt p (a ∘ σ) j = (copyAt p a (σ j)) ∘ σ := by
  funext i; rfl

/-- `KeyMinimal` for the rust orderly key `(ρ, σ, sortedTail)` is permutation-invariant. -/
theorem keyMinimal_comp_perm {n p : ℕ} (rootRank : ℕ → ℕ) (rank1 : WithTop ℕ → ℕ → ℕ)
    {a : Fin n → ℕ} (hmin : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) a)
    (σ : Equiv.Perm (Fin n)) :
    KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (a ∘ σ) := by
  intro j
  rw [orderlyKey_comp_perm, copyAt_comp_perm, orderlyKey_comp_perm]
  exact hmin (σ j)

/-! ### Section 4: DFS Invariants (Sibling-Forbid Completeness, `ρ = rootRank(acc[1])`, `σ = rank1 ρ (acc[2])`) -/

/-- **Sibling-forbid completeness (indexed form):**
In `allCandsIdxForb body base L forb`, if no remaining coordinate of `a` is forbidden and at least
one remaining coordinate lies in `L`, then the *first* hit `L[idx]` in `L` is visited with:
1. `a i0 = L[idx]` for some `i0 ≥ depth`,
2. no remaining coordinate equals any earlier `L[j]` (`j < idx`),
3. the sibling-updated `forb'` still forbids no remaining coordinate of `a`, and
4. `body (base + idx) L[idx] forb' = true`. -/
theorem allCandsIdxForb_sound {n depth : ℕ} {a : Fin n → ℕ}
    {body : ℕ → ℕ → BitSet4 → Bool} {L : List ℕ} {base : ℕ} {forb : BitSet4}
    (hL256 : ∀ w ∈ L, w < 256)
    (ha256 : ∀ i : Fin n, a i < 256)
    (hforb : ∀ i : Fin n, depth ≤ i.val → forb.test (a i) = false)
    (hex : ∃ i : Fin n, depth ≤ i.val ∧ a i ∈ L)
    (hall : allCandsIdxForb body base L forb = true) :
    ∃ (idx : ℕ) (hidx : idx < L.length) (i0 : Fin n) (forb' : BitSet4),
      depth ≤ i0.val ∧ a i0 = L[idx] ∧
      (∀ (j : ℕ) (hj : j < L.length), j < idx → ∀ i : Fin n, depth ≤ i.val → a i ≠ L[j]) ∧
      (∀ i : Fin n, depth ≤ i.val → forb'.test (a i) = false) ∧
      body (base + idx) L[idx] forb' = true := by
  induction L generalizing base forb with
  | nil =>
    obtain ⟨_, _, hmem⟩ := hex
    simp at hmem
  | cons v vs ih =>
    have hv256 : v < 256 := hL256 v (List.mem_cons_self ..)
    have hvs256 : ∀ w ∈ vs, w < 256 := fun w hw => hL256 w (List.mem_cons_of_mem _ hw)
    by_cases hhit : ∃ i : Fin n, depth ≤ i.val ∧ a i = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandsIdxForb, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
      refine ⟨0, Nat.zero_lt_succ _, i0, forb, hi0_ge, hi0_eq, ?_, hforb, ?_⟩
      · intro j _ hj; omega
      · simpa using hall.1
    · push Not at hhit
      have hex_vs : ∃ i : Fin n, depth ≤ i.val ∧ a i ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact absurd heq (hhit i hi_ge)
        · exact ⟨i, hi_ge, hmem⟩
      simp only [allCandsIdxForb] at hall
      by_cases hfv : forb.test v = true
      · simp only [hfv, ↓reduceIte] at hall
        obtain ⟨idx, hidx, i0, forb', hi0_ge, hi0_eq, hmin, hforb', hbody⟩ :=
          ih hvs256 hforb hex_vs hall
        refine ⟨idx + 1, Nat.succ_lt_succ hidx, i0, forb', hi0_ge, hi0_eq, ?_, hforb', ?_⟩
        · intro j hj hji i hi_ge
          cases j with
          | zero => exact hhit i hi_ge
          | succ j' => exact hmin j' (by simpa using hj) (Nat.lt_of_succ_lt_succ hji) i hi_ge
        · simpa [Nat.add_assoc, Nat.add_comm 1] using hbody
      · have hfv' : forb.test v = false := Bool.eq_false_iff.mpr hfv
        simp only [hfv', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
        have hforb_next : ∀ i : Fin n, depth ≤ i.val → (forb.set v).test (a i) = false := by
          intro i hi_ge
          rw [BitSet4.test_set _ hv256 (ha256 i), hforb i hi_ge, Bool.false_or, decide_eq_false]
          exact Ne.symm (hhit i hi_ge)
        obtain ⟨idx, hidx, i0, forb', hi0_ge, hi0_eq, hmin, hforb', hbody⟩ :=
          ih hvs256 hforb_next hex_vs hall.2
        refine ⟨idx + 1, Nat.succ_lt_succ hidx, i0, forb', hi0_ge, hi0_eq, ?_, hforb', ?_⟩
        · intro j hj hji i hi_ge
          cases j with
          | zero => exact hhit i hi_ge
          | succ j' => exact hmin j' (by simpa using hj) (Nat.lt_of_succ_lt_succ hji) i hi_ge
        · simpa [Nat.add_assoc, Nat.add_comm 1] using hbody

/-- **DFS invariant 1 (`ρ = rootRank(acc[1])`):**
Inside root subtree `rho` (the first root coverer in `R = covTable[t0]` hit by `a`),
`rhoK rootRank a = rho` and `rootRank (R[rho]) = rho`. -/
theorem rhoK_eq_of_root_branch {n p half t0 rho : ℕ} {a : Fin n → ℕ}
    (hn : 0 < n)
    (ht0_uncov : isBadTime n p (t0 + 1) 1 = false)
    (ha0 : a ⟨0, hn⟩ = 1)
    (ha_le : ∀ i : Fin n, a i ≤ half)
    (hrho : rho < ((coverersTable n p half)[t0]?.getD []).length)
    (i0 : Fin n) (hi0_eq : a i0 = ((coverersTable n p half)[t0]?.getD [])[rho])
    (hmin : ∀ (j : ℕ) (hj : j < ((coverersTable n p half)[t0]?.getD []).length),
      j < rho → ∀ i : Fin n, 1 ≤ i.val → a i ≠ ((coverersTable n p half)[t0]?.getD [])[j]) :
    let R := (coverersTable n p half)[t0]?.getD []
    let rootRank : ℕ → ℕ := fun v => (rankTableFromList half R).getD v (half + 1)
    rhoK rootRank a = (rho : WithTop ℕ) ∧ rootRank R[rho] = rho := by
  intro R rootRank
  have hrho' : rho < R.length := hrho
  have hnodup : R.Nodup := coverersTable_nodup n p half t0
  have hRlen : R.length ≤ half := coverersTable_length_le n p half t0
  have h1_not_mem : 1 ∉ R := not_mem_coverersTable_of_not_bad ht0_uncov
  have hrr_rho : rootRank R[rho] = rho := by
    have hle : R[rho] ≤ half := by rw [← hi0_eq]; exact ha_le i0
    show (rankTableFromList half R).getD R[rho] (half + 1) = rho
    rw [rankTableFromList_getD R hle, rankInListAux_eq_of_getElem hnodup hrho' 0 (half + 1),
      zero_add]
  refine ⟨?_, hrr_rho⟩
  apply le_antisymm
  · have hle := rhoK_le rootRank a i0
    rwa [hi0_eq, hrr_rho] at hle
  · unfold rhoK
    rw [Finset.le_min_iff]
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    apply WithTop.coe_le_coe.mpr
    show rho ≤ (rankTableFromList half R).getD (a i) (half + 1)
    rw [rankTableFromList_getD R (ha_le i)]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hi_eq, ha0, rankInListAux_of_not_mem h1_not_mem]
      omega
    · have := rankInListAux_ge_of_not_mem_prefix (v := a i) (base := 0) (dflt := half + 1)
        (i := rho) (l := R) (fun j hj hji => Ne.symm (hmin j hj hji i (by omega))) (by omega)
      simpa using this

/-- **DFS invariant 2 (`σ = rank1 ρ (acc[2])`):**
At depth 2 inside root subtree `rho`, when `t1` is uncovered by both `1` and `r_rho`,
and `sigma` is the first coverer in `S = covTable[t1]` hit by `a` at index `≥ 2`,
`sigmaK rootRank rank1 a = sigma` and `rank1 (rho : WithTop ℕ) S[sigma] = sigma`. -/
theorem sigmaK_eq_of_depth2_branch {n p half t1 rho sigma : ℕ}
    {rootRank : ℕ → ℕ} {rank1 : WithTop ℕ → ℕ → ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n)
    (ht1_uncov1 : isBadTime n p (t1 + 1) 1 = false)
    (ht1_uncovR : isBadTime n p (t1 + 1) (a ⟨1, by omega⟩) = false)
    (ha0 : a ⟨0, by omega⟩ = 1)
    (ha_le : ∀ i : Fin n, a i ≤ half)
    (hrho_eq : rhoK rootRank a = (rho : WithTop ℕ))
    (hrank1_rho : ∀ v ≤ half,
      rank1 (rho : WithTop ℕ) v =
        (rankTableFromList half ((coverersTable n p half)[t1]?.getD [])).getD v (half + 1))
    (hsigma : sigma < ((coverersTable n p half)[t1]?.getD []).length)
    (i1 : Fin n) (hi1_eq : a i1 = ((coverersTable n p half)[t1]?.getD [])[sigma])
    (hmin : ∀ (j : ℕ) (hj : j < ((coverersTable n p half)[t1]?.getD []).length),
      j < sigma → ∀ i : Fin n, 2 ≤ i.val → a i ≠ ((coverersTable n p half)[t1]?.getD [])[j]) :
    let S := (coverersTable n p half)[t1]?.getD []
    sigmaK rootRank rank1 a = (sigma : WithTop ℕ) ∧ rank1 (rho : WithTop ℕ) S[sigma] = sigma := by
  intro S
  have hsigma' : sigma < S.length := hsigma
  have hnodup : S.Nodup := coverersTable_nodup n p half t1
  have hSlen : S.length ≤ half := coverersTable_length_le n p half t1
  have hsigma_le : sigma ≤ half := Nat.le_of_lt (Nat.lt_of_lt_of_le hsigma' hSlen)
  have h1_not_mem : 1 ∉ S := not_mem_coverersTable_of_not_bad ht1_uncov1
  have hR_not_mem : a ⟨1, by omega⟩ ∉ S := not_mem_coverersTable_of_not_bad ht1_uncovR
  have hr1_sigma : rank1 (rho : WithTop ℕ) S[sigma] = sigma := by
    have hle : S[sigma] ≤ half := by rw [← hi1_eq]; exact ha_le i1
    rw [hrank1_rho _ hle, rankTableFromList_getD S hle,
      rankInListAux_eq_of_getElem hnodup hsigma' 0 (half + 1), zero_add]
  refine ⟨?_, hr1_sigma⟩
  apply le_antisymm
  · have hle := sigmaK_le rootRank rank1 a i1
    rwa [hrho_eq, hi1_eq, hr1_sigma] at hle
  · unfold sigmaK
    rw [hrho_eq, Finset.le_min_iff]
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    apply WithTop.coe_le_coe.mpr
    rw [hrank1_rho (a i) (ha_le i), rankTableFromList_getD S (ha_le i)]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, ha0, rankInListAux_of_not_mem h1_not_mem]
      exact Nat.le_succ_of_le hsigma_le
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq, rankInListAux_of_not_mem hR_not_mem]
        exact Nat.le_succ_of_le hsigma_le
      · have := rankInListAux_ge_of_not_mem_prefix (v := a i) (base := 0) (dflt := half + 1)
          (i := sigma) (l := S) (fun j hj hji => Ne.symm (hmin j hj hji i (by omega))) (by omega)
        simpa using this

/-! ### Section 5: O3, O4, and LEAF Soundness Bridges -/

theorem foldl_forbProp_test_false {p half s w : ℕ} (hp_odd : p % 2 = 1) (hhalf : half = (p - 1) / 2)
    (hhalf_255 : half < 256) (hw256 : w < 256) {prevRoot : List ℕ} {init : BitSet4}
    (hinit : init.test w = false)
    (hprev : ∀ r ∈ prevRoot, r ≤ half ∧ foldP p (s * r) ≠ w ∧ foldP p (s * modInvP p r) ≠ w) :
    (prevRoot.foldl
      (fun acc r =>
        let f1 := fastFoldP p (s * r)
        let f2 := fastFoldP p (s * (invTable p half).getD r 0)
        (acc.set f1).set f2)
      init).test w = false := by
  induction prevRoot generalizing init with
  | nil => exact hinit
  | cons r rs ih =>
    have hr := hprev r (List.mem_cons_self ..)
    have hf1_le : fastFoldP p (s * r) < 256 := by
      rw [fastFoldP_eq]; have := foldP_le (x := s * r) hp_odd; omega
    have hf2_le : fastFoldP p (s * (invTable p half).getD r 0) < 256 := by
      rw [fastFoldP_eq]; have := foldP_le (x := s * (invTable p half).getD r 0) hp_odd; omega
    apply ih
    · rw [BitSet4.test_set _ hf2_le hw256, BitSet4.test_set _ hf1_le hw256,
        hinit, Bool.false_or, decide_eq_false, decide_eq_false]
      · simp
      · rw [fastFoldP_eq, invTable_getD hr.1]; exact hr.2.2
      · rw [fastFoldP_eq]; exact hr.2.1
    · exact fun r' hr' => hprev r' (List.mem_cons_of_mem _ hr')

/-- **O3 soundness:** on a `KeyMinimal` cover `a` with `rhoK rootRank a = rho`,
the O3 forbid set `F_{a j}` (`forbPropTable[a j]`) never forbids any `a i`. -/
theorem forbPropTable_sound {n p half t0 rho : ℕ} [hpF : Fact p.Prime]
    {rank1 : WithTop ℕ → ℕ → ℕ} {a : Fin n → ℕ}
    (hp2 : 2 < p) (hhalf : half = (p - 1) / 2) (hhalf_255 : half < 256)
    (ha_range : ∀ i : Fin n, 1 ≤ a i ∧ a i ≤ half)
    (hrho_eq : rhoK (fun v => (rankTableFromList half ((coverersTable n p half)[t0]?.getD [])).getD v (half + 1)) a = (rho : WithTop ℕ))
    (hmin : KeyMinimal p (orderlyKey (fun v => (rankTableFromList half ((coverersTable n p half)[t0]?.getD [])).getD v (half + 1)) rank1 sortedTail) a)
    (j i : Fin n) :
    ((forbPropTable p half (invTable p half) ((coverersTable n p half)[t0]?.getD []) rho).getD (a j) BitSet4.zero).test (a i) = false := by
  set R := (coverersTable n p half)[t0]?.getD []
  set rootRank : ℕ → ℕ := fun v => (rankTableFromList half R).getD v (half + 1)
  have hp_odd : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left (by omega)
  have ha_nz : ∀ k : Fin n, ((a k : ℕ) : ZMod p) ≠ 0 := by
    intro k hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hkr := ha_range k
    have := Nat.le_of_dvd (by omega) hz
    omega
  have hj_lt : a j < half + 1 := by have := (ha_range j).2; omega
  have hget : (forbPropTable p half (invTable p half) R rho).getD (a j) BitSet4.zero =
      forbPropFor p (invTable p half) (R.take rho) (a j) := by
    simp [forbPropTable, Array.getD, hj_lt]
  rw [hget]
  unfold forbPropFor
  apply foldl_forbProp_test_false hp_odd hhalf hhalf_255 (by have := (ha_range i).2; omega)
    (BitSet4.test_zero _)
  intro r hr_mem
  rw [List.mem_iff_getElem] at hr_mem
  obtain ⟨idx, hidx, rfl⟩ := hr_mem
  have hidx_rho : idx < rho := Nat.lt_of_lt_of_le hidx (List.length_take_le rho R)
  have hidx_R : idx < R.length := Nat.lt_of_lt_of_le hidx (List.length_take_le' rho R)
  have hget_take : (R.take rho)[idx] = R[idx] := List.getElem_take
  rw [hget_take]
  have hr_mem_R : R[idx] ∈ R := List.getElem_mem hidx_R
  have hr_le : R[idx] ≤ half := coverersTable_mem_le hr_mem_R
  have hrr_lt : (rootRank R[idx] : WithTop ℕ) < rhoK rootRank a := by
    rw [hrho_eq]
    suffices (rankTableFromList half R).getD R[idx] (half + 1) < rho by exact_mod_cast this
    rw [rankTableFromList_getD R hr_le,
      rankInListAux_eq_of_getElem (coverersTable_nodup n p half t0) hidx_R 0 (half + 1), zero_add]
    exact hidx_rho
  have ho3 := orderly_O3 rootRank rank1 hp2 ha_nz hmin (by omega : R[idx] ≤ (p - 1) / 2) hrr_lt i j
  exact ⟨hr_le, ho3.1, ho3.2⟩

/-- **Sibling-forbid + O3 propagation soundness** for `allCandsForbO3`. -/
theorem allCandsForbO3_sound {n depth : ℕ} {a : Fin n → ℕ}
    {ofTable : Array BitSet4} {body : ℕ → BitSet4 → Bool} {L : List ℕ} {forb : BitSet4}
    (hL256 : ∀ w ∈ L, w < 256)
    (ha256 : ∀ i : Fin n, a i < 256)
    (hof : ∀ j i : Fin n, (ofTable.getD (a j) BitSet4.zero).test (a i) = false)
    (hforb : ∀ i : Fin n, depth ≤ i.val → forb.test (a i) = false)
    (hex : ∃ i : Fin n, depth ≤ i.val ∧ a i ∈ L)
    (hall : allCandsForbO3 ofTable body L forb = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forbChild : BitSet4),
      depth ≤ i0.val ∧ a i0 = v ∧
      (∀ i : Fin n, depth ≤ i.val → forbChild.test (a i) = false) ∧
      body v forbChild = true := by
  induction L generalizing forb with
  | nil =>
    obtain ⟨_, _, hmem⟩ := hex
    simp at hmem
  | cons v vs ih =>
    have hv256 : v < 256 := hL256 v (List.mem_cons_self ..)
    have hvs256 : ∀ w ∈ vs, w < 256 := fun w hw => hL256 w (List.mem_cons_of_mem _ hw)
    by_cases hhit : ∃ i : Fin n, depth ≤ i.val ∧ a i = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandsForbO3, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
      refine ⟨v, i0, forb.or (ofTable.getD v BitSet4.zero), hi0_ge, hi0_eq, ?_, hall.1⟩
      intro i hi_ge
      rw [BitSet4.test_or, hforb i hi_ge, ← hi0_eq, hof i0 i]
      rfl
    · push Not at hhit
      have hex_vs : ∃ i : Fin n, depth ≤ i.val ∧ a i ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact absurd heq (hhit i hi_ge)
        · exact ⟨i, hi_ge, hmem⟩
      simp only [allCandsForbO3] at hall
      by_cases hfv : forb.test v = true
      · simp only [hfv, ↓reduceIte] at hall
        exact ih hvs256 hforb hex_vs hall
      · have hfv' : forb.test v = false := Bool.eq_false_iff.mpr hfv
        simp only [hfv', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
        have hforb_next : ∀ i : Fin n, depth ≤ i.val → (forb.set v).test (a i) = false := by
          intro i hi_ge
          rw [BitSet4.test_set _ hv256 (ha256 i), hforb i hi_ge, Bool.false_or, decide_eq_false]
          exact Ne.symm (hhit i hi_ge)
        exact ih hvs256 hforb_next hex_vs hall.2

theorem o4HasSmallRank_sound {ratio rank1Rho : Array Nat} {stride sigma s : Nat} {l : List Nat}
    (h : o4HasSmallRank ratio rank1Rho stride sigma s l = true) :
    ∃ a ∈ l, rank1Rho.getD (ratioGet ratio stride a s) stride < sigma := by
  induction l with
  | nil => simp [o4HasSmallRank] at h
  | cons x xs ih =>
    simp only [o4HasSmallRank, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | hrest
    · exact ⟨x, List.mem_cons_self .., hlt⟩
    · obtain ⟨a, ha, hlt⟩ := ih hrest
      exact ⟨a, List.mem_cons_of_mem _ ha, hlt⟩

theorem o4CutLoop_sound {ratio mulR rank1Rho : Array Nat} {stride sigma : Nat}
    {pre : BitSet4} {accRev l : List Nat}
    (h : o4CutLoop ratio mulR rank1Rho stride sigma pre accRev l = true) :
    ∃ s ∈ l, pre.test (mulR.getD s 0) = true ∧
      ∃ a ∈ accRev, rank1Rho.getD (ratioGet ratio stride a s) stride < sigma := by
  induction l with
  | nil => simp [o4CutLoop] at h
  | cons s rest ih =>
    simp only [o4CutLoop, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨_, hpre⟩, hsm⟩ | hrest
    · exact ⟨s, List.mem_cons_self .., hpre, o4HasSmallRank_sound hsm⟩
    · obtain ⟨s', hs', hpre', ha'⟩ := ih hrest
      exact ⟨s', List.mem_cons_of_mem _ hs', hpre', ha'⟩

/-- **O4 soundness:** `o4CutCheck` returns `false` on every `KeyMinimal` cover. -/
theorem o4CutCheck_eq_false {n p half rho sigma r_rho : ℕ} [hpF : Fact p.Prime]
    {rootRank : ℕ → ℕ} {rank1 : WithTop ℕ → ℕ → ℕ} {rank1Rho : Array ℕ}
    {a : Fin n → ℕ} {accRev : List ℕ}
    (hp2 : 2 < p) (hhalf : half = (p - 1) / 2) (hhalf_255 : half < 256)
    (ha_range : ∀ i : Fin n, 1 ≤ a i ∧ a i ≤ half)
    (hrho_eq : rhoK rootRank a = (rho : WithTop ℕ))
    (hr_le : r_rho ≤ half)
    (hr_rank : rootRank r_rho = rho)
    (hsigma_eq : sigma > 0 → sigmaK rootRank rank1 a = (sigma : WithTop ℕ))
    (hrank1_eq : sigma > 0 → ∀ v ≤ half, rank1Rho.getD v (half + 1) = rank1 (rho : WithTop ℕ) v)
    (hacc_mem : ∀ x ∈ accRev, ∃ i : Fin n, a i = x)
    (hmin : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) a) :
    o4CutCheck (ratioTable p half (invTable p half)) (mulRTable p half r_rho) rank1Rho
      (half + 1) sigma accRev = false := by
  have hp_odd : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left (by omega)
  have ha_nz : ∀ k : Fin n, ((a k : ℕ) : ZMod p) ≠ 0 := by
    intro k hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hkr := ha_range k
    have := Nat.le_of_dvd (by omega) hz
    omega
  unfold o4CutCheck
  by_cases hsig0 : sigma = 0
  · simp [hsig0]
  · have hsig_pos : sigma > 0 := Nat.pos_of_ne_zero hsig0
    have hbeq : (sigma == 0) = false := beq_false_of_ne hsig0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hcut : o4CutLoop (ratioTable p half (invTable p half)) (mulRTable p half r_rho)
        rank1Rho (half + 1) sigma (bitSetOfList accRev) accRev accRev with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨s, hs_mem, hpre_b, av, hav_mem, hlt⟩ := o4CutLoop_sound hcut
      obtain ⟨si, hsi⟩ := hacc_mem s hs_mem
      obtain ⟨ai, hai⟩ := hacc_mem av hav_mem
      have hs_le : s ≤ half := by rw [← hsi]; exact (ha_range si).2
      have hav_le : av ≤ half := by rw [← hai]; exact (ha_range ai).2
      rw [mulRTable_getD hs_le] at hpre_b
      have hacc256 : ∀ y ∈ accRev, y < 256 := fun y hy => by
        obtain ⟨k, hk⟩ := hacc_mem y hy
        have := (ha_range k).2; omega
      have hb256 : foldP p (s * r_rho) < 256 := by
        have := foldP_le (x := s * r_rho) hp_odd; omega
      have hb_mem : foldP p (s * r_rho) ∈ accRev :=
        (bitSetOfList_test_iff hacc256 hb256).mp hpre_b
      obtain ⟨bi, hbi⟩ := hacc_mem _ hb_mem
      rw [ratioGet_ratioTable hav_le hs_le] at hlt
      have hrat_le : foldP p (av * modInvP p s) ≤ half := by
        have := foldP_le (x := av * modInvP p s) hp_odd; omega
      rw [hrank1_eq hsig_pos _ hrat_le, ← hai, ← hsi] at hlt
      have ho4 := orderly_O4 rootRank rank1 hp2 ha_nz hmin (by omega : r_rho ≤ (p - 1) / 2)
        (by rw [hr_rank, hrho_eq]) (si := si) (bi := bi) (by rw [hbi, hsi]) ai
      rw [hsigma_eq hsig_pos, hrho_eq] at ho4
      have ho4_nat : sigma ≤ rank1 (rho : WithTop ℕ) (foldP p (a ai * modInvP p (a si))) := by
        exact_mod_cast ho4
      omega

theorem rankInListAux_le_dflt {v base dflt : ℕ} {l : List ℕ} (h : base + l.length ≤ dflt) :
    rankInListAux v base l dflt ≤ dflt := by
  induction l generalizing base with
  | nil => simp [rankInListAux]
  | cons x xs ih =>
    simp only [rankInListAux]
    split_ifs
    · simp only [List.length_cons] at h; omega
    · apply ih; simp only [List.length_cons] at h; omega

theorem minRankInList_eq_finset_min {n : ℕ} (f : ℕ → ℕ) (arr : Array ℕ) (dflt : ℕ)
    {a : Fin n → ℕ} {l : List ℕ}
    (hn : 0 < n)
    (hperm : l.Perm (List.ofFn a))
    (harr : ∀ i : Fin n, arr.getD (a i) dflt = f (a i))
    (hle : ∀ i : Fin n, arr.getD (a i) dflt ≤ dflt) :
    (minRankInList arr dflt l : WithTop ℕ) = (Finset.univ.image fun i => f (a i)).min := by
  have hmem_iff : ∀ x, x ∈ l ↔ ∃ i : Fin n, a i = x := fun x => by
    rw [hperm.mem_iff, List.mem_ofFn]
  have hne : l ≠ [] := by
    intro hnil
    have hlen := hperm.length_eq
    simp [hnil] at hlen
    omega
  have hall_le : ∀ x ∈ l, arr.getD x dflt ≤ dflt := fun x hx => by
    obtain ⟨i, rfl⟩ := (hmem_iff x).mp hx
    exact hle i
  have hmin_le : ∀ x ∈ l, minRankInList arr dflt l ≤ arr.getD x dflt := by
    clear hperm hmem_iff hne harr hle hall_le
    induction l with
    | nil => intro x hx; simp at hx
    | cons y ys ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [minRankInList]
      rcases hx with rfl | hx
      · exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _) (ih x hx)
  have hex_min : ∃ x ∈ l, minRankInList arr dflt l = arr.getD x dflt := by
    clear hperm hmem_iff harr hle hmin_le
    induction l with
    | nil => exact absurd rfl hne
    | cons y ys ih =>
      have hy_le : arr.getD y dflt ≤ dflt := hall_le y (List.mem_cons_self ..)
      cases ys with
      | nil =>
        refine ⟨y, List.mem_cons_self .., ?_⟩
        simp only [minRankInList]
        exact Nat.min_eq_left hy_le
      | cons z zs =>
        have hys_le : ∀ x ∈ z :: zs, arr.getD x dflt ≤ dflt :=
          fun x hx => hall_le x (List.mem_cons_of_mem _ hx)
        obtain ⟨x, hx_mem, hx_eq⟩ := ih (List.cons_ne_nil _ _) hys_le
        by_cases hcmp : arr.getD y dflt ≤ minRankInList arr dflt (z :: zs)
        · refine ⟨y, List.mem_cons_self .., ?_⟩
          change min (arr.getD y dflt) (minRankInList arr dflt (z :: zs)) = arr.getD y dflt
          exact Nat.min_eq_left hcmp
        · refine ⟨x, List.mem_cons_of_mem _ hx_mem, ?_⟩
          change min (arr.getD y dflt) (minRankInList arr dflt (z :: zs)) = arr.getD x dflt
          rw [Nat.min_eq_right (le_of_not_ge hcmp), hx_eq]
  apply le_antisymm
  · rw [Finset.le_min_iff]
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    apply WithTop.coe_le_coe.mpr
    rw [← harr i]
    exact hmin_le (a i) ((hmem_iff (a i)).mpr ⟨i, rfl⟩)
  · obtain ⟨x, hx_mem, hx_eq⟩ := hex_min
    obtain ⟨i, rfl⟩ := (hmem_iff x).mp hx_mem
    rw [hx_eq, harr i]
    exact Finset.min_le (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem leafIsCanonicalLoop_eq_false_iff {ratio rootRank : Array ℕ} {rank1Tables : Array (Array ℕ)}
    {stride dflt rhoT sigmaT : ℕ} {sortedT acc l : List ℕ} :
    leafIsCanonicalLoop ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc l = false ↔
      ∃ s ∈ l, s ≠ 1 ∧
        leafCopyLt ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc s = true := by
  induction l with
  | nil => simp [leafIsCanonicalLoop]
  | cons s rest ih =>
    simp only [leafIsCanonicalLoop]
    by_cases hs1 : s = 1
    · simp only [hs1, beq_self_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨s', hs', hne, hlt⟩; exact ⟨s', Or.inr hs', hne, hlt⟩
      · rintro ⟨s', rfl | hs', hne, hlt⟩
        · exact absurd rfl hne
        · exact ⟨s', hs', hne, hlt⟩
    · have hbeq : (s == 1) = false := beq_false_of_ne hs1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : leafCopyLt ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc s = true
      · simp only [hlt, ↓reduceIte, true_iff]
        exact ⟨s, List.mem_cons_self .., hs1, hlt⟩
      · have hltf : leafCopyLt ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc s = false :=
          Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨s', hs', hne, hlt'⟩; exact ⟨s', Or.inr hs', hne, hlt'⟩
        · rintro ⟨s', rfl | hs', hne, hlt'⟩
          · exact absurd hlt' hlt
          · exact ⟨s', hs', hne, hlt'⟩

/-- **LEAF soundness:** `leafIsCanonical` returns `true` on every `KeyMinimal` cover. -/
theorem leafIsCanonical_eq_true {n p half rho : ℕ} [hpF : Fact p.Prime]
    {rootRankArr : Array ℕ} {rank1Tables : Array (Array ℕ)}
    {rootRank : ℕ → ℕ} {rank1 : WithTop ℕ → ℕ → ℕ}
    {a : Fin n → ℕ} {acc : List ℕ}
    (hn : 0 < n) (hp2 : 2 < p) (hhalf : half = (p - 1) / 2)
    (ha_range : ∀ i : Fin n, 1 ≤ a i ∧ a i ≤ half)
    (hperm : acc.Perm (List.ofFn a))
    (hrr_eq : ∀ v ≤ half, rootRankArr.getD v (half + 1) = rootRank v)
    (hrr_le : ∀ v ≤ half, rootRank v ≤ half + 1)
    (hr1_eq : ∀ v ≤ half, (rank1Tables.getD rho #[]).getD v (half + 1) = rank1 (rho : WithTop ℕ) v)
    (hr1_le : ∀ v ≤ half, rank1 (rho : WithTop ℕ) v ≤ half + 1)
    (hrho_eq : rhoK rootRank a = (rho : WithTop ℕ))
    (hmin : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) a) :
    leafIsCanonical (ratioTable p half (invTable p half)) rootRankArr rank1Tables
      (half + 1) (half + 1) rho acc = true := by
  have hp_odd : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left (by omega)
  cases hleaf : leafIsCanonical (ratioTable p half (invTable p half)) rootRankArr rank1Tables
      (half + 1) (half + 1) rho acc with
  | true => rfl
  | false =>
    exfalso
    unfold leafIsCanonical at hleaf
    rw [leafIsCanonicalLoop_eq_false_iff] at hleaf
    obtain ⟨s, hs_mem, -, hcopy_lt⟩ := hleaf
    have hs_ofFn : s ∈ List.ofFn a := hperm.mem_iff.mp hs_mem
    rw [List.mem_ofFn] at hs_ofFn
    obtain ⟨j, rfl⟩ := hs_ofFn
    set b : Fin n → ℕ := copyAt p a j
    have hb_le : ∀ i : Fin n, b i ≤ half := fun i => by
      change foldP p (a i * modInvP p (a j)) ≤ half
      have := foldP_le (x := a i * modInvP p (a j)) hp_odd; omega
    have hcopy_perm :
        (acc.map (fun x => ratioGet (ratioTable p half (invTable p half)) (half + 1) x (a j))).Perm
          (List.ofFn b) := by
      have h1 : (acc.map (fun x => ratioGet (ratioTable p half (invTable p half)) (half + 1) x (a j))).Perm
          ((List.ofFn a).map (fun x => ratioGet (ratioTable p half (invTable p half)) (half + 1) x (a j))) :=
        hperm.map _
      have h2 : (List.ofFn a).map (fun x => ratioGet (ratioTable p half (invTable p half)) (half + 1) x (a j)) =
          List.ofFn b := by
        rw [List.map_ofFn]
        congr 1
        funext i
        exact ratioGet_ratioTable (ha_range i).2 (ha_range j).2
      rwa [h2] at h1
    set copy := acc.map (fun x => ratioGet (ratioTable p half (invTable p half)) (half + 1) x (a j))
    set rhoU := minRankInList rootRankArr (half + 1) copy
    set sigmaT := minRankInList (rank1Tables.getD rho #[]) (half + 1) acc
    set sigmaU := minRankInList (rank1Tables.getD rho #[]) (half + 1) copy
    have hrhoU_eq : (rhoU : WithTop ℕ) = rhoK rootRank b :=
      minRankInList_eq_finset_min rootRank rootRankArr (half + 1) hn hcopy_perm
        (fun i => hrr_eq (b i) (hb_le i))
        (fun i => by rw [hrr_eq (b i) (hb_le i)]; exact hrr_le (b i) (hb_le i))
    have hsigmaT_eq : (sigmaT : WithTop ℕ) = sigmaK rootRank rank1 a := by
      unfold sigmaK
      rw [hrho_eq]
      exact minRankInList_eq_finset_min (rank1 (rho : WithTop ℕ)) (rank1Tables.getD rho #[])
        (half + 1) hn hperm
        (fun i => hr1_eq (a i) (ha_range i).2)
        (fun i => by rw [hr1_eq (a i) (ha_range i).2]; exact hr1_le (a i) (ha_range i).2)
    have hkey_le := hmin j
    have hkey_not_lt : ¬ orderlyKey rootRank rank1 sortedTail b <
        orderlyKey rootRank rank1 sortedTail a := not_lt.mpr hkey_le
    apply hkey_not_lt
    unfold leafCopyLt at hcopy_lt
    change (if rhoU < rho then true else if rho < rhoU then false else
      if sigmaU < sigmaT then true else if sigmaT < sigmaU then false else
      listLexLt (sortListNat copy) (sortListNat acc)) = true at hcopy_lt
    unfold orderlyKey
    rw [Prod.Lex.toLex_lt_toLex]
    split_ifs at hcopy_lt with h1 h2 h3 h4
    · left
      show rhoK rootRank b < rhoK rootRank a
      rw [← hrhoU_eq, hrho_eq]
      exact WithTop.coe_lt_coe.mpr h1
    · right
      have hrho_eq_nat : rhoU = rho := by omega
      have hrho_b : rhoK rootRank b = rhoK rootRank a := by
        rw [← hrhoU_eq, hrho_eq, hrho_eq_nat]
      refine ⟨hrho_b, ?_⟩
      change toLex (sigmaK rootRank rank1 b, sortedTail b) <
        toLex (sigmaK rootRank rank1 a, sortedTail a)
      rw [Prod.Lex.toLex_lt_toLex]
      left
      show sigmaK rootRank rank1 b < sigmaK rootRank rank1 a
      have hsigmaU_eq : (sigmaU : WithTop ℕ) = sigmaK rootRank rank1 b := by
        unfold sigmaK
        rw [hrho_b, hrho_eq]
        exact minRankInList_eq_finset_min (rank1 (rho : WithTop ℕ)) (rank1Tables.getD rho #[])
          (half + 1) hn hcopy_perm
          (fun i => hr1_eq (b i) (hb_le i))
          (fun i => by rw [hr1_eq (b i) (hb_le i)]; exact hr1_le (b i) (hb_le i))
      rw [← hsigmaU_eq, ← hsigmaT_eq]
      exact WithTop.coe_lt_coe.mpr h3
    · right
      have hrho_eq_nat : rhoU = rho := by omega
      have hrho_b : rhoK rootRank b = rhoK rootRank a := by
        rw [← hrhoU_eq, hrho_eq, hrho_eq_nat]
      have hsigma_eq_nat : sigmaU = sigmaT := by omega
      have hsigma_b : sigmaK rootRank rank1 b = sigmaK rootRank rank1 a := by
        have hsigmaU_eq : (sigmaU : WithTop ℕ) = sigmaK rootRank rank1 b := by
          unfold sigmaK
          rw [hrho_b, hrho_eq]
          exact minRankInList_eq_finset_min (rank1 (rho : WithTop ℕ)) (rank1Tables.getD rho #[])
            (half + 1) hn hcopy_perm
            (fun i => hr1_eq (b i) (hb_le i))
            (fun i => by rw [hr1_eq (b i) (hb_le i)]; exact hr1_le (b i) (hb_le i))
        rw [← hsigmaU_eq, ← hsigmaT_eq, hsigma_eq_nat]
      refine ⟨hrho_b, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨hsigma_b, ?_⟩
      rw [listLexLt_iff] at hcopy_lt
      unfold sortedTail
      rw [← sortListNat_eq_mergeSort, ← sortListNat_eq_mergeSort,
        ← sortListNat_eq_of_perm hcopy_perm, ← sortListNat_eq_of_perm hperm]
      exact hcopy_lt

end LonelyRunner
