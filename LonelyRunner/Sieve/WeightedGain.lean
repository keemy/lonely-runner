module

public import LonelyRunner.Sieve.CoverChecker
public import Mathlib.Data.Multiset.Sort

@[expose] public section

/-!
# Weighted Gain Pruning `(B)/(E)` via Top-`s` Sums

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`:
* `Search.lean` §(b): `gain`, `IsTop`, `bound_B`, `bound_E`, `prune_B`, `prune_E`
* `TopSum.lean`: `topSum`, `sum_sublist_le_take`, `isTop_topSum`, `prune_B_topSum`, `prune_E_topSum`

Extended with:
* `topSum_mono_subset` and `topSum_delete_sound` (justifying our zero-re-sort `O(1)` per-class
  `(E)` deletion check against `topSum f R (s - 1)` in `tools/solver/src/wgain.rs`).
* `ValidCompletion`, `prune_E_batch`, and `validCompletion_of_isImproper` bridging directly to
  `LonelyRunner.CoverChecker` (`isBadTime`, `hasTimeWitness`, `isImproper`).
-/

namespace LonelyRunner.WeightedGain

open scoped BigOperators

section SearchCore

variable {X T : Type*}

/-- `C` covers every time in `T`. -/
def IsCover (A : X → Finset T) (C : Finset X) : Prop :=
  ∀ t : T, ∃ x ∈ C, t ∈ A x

/-- Minimal cover: no proper subset covers. -/
def IsMinCover (A : X → Finset T) (C : Finset X) : Prop :=
  IsCover A C ∧ ∀ C' : Finset X, C' ⊂ C → ¬ IsCover A C'

/-- `C ∈ E(ν)` for the node `ν = (S, R)` with `K` slots in total. -/
def InE [DecidableEq X] (A : X → Finset T) (K : ℕ) (S R C : Finset X) : Prop :=
  IsMinCover A C ∧ S ⊆ C ∧ C \ S ⊆ R ∧ C.card ≤ K

theorem IsCover.mono {A : X → Finset T} {C C' : Finset X} (h : IsCover A C) (hsub : C ⊆ C') :
    IsCover A C' := by
  intro t
  obtain ⟨x, hx, ht⟩ := h t
  exact ⟨x, hsub hx, ht⟩

end SearchCore

section Gain

variable {X T : Type*} [DecidableEq T]

/-- `g_w(x) = Σ_{t ∈ U ∩ A x} w t`. -/
def gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (x : X) : ℕ :=
  ∑ t ∈ U.filter (fun t => t ∈ A x), w t

/-- `b` bounds the sum of `f` over every subset of `R` with at most `s` elements. -/
def IsTop (f : X → ℕ) (R : Finset X) (s b : ℕ) : Prop :=
  ∀ Y : Finset X, Y ⊆ R → Y.card ≤ s → ∑ y ∈ Y, f y ≤ b

/-- If `Y` covers `U`, the total weight of `U` is at most the total gain of `Y`. -/
theorem weight_le_sum_gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y : Finset X)
    (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) :
    ∑ t ∈ U, w t ≤ ∑ x ∈ Y, gain A w U x := by
  have hswap : ∑ x ∈ Y, gain A w U x = ∑ t ∈ U, ∑ x ∈ Y, (if t ∈ A x then w t else 0) := by
    unfold gain
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨x, hx, htx⟩ := hcov t ht
  calc
    w t = (if t ∈ A x then w t else 0) := by simp [htx]
    _ ≤ ∑ x ∈ Y, (if t ∈ A x then w t else 0) :=
        Finset.single_le_sum (f := fun x => if t ∈ A x then w t else 0)
          (fun _ _ => Nat.zero_le _) hx

/-- **(B)**: `w(U) ≤ Top_s`. -/
theorem bound_B (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X) (s b : ℕ)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x)
    (htop : IsTop (gain A w U) R s b) : ∑ t ∈ U, w t ≤ b :=
  (weight_le_sum_gain A w U Y hcov).trans (htop Y hY hcard)

/-- **(E)**: every `x ∈ Y` satisfies `g_w(x) + Top_{s-1}(R) ≥ w(U)` (Top over all of `R`). -/
theorem bound_E [DecidableEq X] (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X)
    (s b : ℕ) (x : X)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) (hx : x ∈ Y)
    (htop : IsTop (gain A w U) R (s - 1) b) : ∑ t ∈ U, w t ≤ gain A w U x + b := by
  have h1 := weight_le_sum_gain A w U Y hcov
  have h2 : gain A w U x + ∑ y ∈ Y.erase x, gain A w U y = ∑ y ∈ Y, gain A w U y :=
    Finset.add_sum_erase Y (gain A w U) hx
  have hc : (Y.erase x).card ≤ s - 1 := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have h3 := htop (Y.erase x) ((Finset.erase_subset x Y).trans hY) hc
  omega

section Uncov

variable [DecidableEq X] [Fintype T]

/-- The uncovered times of a partial selection `S`. -/
def uncov (A : X → Finset T) (S : Finset X) : Finset T :=
  Finset.univ.filter (fun t => ∀ x ∈ S, t ∉ A x)

theorem cover_of_inE {A : X → Finset T} {K : ℕ} {S R C : Finset X} (hC : InE A K S R C) :
    ∀ t ∈ uncov A S, ∃ x ∈ C \ S, t ∈ A x := by
  intro t ht
  obtain ⟨x, hxC, htx⟩ := hC.1.1 t
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hxC, fun hxS => ?_⟩, htx⟩
  exact (Finset.mem_filter.mp ht).2 x hxS htx

theorem card_sdiff_le_slots {K : ℕ} {S C : Finset X} (hS : S ⊆ C) (hK : C.card ≤ K) :
    (C \ S).card ≤ K - S.card := by
  have h := Finset.card_sdiff_add_card_eq_card hS
  omega

/-- If (B) fails at a node, `E(ν) = ∅`. -/
theorem prune_B {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card) b)
    (hfail : b < ∑ t ∈ uncov A S, w t) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  have h := bound_B A w (uncov A S) (C \ S) R (K - S.card) b hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) htop
  omega

/-- If (E) fails for `x`, no member of `E(ν)` uses `x` outside `S`. -/
theorem prune_E {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (x : X) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card - 1) b)
    (hfail : gain A w (uncov A S) x + b < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x := by
  intro C hC y hy
  refine Finset.mem_erase.mpr ⟨?_, hC.2.2.1 hy⟩
  intro hyx
  rw [hyx] at hy
  have h := bound_E A w (uncov A S) (C \ S) R (K - S.card) b x hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) hy htop
  omega

end Uncov

end Gain

/-! ### Top-`s` sums (Silver `TopSum.lean`) and `O(1)` deletion monotonicity -/

section TopSum

/-- Sum of the `s` largest values of `f` on `R`. -/
def topSum {X : Type*} (f : X → ℕ) (R : Finset X) (s : ℕ) : ℕ :=
  (((R.val.map f).sort (· ≥ ·)).take s).sum

/-- Any sublist of length `≤ s` of a descending list has sum at most the `take s` prefix sum. -/
theorem sum_sublist_le_take :
    ∀ {l' l : List ℕ} {s : ℕ},
      l'.Sublist l → l.Pairwise (· ≥ ·) → l'.length ≤ s →
      l'.sum ≤ (l.take s).sum
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], _, hsub, _, _ => by cases hsub
  | _ :: _, _ :: _, 0, _, _, hlen => by simp at hlen
  | b :: bs, a :: as, s + 1, hsub, hp, hlen => by
    have hp_as : as.Pairwise (· ≥ ·) := hp.of_cons
    cases hsub with
    | cons _ hrest =>
      have hb_mem : b ∈ as := hrest.subset (by simp)
      have hba : a ≥ b := (List.pairwise_cons.mp hp).1 b hb_mem
      have hbs : bs.Sublist as := (List.sublist_cons_self b bs).trans hrest
      have hlen' : bs.length ≤ s := by
        simp only [List.length_cons] at hlen
        omega
      have ih := sum_sublist_le_take hbs hp_as hlen'
      simp only [List.take_succ_cons, List.sum_cons]
      omega
    | cons_cons _ hrest =>
      have hbs : bs.Sublist as := hrest
      have hlen' : bs.length ≤ s := by
        simp only [List.length_cons] at hlen
        omega
      have ih := sum_sublist_le_take hbs hp_as hlen'
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- If two descending lists of `ℕ` satisfy `(l₁ : Multiset ℕ) ≤ (l₂ : Multiset ℕ)`, then `l₁` is
a sublist of `l₂`. -/
theorem sublist_of_multiset_le_pairwise :
    ∀ {l₁ l₂ : List ℕ},
      l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      (l₁ : Multiset ℕ) ≤ (l₂ : Multiset ℕ) → l₁.Sublist l₂
  | [], _, _, _, _ => List.nil_sublist _
  | b :: bs, [], _, _, hle => by
    have h0 : (b :: bs : Multiset ℕ) = 0 := Multiset.le_zero.mp hle
    simp at h0
  | b :: bs, a :: as, hp₁, hp₂, hle => by
    have hle' : (b ::ₘ (bs : Multiset ℕ)) ≤ (a ::ₘ (as : Multiset ℕ)) := by
      simpa using hle
    have hb_mem : b ∈ a ::ₘ (as : Multiset ℕ) :=
      Multiset.mem_of_le hle' (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hb_mem with hba | hbas
    · subst hba
      have hle_sub : (bs : Multiset ℕ) ≤ (as : Multiset ℕ) :=
        Multiset.cons_le_cons_iff b |>.mp hle'
      exact (sublist_of_multiset_le_pairwise hp₁.of_cons hp₂.of_cons hle_sub).cons_cons b
    · have hba : b ≤ a := (List.pairwise_cons.mp hp₂).1 b (by simpa using hbas)
      by_cases hne : b = a
      · subst hne
        have hle_sub : (bs : Multiset ℕ) ≤ (as : Multiset ℕ) :=
          Multiset.cons_le_cons_iff b |>.mp hle'
        exact (sublist_of_multiset_le_pairwise hp₁.of_cons hp₂.of_cons hle_sub).cons_cons b
      · have ha_notin_bs : a ∉ bs := by
          intro ha
          have hab : b ≥ a := (List.pairwise_cons.mp hp₁).1 a ha
          omega
        have ha_notin : a ∉ (b :: bs : Multiset ℕ) := by
          simp [Ne.symm hne, ha_notin_bs]
        have hle_sub : (b :: bs : Multiset ℕ) ≤ (as : Multiset ℕ) := by
          rw [Multiset.le_iff_count] at hle' ⊢
          intro x
          by_cases hxa : x = a
          · subst hxa
            have h0 : Multiset.count x (b :: bs : Multiset ℕ) = 0 :=
              Multiset.count_eq_zero.mpr ha_notin
            simp [h0]
          · have hx := hle' x
            rw [Multiset.count_cons_of_ne hxa] at hx
            exact hx
        exact (sublist_of_multiset_le_pairwise hp₁ hp₂.of_cons hle_sub).cons a

private theorem multiset_sort_sublist_of_le {m₁ m₂ : Multiset ℕ} (hle : m₁ ≤ m₂) :
    (m₁.sort (· ≥ ·)).Sublist (m₂.sort (· ≥ ·)) := by
  refine sublist_of_multiset_le_pairwise (Multiset.pairwise_sort m₁ (· ≥ ·))
    (Multiset.pairwise_sort m₂ (· ≥ ·)) ?_
  simpa [Multiset.sort_eq] using hle

/-- `topSum f R s` bounds the sum of `f` over every `Y ⊆ R` with `Y.card ≤ s`. -/
theorem isTop_topSum {X : Type*} (f : X → ℕ) (R : Finset X) (s : ℕ) :
    IsTop f R s (topSum f R s) := by
  intro Y hY hcard
  have hle_m : Y.val.map f ≤ R.val.map f :=
    Multiset.map_le_map (Finset.val_le_iff_val_subset.mpr hY)
  have hsub := multiset_sort_sublist_of_le hle_m
  have hlen : ((Y.val.map f).sort (· ≥ ·)).length ≤ s := by
    simpa [Multiset.length_sort] using hcard
  have hsum_eq : ∑ y ∈ Y, f y = ((Y.val.map f).sort (· ≥ ·)).sum := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, Finset.sum_eq_multiset_sum]
  rw [hsum_eq]
  exact sum_sublist_le_take hsub (Multiset.pairwise_sort (R.val.map f) (· ≥ ·)) hlen

/-- `topSum` is monotone in the available set `R`. -/
theorem topSum_mono_subset {X : Type*} {f : X → ℕ} {R₁ R₂ : Finset X}
    (hsub : R₁ ⊆ R₂) (s : ℕ) : topSum f R₁ s ≤ topSum f R₂ s := by
  unfold topSum
  have hle_m : R₁.val.map f ≤ R₂.val.map f :=
    Multiset.map_le_map (Finset.val_le_iff_val_subset.mpr hsub)
  have hsub_list :
      (((R₁.val.map f).sort (· ≥ ·)).take s).Sublist ((R₂.val.map f).sort (· ≥ ·)) :=
    (List.take_sublist s _).trans (multiset_sort_sublist_of_le hle_m)
  exact sum_sublist_le_take hsub_list (Multiset.pairwise_sort (R₂.val.map f) (· ≥ ·))
    (List.length_take_le s _)

/-- `topSum` does not increase upon erasing an element `x`. -/
theorem topSum_erase_le {X : Type*} [DecidableEq X] (f : X → ℕ) (R : Finset X) (x : X) (s : ℕ) :
    topSum f (R.erase x) s ≤ topSum f R s :=
  topSum_mono_subset (Finset.erase_subset x R) s

/-- `(B)` pruning with `topSum`. -/
theorem prune_B_topSum {X T : Type*} [DecidableEq X] [DecidableEq T] [Fintype T]
    {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ)
    (hfail : topSum (gain A w (uncov A S)) R (K - S.card) < ∑ t ∈ uncov A S, w t) :
    ∀ C, ¬ InE A K S R C :=
  prune_B w (topSum (gain A w (uncov A S)) R (K - S.card))
    (isTop_topSum (gain A w (uncov A S)) R (K - S.card)) hfail

/-- `(E)` deletion with `topSum`. -/
theorem prune_E_topSum {X T : Type*} [DecidableEq X] [DecidableEq T] [Fintype T]
    {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (x : X)
    (hfail : gain A w (uncov A S) x +
      topSum (gain A w (uncov A S)) R (K - S.card - 1) < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x :=
  prune_E w x (topSum (gain A w (uncov A S)) R (K - S.card - 1))
    (isTop_topSum (gain A w (uncov A S)) R (K - S.card - 1)) hfail

/-- Soundness of the zero-re-sort `O(1)` per-class `(E)` check: checking
`gain x + topSum R (rem - 1) < W` already implies `gain x + topSum (R.erase x) (rem - 1) < W`
and directly licenses deleting `x` from `R`. -/
theorem topSum_delete_sound {X T : Type*} [DecidableEq X] [DecidableEq T] [Fintype T]
    {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (x : X)
    (hfail : gain A w (uncov A S) x +
      topSum (gain A w (uncov A S)) R (K - S.card - 1) < ∑ t ∈ uncov A S, w t) :
    (gain A w (uncov A S) x +
      topSum (gain A w (uncov A S)) (R.erase x) (K - S.card - 1) < ∑ t ∈ uncov A S, w t) ∧
      ∀ C, InE A K S R C → C \ S ⊆ R.erase x := by
  have hle := topSum_erase_le (gain A w (uncov A S)) R x (K - S.card - 1)
  exact ⟨by omega, prune_E_topSum w x hfail⟩

end TopSum

/-! ### Bridge to `CoverChecker` and valid residual completions -/

section Bridge

variable {X T : Type*}

/-- Residual completion condition used at each DFS node `(U, R, rem)`:
`Y` uses at most `rem` classes from `R` and covers all uncovered times in `U`. -/
def ValidCompletion (A : X → Finset T) (U : Finset T) (rem : ℕ) (R Y : Finset X) : Prop :=
  Y ⊆ R ∧ Y.card ≤ rem ∧ ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x

/-- `(B)` pruning eliminates all valid residual completions. -/
theorem prune_B_completion [DecidableEq T] {A : X → Finset T} {U : Finset T} {rem : ℕ}
    {R : Finset X} (w : T → ℕ)
    (hfail : topSum (gain A w U) R rem < ∑ t ∈ U, w t) :
    ∀ Y, ¬ ValidCompletion A U rem R Y := by
  rintro Y ⟨hY, hcard, hcov⟩
  have h := bound_B A w U Y R rem (topSum (gain A w U) R rem) hY hcard hcov
    (isTop_topSum (gain A w U) R rem)
  omega

/-- Single-class `(E)` deletion preserves all valid residual completions. -/
theorem prune_E_completion [DecidableEq X] [DecidableEq T] {A : X → Finset T} {U : Finset T}
    {rem : ℕ} {R : Finset X} (w : T → ℕ) (x : X)
    (hfail : gain A w U x + topSum (gain A w U) R (rem - 1) < ∑ t ∈ U, w t) :
    ∀ Y, ValidCompletion A U rem R Y → ValidCompletion A U rem (R.erase x) Y := by
  rintro Y ⟨hY, hcard, hcov⟩
  refine ⟨?_, hcard, hcov⟩
  intro y hy
  refine Finset.mem_erase.mpr ⟨?_, hY hy⟩
  intro hyx
  rw [hyx] at hy
  have h := bound_E A w U Y R rem (topSum (gain A w U) R (rem - 1)) x hY hcard hcov hy
    (isTop_topSum (gain A w U) R (rem - 1))
  omega

/-- Batch `(E)` deletion: deleting any list `D` of classes whose `O(1)` bound against `R` fails
in a single round preserves every valid completion (no re-sorting needed within a round). -/
theorem prune_E_batch [DecidableEq X] [DecidableEq T] {A : X → Finset T} {U : Finset T}
    {rem : ℕ} {R : Finset X} (w : T → ℕ) :
    ∀ D : List X,
      (∀ x ∈ D, gain A w U x + topSum (gain A w U) R (rem - 1) < ∑ t ∈ U, w t) →
      ∀ Y, ValidCompletion A U rem R Y → ValidCompletion A U rem (D.foldl Finset.erase R) Y
  | [], _, Y, hV => hV
  | x :: xs, hD, Y, hV => by
    have hV' := prune_E_completion w x (hD x (by simp)) Y hV
    have hD' : ∀ z ∈ xs, gain A w U z + topSum (gain A w U) (R.erase x) (rem - 1) <
        ∑ t ∈ U, w t := by
      intro z hz
      have hle := topSum_erase_le (gain A w U) R x (rem - 1)
      have hz0 := hD z (by simp [hz])
      omega
    exact prune_E_batch w xs hD' Y hV'

/-- Multi-round `(E)` chaining: any sequence of deletions `R' ⊆ R` preserving `ValidCompletion`
composes cleanly across rounds (e.g. `IterDual` recomputing weights after deletions). -/
theorem validCompletion_trans {A : X → Finset T} {U : Finset T} {rem : ℕ} {R₀ R₁ R₂ : Finset X}
    (h₁ : ∀ Y, ValidCompletion A U rem R₀ Y → ValidCompletion A U rem R₁ Y)
    (h₂ : ∀ Y, ValidCompletion A U rem R₁ Y → ValidCompletion A U rem R₂ Y) :
    ∀ Y, ValidCompletion A U rem R₀ Y → ValidCompletion A U rem R₂ Y :=
  fun Y hY => h₂ Y (h₁ Y hY)

/-- Level-1 bad-time cover family matching `CoverChecker.isBadTime`. -/
def lrBadTimes (n p half : ℕ) (v : ℕ) : Finset (Fin half) :=
  Finset.univ.filter fun t => isBadTime n p (t.val + 1) v = true

/-- Any `(n, ell, p)`-improper speed tuple `u` whose mod-`p` residues lie in `1..half`, with
prefix `S` already matched and remaining coordinates yielding `Y` of size `≤ rem` inside `R`,
induces a `ValidCompletion` of `uncov (lrBadTimes n p half) S`. -/
theorem validCompletion_of_isImproper {n ell p half rem : ℕ}
    {u : Fin n → ℕ} {S R Y : Finset ℕ}
    (hell : 0 < ell) (hp : 0 < p) (hhalf : half < p)
    (hu : isImproper ell p u)
    (hY_sub : Y ⊆ R) (hY_card : Y.card ≤ rem)
    (hpart : ∀ i : Fin n, u i % p ∈ S ∨ u i % p ∈ Y) :
    ValidCompletion (lrBadTimes n p half) (uncov (lrBadTimes n p half) S) rem R Y := by
  refine ⟨hY_sub, hY_card, fun t ht => ?_⟩
  have hu1 : isImproper 1 p (fun i => u i % (1 * p)) := by
    have hmul : isImproper (ell * 1) p u := by simpa [mul_one] using hu
    exact isImproper_of_mod Nat.one_pos hp hell hmul
  by_contra hnone
  push Not at hnone
  have hgood_all : ∀ i : Fin n, isBadTime n p (t.val + 1) (u i % p) = false := by
    intro i
    cases hb : isBadTime n p (t.val + 1) (u i % p)
    · rfl
    · have ht_mem : t ∈ lrBadTimes n p half (u i % p) := by
        simp [lrBadTimes, hb]
      rcases hpart i with hiS | hiY
      · exact absurd ht_mem ((Finset.mem_filter.mp ht).2 (u i % p) hiS)
      · exact absurd ht_mem (hnone (u i % p) hiY)
  have hwit : hasTimeWitness 1 p (fun i => u i % (1 * p)) := by
    refine ⟨t.val + 1, by rw [one_mul]; have := t.isLt; omega, fun i => ?_⟩
    have hi := (isBadTime_eq_false_iff hp).mp (hgood_all i)
    simpa [one_mul] using hi
  exact (isImproper_iff.mp hu1).2.2 hwit

end Bridge

end LonelyRunner.WeightedGain
