module

public import LonelyRunner.Sieve.RelationCapsSpecConeV2

@[expose] public section

/-!
# Zero-Enumeration Spectral-Cone v3 (`SpecConeV3`) Algebraic `scCap` Formalization

Formalizes **`SpecConeV3`** on top of `LonelyRunner.Sieve.RelationCapsSpecConeV2`:

1. **Branch A — Exact `𝔽₂`-Coset Support Deduplication (`universal_support_dedup_riesz_le`):**
   On the deduplicated odd-relation set `K ⊆ O` with `suppVec x = suppVec y → x = ±y`, in Case
   `d = 1` (`p ≤ 4 * T`) any two integer coordinate vectors `c₁, c₂ : Fin j → ℤ` with the same
   mod-2 parity vector (`parVec c₁ = parVec c₂`) produce `x₁ = ∑ c₁_k h_k, x₂ = ∑ c₂_k h_k ∈ K`
   with `suppVec x₁ = suppVec x₂`, hence `x₁ = ±x₂`, hence `c₁ = ±c₂` by linear independence.
   Therefore:
   - Every `𝔽₂`-coset contributes `≤ 2` vectors (`1` antipodal pair) to `Cset`.
   - All `j` weight-1 `𝔽₂`-cosets (both unit vectors `±h_k` AND all non-unit `f2Wt = 1`
     combinations `2h₀ ± h_k`, etc.) collapse into `c1 = 2 * j` (`0` extra vectors!).
   - Every higher-weight `𝔽₂`-orbit with per-group odd-count key `key = [o₀, ..., o_{K-1}]`
     is capped at `f2OrbCapFromKey runs key = 2 * ∏_g C(n_g, o_g)`, both per-bucket AND
     collectively across all signatures sharing the same `key`!

2. **Branch B — Disjoint `[3, 3, 3]` Even-Relation Cancellation + Raw `V3`:**
   For profiles `s` with `4 ≤ s.length` and `s.take 3 = [3, 3, 3]`, applies `riesz_T3_bound`
   directly on `(O₃, E₃)` (`(5/8)δ + 7/4`) and bounds `(O \ O₃)` via raw `V3` (`checkV3Cert_sound`
   minus the `6` basis vectors `{±h₀, ±h₁, ±h₂} ⊆ O₃`) with zero support-dedup overlap.

3. **Kernel-Verified `scCapConeV3_{15..20}` Tables, Audits & Drop-In Soundness Theorems:**
   Exports `scCapConeV3_{15..20}`, `decide +kernel` audits `scCapConeV3_{15..20}_audit`,
   universal dominance over `scCapCone{15..16}` / `scCapConeV2_{17..20}`, and drop-in soundness
   theorems `rankR_det_le_scCapConeV3_{15..20}`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
pure kernel verification (`decide +kernel`), and zero warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV3

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2

/-! ## §1. Exact `𝔽₂`-Coset Parity Vector Deduplication & Per-Key Orbit Caps -/

section F2CosetDedup

/-- Per-group odd-entry count signature `f2Key` of a signature `sig : List (List ℕ)`. -/
def sigF2Key (sig : List (List ℕ)) : List ℕ :=
  sig.map fun m => (m.filter fun x => x % 2 == 1).length

/-- Total `𝔽₂` Hamming weight of a signature `sig : List (List ℕ)`. -/
def sigF2Wt (sig : List (List ℕ)) : ℕ :=
  (sigF2Key sig).sum

/-- Exact `𝔽₂`-coset antipodal-pair cap `2 * ∏_g C(n_g, o_g)` for a run list and `f2Key`. -/
def f2OrbCapFromKey (runs : List (ℕ × ℕ)) (key : List ℕ) : ℕ :=
  2 * (runs.zip key).foldl (fun acc x => acc * Nat.choose x.1.2 x.2) 1

/-- Mod-2 parity vector `parVec c : Fin j → Bool` of an integer coordinate vector `c : Fin j → ℤ`. -/
def parVec {j : ℕ} (c : Fin j → ℤ) : Fin j → Bool :=
  fun k => decide ((c k).natAbs % 2 = 1)

/-- Fiberwise antipodal bound: if `parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂` on `S`,
then `S.card ≤ 2 * (S.image parVec).card`. -/
lemma card_le_two_mul_parVec_image {j : ℕ} {S : Finset (Fin j → ℤ)}
    (hS_f2 : ∀ c₁ ∈ S, ∀ c₂ ∈ S, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂) :
    S.card ≤ 2 * (S.image parVec).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := parVec) (t := S.image parVec)
    (fun c hc => Finset.mem_image_of_mem parVec hc)]
  calc ∑ p ∈ S.image parVec, (S.filter fun c => parVec c = p).card
      ≤ ∑ _p ∈ S.image parVec, 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hp
        have hsub : S.filter (fun c => parVec c = parVec c₀) ⊆ ({c₀, -c₀} : Finset (Fin j → ℤ)) := by
          intro c hc
          obtain ⟨hcS, hpeq⟩ := Finset.mem_filter.mp hc
          rcases hS_f2 c hcS c₀ hc₀ hpeq with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    _ = 2 * (S.image parVec).card := by simp [mul_comm]

/-- Weight-1 `𝔽₂`-coset collapse: all `c ∈ C` with `|(parVec c).supp| = 1` contribute `≤ 2 * j`. -/
lemma card_wt1_le_two_mul_j {j : ℕ} {C : Finset (Fin j → ℤ)}
    (hC_f2 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂) :
    (C.filter fun c => (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1).card ≤ 2 * j := by
  classical
  let C1 := C.filter fun c => (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1
  have h1_f2 : ∀ c₁ ∈ C1, ∀ c₂ ∈ C1, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂ :=
    fun c₁ h₁ c₂ h₂ hp => hC_f2 c₁ (Finset.mem_filter.mp h₁).1 c₂ (Finset.mem_filter.mp h₂).1 hp
  have himg_sub : C1.image parVec ⊆ Finset.univ.image (fun i : Fin j => fun k : Fin j => decide (k = i)) := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    have hcard1 : (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1 :=
      (Finset.mem_filter.mp hc).2
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
    funext k
    have hmem : k ∈ Finset.univ.filter (fun i : Fin j => parVec c i = true) ↔ k = i₀ := by
      rw [hi₀]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hk : parVec c k with
    | true =>
      have heq : k = i₀ := hmem.mp hk
      simp [heq]
    | false =>
      have hne : k ≠ i₀ := fun heq => by have := hmem.mpr heq; rw [hk] at this; exact Bool.false_ne_true this
      simp [hne]
  have himg_card : (C1.image parVec).card ≤ j := by
    calc (C1.image parVec).card
        ≤ (Finset.univ.image (fun i : Fin j => fun k : Fin j => decide (k = i))).card :=
          Finset.card_le_card himg_sub
      _ ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_image_le
      _ = j := by simp
  exact le_trans (card_le_two_mul_parVec_image h1_f2) (Nat.mul_le_mul_left 2 himg_card)

/-- For any odd-parity vector `c : Fin j → ℤ`, if `|supp(c)| = 1` then `f2Wt(c) = 1`. -/
lemma f2Wt_eq_one_of_supp_eq_one {j : ℕ} {c : Fin j → ℤ}
    (hodd : (∑ i : Fin j, (c i).natAbs) % 2 = 1)
    (hsupp1 : (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1) :
    (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsupp1
  have hzero : ∀ i : Fin j, i ≠ i₀ → c i = 0 := fun i hne => by
    by_contra hnz
    have hmem : i ∈ Finset.univ.filter (fun k : Fin j => c k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hne hmem
  have hsum_eq : ∑ i : Fin j, (c i).natAbs = (c i₀).natAbs := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hne; rw [hzero i hne]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_eq] at hodd
  have hfilt : Finset.univ.filter (fun i : Fin j => parVec c i = true) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, parVec, decide_eq_true_eq]
    constructor
    · intro hmod
      by_contra hne
      rw [hzero i hne] at hmod; simp at hmod
    · intro rfl; exact hodd
  rw [hfilt, Finset.card_singleton]

private lemma foldl_mul_init (l : List ℕ) (init : ℕ) :
    l.foldl (· * ·) init = init * l.prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, mul_assoc]

private lemma zip_foldl_choose_eq_prod {runs : List (ℕ × ℕ)} {key : List ℕ}
    (hlen : key.length = runs.length) :
    (runs.zip key).foldl (fun acc x => acc * Nat.choose x.1.2 x.2) 1 =
      ∏ g : Fin runs.length, Nat.choose runs[g.1].2 (key.getD g.1 0) := by
  have h1 : ∀ (l : List ((ℕ × ℕ) × ℕ)) (init : ℕ),
      l.foldl (fun acc x => acc * Nat.choose x.1.2 x.2) init =
        init * (l.map fun x => Nat.choose x.1.2 x.2).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [List.foldl_cons, ih, mul_assoc]
  rw [h1, one_mul]
  have hlen_zip : (runs.zip key).length = runs.length := by simp [hlen]
  have hmap_eq : (runs.zip key).map (fun x => Nat.choose x.1.2 x.2) =
      List.ofFn (fun g : Fin runs.length => Nat.choose runs[g.1].2 (key.getD g.1 0)) := by
    apply List.ext_getElem (by simp [hlen_zip])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    have hi_key : i < key.length := by
      simp only [List.length_map, List.length_zip, hlen, min_self] at hi1; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_key]
  rw [hmap_eq, List.prod_ofFn]

/-- For `c ∈ sigOrbit runs sFn sig`, the number of odd coordinates of `c` in group `g` equals
`(sigF2Key sig).getD g.1 0`, and the total `f2Wt(c)` equals `sigF2Wt sig`. -/
lemma sigOrbit_parVec_counts {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hsum : (runs.map Prod.snd).sum = j)
    {sig : List (List ℕ)} {c : Fin j → ℤ}
    (hc : c ∈ sigOrbit runs sFn sig) :
    (sigF2Key sig).length = runs.length ∧
    (∀ g : Fin runs.length,
      (Finset.univ.filter fun t : Fin runs[g.1].2 =>
        parVec c ⟨grpStart runs g.1 + t.1, by
          have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
          rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ = true).card =
      (sigF2Key sig).getD g.1 0) ∧
    (Finset.univ.filter fun i : Fin j => parVec c i = true).card = sigF2Wt sig := by
  classical
  rw [sigOrbit_eq_raw hs_runs] at hc
  have hsig : sigOfVecRaw runs hsum c = sig := (mem_sigOrbitRaw_iff).mp hc
  have hlen_sig : sig.length = runs.length := by rw [← hsig]; simp [sigOfVecRaw]
  have hlen_key : (sigF2Key sig).length = runs.length := by simp [sigF2Key, hlen_sig]
  have hgrp : ∀ g : Fin runs.length,
      (Finset.univ.filter fun t : Fin runs[g.1].2 =>
        parVec c ⟨grpStart runs g.1 + t.1, by
          have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
          rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ = true).card =
      (sigF2Key sig).getD g.1 0 := by
    intro g
    have hg_lt : g.1 < sig.length := by rw [hlen_sig]; exact g.2
    have hg_sig : sig[g.1]'hg_lt =
        sortDesc (List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs) := by
      have h1 := congrArg (fun l => l[g.1]?) hsig
      rw [List.getElem?_eq_getElem hg_lt, sigOfVecRaw, List.getElem?_ofFn] at h1
      simp only [g.2, ↓reduceDIte] at h1
      exact (Option.some.inj h1).symm
    have hkey_g : (sigF2Key sig).getD g.1 0 = ((sig[g.1]'hg_lt).filter fun x => x % 2 == 1).length := by
      simp [sigF2Key, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg_lt]
    rw [hkey_g, hg_sig]
    have hperm : (sortDesc (List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs)).Perm
        (List.ofFn fun t : Fin runs[g.1].2 => (grpSliceRaw runs hsum c g t).natAbs) :=
      sortDesc_perm _
    rw [(hperm.filter (fun x => x % 2 == 1)).length_eq]
    have hofFn_card : ∀ (n : ℕ) (f : Fin n → ℕ),
        ((List.ofFn f).filter fun x => x % 2 == 1).length =
          (Finset.univ.filter fun t : Fin n => f t % 2 = 1).card := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.ofFn_succ, List.filter_cons, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
        have hmap_f : Finset.filter (fun t : Fin (n + 1) => f t % 2 = 1) (Finset.map ⟨Fin.succ, Fin.succ_injective n⟩ Finset.univ) =
            (Finset.univ.filter fun t : Fin n => f t.succ % 2 = 1).map (Fin.succEmb n) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, hy⟩
        have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ.filter fun t : Fin n => f t.succ % 2 = 1).map
            (Fin.succEmb n) := by simp
        by_cases h0 : f 0 % 2 = 1
        · simp only [h0, beq_self_eq_true, ↓reduceIte, List.length_cons]
          rw [hmap_f, Finset.card_insert_of_notMem hnotmem, Finset.card_map, ih (fun t => f t.succ)]
        · have h0b : (f 0 % 2 == 1) = false := beq_false_of_ne h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte, h0]
          rw [hmap_f, Finset.card_map, ih (fun t => f t.succ)]
    rw [hofFn_card]
    rfl
  refine ⟨hlen_key, hgrp, ?_⟩
  -- Total f2Wt = sum over groups g of group odd counts = sigF2Wt sig
  have hpart : (Finset.univ.filter fun i : Fin j => parVec c i = true).card =
      ∑ g : Fin runs.length, (Finset.univ.filter fun i : Fin j => grpOfRunsRaw runs hsum i = g ∧ parVec c i = true).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := grpOfRunsRaw runs hsum) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ => by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hpart]
  have hsum_eq : ∑ g : Fin runs.length,
      (Finset.univ.filter fun i : Fin j => grpOfRunsRaw runs hsum i = g ∧ parVec c i = true).card =
      ∑ g : Fin runs.length, (sigF2Key sig).getD g.1 0 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hgrp g]
    have hle : grpStart runs g.1 + runs[g.1].2 ≤ j := by
      have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
      rw [grpStart_succ g.2, grpStart_end, hsum] at this; exact this
    refine Finset.card_bij (fun i hi =>
        (⟨i.1 - grpStart runs g.1, by
          have h := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin runs[g.1].2))
      (fun i hi => by
        have h1 := (grpOfRunsRaw_iff runs hsum i g).mp (Finset.mem_filter.mp hi).2.1
        have h2 := (Finset.mem_filter.mp hi).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert h2 using 2; exact Fin.ext (by dsimp; omega))
      (fun a ha b hb heq => by
        have ha' := (grpOfRunsRaw_iff runs hsum a g).mp (Finset.mem_filter.mp ha).2.1
        have hb' := (grpOfRunsRaw_iff runs hsum b g).mp (Finset.mem_filter.mp hb).2.1
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun t ht => ⟨⟨grpStart runs g.1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (grpOfRunsRaw_iff runs hsum _ g).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          (Finset.mem_filter.mp ht).2⟩,
        Fin.ext (by dsimp; omega)⟩)
  rw [hsum_eq]
  unfold sigF2Wt
  have hof : sigF2Key sig = List.ofFn fun g : Fin runs.length => (sigF2Key sig).getD g.1 0 := by
    apply List.ext_getElem (by simp [hlen_key])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  conv_rhs => rw [hof]
  rw [List.sum_ofFn]

/-- **Per-`f2Key` `𝔽₂`-Coset Orbit Cap:** Any `S ⊆ C` whose elements all have parity vectors with
per-group odd-count vector `key` (`key.length = runs.length`) has `S.card ≤ f2OrbCapFromKey runs key`. -/
lemma card_le_f2OrbCapFromKey {j : ℕ} {runs : List (ℕ × ℕ)}
    (hsum : (runs.map Prod.snd).sum = j)
    {key : List ℕ} (hlen : key.length = runs.length)
    {S : Finset (Fin j → ℤ)}
    (hS_f2 : ∀ c₁ ∈ S, ∀ c₂ ∈ S, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂)
    (hS_key : ∀ c ∈ S, ∀ g : Fin runs.length,
      (Finset.univ.filter fun t : Fin runs[g.1].2 =>
        parVec c ⟨grpStart runs g.1 + t.1, by
          have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
          rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ = true).card =
      key.getD g.1 0) :
    S.card ≤ f2OrbCapFromKey runs key := by
  classical
  refine le_trans (card_le_two_mul_parVec_image hS_f2) ?_
  unfold f2OrbCapFromKey
  rw [zip_foldl_choose_eq_prod hlen]
  refine Nat.mul_le_mul_left 2 ?_
  -- Inject `S.image parVec` into `Fintype.piFinset fun g => powersetCard (key.getD g.1 0) univ`!
  let target : Finset (∀ g : Fin runs.length, Finset (Fin runs[g.1].2)) :=
    Fintype.piFinset fun g => Finset.powersetCard (key.getD g.1 0) (Finset.univ : Finset (Fin runs[g.1].2))
  let φ : (Fin j → Bool) → (∀ g : Fin runs.length, Finset (Fin runs[g.1].2)) := fun p g =>
    Finset.univ.filter fun t : Fin runs[g.1].2 =>
      p ⟨grpStart runs g.1 + t.1, by
        have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
        rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ = true
  have hmaps : ∀ p ∈ S.image parVec, φ p ∈ target := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    rw [Fintype.mem_piFinset]
    intro g
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_key c hc g⟩
  have hinj : Set.InjOn φ (S.image parVec) := by
    intro p₁ _ p₂ _ heq
    funext i
    let g := grpOfRunsRaw runs hsum i
    have hg := (grpOfRunsRaw_iff runs hsum i g).mp rfl
    let t : Fin runs[g.1].2 := ⟨i.1 - grpStart runs g.1, by omega⟩
    have hmem : t ∈ φ p₁ g ↔ t ∈ φ p₂ g := by rw [heq]
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hi_eq : (⟨grpStart runs g.1 + t.1, by
        have := grpStart_mono runs (show g.1 + 1 ≤ runs.length by omega)
        rw [grpStart_succ g.2, grpStart_end, hsum] at this; omega⟩ : Fin j) = i :=
      Fin.ext (by dsimp [t]; omega)
    rw [hi_eq] at hmem
    cases h1 : p₁ i <;> cases h2 : p₂ i <;> simp_all
  calc (S.image parVec).card
      ≤ target.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = ∏ g : Fin runs.length, (Finset.powersetCard (key.getD g.1 0) (Finset.univ : Finset (Fin runs[g.1].2))).card :=
        Fintype.card_piFinset _
    _ = ∏ g : Fin runs.length, Nat.choose runs[g.1].2 (key.getD g.1 0) := by
        refine Finset.prod_congr rfl fun g _ => by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end F2CosetDedup

/-! ## §2. Pure-`ℕ` `SpecConeV3` Branch A (`𝔽₂`-Coset Dedup) Verifier & Soundness -/

section V3F2Verifier

/-- Group remaining bucket indices by `sigF2Key` and sum `min (f2OrbCapFromKey runs key) (∑_{i ∈ G} cap_i)`. -/
def sumGroupedF2Add (k : List ℕ) (c : ℕ) : List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [] => [(k, c)]
  | (k0, s0) :: rest => if k0 == k then (k0, s0 + c) :: rest else (k0, s0) :: sumGroupedF2Add k c rest

def sumGroupedF2Build (runs : List (ℕ × ℕ)) (sigs : List SigInfo) (capsF2 : List ℕ) :
    List ℕ → List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [], acc => acc
  | idx :: rest, acc =>
    match sigs[idx]? with
    | none => sumGroupedF2Build runs sigs capsF2 rest acc
    | some b =>
      let k := sigF2Key b.sig
      let c := min (capsF2.getD idx 0) (f2OrbCapFromKey runs k)
      sumGroupedF2Build runs sigs capsF2 rest (sumGroupedF2Add k c acc)

def sumGroupedF2 (runs : List (ℕ × ℕ)) (sigs : List SigInfo) (capsF2 : List ℕ)
    (remIdxs : List ℕ) : ℕ :=
  (sumGroupedF2Build runs sigs capsF2 remIdxs []).foldl
    (fun acc (k, s) => acc + min (f2OrbCapFromKey runs k) s) 0

/-- Pure-`ℕ` Branch A leaf-cap verifier: `2 * j + groupedCap + sumGroupedF2 ≤ targetCap`. -/
def checkLeafCapF2 (runs : List (ℕ × ℕ)) (j : ℕ) (sigs : List SigInfo) (caps : List ℕ)
    (q1Map : List (ℕ × ℕ)) (r1Groups : List (List ℕ)) (targetCap : ℕ) : Bool :=
  let c1 := 2 * j
  let capsF2 := (List.range sigs.length).map fun i =>
    match sigs[i]? with
    | none => 0
    | some b => min (caps.getD i 0) (f2OrbCapFromKey runs (sigF2Key b.sig))
  if r1Groups.isEmpty then
    decide (c1 + sumGroupedF2 runs sigs capsF2 (List.range sigs.length) ≤ targetCap)
  else
    let allFlat := r1Groups.flatten
    if !checkLeafCap.listNodup allFlat then false
    else if !(r1Groups.all (checkGroupIncompat runs sigs capsF2 q1Map)) then false
    else
      let nonEmptyCnt := (r1Groups.filter (fun g => !g.isEmpty)).length
      let groupedCap := 2 * nonEmptyCnt
      let remIdxs := (List.range sigs.length).filter (fun i => !allFlat.contains i)
      let remCap := sumGroupedF2 runs sigs capsF2 remIdxs
      decide (c1 + groupedCap + remCap ≤ targetCap)

/-- Pure-`ℕ` Branch A `λ₂`-slice verifier (allows `j ≥ 3`; `q2Certs` requires `j ≥ 4`). -/
def checkL2SliceF2 (runs : List (ℕ × ℕ)) (j w T p targetCap : ℕ) (sigs : List SigInfo) :
    L2SliceCert → Bool
  | .infeasLow _ hi nuNum nuDen => checkInfeasLow j T p hi nuNum nuDen
  | .infeasHigh lo _ nuNum nuDen => checkInfeasHigh j T p lo nuNum nuDen
  | .active lo hi q1Certs q2Certs box =>
    let q1Ok := q1Certs.all fun qc =>
      checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen
    let q2Ok := q2Certs.all fun qc =>
      checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen
    if !q1Ok || !q2Ok then false
    else
      let q1Map := q1Certs.map fun qc => (qc.ss, qc.q1)
      let q2Map := q2Certs.map fun qc => (qc.ss, qc.q2)
      let K := runs.length
      match box with
      | .global r1Groups =>
        let caps := sigs.map fun b => bucketCapExactGlobal runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss)
        checkLeafCapF2 runs j sigs caps q1Map r1Groups targetCap
      | .k1 r1Groups =>
        if K != 1 then false
        else
          let caps := sigs.map fun b => bucketCapExactK1 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss)
          checkLeafCapF2 runs j sigs caps q1Map r1Groups targetCap
      | .k2 p1Boxes =>
        if K != 2 || j < 4 then false
        else
          let n0 := (runs.getD 0 (1, 1)).2
          let n1 := (runs.getD 1 (1, 1)).2
          let p1Lo := 1000 - 1000 * n1
          let p1Hi := min 1000 (1000 * n0)
          let p2LoG := 2000 - 1000 * n1
          let p2HiG := min 2000 (1000 * n0)
          checkIntervalCover p1Lo p1Hi (fun a1 b1 p2Boxes =>
            let lo2 := max p2LoG a1
            let hi2 := min p2HiG (b1 + 1000)
            if hi2 < lo2 then true
            else
              checkIntervalCover lo2 hi2 (fun a2 b2 tBoxes =>
                let tm := t01MaxK2Scaled a2 b2 n0 n1
                checkIntervalCover 0 tm (fun u v r1Groups =>
                  let caps := sigs.map fun b =>
                    bucketCapExactK2 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss) a1 b1 a2 b2 u v
                  checkLeafCapF2 runs j sigs caps q1Map r1Groups targetCap) tBoxes) p2Boxes) p1Boxes
      | .k3 p0Boxes =>
        if K != 3 || j < 4 then false
        else
          let n0 := (runs.getD 0 (1, 1)).2
          let n1 := (runs.getD 1 (1, 1)).2
          let n2 := (runs.getD 2 (1, 1)).2
          let p0HiG := min 2000 (1000 * n0)
          let p1HiG := min 2000 (1000 * n1)
          let p2HiG := min 2000 (1000 * n2)
          checkIntervalCover 0 p0HiG (fun a0 b0 p1Boxes =>
            let lo1 := 2000 - b0 - p2HiG
            let hi1 := min p1HiG (2000 - a0)
            if hi1 < lo1 then true
            else
              checkIntervalCover lo1 hi1 (fun a1 b1 r1Groups =>
                let a2 := 2000 - b0 - b1
                let b2 := min p2HiG (2000 - a0 - a1)
                if b2 < a2 then true
                else
                  let caps := sigs.map fun b =>
                    bucketCapExactK3 runs b (lookupQ q1Map b.ss) (lookupQ q2Map b.ss) a0 b0 a1 b1 a2 b2
                  checkLeafCapF2 runs j sigs caps q1Map r1Groups targetCap) p1Boxes) p0Boxes

/-- Verify a `λ₂` slice list covers `[0, ∞)` and every slice passes `checkL2SliceF2`. -/
def checkSliceListF2 (runs : List (ℕ × ℕ)) (j w T p targetCap : ℕ) (sigs : List SigInfo) :
    List L2SliceCert → Bool
  | [] => false
  | sl :: rest =>
    if sliceLo sl != 0 then false
    else
      let rec go (prev : L2SliceCert) : List L2SliceCert → Bool
        | [] => (sliceHi prev == 0) && checkL2SliceF2 runs j w T p targetCap sigs prev
        | nxt :: xs =>
          let h := sliceHi prev
          if h == 0 || h < sliceLo nxt then false
          else if !checkL2SliceF2 runs j w T p targetCap sigs prev then false
          else go nxt xs
      go sl rest

/-- Complete pure-`ℕ` Branch A (`𝔽₂`-coset dedup) certificate verifier for `(sw, L, w, T, p, targetCap)`. -/
def checkV3F2Cert (sw : List ℕ) (L w T p targetCap : ℕ) (cert : V3Cert) : Bool :=
  let j := sw.length
  if j < 3 then false
  else
    let runs := groupRuns sw
    let (_, rawSigs) := enumSigs runs L w T p
    let sigs := rawSigs.filter fun b => sigF2Wt b.sig != 1
    if targetCap < 2 * j then false
    else if sigs.isEmpty then true
    else checkSliceListF2 runs j w T p targetCap sigs cert

end V3F2Verifier

/-! ## §2b. Soundness of `sumGroupedF2`, `checkLeafCapF2`, `checkL2SliceF2`, and `checkV3F2Cert` -/

section V3F2Soundness

private lemma foldl_add_init {α : Type} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private lemma sumGroupedF2Add_nodup_and_val (k : List ℕ) (c : ℕ) (acc : List (List ℕ × ℕ))
    (hnd : (acc.map Prod.fst).Nodup) :
    ((sumGroupedF2Add k c acc).map Prod.fst).Nodup ∧
    (∀ k', k' ∈ (sumGroupedF2Add k c acc).map Prod.fst ↔ k' = k ∨ k' ∈ acc.map Prod.fst) ∧
    (∀ k' s', (k', s') ∈ sumGroupedF2Add k c acc →
      (k' = k → (∃ s0, (k, s0) ∈ acc ∧ s' = s0 + c) ∨ (k ∉ acc.map Prod.fst ∧ s' = c)) ∧
      (k' ≠ k → (k', s') ∈ acc)) := by
  induction acc with
  | nil =>
    simp [sumGroupedF2Add]
  | cons hd tl ih =>
    rcases hd with ⟨k0, s0⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hk0_nmem, htl_nd⟩ := hnd
    obtain ⟨ih_nd, ih_mem, ih_val⟩ := ih htl_nd
    unfold sumGroupedF2Add
    by_cases heq : k0 == k
    · have hk0 : k0 = k := beq_iff_eq.mp heq
      subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨⟨hk0_nmem, htl_nd⟩, fun k' => by simp only [List.mem_cons]; tauto, fun k' s' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with hhd | htl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
        exact ⟨fun _ => Or.inl ⟨s0, by simp, rfl⟩, fun hne => absurd rfl hne⟩
      · refine ⟨fun hkk => ?_, fun _ => by simp [htl]⟩
        subst hkk; exfalso; exact hk0_nmem (List.mem_map.mpr ⟨(k', s'), htl, rfl⟩)
    · have hne0 : k0 ≠ k := fun h => heq (beq_iff_eq.mpr h)
      simp only [heq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨⟨fun hmem => ?_, ih_nd⟩, fun k' => ?_, fun k' s' hmem => ?_⟩
      · rcases (ih_mem k0).mp hmem with rfl | htl'
        · exact hne0 rfl
        · exact hk0_nmem htl'
      · rw [List.mem_cons, List.mem_cons, ih_mem k']; tauto
      · rcases List.mem_cons.mp hmem with hhd | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
          exact ⟨fun heq' => absurd heq' hne0, fun _ => by simp⟩
        · obtain ⟨hv1, hv2⟩ := ih_val k' s' htl
          refine ⟨fun hkk => ?_, fun hne => List.mem_cons_of_mem _ (hv2 hne)⟩
          subst hkk
          rcases hv1 rfl with ⟨s1, hs1, rfl⟩ | ⟨hnm, rfl⟩
          · exact Or.inl ⟨s1, List.mem_cons_of_mem _ hs1, rfl⟩
          · exact Or.inr ⟨fun hm => by rcases List.mem_cons.mp hm with h1 | h2; exact hne0 h1.symm; exact hnm h2, rfl⟩

/-- Key soundness lemma for `sumGroupedF2`: the biUnion of `Cb idx` over `idx ∈ remIdxs`
has cardinality `≤ sumGroupedF2 runs sigs capsF2 remIdxs`! -/
lemma sumGroupedF2_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hsum : (runs.map Prod.snd).sum = j)
    {sigs : List SigInfo} {capsF2 : List ℕ}
    {C : Finset (Fin j → ℤ)}
    (hC_f2 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂)
    (hC_caps : ∀ idx (hi : idx < sigs.length),
      (C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'hi).sig).card ≤ capsF2.getD idx 0)
    (remIdxs : List ℕ) :
    let Cb (idx : ℕ) : Finset (Fin j → ℤ) :=
      if h : idx < sigs.length then C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'h).sig else ∅
    (remIdxs.toFinset.biUnion Cb).card ≤ sumGroupedF2 runs sigs capsF2 remIdxs := by
  classical
  intro Cb
  -- Prove stronger invariant on `sumGroupedF2Build`:
  -- For any `acc` with nodup keys and `S_acc : List ℕ → Finset (Fin j → ℤ)` such that
  -- `∀ (k, s) ∈ acc, (S_acc k).card ≤ s` and every `c ∈ S_acc k` lies in some `Cb idx` with `sigF2Key = k`,
  -- building over `l` gives a list `res` whose foldl sum dominates `((keys_res).biUnion S_res).card`!
  have hbuild : ∀ (l : List ℕ) (acc : List (List ℕ × ℕ)) (S : List ℕ → Finset (Fin j → ℤ)),
      (acc.map Prod.fst).Nodup →
      (∀ k, k ∉ acc.map Prod.fst → S k = ∅) →
      (∀ k s, (k, s) ∈ acc → (S k).card ≤ s) →
      (∀ k, ∀ c ∈ S k, c ∈ C ∧ ∃ b : SigInfo, c ∈ sigOrbit runs sFn b.sig ∧ sigF2Key b.sig = k) →
      let res := sumGroupedF2Build runs sigs capsF2 l acc
      let S' : List ℕ → Finset (Fin j → ℤ) := fun k =>
        S k ∪ (l.toFinset.filter fun idx =>
          match sigs[idx]? with | none => false | some b => sigF2Key b.sig == k).biUnion Cb
      (res.map Prod.fst).Nodup ∧
      (∀ k, k ∉ res.map Prod.fst → S' k = ∅) ∧
      (∀ k s, (k, s) ∈ res → (S' k).card ≤ s) ∧
      (∀ k, ∀ c ∈ S' k, c ∈ C ∧ ∃ b : SigInfo, c ∈ sigOrbit runs sFn b.sig ∧ sigF2Key b.sig = k) := by
    intro l
    induction l with
    | nil =>
      intro acc S hnd hemp hle hmem
      refine ⟨hnd, ?_, ?_, ?_⟩
      · intro k hk; simpa using hemp k hk
      · intro k s hks; simpa using hle k s hks
      · intro k c hc; simp at hc; exact hmem k c hc
    | cons idx rest ih =>
      intro acc S hnd hemp hle hmem
      unfold sumGroupedF2Build
      cases hsi : sigs[idx]? with
      | none =>
        have hCb_emp : Cb idx = ∅ := by
          dsimp only [Cb]; split_ifs with hlt
          · rw [List.getElem?_eq_getElem hlt] at hsi; simp at hsi
          · rfl
        have hih := ih acc S hnd hemp hle hmem
        refine ⟨hih.1, fun k hk => ?_, fun k s hks => ?_, fun k c hc => ?_⟩
        · have heq := hih.2.1 k hk
          ext c; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons, Finset.notMem_empty, iff_false, not_or, not_exists, not_and]
          refine ⟨fun hc => by have := Finset.ext_iff.mp heq c; simp [hc] at this, fun i hi => ?_⟩
          rcases hi.1 with rfl | hrest
          · rw [hCb_emp]; simp
          · intro hc; have := Finset.ext_iff.mp heq c
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
              Finset.notMem_empty, iff_false, not_or, not_exists, not_and] at this
            exact this.2 i ⟨hrest, hi.2⟩ hc
        · have hle' := hih.2.2.1 k s hks
          refine le_trans (Finset.card_le_card fun c hc => ?_) hle'
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons] at hc ⊢
          rcases hc with h1 | ⟨i, ⟨rfl | hrest, hki⟩, hci⟩
          · exact Or.inl h1
          · rw [hCb_emp] at hci; simp at hci
          · exact Or.inr ⟨i, ⟨hrest, hki⟩, hci⟩
        · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons] at hc
          rcases hc with h1 | ⟨i, ⟨rfl | hrest, hki⟩, hci⟩
          · exact hmem k c h1
          · rw [hCb_emp] at hci; simp at hci
          · exact hih.2.2.2 k c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrest, hki⟩, hci⟩))
      | some b =>
        have hidx_lt : idx < sigs.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsi; simp at hsi
        have hb_eq : sigs[idx]'hidx_lt = b := by rw [List.getElem?_eq_getElem hidx_lt] at hsi; exact Option.some.inj hsi
        set k0 := sigF2Key b.sig
        set c0 := min (capsF2.getD idx 0) (f2OrbCapFromKey runs k0)
        let S1 : List ℕ → Finset (Fin j → ℤ) := fun k => if k = k0 then S k ∪ Cb idx else S k
        obtain ⟨hnd1, hmem1, hval1⟩ := sumGroupedF2Add_nodup_and_val k0 c0 acc hnd
        have hCb_le : (Cb idx).card ≤ c0 := by
          have h1 : (Cb idx).card ≤ capsF2.getD idx 0 := by simpa [Cb, hidx_lt] using hC_caps idx hidx_lt
          have h2 : (Cb idx).card ≤ f2OrbCapFromKey runs k0 := by
            by_cases hne : (Cb idx).Nonempty
            · obtain ⟨c_ex, hc_ex⟩ := hne
              have horb_ex : c_ex ∈ sigOrbit runs sFn b.sig := by
                simp only [Cb, hidx_lt, ↓reduceDIte, hb_eq, Finset.mem_filter] at hc_ex; exact hc_ex.2
              have hlen_k0 : k0.length = runs.length := (sigOrbit_parVec_counts hs_runs hsum horb_ex).1
              refine card_le_f2OrbCapFromKey hsum hlen_k0 (fun c₁ h₁ c₂ h₂ hp => ?_) (fun c hc g => ?_)
              · simp only [Cb, hidx_lt, ↓reduceDIte, Finset.mem_filter] at h₁ h₂
                exact hC_f2 c₁ h₁.1 c₂ h₂.1 hp
              · simp only [Cb, hidx_lt, ↓reduceDIte, hb_eq, Finset.mem_filter] at hc
                exact (sigOrbit_parVec_counts hs_runs hsum hc.2).2.1 g
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          exact le_min h1 h2
        have hemp1 : ∀ k, k ∉ (sumGroupedF2Add k0 c0 acc).map Prod.fst → S1 k = ∅ := fun k hk => by
          have hk' : k ≠ k0 ∧ k ∉ acc.map Prod.fst := by
            rw [hmem1] at hk; push Not at hk; exact hk
          simp [S1, hk'.1, hemp k hk'.2]
        have hle1 : ∀ k s, (k, s) ∈ sumGroupedF2Add k0 c0 acc → (S1 k).card ≤ s := fun k s hks => by
          obtain ⟨hv1, hv2⟩ := hval1 k s hks
          by_cases hkk : k = k0
          · subst hkk
            simp only [S1, ↓reduceIte]
            rcases hv1 rfl with ⟨s_old, hs_old, rfl⟩ | ⟨hnm, rfl⟩
            · exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hle k0 s_old hs_old) hCb_le)
            · rw [hemp k0 hnm, Finset.empty_union]; exact hCb_le
          · simp only [S1, hkk, ↓reduceIte]; exact hle k s (hv2 hkk)
        have hmemS1 : ∀ k, ∀ c ∈ S1 k, c ∈ C ∧ ∃ b' : SigInfo, c ∈ sigOrbit runs sFn b'.sig ∧ sigF2Key b'.sig = k := by
          intro k c hc
          dsimp only [S1] at hc
          split_ifs at hc with hkk
          · rcases Finset.mem_union.mp hc with h1 | h2
            · exact hmem k c h1
            · simp only [Cb, hidx_lt, ↓reduceDIte, hb_eq, Finset.mem_filter] at h2
              exact ⟨h2.1, b, h2.2, hkk.symm⟩
          · exact hmem k c hc
        have hih := ih (sumGroupedF2Add k0 c0 acc) S1 hnd1 hemp1 hle1 hmemS1
        have hSeq : ∀ k, (S1 k ∪ (rest.toFinset.filter fun i =>
            match sigs[i]? with | none => false | some b' => sigF2Key b'.sig == k).biUnion Cb) =
            (S k ∪ ((idx :: rest).toFinset.filter fun i =>
            match sigs[i]? with | none => false | some b' => sigF2Key b'.sig == k).biUnion Cb) := by
          intro k; ext c
          by_cases hkk : k = k0
          · subst hkk
            simp only [S1, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro ((h1 | h2) | ⟨i, ⟨hr, hk⟩, hci⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨idx, ⟨Or.inl rfl, by simp [hsi, k0]⟩, h2⟩
              · exact Or.inr ⟨i, ⟨Or.inr hr, hk⟩, hci⟩
            · rintro (h1 | ⟨i, ⟨rfl | hr, hk⟩, hci⟩)
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr hci)
              · exact Or.inr ⟨i, ⟨hr, hk⟩, hci⟩
          · simp only [S1, hkk, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro (h1 | ⟨i, ⟨hr, hk⟩, hci⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨i, ⟨Or.inr hr, hk⟩, hci⟩
            · rintro (h1 | ⟨i, ⟨rfl | hr, hk⟩, hci⟩)
              · exact Or.inl h1
              · simp [hsi, k0, Ne.symm hkk] at hk
              · exact Or.inr ⟨i, ⟨hr, hk⟩, hci⟩
        refine ⟨hih.1, fun k hk => ?_, fun k s hks => ?_, fun k c hc => ?_⟩
        · have h1 := hih.2.1 k hk; dsimp only at h1 ⊢; rw [← hSeq k]; exact h1
        · have h1 := hih.2.2.1 k s hks; dsimp only at h1 ⊢; rw [← hSeq k]; exact h1
        · have h1 := hih.2.2.2 k c; dsimp only at h1 hc; rw [← hSeq k] at hc; exact h1 hc
  have hres := hbuild remIdxs [] (fun _ => ∅) List.nodup_nil (fun _ _ => rfl) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  dsimp only at hres
  set res := sumGroupedF2Build runs sigs capsF2 remIdxs []
  let S' : List ℕ → Finset (Fin j → ℤ) := fun k =>
    (remIdxs.toFinset.filter fun idx =>
      match sigs[idx]? with | none => false | some b => sigF2Key b.sig == k).biUnion Cb
  have hS'_eq : ∀ k, (∅ ∪ (remIdxs.toFinset.filter fun idx =>
      match sigs[idx]? with | none => false | some b => sigF2Key b.sig == k).biUnion Cb) = S' k :=
    fun k => Finset.empty_union _
  -- Cover `remIdxs.toFinset.biUnion Cb` by `(res.map Prod.fst).toFinset.biUnion S'`!
  have hcov : remIdxs.toFinset.biUnion Cb ⊆ (res.map Prod.fst).toFinset.biUnion S' := by
    intro c hc
    obtain ⟨idx, hidx, hci⟩ := Finset.mem_biUnion.mp hc
    have hidx_lt : idx < sigs.length := by
      dsimp only [Cb] at hci; split_ifs at hci with hlt; exact hlt; simp at hci
    set b := sigs[idx]'hidx_lt
    set k := sigF2Key b.sig
    have hcS' : c ∈ S' k := Finset.mem_biUnion.mpr ⟨idx,
      Finset.mem_filter.mpr ⟨hidx, by simp [List.getElem?_eq_getElem hidx_lt, b, k]⟩, hci⟩
    have hk_mem : k ∈ res.map Prod.fst := by
      by_contra hnm
      have hemp := hres.2.1 k hnm
      rw [hS'_eq k] at hemp; rw [hemp] at hcS'; simp at hcS'
    exact Finset.mem_biUnion.mpr ⟨k, List.mem_toFinset.mpr hk_mem, hcS'⟩
  -- Bound each `(S' k).card ≤ min (f2OrbCapFromKey runs k) s` for `(k, s) ∈ res`:
  have hS'_le : ∀ k s, (k, s) ∈ res → (S' k).card ≤ min (f2OrbCapFromKey runs k) s := by
    intro k s hks
    refine le_min ?_ (by rw [← hS'_eq k]; exact hres.2.2.1 k s hks)
    by_cases hne : (S' k).Nonempty
    · obtain ⟨c_ex, hc_ex⟩ := hne
      rw [← hS'_eq k] at hc_ex
      obtain ⟨_, b_ex, horb_ex, hkey_ex⟩ := hres.2.2.2 k c_ex hc_ex
      have hlen_k : k.length = runs.length := by
        rw [← hkey_ex]; exact (sigOrbit_parVec_counts hs_runs hsum horb_ex).1
      refine card_le_f2OrbCapFromKey hsum hlen_k (fun c₁ h₁ c₂ h₂ hp => ?_) (fun c hc g => ?_)
      · rw [← hS'_eq k] at h₁ h₂
        exact hC_f2 c₁ (hres.2.2.2 k c₁ h₁).1 c₂ (hres.2.2.2 k c₂ h₂).1 hp
      · rw [← hS'_eq k] at hc
        obtain ⟨_, b', horb', hkey'⟩ := hres.2.2.2 k c hc
        rw [← hkey']; exact (sigOrbit_parVec_counts hs_runs hsum horb').2.1 g
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  unfold sumGroupedF2
  change (remIdxs.toFinset.biUnion Cb).card ≤
    res.foldl (fun acc x => acc + min (f2OrbCapFromKey runs x.1) x.2) 0
  rw [foldl_add_init, zero_add]
  have hsum_gen : ∀ l : List (List ℕ × ℕ),
      (l.map Prod.fst).Nodup →
      (∀ k s, (k, s) ∈ l → (S' k).card ≤ min (f2OrbCapFromKey runs k) s) →
      ∑ k ∈ (l.map Prod.fst).toFinset, (S' k).card ≤
        (l.map fun x => min (f2OrbCapFromKey runs x.1) x.2).sum := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      rcases hd with ⟨k, s⟩
      intro hnd_l hle_l
      rw [List.map_cons, List.nodup_cons] at hnd_l
      simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
      rw [Finset.sum_insert (by simp [hnd_l.1])]
      exact Nat.add_le_add (hle_l k s (by simp))
        (ih hnd_l.2 (fun k' s' h' => hle_l k' s' (List.mem_cons_of_mem _ h')))
  have hsum_res := hsum_gen res hres.1 hS'_le
  exact le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le hsum_res)

/-- Soundness of `checkLeafCapF2`: combines `c1 = 2*j`, R1-incompatible groups, and `sumGroupedF2`! -/
lemma checkLeafCapF2_sound {j : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hsum : (runs.map Prod.snd).sum = j)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {targetCap : ℕ} {sigs : List SigInfo} {caps : List ℕ} {q1Map : List (ℕ × ℕ)}
    {r1Groups : List (List ℕ)}
    (hwf_all : ∀ b ∈ sigs, SigInfoWF runs b)
    (hchk : checkLeafCapF2 runs j sigs caps q1Map r1Groups targetCap = true)
    {u1 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    {C : Finset (Fin j → ℤ)}
    (hC_f2 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂)
    (hC_cov : ∀ c ∈ C, (Finset.univ.filter fun i : Fin j => parVec c i = true).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig)
    (hC_q1 : ∀ idx (hi : idx < sigs.length),
      let b := sigs[idx]'hi
      let q1 := lookupQ q1Map b.ss
      q1 ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (q1 : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_caps : ∀ idx (hi : idx < sigs.length),
      (C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'hi).sig).card ≤ caps.getD idx 0) :
    C.card ≤ targetCap := by
  classical
  let C1 := C.filter fun c => (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1
  let C2 := C.filter fun c => (Finset.univ.filter fun i : Fin j => parVec c i = true).card ≠ 1
  have hC1_le : C1.card ≤ 2 * j := card_wt1_le_two_mul_j hC_f2
  have hC_split : C.card = C1.card + C2.card := by
    have hdisj : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hun : C1 ∪ C2 = C := by
      ext c; simp only [C1, C2, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  let Cb (idx : ℕ) : Finset (Fin j → ℤ) :=
    if h : idx < sigs.length then C.filter fun c => c ∈ sigOrbit runs sFn (sigs[idx]'h).sig else ∅
  have hC2_sub : C2 ⊆ (List.range sigs.length).toFinset.biUnion Cb := by
    intro c hc
    obtain ⟨b, hb, horb⟩ := hC_cov c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
    exact Finset.mem_biUnion.mpr ⟨idx, List.mem_toFinset.mpr (List.mem_range.mpr hidx),
      by simp [Cb, hidx, (Finset.mem_filter.mp hc).1, horb]⟩
  unfold checkLeafCapF2 at hchk
  set capsF2 := (List.range sigs.length).map fun i =>
    match sigs[i]? with
    | none => 0
    | some b => min (caps.getD i 0) (f2OrbCapFromKey runs (sigF2Key b.sig))
  have hC_capsF2 : ∀ idx (hi : idx < sigs.length), (Cb idx).card ≤ capsF2.getD idx 0 := by
    intro idx hi
    have hget : capsF2.getD idx 0 = min (caps.getD idx 0) (f2OrbCapFromKey runs (sigF2Key (sigs[idx]'hi).sig)) := by
      simp [capsF2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem hi]
    rw [hget]
    refine le_min (by simpa [Cb, hi] using hC_caps idx hi) ?_
    by_cases hne : (Cb idx).Nonempty
    · obtain ⟨c_ex, hc_ex⟩ := hne
      simp only [Cb, hi, ↓reduceDIte, Finset.mem_filter] at hc_ex
      have hlen_k : (sigF2Key (sigs[idx]'hi).sig).length = runs.length :=
        (sigOrbit_parVec_counts hs_runs hsum hc_ex.2).1
      refine card_le_f2OrbCapFromKey hsum hlen_k (fun c₁ h₁ c₂ h₂ hp => ?_) (fun c hc g => ?_)
      · simp only [Cb, hi, ↓reduceDIte, Finset.mem_filter] at h₁ h₂
        exact hC_f2 c₁ h₁.1 c₂ h₂.1 hp
      · simp only [Cb, hi, ↓reduceDIte, Finset.mem_filter] at hc
        exact (sigOrbit_parVec_counts hs_runs hsum hc.2).2.1 g
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  by_cases hemp : r1Groups.isEmpty = true
  · simp only [hemp, ↓reduceIte, decide_eq_true_eq] at hchk
    have hrem := sumGroupedF2_sound hs_runs hsum hC_f2 (fun idx hi => by simpa [Cb, hi] using hC_capsF2 idx hi)
      (List.range sigs.length)
    have hC2_le : C2.card ≤ sumGroupedF2 runs sigs capsF2 (List.range sigs.length) :=
      le_trans (Finset.card_le_card hC2_sub) hrem
    omega
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
  set allFlat := r1Groups.flatten
  by_cases hnd : checkLeafCap.listNodup allFlat = false
  · simp [hnd] at hchk
  have hndT : checkLeafCap.listNodup allFlat = true := Bool.eq_true_of_not_eq_false hnd
  simp only [hndT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hgrpOk : r1Groups.all (checkGroupIncompat runs sigs capsF2 q1Map) = false
  · simp [hgrpOk] at hchk
  have hgrpT : r1Groups.all (checkGroupIncompat runs sigs capsF2 q1Map) = true := Bool.eq_true_of_not_eq_false hgrpOk
  simp only [hgrpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  have hlistNodup : ∀ l : List ℕ, checkLeafCap.listNodup l = true → l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h; unfold checkLeafCap.listNodup at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
  have hflat_nd : allFlat.Nodup := hlistNodup allFlat hndT
  have hgrp_cap : ∀ g ∈ r1Groups, (g.toFinset.biUnion Cb).card ≤ if g.isEmpty then 0 else 2 := by
    intro g hg
    have hg_ok := List.all_eq_true.mp hgrpT g hg
    have hprops : ∀ l : List ℕ, checkGroupIncompat runs sigs capsF2 q1Map l = true →
        (∀ idx ∈ l, (Cb idx).card ≤ 2) ∧
        (∀ i ∈ l, ∀ k ∈ l, i ≠ k → (Cb i).card = 0 ∨ (Cb k).card = 0) := by
      intro l; induction l with
      | nil => intro _; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      | cons i rest ih =>
        intro hl; unfold checkGroupIncompat at hl
        cases hsi : sigs[i]? with
        | none => simp [hsi] at hl
        | some bi =>
          cases hci : capsF2[i]? with
          | none => simp [hsi, hci] at hl
          | some ci =>
            simp only [hsi, hci, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
            obtain ⟨⟨hci2, hall⟩, hrest⟩ := hl
            have hi_lt : i < sigs.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsi; simp at hsi
            have hbi_eq : sigs[i]'hi_lt = bi := by rw [List.getElem?_eq_getElem hi_lt] at hsi; exact Option.some.inj hsi
            have hci_eq : capsF2.getD i 0 = ci := by simp [List.getD_eq_getElem?_getD, hci]
            have hCbi_le2 : (Cb i).card ≤ 2 := le_trans (hC_capsF2 i hi_lt) (by omega)
            obtain ⟨ih1, ih2⟩ := ih hrest
            refine ⟨fun idx hidx => ?_, fun a ha b hb hab => ?_⟩
            · rcases List.mem_cons.mp hidx with rfl | hmem
              · exact hCbi_le2
              · exact ih1 idx hmem
            · have hincompat_i : ∀ k ∈ rest, (Cb i).card = 0 ∨ (Cb k).card = 0 := fun k hk => by
                have hpair := hall k hk
                cases hsk : sigs[k]? with
                | none => simp [hsk] at hpair
                | some bk =>
                  simp only [hsk, Bool.and_eq_true, decide_eq_true_eq] at hpair
                  have hk_lt : k < sigs.length := by
                    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsk; simp at hsk
                  have hbk_eq : sigs[k]'hk_lt = bk := by rw [List.getElem?_eq_getElem hk_lt] at hsk; exact Option.some.inj hsk
                  by_contra hboth; push Not at hboth
                  obtain ⟨ca, hca⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
                  obtain ⟨cb, hcb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
                  simp only [Cb, hi_lt, hk_lt, ↓reduceDIte, hbi_eq, hbk_eq, Finset.mem_filter] at hca hcb
                  have hqa_ne : lookupQ q1Map bi.ss ≠ 0 := by
                    intro h0; unfold r1BucketsIncompat at hpair; simp [h0] at hpair
                  have hqb_ne : lookupQ q1Map bk.ss ≠ 0 := by
                    intro h0; unfold r1BucketsIncompat at hpair; simp [h0] at hpair
                  have hq1a := hC_q1 i hi_lt (by simpa [hbi_eq] using hqa_ne) ca hca.1 (by simpa [hbi_eq] using hca.2)
                  have hq1b := hC_q1 k hk_lt (by simpa [hbk_eq] using hqb_ne) cb hcb.1 (by simpa [hbk_eq] using hcb.2)
                  rw [hbi_eq] at hq1a; rw [hbk_eq] at hq1b
                  exact r1BucketsIncompat_sound hs_runs hruns_pos
                    (hwf_all bi (by rw [← hbi_eq]; exact List.getElem_mem hi_lt))
                    (hwf_all bk (by rw [← hbk_eq]; exact List.getElem_mem hk_lt))
                    hpair.2 hu1 hca.2 hcb.2 hq1a hq1b
              rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
              · exact absurd rfl hab
              · exact hincompat_i b hb'
              · exact (hincompat_i a ha').symm
              · exact ih2 a ha' b hb' hab
    obtain ⟨h1, h2⟩ := hprops g hg_ok
    refine le_trans Finset.card_biUnion_le ?_
    by_cases hg_emp : g.isEmpty = true
    · have hnil : g = [] := List.isEmpty_iff.mp hg_emp
      subst hnil; simp
    · simp only [hg_emp, Bool.false_eq_true, ↓reduceIte]
      by_cases hex : ∃ idx ∈ g.toFinset, (Cb idx).card ≠ 0
      · obtain ⟨i0, hi0, hne0⟩ := hex
        have hsum_single : ∑ idx ∈ g.toFinset, (Cb idx).card = (Cb i0).card := by
          refine Finset.sum_eq_single i0 (fun k hk hne => ?_) (fun h => absurd hi0 h)
          rcases h2 i0 (List.mem_toFinset.mp hi0) k (List.mem_toFinset.mp hk) hne.symm with h0 | h0
          · exact absurd h0 hne0
          · exact h0
        rw [hsum_single]; exact h1 i0 (List.mem_toFinset.mp hi0)
      · push Not at hex
        rw [Finset.sum_eq_zero fun idx hidx => hex idx hidx]; exact Nat.zero_le 2
  -- Split `(List.range sigs.length).toFinset.biUnion Cb` into `r1Groups` union `remIdxs`:
  set remIdxs := (List.range sigs.length).filter (fun i => !allFlat.contains i)
  have hsplit_cov : (List.range sigs.length).toFinset.biUnion Cb ⊆
      (r1Groups.toFinset.biUnion fun g => g.toFinset.biUnion Cb) ∪ (remIdxs.toFinset.biUnion Cb) := by
    intro c hc
    obtain ⟨idx, hidx, hci⟩ := Finset.mem_biUnion.mp hc
    by_cases hfl : idx ∈ allFlat
    · obtain ⟨g, hg, hidx_g⟩ := List.mem_flatten.mp hfl
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg,
        Finset.mem_biUnion.mpr ⟨idx, List.mem_toFinset.mpr hidx_g, hci⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, ?_, hci⟩)
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hidx, by simp [hfl]⟩)
  have hgrp_sum : (r1Groups.toFinset.biUnion fun g => g.toFinset.biUnion Cb).card ≤
      2 * (r1Groups.filter fun g => !g.isEmpty).length := by
    refine le_trans Finset.card_biUnion_le ?_
    have h1 : ∑ g ∈ r1Groups.toFinset, (g.toFinset.biUnion Cb).card ≤
        ∑ g ∈ r1Groups.toFinset, if g.isEmpty then 0 else 2 :=
      Finset.sum_le_sum fun g hg => hgrp_cap g (List.mem_toFinset.mp hg)
    have h2 : ∑ g ∈ r1Groups.toFinset, (if g.isEmpty then 0 else 2) ≤
        2 * (r1Groups.filter fun g => !g.isEmpty).length := by
      -- Every nonempty `g ∈ r1Groups.toFinset` appears in `r1Groups.filter (!·.isEmpty)`
      have hsub : (r1Groups.toFinset.filter fun g => !g.isEmpty) ⊆ (r1Groups.filter fun g => !g.isEmpty).toFinset := by
        intro g hg; simp only [Finset.mem_filter, List.mem_toFinset] at hg ⊢
        exact List.mem_filter.mpr hg
      calc ∑ g ∈ r1Groups.toFinset, (if g.isEmpty then 0 else 2)
          = ∑ g ∈ r1Groups.toFinset.filter (fun g => !g.isEmpty), 2 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ => by cases g.isEmpty <;> simp
        _ = 2 * (r1Groups.toFinset.filter fun g => !g.isEmpty).card := by simp [mul_comm]
        _ ≤ 2 * (r1Groups.filter fun g => !g.isEmpty).toFinset.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
        _ ≤ 2 * (r1Groups.filter fun g => !g.isEmpty).length := Nat.mul_le_mul_left 2 (List.toFinset_card_le _)
    exact le_trans h1 h2
  have hrem_le := sumGroupedF2_sound hs_runs hsum hC_f2 (fun idx hi => by simpa [Cb, hi] using hC_capsF2 idx hi) remIdxs
  have hC2_le : C2.card ≤ 2 * (r1Groups.filter fun g => !g.isEmpty).length + sumGroupedF2 runs sigs capsF2 remIdxs :=
    le_trans (Finset.card_le_card (Finset.Subset.trans hC2_sub hsplit_cov))
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hgrp_sum hrem_le))
  omega

/-- Soundness of `checkSliceListF2`: extracts a slice containing `λ₂` with `checkL2SliceF2 = true`. -/
lemma checkSliceListF2_sound {runs : List (ℕ × ℕ)} {j w T p targetCap : ℕ} {sigs : List SigInfo}
    {slices : List L2SliceCert}
    (hchk : checkSliceListF2 runs j w T p targetCap sigs slices = true)
    {lam2 : ℝ} (hlam2_nn : 0 ≤ lam2) :
    ∃ sl ∈ slices,
      (sliceLo sl : ℝ) / 1000 ≤ lam2 ∧
      (sliceHi sl ≠ 0 → lam2 ≤ (sliceHi sl : ℝ) / 1000) ∧
      checkL2SliceF2 runs j w T p targetCap sigs sl = true := by
  cases slices with
  | nil => simp [checkSliceListF2] at hchk
  | cons sl rest =>
    unfold checkSliceListF2 at hchk
    by_cases h0 : (sliceLo sl != 0) = true
    · simp [h0] at hchk
    have hlo0 : sliceLo sl = 0 := by simpa using h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
    have hgo : ∀ (prev : L2SliceCert) (xs : List L2SliceCert),
        checkSliceListF2.go runs j w T p targetCap sigs prev xs = true →
        (sliceLo prev : ℝ) / 1000 ≤ lam2 →
        ∃ s ∈ prev :: xs,
          (sliceLo s : ℝ) / 1000 ≤ lam2 ∧
          (sliceHi s ≠ 0 → lam2 ≤ (sliceHi s : ℝ) / 1000) ∧
          checkL2SliceF2 runs j w T p targetCap sigs s = true := by
      intro prev xs; induction xs generalizing prev with
      | nil =>
        intro h hlo
        unfold checkSliceListF2.go at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨prev, by simp, hlo, fun hne => absurd h.1 hne, h.2⟩
      | cons nxt xs ih =>
        intro h hlo
        unfold checkSliceListF2.go at h
        by_cases hbad : (sliceHi prev == 0 || sliceHi prev < sliceLo nxt) = true
        · simp [hbad] at h
        have hbadf : (sliceHi prev == 0 || sliceHi prev < sliceLo nxt) = false := Bool.eq_false_iff.mpr hbad
        simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hok : checkL2SliceF2 runs j w T p targetCap sigs prev = true
        · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hle : lam2 ≤ (sliceHi prev : ℝ) / 1000
          · exact ⟨prev, by simp, hlo, fun _ => hle, hok⟩
          · have hge : (sliceLo nxt : ℝ) / 1000 ≤ lam2 := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt] at hbadf
              have hleN : (sliceLo nxt : ℝ) ≤ (sliceHi prev : ℝ) := by exact_mod_cast hbadf.2
              linarith
            obtain ⟨s, hs, h1, h2, h3⟩ := ih nxt h hge
            exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2, h3⟩
        · have hokf : checkL2SliceF2 runs j w T p targetCap sigs prev = false := Bool.eq_false_iff.mpr hok
          simp [hokf] at h
    exact hgo sl rest hchk (by rw [hlo0]; simpa using hlam2_nn)

private lemma lookupQ_mem_of_ne_zero {l : List (ℕ × ℕ)} {ss : ℕ} (hne : lookupQ l ss ≠ 0) :
    (ss, lookupQ l ss) ∈ l := by
  induction l with
  | nil => simp [lookupQ] at hne
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupQ at hne ⊢
    by_cases h : k == ss
    · have heq : k = ss := beq_iff_eq.mp h
      subst heq; simp
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      exact List.mem_cons_of_mem _ (ih hne)

/-- Soundness of `checkL2SliceF2` for `3 ≤ j`, reusing `V2`'s duals & `bucketCapExact*_sound`! -/
lemma checkL2SliceF2_sound {j w T p targetCap : ℕ} {sFn : Fin j → ℕ} {runs : List (ℕ × ℕ)}
    (hj3 : 3 ≤ j) (hp_pos : 0 < p)
    (hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g)
    (hsum : (runs.map Prod.snd).sum = j)
    (hs_pos : ∀ i : Fin j, 0 < sFn i)
    (hruns_pos : ∀ p ∈ runs, 0 < p.1 ∧ 0 < p.2)
    {sigs : List SigInfo} (hwf_all : ∀ b ∈ sigs, SigInfoWF runs b)
    {sl : L2SliceCert} (hchk : checkL2SliceF2 runs j w T p targetCap sigs sl = true)
    {lam1 lam2 lam3 : ℝ} {μ : Fin (j - 3) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hlam23 : lam2 ≤ lam3)
    (hμ_ge : ∀ m, lam3 ≤ μ m)
    (htr : lam1 + lam2 + lam3 + ∑ m : Fin (j - 3), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m)
    (hlo_sl : (sliceLo sl : ℝ) / 1000 ≤ lam2)
    (hhi_sl : sliceHi sl ≠ 0 → lam2 ≤ (sliceHi sl : ℝ) / 1000)
    {u1 u2 : Fin j → ℝ} (hu1 : ∑ i : Fin j, (u1 i) ^ 2 = 1)
    (hu2 : ∑ i : Fin j, (u2 i) ^ 2 = 1) (hu12 : ∑ i : Fin j, u1 i * u2 i = 0)
    {C : Finset (Fin j → ℤ)}
    (hC_f2 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂)
    (hC_cov : ∀ c ∈ C, (Finset.univ.filter fun i : Fin j => parVec c i = true).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig)
    (hC_cone1 : ∀ c ∈ C,
      lam2 * (∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2) - (w : ℝ) ≤
      (lam2 - lam1) * (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)
    (hC_cone2 : ∀ c ∈ C,
      lam3 * (∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2) - (w : ℝ) ≤
      (lam3 - lam1) * ((∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
        (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2)) :
    C.card ≤ targetCap := by
  classical
  let μ2 : Fin (j - 2) → ℝ := fun m => if h : m.1 = 0 then lam3 else μ ⟨m.1 - 1, by omega⟩
  have hμ2_ge : ∀ m : Fin (j - 2), lam2 ≤ μ2 m := fun m => by
    dsimp only [μ2]; split_ifs; exact hlam23; exact le_trans hlam23 (hμ_ge _)
  have hμ2_sum : ∑ m : Fin (j - 2), μ2 m = lam3 + ∑ m : Fin (j - 3), μ m := by
    let m0 : Fin (j - 2) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
    have h0 : μ2 m0 = lam3 := by simp [μ2, m0]
    rw [h0]; congr 1
    refine Finset.sum_bij (fun m hm => (⟨m.1 - 1, by have := (Finset.mem_erase.mp hm).1; have := m.2; omega⟩ : Fin (j - 3)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun m _ => ⟨⟨m.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [m0, Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (Nat.add_sub_cancel m.1 1)⟩)
      (fun m hm => by have hm0 : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); simp [μ2, hm0])
  have hμ2_prod : ∏ m : Fin (j - 2), μ2 m = lam3 * ∏ m : Fin (j - 3), μ m := by
    let m0 : Fin (j - 2) := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m0)]
    have h0 : μ2 m0 = lam3 := by simp [μ2, m0]
    rw [h0]; congr 1
    refine Finset.prod_bij (fun m hm => (⟨m.1 - 1, by have := (Finset.mem_erase.mp hm).1; have := m.2; omega⟩ : Fin (j - 3)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun m _ => ⟨⟨m.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [m0, Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (Nat.add_sub_cancel m.1 1)⟩)
      (fun m hm => by have hm0 : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h); simp [μ2, hm0])
  have htr2 : lam1 + lam2 + ∑ m : Fin (j - 2), μ2 m = (j : ℝ) := by rw [hμ2_sum]; linarith
  have hdet2 : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ2 m := by
    rw [hμ2_prod]; linarith [show lam1 * lam2 * (lam3 * ∏ m, μ m) = lam1 * lam2 * lam3 * ∏ m, μ m by ring]
  cases sl with
  | infeasLow lo hi nuNum nuDen =>
    unfold checkL2SliceF2 at hchk
    have hhi_ne : hi ≠ 0 := by intro h0; subst h0; unfold checkInfeasLow at hchk; simp at hchk
    exact absurd (infeasLow_sound hp_pos hchk hlam1_pos hlam12 hμ2_ge htr2 hdet2 (hhi_sl hhi_ne)) False.elim
  | infeasHigh lo hi nuNum nuDen =>
    unfold checkL2SliceF2 at hchk
    exact absurd (infeasHigh_sound hp_pos hchk hlam1_pos hlam12 hμ2_ge htr2 hdet2 hlo_sl) False.elim
  | active lo hi q1Certs q2Certs box =>
    unfold checkL2SliceF2 at hchk
    dsimp only [sliceLo, sliceHi] at hlo_sl hhi_sl
    by_cases hq_bad : (!(q1Certs.all fun qc => checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen) ||
        !(q2Certs.all fun qc => checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen)) = true
    · simp [hq_bad] at hchk
    simp only [hq_bad, Bool.false_eq_true, ↓reduceIte] at hchk
    have hq1_all : ∀ qc ∈ q1Certs, checkQ1Dual j qc.ss w T p lo qc.q1 qc.useHalf qc.mNum qc.nNum qc.multDen = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq_bad; push Not at hq_bad
      exact List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hq_bad.1)
    have hq2_all : ∀ qc ∈ q2Certs, checkQ2Dual j qc.ss w T p hi qc.q2 qc.mode qc.mNum qc.nNum qc.multDen = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq_bad; push Not at hq_bad
      exact List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hq_bad.2)
    set q1Map := q1Certs.map fun qc => (qc.ss, qc.q1)
    set q2Map := q2Certs.map fun qc => (qc.ss, qc.q2)
    have horb_ss : ∀ (b : SigInfo), SigInfoWF runs b → ∀ c ∈ sigOrbit runs sFn b.sig,
        ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 = (b.ss : ℝ) := by
      intro b hwf c hc
      obtain ⟨_, _, _, _, hcg, _⟩ := sigOrbit_var_params hs_runs hruns_pos hwf
      rw [← Finset.sum_fiberwise_of_maps_to (g := grpOfRuns runs hs_runs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp_rw [hcg c hc, hwf.2.2.2.2.1, ← Nat.cast_sum]
      congr 1
      have hlen_cg : b.cGrp.length = runs.length := hwf.2.1
      have hgen : ∀ (l : List ℕ), ∑ g : Fin l.length, l.getD g.1 0 = l.sum := fun l => by
        have hof : l = List.ofFn fun g : Fin l.length => l.getD g.1 0 := by
          apply List.ext_getElem (by simp)
          intro i hi1 _; simp [List.getD_eq_getElem?_getD]
        conv_rhs => rw [hof]
        rw [List.sum_ofFn]
      have hbij : ∑ g : Fin runs.length, b.cGrp.getD g.1 0 = ∑ g : Fin b.cGrp.length, b.cGrp.getD g.1 0 :=
        Finset.sum_bij (fun g _ => (⟨g.1, by omega⟩ : Fin b.cGrp.length)) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun g _ => ⟨⟨g.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hbij, hgen]
    have hC_q1_all : ∀ b ∈ sigs, lookupQ q1Map b.ss ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (lookupQ q1Map b.ss : ℝ) / 1000 ≤ (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := by
      intro b hb hqnz c hc horb
      have hmem := lookupQ_mem_of_ne_zero hqnz
      obtain ⟨qc, hqc, hqc_eq⟩ := List.mem_map.mp hmem
      obtain ⟨hss_eq, hq_eq⟩ := Prod.mk.inj hqc_eq
      rw [← hq_eq]
      have hcone := hC_cone1 c hc
      rw [horb_ss b (hwf_all b hb) c horb, ← hss_eq] at hcone
      exact q1Dual_sound hp_pos (hq1_all qc hqc) hlam1_pos hlam12 hμ2_ge htr2 hdet2 hlo_sl hcone
    have hC_q2_all : ∀ b ∈ sigs, lookupQ q2Map b.ss ≠ 0 → ∀ c ∈ C, c ∈ sigOrbit runs sFn b.sig →
        (lookupQ q2Map b.ss : ℝ) / 1000 ≤
          (∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 +
          (∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ)) ^ 2 := by
      intro b hb hqnz c hc horb
      have hmem := lookupQ_mem_of_ne_zero hqnz
      obtain ⟨qc, hqc, hqc_eq⟩ := List.mem_map.mp hmem
      obtain ⟨hss_eq, hq_eq⟩ := Prod.mk.inj hqc_eq
      rw [← hq_eq]
      have hhi_nz : hi ≠ 0 := by have := hq2_all qc hqc; unfold checkQ2Dual at this; intro h0; simp [h0] at this
      have hcone := hC_cone2 c hc
      rw [horb_ss b (hwf_all b hb) c horb, ← hss_eq] at hcone
      exact q2Dual_sound hp_pos (hq2_all qc hqc) hlam1_pos hlam12 hlam23 hμ_ge htr hdet (hhi_sl hhi_nz) hcone
    have hng_card : ∀ g : Fin runs.length, (Finset.univ.filter fun i : Fin j => grpOfRuns runs hs_runs i = g).card = (runs[g.1]'g.2).2 :=
      fun g => grpOfRuns_card hs_runs g
    have hng_pos : ∀ g : Fin runs.length, 0 < (runs[g.1]'g.2).2 :=
      fun g => (hruns_pos _ (List.getElem_mem g.2)).2
    have hmd1000 : ∀ x y : ℕ, ((min x y : ℕ) : ℝ) / 1000 = min ((x : ℝ) / 1000) ((y : ℝ) / 1000) := fun x y => by
      rw [Nat.cast_min]; by_cases h : (x : ℝ) ≤ (y : ℝ)
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
    cases box with
    | global r1Groups =>
      refine checkLeafCapF2_sound hs_runs hsum hruns_pos hwf_all hchk hu1 hC_f2 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactGlobal_sound hs_runs hs_pos hruns_pos (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k1 r1Groups =>
      by_cases hK1 : (runs.length != 1) = true
      · simp [hK1] at hchk
      simp only [hK1, Bool.false_eq_true, ↓reduceIte] at hchk
      have hK1_eq : runs.length = 1 := by simp at hK1; exact hK1
      refine checkLeafCapF2_sound hs_runs hsum hruns_pos hwf_all hchk hu1 hC_f2 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK1_sound hs_runs hs_pos hruns_pos hK1_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k2 p1Boxes =>
      by_cases hbad : (runs.length != 2 || j < 4) = true
      · simp [hbad] at hchk
      have hbadf : (runs.length != 2 || j < 4) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt] at hbadf
      obtain ⟨hK2_eq, _⟩ := hbadf
      obtain ⟨_, _, hP1_sum, hP1_bd, _, _, _, _⟩ := proj_rank1_props hng_card hu1
      obtain ⟨_, _, hP2_sum, hP2_bd, hP2_tsum, hP2_tge, _⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
      let g0 : Fin runs.length := ⟨0, by omega⟩
      let g1 : Fin runs.length := ⟨1, by omega⟩
      have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
      have huniv2 : (Finset.univ : Finset (Fin runs.length)) = {g0, g1} := by
        ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h : g.1 = 0
        · left; exact Fin.ext h
        · right; exact Fin.ext (by dsimp only [g1]; have := g.2; omega)
      set n0 := (runs.getD 0 (1, 1)).2; set n1 := (runs.getD 1 (1, 1)).2
      have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
      have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
      have hn0_pos : 0 < n0 := by rw [← hn0_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
      have hn1_pos : 0 < n1 := by rw [← hn1_eq]; exact (hruns_pos _ (List.getElem_mem (by omega))).2
      set p1_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u1 i) ^ 2
      set p2_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set t01 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
        ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (u1 i * u1 k + u2 i * u2 k) ^ 2
      have hp1_bd0 : ((1000 - 1000 * n1 : ℕ) : ℝ) / 1000 ≤ p1_0 ∧ p1_0 ≤ ((min 1000 (1000 * n0) : ℕ) : ℝ) / 1000 := by
        have h1 := hP1_bd g0; have h2 := hP1_bd g1
        dsimp only at h1 h2 hP1_sum
        rw [huniv2, Finset.sum_pair hg01] at hP1_sum
        have heq0 : p1_0 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b) i i :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        rw [heq0]; constructor
        · have : 1000 - 1000 * n1 = 0 := by omega
          rw [this]; simp; exact h1.1
        · rw [hmd1000, le_min_iff]
          exact ⟨by linarith [h1.2.1], by push_cast; rw [← hn0_eq]; linarith [h1.2.2]⟩
      obtain ⟨a1, b1, p2Boxes, _, ha1b1, hb1_hi, ha1_le, hb1_ge, hp2_chk⟩ :=
        checkIntervalCover_sound hchk hp1_bd0.1 hp1_bd0.2
      have hb1_le1000 : b1 ≤ 1000 := le_trans hb1_hi (min_le_left _ _)
      have hp1_le_p2 : p1_0 ≤ p2_0 := Finset.sum_le_sum fun i _ => by linarith [sq_nonneg (u2 i)]
      have hp2_le_p1_1 : p2_0 ≤ p1_0 + 1 := by
        have hdiff : p2_0 - p1_0 = ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u2 i) ^ 2 := by
          dsimp only [p2_0, p1_0]; rw [Finset.sum_add_distrib]; ring
        have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (u2 i) ^ 2 ≤ 1 := by
          rw [← hu2]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        linarith
      have hp2_sum2 : p2_0 + ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) = 2 := by
        have hsum_eq := hP2_sum
        rw [huniv2, Finset.sum_pair hg01] at hsum_eq
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        rw [h0, h1] at hsum_eq; exact hsum_eq
      have hp2_bd0 : ((max (2000 - 1000 * n1) a1 : ℕ) : ℝ) / 1000 ≤ p2_0 ∧
          p2_0 ≤ ((min (min 2000 (1000 * n0)) (b1 + 1000) : ℕ) : ℝ) / 1000 := by
        have h0 := hP2_bd g0; have h1 := hP2_bd g1
        dsimp only at h0 h1
        have heq0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have heq1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = 2 - p2_0 := by
          have := hp2_sum2
          have h1s : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp [sq]
          rw [h1s]; linarith
        rw [heq0] at h0; rw [heq1, hn1_eq] at h1; rw [hn0_eq] at h0
        constructor
        · rw [Nat.cast_max, div_le_iff₀ (by positivity : (0 : ℝ) < 1000), max_le_iff]
          constructor
          · by_cases hle : 1000 * n1 ≤ 2000
            · rw [Nat.cast_sub hle]; push_cast; linarith [h1.2.2.2.2]
            · have : 2000 - 1000 * n1 = 0 := by omega
              rw [this]; simp; linarith [h0.2.2.1]
          · linarith
        · rw [Nat.cast_min, Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff, le_min_iff]
          refine ⟨⟨by push_cast; linarith [h0.2.2.2.1], by push_cast; linarith [h0.2.2.2.2]⟩, by push_cast; linarith⟩
      have hlo2_le_hi2 : ¬ (min (min 2000 (1000 * n0)) (b1 + 1000) < max (2000 - 1000 * n1) a1) := by
        intro hlt
        have hltR : ((min (min 2000 (1000 * n0)) (b1 + 1000) : ℕ) : ℝ) < ((max (2000 - 1000 * n1) a1 : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith [hp2_bd0.1, hp2_bd0.2]
      simp only [hlo2_le_hi2, ↓reduceIte] at hp2_chk
      obtain ⟨a2, b2, tBoxes, _, ha2b2, hb2_hi, ha2_le, hb2_ge, ht_chk⟩ :=
        checkIntervalCover_sound hp2_chk hp2_bd0.1 hp2_bd0.2
      have hb2_le2000 : b2 ≤ 2000 := le_trans hb2_hi (le_trans (min_le_left _ _) (min_le_left _ _))
      have ht01_nn : 0 ≤ t01 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht01_le : t01 ≤ (t01MaxK2Scaled a2 b2 n0 n1 : ℝ) / 1000 := by
        have h0_sum := hP2_tsum g0; have h0_ge := hP2_tge g0
        have h1_sum := hP2_tsum g1; have h1_ge := hP2_tge g1
        dsimp only at h0_sum h0_ge h1_sum h1_ge
        rw [huniv2, Finset.sum_pair hg01] at h0_sum h1_sum
        have heq0 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = p2_0 :=
          Finset.sum_congr rfl fun i _ => by simp [sq]
        have heq1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i = 2 - p2_0 := by
          have h1s : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp [sq]
          rw [h1s]; linarith
        have ht10_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
              ((Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i k) ^ 2 = t01 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        have ht01_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0),
            ∑ k ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1),
              ((Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i k) ^ 2 = t01 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp
        rw [heq0, ht01_eq] at h0_sum; rw [heq0, hn0_eq] at h0_ge
        rw [heq1, ht10_eq] at h1_sum; rw [heq1, hn1_eq] at h1_ge
        have hq0 : t01 ≤ (quadMaxScaled a2 b2 (min 2 n0) : ℝ) / 1000 := by
          have h0 := hP2_bd g0; dsimp only at h0; rw [heq0, hn0_eq] at h0
          have hq := quadMaxScaled_sound (by omega : 0 < min 2 n0) ha2_le hb2_ge
            (by rw [Nat.cast_min]; exact le_min h0.2.2.2.1 h0.2.2.2.2)
          linarith
        have hq1 : t01 ≤ (quadMaxScaled (2000 - b2) (2000 - a2) (min 2 n1) : ℝ) / 1000 := by
          have h1 := hP2_bd g1; dsimp only at h1; rw [heq1, hn1_eq] at h1
          have ha2_le2000 : a2 ≤ 2000 := le_trans ha2b2 hb2_le2000
          have hlo1 : ((2000 - b2 : ℕ) : ℝ) / 1000 ≤ 2 - p2_0 := by rw [Nat.cast_sub hb2_le2000]; push_cast; linarith
          have hhi1 : 2 - p2_0 ≤ ((2000 - a2 : ℕ) : ℝ) / 1000 := by rw [Nat.cast_sub ha2_le2000]; push_cast; linarith
          have hq := quadMaxScaled_sound (by omega : 0 < min 2 n1) hlo1 hhi1
            (by rw [Nat.cast_min]; exact le_min h1.2.2.2.1 h1.2.2.2.2)
          linarith
        unfold t01MaxK2Scaled; rw [hmd1000]; exact le_min hq0 hq1
      obtain ⟨u, v, r1Groups, _, huv, _, hu_le, hv_ge, hleaf_chk⟩ :=
        checkIntervalCover_sound ht_chk (by simp; exact ht01_nn) ht01_le
      refine checkLeafCapF2_sound hs_runs hsum hruns_pos hwf_all hleaf_chk hu1 hC_f2 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK2_sound hs_runs hs_pos hruns_pos hK2_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        ha1b1 hb1_le1000 ha2b2 hb2_le2000 huv ha1_le hb1_ge ha2_le hb2_ge hu_le hv_ge
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    | k3 p0Boxes =>
      by_cases hbad : (runs.length != 3 || j < 4) = true
      · simp [hbad] at hchk
      have hbadf : (runs.length != 3 || j < 4) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt] at hbadf
      obtain ⟨hK3_eq, _⟩ := hbadf
      obtain ⟨_, _, hP2_sum, hP2_bd, _, _, _⟩ := proj_rank2_props hng_card hng_pos hu1 hu2 hu12
      let g0 : Fin runs.length := ⟨0, by omega⟩
      let g1 : Fin runs.length := ⟨1, by omega⟩
      let g2 : Fin runs.length := ⟨2, by omega⟩
      have hg01 : g0 ≠ g1 := by simp [g0, g1, Fin.ext_iff]
      have hg02 : g0 ≠ g2 := by simp [g0, g2, Fin.ext_iff]
      have hg12 : g1 ≠ g2 := by simp [g1, g2, Fin.ext_iff]
      have hsum3 : ∀ f : Fin runs.length → ℝ, ∑ g : Fin runs.length, f g = f g0 + f g1 + f g2 := fun f => by
        have huniv : (Finset.univ : Finset (Fin runs.length)) = {g0, g1, g2} := by
          ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases h0 : g.1 = 0; · left; exact Fin.ext h0
          · by_cases h1 : g.1 = 1; · right; left; exact Fin.ext h1
            · right; right; exact Fin.ext (by dsimp only [g2]; have := g.2; omega)
        rw [huniv, Finset.sum_insert (by simp [hg01, hg02]), Finset.sum_pair hg12]; ring
      set n0 := (runs.getD 0 (1, 1)).2; set n1 := (runs.getD 1 (1, 1)).2; set n2 := (runs.getD 2 (1, 1)).2
      have hn0_eq : (runs[0]'(by omega)).2 = n0 := by simp [n0, List.getD_eq_getElem?_getD, show 0 < runs.length by omega]
      have hn1_eq : (runs[1]'(by omega)).2 = n1 := by simp [n1, List.getD_eq_getElem?_getD, show 1 < runs.length by omega]
      have hn2_eq : (runs[2]'(by omega)).2 = n2 := by simp [n2, List.getD_eq_getElem?_getD, show 2 < runs.length by omega]
      set p2_0 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g0), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set p2_1 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g1), ((u1 i) ^ 2 + (u2 i) ^ 2)
      set p2_2 := ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g2), ((u1 i) ^ 2 + (u2 i) ^ 2)
      have heq_g : ∀ (g : Fin runs.length),
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g),
            (Matrix.of fun a b => u1 a * u1 b + u2 a * u2 b) i i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin j => grpOfRuns runs hs_runs i = g), ((u1 i) ^ 2 + (u2 i) ^ 2) :=
        fun g => Finset.sum_congr rfl fun i _ => by simp [sq]
      have hp2_sum3 : p2_0 + p2_1 + p2_2 = 2 := by
        have := hP2_sum; dsimp only at this; rw [hsum3] at this; simp_rw [heq_g] at this; exact this
      have hb0_g := hP2_bd g0; dsimp only at hb0_g; rw [heq_g g0, hn0_eq] at hb0_g
      have hb1_g := hP2_bd g1; dsimp only at hb1_g; rw [heq_g g1, hn1_eq] at hb1_g
      have hb2_g := hP2_bd g2; dsimp only at hb2_g; rw [heq_g g2, hn2_eq] at hb2_g
      set p0HiG := min 2000 (1000 * n0)
      set p1HiG := min 2000 (1000 * n1)
      set p2HiG := min 2000 (1000 * n2)
      have hp0_hi : p2_0 ≤ (p0HiG : ℝ) / 1000 := by
        dsimp only [p0HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb0_g.2.2.2.1], by push_cast; linarith [hb0_g.2.2.2.2]⟩
      have hp1_hiG : p2_1 ≤ (p1HiG : ℝ) / 1000 := by
        dsimp only [p1HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb1_g.2.2.2.1], by push_cast; linarith [hb1_g.2.2.2.2]⟩
      have hp2_hiG : p2_2 ≤ (p2HiG : ℝ) / 1000 := by
        dsimp only [p2HiG]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        exact ⟨by push_cast; linarith [hb2_g.2.2.2.1], by push_cast; linarith [hb2_g.2.2.2.2]⟩
      obtain ⟨a0, b0, p1Boxes, _, ha0b0, hb0_hi, ha0_le, hb0_ge, hp1_chk⟩ :=
        checkIntervalCover_sound hchk (by simp; exact hb0_g.2.2.1) hp0_hi
      have hb0_le2000 : b0 ≤ 2000 := le_trans hb0_hi (min_le_left _ _)
      have ha0_le2000 : a0 ≤ 2000 := le_trans ha0b0 hb0_le2000
      set lo1 := 2000 - b0 - p2HiG
      set hi1 := min p1HiG (2000 - a0)
      have hp1_lo : (lo1 : ℝ) / 1000 ≤ p2_1 := by
        dsimp only [lo1]
        by_cases hle : b0 + p2HiG ≤ 2000
        · have : 2000 - b0 - p2HiG = 2000 - (b0 + p2HiG) := by omega
          rw [this, Nat.cast_sub hle]; push_cast; linarith
        · have : 2000 - b0 - p2HiG = 0 := by omega
          rw [this]; simp; exact hb1_g.2.2.1
      have hp1_hi : p2_1 ≤ (hi1 : ℝ) / 1000 := by
        dsimp only [hi1]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        refine ⟨by linarith, ?_⟩
        rw [Nat.cast_sub ha0_le2000]; push_cast; linarith [hb2_g.2.2.1]
      have hlo1_le_hi1 : ¬ (hi1 < lo1) := by
        intro hlt; have : (hi1 : ℝ) < (lo1 : ℝ) := by exact_mod_cast hlt
        linarith
      simp only [hlo1_le_hi1, ↓reduceIte] at hp1_chk
      obtain ⟨a1, b1, r1Groups, _, ha1b1, hb1_hi, ha1_le, hb1_ge, hr1_chk⟩ :=
        checkIntervalCover_sound hp1_chk hp1_lo hp1_hi
      have ha01_le2000 : a0 + a1 ≤ 2000 := by
        have : b1 ≤ 2000 - a0 := le_trans hb1_hi (min_le_right _ _)
        omega
      set a2 := 2000 - b0 - b1
      set b2 := min p2HiG (2000 - a0 - a1)
      have hp2_lo : (a2 : ℝ) / 1000 ≤ p2_2 := by
        dsimp only [a2]
        by_cases hle : b0 + b1 ≤ 2000
        · have : 2000 - b0 - b1 = 2000 - (b0 + b1) := by omega
          rw [this, Nat.cast_sub hle]; push_cast; linarith
        · have : 2000 - b0 - b1 = 0 := by omega
          rw [this]; simp; exact hb2_g.2.2.1
      have hp2_hi : p2_2 ≤ (b2 : ℝ) / 1000 := by
        dsimp only [b2]; rw [Nat.cast_min, le_div_iff₀ (by positivity : (0 : ℝ) < 1000), le_min_iff]
        refine ⟨by linarith, ?_⟩
        have : 2000 - a0 - a1 = 2000 - (a0 + a1) := by omega
        rw [this, Nat.cast_sub ha01_le2000]; push_cast; linarith
      have ha2b2 : a2 ≤ b2 := by
        have : (a2 : ℝ) ≤ (b2 : ℝ) := by linarith
        exact_mod_cast this
      have hb2_not_lt : ¬ (b2 < a2) := by omega
      simp only [hb2_not_lt, ↓reduceIte] at hr1_chk
      refine checkLeafCapF2_sound hs_runs hsum hruns_pos hwf_all hr1_chk hu1 hC_f2 hC_cov
        (fun idx hi => hC_q1_all _ (List.getElem_mem hi)) (fun idx hi => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact bucketCapExactK3_sound hs_runs hs_pos hruns_pos hK3_eq (hwf_all _ (List.getElem_mem hi)) hu1 hu2 hu12
        ha0b0 ha1b1 ha2b2 ha0_le hb0_ge ha1_le hb1_ge hp2_lo hp2_hi
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q1_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        (fun hq c hc => hC_q2_all _ (List.getElem_mem hi) hq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)

/-- **Master Soundness of `checkV3F2Cert` (Branch A `𝔽₂`-Coset Support Deduplication):**
For any `j ≥ 3`, positive weights `sFn`, unit-diagonal PD Gram matrix `M` with `det M ≥ T/p`,
and any `𝔽₂`-deduplicated odd-parity set `C : Finset (Fin j → ℤ)` (`parVec c₁ = parVec c₂ → c₁ = ±c₂`):
if `checkV3F2Cert (List.ofFn sFn) L w T p targetCap cert = true`, then `C.card ≤ targetCap`! -/
theorem checkV3F2Cert_sound {j L w T p targetCap : ℕ}
    (hp_pos : 0 < p) (hL_pos : 0 < L)
    {sFn : Fin j → ℕ} (hs_pos : ∀ i : Fin j, 0 < sFn i)
    {cert : V3Cert} (hchk : checkV3F2Cert (List.ofFn sFn) L w T p targetCap cert = true)
    {M : Matrix (Fin j) (Fin j) ℝ}
    (hM : M.PosDef)
    (hdiag : ∀ i : Fin j, M i i = 1)
    (hdet : (T : ℝ) / (p : ℝ) ≤ M.det)
    {C : Finset (Fin j → ℤ)}
    (hC_f2 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂)
    (hC_odd : ∀ c ∈ C, (∑ i : Fin j, (c i).natAbs) % 2 = 1)
    (hC_quad : ∀ c ∈ C, ∑ i : Fin j, ∑ k : Fin j,
      (Real.sqrt (sFn i) * (c i : ℝ)) * M i k * (Real.sqrt (sFn k) * (c k : ℝ)) ≤ (w : ℝ))
    (hC_L : ∀ c ∈ C, L * (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) ≤ 1000 * w)
    (hC_coord : ∀ c ∈ C, ∀ i : Fin j, (c i).natAbs ^ 2 * T * sFn i ≤ w * p)
    (hC_fisch : ∀ c ∈ C,
      (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 ∨
      fischerSupportOk (Finset.univ.filter fun i : Fin j => c i ≠ 0).card w
        (∑ i : Fin j, sFn i * (c i).natAbs ^ 2) T p = true) :
    C.card ≤ targetCap := by
  classical
  unfold checkV3F2Cert at hchk
  have hlen : (List.ofFn sFn).length = j := List.length_ofFn
  rw [hlen] at hchk
  by_cases hj3 : j < 3
  · simp [hj3] at hchk
  simp only [hj3, ↓reduceIte] at hchk
  have hj3_ge : 3 ≤ j := by omega
  set runs := groupRuns (List.ofFn sFn)
  obtain ⟨hruns_n_pos, hruns_fm, hruns_sum⟩ := groupRuns_spec (List.ofFn sFn)
  rw [hlen] at hruns_sum
  have hs_runs : List.ofFn sFn = runs.flatMap fun (s_g, n_g) => List.replicate n_g s_g := hruns_fm.symm
  have hruns_pos : ∀ q ∈ runs, 0 < q.1 ∧ 0 < q.2 := by
    intro q hq
    refine ⟨?_, hruns_n_pos q hq⟩
    have hmem_fm : q.1 ∈ runs.flatMap fun p => List.replicate p.2 p.1 :=
      List.mem_flatMap.mpr ⟨q, hq, List.mem_replicate.mpr ⟨ne_of_gt (hruns_n_pos q hq), rfl⟩⟩
    rw [hruns_fm, List.mem_ofFn] at hmem_fm
    obtain ⟨i, hi⟩ := hmem_fm; rw [← hi]; exact hs_pos i
  have hspec := enumSigs_spec hs_runs hruns_pos hL_pos C fun c hc =>
    ⟨hC_odd c hc, hC_L c hc, hC_coord c hc, hC_fisch c hc⟩
  rcases henum_eq : enumSigs runs L w T p with ⟨c1, rawSigs⟩
  rw [henum_eq] at hspec hchk
  obtain ⟨hwf_raw, _, hC_cov_raw⟩ := hspec
  set sigs := rawSigs.filter fun b => sigF2Wt b.sig != 1
  by_cases hc1_gt : targetCap < 2 * j
  · simp [hc1_gt] at hchk
  simp only [hc1_gt, ↓reduceIte] at hchk
  have hC_cov : ∀ c ∈ C, (Finset.univ.filter fun i : Fin j => parVec c i = true).card ≠ 1 →
      ∃ b ∈ sigs, c ∈ sigOrbit runs sFn b.sig := by
    intro c hc hf2_ne1
    have hsupp_ne1 : (Finset.univ.filter fun i : Fin j => c i ≠ 0).card ≠ 1 := fun h1 =>
      hf2_ne1 (f2Wt_eq_one_of_supp_eq_one (hC_odd c hc) h1)
    obtain ⟨b, hb_raw, horb⟩ := hC_cov_raw c hc hsupp_ne1
    have hwt := (sigOrbit_parVec_counts hs_runs hruns_sum horb).2.2
    refine ⟨b, List.mem_filter.mpr ⟨hb_raw, by simp [← hwt, hf2_ne1]⟩, horb⟩
  by_cases hsig_emp : sigs.isEmpty = true
  · have hnil : sigs = [] := List.isEmpty_iff.mp hsig_emp
    have hsub1 : C ⊆ C.filter fun c => (Finset.univ.filter fun i : Fin j => parVec c i = true).card = 1 := by
      intro c hc
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      by_contra hne1
      obtain ⟨b, hb, _⟩ := hC_cov c hc hne1
      rw [hnil] at hb; simp at hb
    exact le_trans (Finset.card_le_card hsub1) (le_trans (card_wt1_le_two_mul_j hC_f2) (by omega))
  simp only [hsig_emp, Bool.false_eq_true, ↓reduceIte] at hchk
  have hwf_all : ∀ b ∈ sigs, SigInfoWF runs b := fun b hb => hwf_raw b (List.mem_filter.mp hb).1
  have htr_M : M.trace = (j : ℝ) := by rw [Matrix.trace]; simp [Matrix.diag, hdiag]
  obtain ⟨lam1, lam2, lam3, μ, u1, u2, hlam1_pos, hlam12, hlam23, hμ_ge, hu1, hu2, hu12, htr, hdet_eq, hcone1, hcone2⟩ :=
    spectral_cone_rank2_ineq hj3_ge hM htr_M
  have hdet_spec : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * lam3 * ∏ m : Fin (j - 3), μ m := by
    rw [hdet_eq]; exact hdet
  obtain ⟨sl, _, hlo_sl, hhi_sl, hsl_chk⟩ := checkSliceListF2_sound hchk (le_trans (le_of_lt hlam1_pos) hlam12)
  refine checkL2SliceF2_sound hj3_ge hp_pos hs_runs hruns_sum hs_pos hruns_pos hwf_all hsl_chk
    hlam1_pos hlam12 hlam23 hμ_ge htr hdet_spec hlo_sl hhi_sl hu1 hu2 hu12 hC_f2 hC_cov ?_ ?_
  · intro c hc
    let y : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c i : ℝ)
    have h1 := hcone1 y
    have h2 := hC_quad c hc
    have hysq : ∑ i : Fin j, (y i) ^ 2 = ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy1 : ∑ i : Fin j, u1 i * y i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [hysq, hy1] at h1; linarith
  · intro c hc
    let y : Fin j → ℝ := fun i => Real.sqrt (sFn i) * (c i : ℝ)
    have h1 := hcone2 y
    have h2 := hC_quad c hc
    have hysq : ∑ i : Fin j, (y i) ^ 2 = ∑ i : Fin j, (sFn i : ℝ) * (c i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy1 : ∑ i : Fin j, u1 i * y i = ∑ i : Fin j, u1 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    have hy2 : ∑ i : Fin j, u2 i * y i = ∑ i : Fin j, u2 i * Real.sqrt (sFn i) * (c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
    rw [hysq, hy1, hy2] at h1; linarith

end V3F2Soundness

/-! ## §3. Disjoint `[3, 3, 3]`-Hybrid Abel Lemma & Profile-Level `SpecConeV3` Verifier -/

section ProfileV3ExtVerifier

/-- **Branch B `[3, 3, 3]`-Hybrid Abel Summation Soundness (`r6AbelSum_le_riesz_333`):**
If `8 * r6AbelSum nOdd dNum dDen M + 14 * dDen * 2 ^ nOdd ≤ 3 * dNum * 2 ^ nOdd` and
`(O'.filter (l1Weight · ≤ w)).card ≤ M w` for all odd `3 ≤ w ≤ nOdd`, then for EVERY `δ ≥ dNum / dDen`:
`(5 / 8) * δ + 7 / 4 + ∑ x ∈ O', (δ + l1Weight x) / 2^(l1Weight x) ≤ δ`! -/
theorem r6AbelSum_le_riesz_333 {n nOdd dNum dDen : ℕ}
    (hnOdd_ge3 : 3 ≤ nOdd) (hnOdd_odd : Odd nOdd)
    (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ δ)
    (O' : Finset (Fin n → ℤ))
    (hO_wt : ∀ x ∈ O', Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd)
    (M : ℕ → ℕ)
    (hM : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (O'.filter fun x => l1Weight x ≤ w).card ≤ M w)
    (hsum : 8 * r6AbelSum nOdd dNum dDen M + 14 * dDen * 2 ^ nOdd ≤ 3 * dNum * 2 ^ nOdd) :
    (5 / 8 : ℝ) * δ + 7 / 4 + ∑ x ∈ O', (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤ δ := by
  classical
  let m := (nOdd - 1) / 2
  have hm_eq : 2 * m + 1 = nOdd := by obtain ⟨k, hk⟩ := hnOdd_odd; dsimp only [m]; omega
  have hm_pos : 1 ≤ m := by omega
  let wOf : ℕ → ℕ := fun i => 2 * i + 3
  let cnt : ℕ → ℕ := fun i => (O'.filter fun x => l1Weight x = wOf i).card
  let cum : ℕ → ℕ := fun i => (O'.filter fun x => l1Weight x ≤ wOf i).card
  let g : ℕ → ℕ := fun i => (dNum + wOf i * dDen) * 2 ^ (nOdd - wOf i)
  have hfold_sum : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  have habel_eq : r6AbelSum nOdd dNum dDen M =
      ∑ i ∈ Finset.range m, if i + 1 < m then M (wOf i) * (g i - g (i + 1)) else M (wOf i) * g i := by
    unfold r6AbelSum; dsimp only
    have hfold_if : ∀ (l : List ℕ) (init : ℕ),
        l.foldl (fun acc w => if w < nOdd then acc + M w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
          else acc + M w * (dNum + w * dDen)) init =
        l.foldl (fun acc w => acc + if w < nOdd then M w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
          else M w * (dNum + w * dDen)) init := fun l init => by congr 1; funext acc w; split_ifs <;> rfl
    rw [hfold_if]
    have hsum_range_list : ∀ (N : ℕ) (f : ℕ → ℕ), ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
      intro N f; induction N with
      | zero => simp
      | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
    rw [hfold_sum, zero_add, List.map_map]; change ((List.range m).map _).sum = _; rw [hsum_range_list]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    by_cases hlast : i + 1 < m
    · have hlt : wOf i < nOdd := by dsimp only [wOf]; omega
      simp only [Function.comp_apply, wOf, hlt, hlast, ↓reduceIte, g]
      have hpow : nOdd - (2 * i + 3) = (nOdd - (2 * i + 3) - 2) + 2 := by omega
      have hpow2 : nOdd - (2 * (i + 1) + 3) = nOdd - (2 * i + 3) - 2 := by omega
      rw [hpow2, hpow, pow_add]
      have hsub : (dNum + (2 * i + 3) * dDen) * (2 ^ (nOdd - (2 * i + 3) - 2) * 2 ^ 2) -
          (dNum + (2 * (i + 1) + 3) * dDen) * 2 ^ (nOdd - (2 * i + 3) - 2) =
          (3 * dNum + (3 * (2 * i + 3) - 2) * dDen) * 2 ^ (nOdd - (2 * i + 3) - 2) := by
        have h1 : (dNum + (2 * i + 3) * dDen) * (2 ^ (nOdd - (2 * i + 3) - 2) * 2 ^ 2) =
            (4 * dNum + (8 * i + 12) * dDen) * 2 ^ (nOdd - (2 * i + 3) - 2) := by ring
        have h2 : (dNum + (2 * (i + 1) + 3) * dDen) * 2 ^ (nOdd - (2 * i + 3) - 2) =
            (dNum + (2 * i + 5) * dDen) * 2 ^ (nOdd - (2 * i + 3) - 2) := by ring
        have h3 : (3 * dNum + (3 * (2 * i + 3) - 2) * dDen) = (3 * dNum + (6 * i + 7) * dDen) := by
          have : 3 * (2 * i + 3) - 2 = 6 * i + 7 := by omega
          rw [this]
        rw [h1, h2, h3, ← Nat.sub_mul]; congr 1
        have h4 : 4 * dNum + (8 * i + 12) * dDen = (3 * dNum + (6 * i + 7) * dDen) + (dNum + (2 * i + 5) * dDen) := by ring
        omega
      rw [Nat.add_sub_cancel, hsub, mul_assoc]
    · have heq : wOf i = nOdd := by dsimp only [wOf]; omega
      simp only [Function.comp_apply, wOf, hlast, g, heq, lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
  have hg_anti : ∀ i, i + 1 < m → g (i + 1) ≤ g i := fun i hi => by
    dsimp only [g, wOf]
    have hpow : nOdd - (2 * i + 3) = (nOdd - (2 * (i + 1) + 3)) + 2 := by omega
    rw [hpow, pow_add]
    have h1 : dNum + (2 * (i + 1) + 3) * dDen ≤ (dNum + (2 * i + 3) * dDen) * 4 := by nlinarith
    calc (dNum + (2 * (i + 1) + 3) * dDen) * 2 ^ (nOdd - (2 * (i + 1) + 3))
        ≤ ((dNum + (2 * i + 3) * dDen) * 4) * 2 ^ (nOdd - (2 * (i + 1) + 3)) := Nat.mul_le_mul_right _ h1
      _ = (dNum + (2 * i + 3) * dDen) * (2 ^ (nOdd - (2 * (i + 1) + 3)) * 2 ^ 2) := by ring
  have hcum_eq : ∀ k, k < m → cum k = ∑ i ∈ Finset.range (k + 1), cnt i := fun k hk => by
    induction k with
    | zero =>
      rw [Nat.zero_add, Finset.sum_range_one]; dsimp only [cum, cnt]
      congr 1; ext x; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hx; have := (hO_wt x hx).2.1; dsimp only [wOf]; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]; dsimp only [cum, cnt]
      have hdisj : Disjoint (O'.filter fun x => l1Weight x ≤ wOf k) (O'.filter fun x => l1Weight x = wOf (k + 1)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by dsimp only [wOf] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hx, hle⟩; have hodd := (hO_wt x hx).1; dsimp only [wOf] at hle ⊢
        by_cases heq : l1Weight x = 2 * (k + 1) + 3
        · exact Or.inr ⟨hx, heq⟩
        · obtain ⟨t, ht⟩ := hodd; exact Or.inl ⟨hx, by omega⟩
      · rintro (⟨hx, hle⟩ | ⟨hx, heq⟩)
        · exact ⟨hx, by dsimp only [wOf] at hle ⊢; omega⟩
        · exact ⟨hx, by omega⟩
  have habel_id : ∀ k, 1 ≤ k → k ≤ m →
      ∑ i ∈ Finset.range k, cnt i * g i =
      (∑ i ∈ Finset.range (k - 1), cum i * (g i - g (i + 1))) + cum (k - 1) * g (k - 1) := by
    intro k hk1 hkm; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [hcum_eq 0 (by omega)]
      · have ih' := ih (by omega) (by omega)
        rw [Finset.sum_range_succ, ih']
        have hsub1 : k + 1 - 1 = k := by omega
        have hksub : k = (k - 1) + 1 := by omega
        rw [hsub1]; conv_rhs => rw [hksub, Finset.sum_range_succ, ← hksub]
        have hcum_k : cum k = cum (k - 1) + cnt k := by
          rw [hcum_eq k (by omega), hcum_eq (k - 1) (by omega), Finset.sum_range_succ, ← hksub]
        have hgk' : g k ≤ g (k - 1) := by have := hg_anti (k - 1) (by omega); rwa [← hksub] at this
        rw [hcum_k, add_mul]
        have hcancel : cum (k - 1) * (g (k - 1) - g k) + cum (k - 1) * g k = cum (k - 1) * g (k - 1) := by
          rw [← mul_add, Nat.sub_add_cancel hgk']
        have hstep3 : cum (k - 1) * (g (k - 1) - g (k - 1 + 1)) = cum (k - 1) * (g (k - 1) - g k) := by rw [← hksub]
        linarith
  have hnat_sum_le : ∑ i ∈ Finset.range m, cnt i * g i ≤ r6AbelSum nOdd dNum dDen M := by
    have h1 := habel_id m hm_pos (le_refl m)
    have h2 : (∑ i ∈ Finset.range (m - 1), cum i * (g i - g (i + 1))) + cum (m - 1) * g (m - 1) =
        ∑ i ∈ Finset.range m, if i + 1 < m then cum i * (g i - g (i + 1)) else cum i * g i := by
      have hm_split : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.range_add_one]
      rw [hm_split, Finset.sum_insert Finset.notMem_range_self]
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceIte]; rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i + 1 < m := by have := Finset.mem_range.mp hi; omega
      simp [hi']
    rw [h2] at h1; rw [h1, habel_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i < m := Finset.mem_range.mp hi
    have hMi : cum i ≤ M (wOf i) := hM (wOf i) ⟨i + 1, by dsimp only [wOf]; omega⟩ (by dsimp only [wOf]; omega) (by dsimp only [wOf]; omega)
    split_ifs <;> exact Nat.mul_le_mul_right _ hMi
  have hO_sum_nat : ∑ x ∈ O', (dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x) =
      ∑ i ∈ Finset.range m, cnt i * g i := by
    have hmaps : ∀ x ∈ O', (l1Weight x - 3) / 2 ∈ Finset.range m := fun x hx => by
      obtain ⟨⟨t, ht⟩, h3, hle⟩ := hO_wt x hx; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hfib : O'.filter (fun x => (l1Weight x - 3) / 2 = i) = O'.filter (fun x => l1Weight x = wOf i) := by
      ext x; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hx; obtain ⟨⟨t, ht⟩, h3, _⟩ := hO_wt x hx; dsimp only [wOf]; omega
    rw [hfib]
    have hterm : ∀ x ∈ O'.filter (fun x => l1Weight x = wOf i),
        (dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x) = g i := fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  let d : ℝ := (dNum : ℝ) / (dDen : ℝ)
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hdDen_pos : (0 : ℝ) < (dDen : ℝ) := Nat.cast_pos.mpr hdDen
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ nOdd := by positivity
  have hsum_d : ∑ x ∈ O', (d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x ≤ (3 / 8 : ℝ) * d - 7 / 4 := by
    have hnat8 : 8 * (∑ x ∈ O', (dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x)) + 14 * dDen * 2 ^ nOdd ≤ 3 * dNum * 2 ^ nOdd := by
      rw [hO_sum_nat]; exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hnat_sum_le) _) hsum
    have hR : (8 : ℝ) * ((∑ x ∈ O', (dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x) : ℕ) : ℝ) +
        14 * (dDen : ℝ) * (2 : ℝ) ^ nOdd ≤ 3 * (dNum : ℝ) * (2 : ℝ) ^ nOdd := by exact_mod_cast hnat8
    have hterm_eq : ∀ x ∈ O',
        ((dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x) : ℝ) =
          (dDen : ℝ) * (2 : ℝ) ^ nOdd * ((d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := fun x hx => by
      have hle : l1Weight x ≤ nOdd := (hO_wt x hx).2.2
      have hpow : (2 : ℝ) ^ nOdd = (2 : ℝ) ^ (nOdd - l1Weight x) * (2 : ℝ) ^ l1Weight x := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      dsimp only [d]; rw [hpow]; field_simp [ne_of_gt hdDen_pos]
    have hsum_eq : ((∑ x ∈ O', (dNum + l1Weight x * dDen) * 2 ^ (nOdd - l1Weight x) : ℕ) : ℝ) =
        (dDen : ℝ) * (2 : ℝ) ^ nOdd * ∑ x ∈ O', (d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by push_cast; exact hterm_eq x hx
    rw [hsum_eq] at hR
    have hden_pos : (0 : ℝ) < 8 * (dDen : ℝ) * (2 : ℝ) ^ nOdd := by positivity
    have h1 : (8 * (dDen : ℝ) * (2 : ℝ) ^ nOdd) * (∑ x ∈ O', (d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤
        (8 * (dDen : ℝ) * (2 : ℝ) ^ nOdd) * ((3 / 8 : ℝ) * d - 7 / 4) := by
      have hrew : (8 * (dDen : ℝ) * (2 : ℝ) ^ nOdd) * ((3 / 8 : ℝ) * d - 7 / 4) =
          3 * (dNum : ℝ) * (2 : ℝ) ^ nOdd - 14 * (dDen : ℝ) * (2 : ℝ) ^ nOdd := by
        dsimp only [d]; field_simp [ne_of_gt hdDen_pos]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hden_pos
  have hwt_coeff : ∑ x ∈ O', (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ 3 / 8 := by
    have hle_d : d * ∑ x ∈ O', (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ ∑ x ∈ O', (d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (l1Weight x)]) (by positivity)
    have hle_38 : d * ∑ x ∈ O', (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ d * (3 / 8 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hle_38 hd_pos
  have hsplit_δ : ∑ x ∈ O', (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
      (∑ x ∈ O', (d + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) +
      (δ - d) * (∑ x ∈ O', (1 : ℝ) / (2 : ℝ) ^ l1Weight x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit_δ]
  have hmul : (δ - d) * (∑ x ∈ O', (1 : ℝ) / (2 : ℝ) ^ l1Weight x) ≤ (δ - d) * (3 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left hwt_coeff (by linarith [hδ])
  linarith

private lemma foldl_mul_eq_prod_sc (l : List ℕ) : l.foldl (· * ·) 1 = l.prod := by
  have h1 : ∀ (xs : List ℕ) (init : ℕ), xs.foldl (· * ·) init = init * xs.prod := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x t ih => intro init; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  rw [h1, one_mul]

private lemma list_prod_le_pow_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hM w (by simp)) (ih (fun u hu => hM u (by simp [hu])))

private lemma list_sum_le_mul_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    have hle := hM w (by simp)
    have ih' := ih (fun u hu => hM u (by simp [hu]))
    omega

private lemma normSq_eq_l1Weight_of_ternary_sc {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) :
    normSq (vecR x) = (l1Weight x : ℝ) := by
  unfold normSq dotVec l1Weight vecR
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx i with h | h | h <;> simp [h]

private lemma ternary_eq_zero_of_l1Weight_le_two_sc {a : ℕ} {v : Fin a → ℕ}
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
    have hvi_pos : 0 < v i := hv_pos i
    have hvj_pos : 0 < v j := hv_pos j
    have hv_ne : v i ≠ v j := fun heq => hji (hv_inj heq).symm
    rcases hbox i with hi' | hi' | hi' <;> rcases hbox j with hj' | hj' | hj' <;>
      simp [hi', hj'] at hi hj1 horth <;> omega

private lemma filter_le_length_iff_mono_sc {r : ℕ} (sFn : Fin r → ℕ)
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
    congr 1; ext k; simp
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
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hmk; push Not at hmk
      have hmem : k ∈ A := hA_down k m (Fin.mk_le_mk.mpr hmk) hm
      exact hk_gt (Finset.mem_filter.mp hmem).2
    have hcard_le : A.card ≤ k.1 := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = k.1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = (Finset.univ : Finset (Fin k.1)).card :=
          Finset.card_bij (fun m hm => (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        simpa using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq h1)
    rw [hlen_eq] at hk_lt; dsimp only [A] at hcard_le; omega
  · intro hsk
    have hsub : Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1) ⊆ A := fun m hm =>
      hA_down m k (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩)
    have hcard_ge : k.1 + 1 ≤ A.card := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = k.1 + 1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = (Finset.univ : Finset (Fin (k.1 + 1))).card :=
          Finset.card_bij (fun m hm => (⟨m.1, by have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (k.1 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by have hb := b.2; have hk := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have hb := b.2; omega⟩, rfl⟩)
        simpa using hbij
      exact le_trans (le_of_eq h1.symm) (Finset.card_le_card hsub)
    rw [hlen_eq]; dsimp only [A] at hcard_ge; omega


private lemma odd_ternary_prefix_le_two_pow_sc {a r : ℕ} {v : Fin a → ℕ}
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

private lemma foldl_max_ge_mem_sc {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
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

private lemma hyperplane_div_mono_sc {b0 b1 c1 c2 q : ℕ}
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

private lemma hyperplaneCapFromB01_mono_sc {b0 b1 c1 c2 : ℕ} (hb : b1 ≤ b0) (hle : c2 ≤ c1) :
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
      have hq2 := hyperplane_div_mono_sc hb hd2 hd12 hq_ineq
      have hq2' : q * 2 ^ (d2 - 1) ≤ (2 ^ d2 - 1) * b1 - (2 ^ (d2 - 1) - 1) * b0 := by omega
      have hdiv := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (d2 - 1) ≠ 0))).mpr hq2'
      exact le_trans (min_le_right _ _) hdiv
    · have hq0 : q = 0 := by
        dsimp only [q]
        have hzero : (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 = 0 := by omega
        rw [hzero]; simp
      exact le_trans (min_le_right _ _) (by rw [hq0]; exact Nat.zero_le _)

private lemma card_powersetCard_even_inter_sc {a u : ℕ} (T : Finset (Fin a)) :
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
    have hi_le : 2 * i ≤ u := by have := Finset.mem_range.mp hi; omega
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
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma card_supps_le_hyperplaneOddWtCap_sc {a r j u : ℕ} {v : Fin a → ℕ}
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
  · unfold hyperplaneOddWtCap hyperplaneCapFromB01; simp [hcod0]; exact hsupps_le_b0
  by_cases hemp : supps = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hne : supps.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
  obtain ⟨S0, hS0⟩ := hne
  obtain ⟨x0, hx0, _⟩ := Finset.mem_image.mp hS0
  have hua : u ≤ a := by
    have := (Finset.mem_powersetCard.mp (hsupps_sub hS0)).2
    have hle := Finset.card_le_card (Finset.subset_univ S0)
    simpa [this] using hle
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
      have h1 := Submodule.finrank_le (LinearMap.range L); simpa using h1
    have hker : Module.finrank (ZMod 2) (LinearMap.ker L) = C := rfl
    omega
  have hC_pos : 1 ≤ C := by omega
  let U : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ Kperp
  have hU_card : U.card = 2 ^ C := by
    have h1 : U.card = Fintype.card Kperp := by rw [Fintype.card_subtype]
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Kperp)]; simp [C]
  have h0_mem_U : (0 : Fin a → ZMod 2) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kperp.zero_mem⟩
  have hU_erase_card : (U.erase 0).card = 2 ^ C - 1 := by rw [Finset.card_erase_of_mem h0_mem_U, hU_card]
  have horth_supp : ∀ x ∈ Ku, ∀ w ∈ U, ∑ i ∈ supp x, w i = 0 := by
    intro x hx w hw
    have hwK : w ∈ Kperp := (Finset.mem_filter.mp hw).2
    obtain ⟨c, hc⟩ := hsat x (hKu_span x hx)
    have hsum1 : ∑ i ∈ supp x, w i = ∑ i : Fin a, w i * (x i : ZMod 2) := by
      unfold supp; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (mem_ternaryRels.mp (hKu_ter x hx).1).1 i with h1 | h1 | h1 <;> simp [h1]
    rw [hsum1]
    have hsum2 : ∑ i : Fin a, w i * (x i : ZMod 2) =
        ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) := by
      have hxi : ∀ i : Fin a, (x i : ZMod 2) = ∑ k : Fin j, (c k : ZMod 2) * (b k i : ZMod 2) := fun i => by
        have h1 := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; push_cast; rfl
      calc ∑ i : Fin a, w i * (x i : ZMod 2)
          = ∑ i : Fin a, ∑ k : Fin j, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun i _ => by rw [hxi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin j, ∑ i : Fin a, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) := Finset.sum_comm
        _ = ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 : L w k = 0 := congrFun (LinearMap.mem_ker.mp hwK) k
    change (c k : ZMod 2) * L w k = 0; rw [hk0, mul_zero]
  have h1_not_U : (fun _ : Fin a => (1 : ZMod 2)) ∉ U := by
    intro h1U
    have h0 := horth_supp x0 hx0 (fun _ => 1) h1U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    have hcard0 : (supp x0).card = u := by
      rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x0 hx0).1).1)]
      exact (hKu_ter x0 hx0).2
    rw [hcard0] at h0; obtain ⟨m, rfl⟩ := hu_odd; push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0; exact one_ne_zero h0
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
          have hmem : i ∈ Tw := heq.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2 hi⟩
      simpa using Finset.card_lt_card hss
    have heq_fil : (AllU.filter fun S => ∑ i ∈ S, w i = 0) =
        AllU.filter fun S => Even (S ∩ Tw).card := by
      ext S; simp only [Finset.mem_filter]
      have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
        have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hwi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            rcases hz2 (w i) with h0 | h1
            · exact absurd h0 hwi
            · exact h1
          · intro i hi hnot; by_contra hne0
            exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      constructor <;> rintro ⟨hS, hcond⟩ <;> refine ⟨hS, ?_⟩
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hcond; exact even_iff_two_dvd.mpr hcond
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp hcond
    refine le_min ?_ (by simpa [AllU, b0] using Finset.card_le_card (Finset.filter_subset _ AllU))
    rw [heq_fil, card_powersetCard_even_inter_sc Tw]
    unfold maxWtCodim1
    have hcond_f : (a ≤ 1 || u > a) = false := by
      simp [decide_eq_false (by omega : ¬ a ≤ 1), decide_eq_false (by omega : ¬ u > a)]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have hmem : codim1Sum a u Tw.card ∈ ((List.range (a - 1)).map fun i => codim1Sum a u (i + 1)) := by
      rw [List.mem_map]; exact ⟨Tw.card - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    exact foldl_max_ge_mem_sc hmem
  have hsupps_le_b1 : supps.card ≤ b1 := by
    have hUne : (U.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hU_erase_card]; have : 2 ≤ 2 ^ C := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hC_pos); omega)
    obtain ⟨w, hw⟩ := hUne
    have hsub : supps ⊆ AllU.filter fun S => ∑ i ∈ S, w i = 0 := fun S hS => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨hsupps_sub hS, horth_supp x hx w (Finset.mem_erase.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub) (hH_le_b1 w hw)
  let P := ((U.erase 0) ×ˢ AllU).filter fun p => ∑ i ∈ p.2, p.1 i = 0
  have hP_upper : P.card ≤ (2 ^ C - 1) * b1 := by
    have h1 : P.card = ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = (U.erase 0).biUnion fun w => (AllU.filter fun S => ∑ i ∈ S, w i = 0).image (fun S => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
      · intro w1 _ w2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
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
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd heq).symm
    have hfib_in : ∀ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card = 2 ^ C - 1 := by
      intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.filter_true_of_mem fun w hw => horth_supp x hx w (Finset.mem_erase.mp hw).2, hU_erase_card]
    have hfib_any : ∀ S ∈ AllU, 2 ^ (C - 1) - 1 ≤ ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      intro S _
      by_cases hall : ∀ w ∈ U, ∑ i ∈ S, w i = 0
      · rw [Finset.filter_true_of_mem fun w hw => hall w (Finset.mem_erase.mp hw).2, hU_erase_card]
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : C - 1 ≤ C); omega
      · push Not at hall; obtain ⟨w0, hw0U, hw0ne⟩ := hall
        have hw0_1 : ∑ i ∈ S, w0 i = 1 := by rcases hz2 (∑ i ∈ S, w0 i) with h | h; exact absurd h hw0ne; exact h
        let U0 := U.filter fun w => ∑ i ∈ S, w i = 0
        let U1 := U.filter fun w => ∑ i ∈ S, w i = 1
        have hdisj01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun w h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact zero_ne_one e2
        have hunion01 : U0 ∪ U1 = U := by
          ext w; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases hz2 (∑ i ∈ S, w i) with hs | hs; exact Or.inl ⟨h, hs⟩; exact Or.inr ⟨h, hs⟩
        have hcard_eq : U0.card = U1.card := by
          refine Finset.card_bij (fun w _ => w + w0) ?_ ?_ ?_
          · intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩
            simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1, zero_add]
          · intro w1 _ w2 _ heq; exact add_right_cancel heq
          · intro w hw
            refine ⟨w + w0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩, ?_⟩
            · simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1]; decide
            · funext i; simp only [Pi.add_apply]; rw [add_assoc, hadd2 (w0 i), add_zero]
        have hU0_card : U0.card = 2 ^ (C - 1) := by
          have hsum := Finset.card_union_of_disjoint hdisj01
          rw [hunion01, hU_card, hcard_eq] at hsum
          have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have h0_U0 : (0 : Fin a → ZMod 2) ∈ U0 := Finset.mem_filter.mpr ⟨h0_mem_U, by simp⟩
        have heq_er : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U0.erase 0 := by
          ext w; simp only [U0, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq_er, Finset.card_erase_of_mem h0_U0, hU0_card]
    rw [h1]
    have hsplitA : AllU = supps ∪ (AllU \ supps) := (Finset.union_sdiff_of_subset hsupps_sub).symm
    have hsum_split : ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        (∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) +
        (∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) := by
      conv_lhs => rw [hsplitA]
      exact Finset.sum_union Finset.disjoint_sdiff
    rw [hsum_split]
    have hAllU_card : AllU.card = b0 := by
      dsimp only [AllU, b0]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsdiff_card : (AllU \ supps).card = b0 - supps.card := by
      rw [Finset.card_sdiff_of_subset hsupps_sub, hAllU_card]
    have hsum1 : ∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        supps.card * (2 ^ C - 1) := by rw [Finset.sum_congr rfl hfib_in, Finset.sum_const, smul_eq_mul]
    have hsum2 : (b0 - supps.card) * (2 ^ (C - 1) - 1) ≤
        ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      calc (b0 - supps.card) * (2 ^ (C - 1) - 1)
          = ∑ _S ∈ AllU \ supps, (2 ^ (C - 1) - 1) := by rw [Finset.sum_const, smul_eq_mul, hsdiff_card]
        _ ≤ ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card :=
            Finset.sum_le_sum fun S hS => hfib_any S (Finset.mem_sdiff.mp hS).1
    have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
    have hp_pos : 1 ≤ 2 ^ (C - 1) := Nat.one_le_pow _ 2 (by omega)
    have hstep : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 =
        supps.card * (2 ^ C - 1) + (b0 - supps.card) * (2 ^ (C - 1) - 1) := by
      rw [hp2]; zify [hsupps_le_b0, hp_pos, show 1 ≤ 2 * 2 ^ (C - 1) by omega]; ring
    omega
  have hmain : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ (2 ^ C - 1) * b1 :=
    le_trans hP_lower hP_upper
  unfold hyperplaneOddWtCap hyperplaneCapFromB01
  simp only [hcod0, beq_iff_eq, ↓reduceIte]
  refine le_min hsupps_le_b1 ?_
  set c := min (a - j) 20
  have hred := hyperplane_div_mono_sc (min_le_right _ _ : b1 ≤ b0) (by omega : 1 ≤ c) (by omega : c ≤ C) hmain
  have hred' : supps.card * 2 ^ (c - 1) ≤ (2 ^ c - 1) * b1 - (2 ^ (c - 1) - 1) * b0 :=
    Nat.le_sub_of_add_le hred
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (c - 1) ≠ 0))).mpr hred'

private lemma card_K_le_cumKBound_sc {a r : ℕ} {v : Fin a → ℕ}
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
    have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj (Finset.mem_filter.mp hx).1 (by omega)
    have ho := (Finset.mem_filter.mp hx).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
  have hprefix_span : ∀ u (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ u →
      ∀ (ju : ℕ) (hju_eq : ju = ((List.ofFn sFn).filter (· ≤ u)).length) (hju_le : ju ≤ r),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin ju =>
          vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩)) := by
    intro u x hxO hxu ju hju_eq hju_le
    obtain ⟨_, hju_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono u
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
        rw [← hju_eq] at hlt; exact hnot_lt hlt
      change sFn ⟨ju, hju_lt⟩ ≤ l1Weight x at hgre; omega
  have hK_empty_of_zero : ∀ u, (s.filter (· ≤ u)).length = 0 →
      (K.filter fun x => l1Weight x ≤ u) = ∅ := by
    intro u hu0; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hsp := hprefix_span u x hxO (Finset.mem_filter.mp hx).2 0 hu0.symm (Nat.zero_le r)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨c, hc⟩ := hsp
    have hx0' : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun (by rw [← hc]; simp : vecQ x = 0) i)
    have hge3 := hO_ge3 x hxO; rw [hx0'] at hge3; simp [l1Weight] at hge3
  unfold cumKBound
  set jw := (s.filter (· ≤ w)).length with hjw_eq
  have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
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
    odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Kw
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
    have hju_le : ju ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono u).1
    have hra : r ≤ a := by have h1 := hh_li.fintype_card_le_finrank; simp at h1; exact h1
    refine le_min ?_ ?_
    · exact odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Ku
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
            rcases hy_ter with h1 | h1 | h1 <;> rcases hx_ter with h2 | h2 | h2 <;> simp_all [suppVec]
          rcases hK_uniq y hyK x0 (Finset.mem_filter.mp hx0).1 hsv with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hsupps_le : supps.card ≤ hyperplaneOddWtCap a (a - ju) u :=
        card_supps_le_hyperplaneOddWtCap_sc hh_li hh_orth hju_pos hju_le (le_trans hju_le hra)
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
    have hxK := (Finset.mem_filter.mp hx).1; have hxw := (Finset.mem_filter.mp hx).2
    have hxO := hK_sub hxK; have hge3 := hO_ge3 x hxO
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hxO).2
    exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hxK, by omega⟩⟩
  have hsum_map : (ws.map layerFn).sum = ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := by
    dsimp only [ws]; rw [List.map_map]
    induction ((w - 1) / 2) with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp [Function.comp_def]
  have hle_sup : Kw.card ≤ (ws.map layerFn).sum := by
    rw [hsum_map]
    calc Kw.card ≤ ((Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3).card :=
          Finset.card_le_card hKw_sub
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), (K.filter fun x => l1Weight x = 2 * i + 3).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := Finset.sum_le_sum hlayer_bd
  dsimp only [s, sFn, ws] at hfold_eq; simp only [beq_iff_eq] at hfold_eq; rw [hfold_eq]
  exact le_min hle_2pow hle_sup


private lemma pascalRow_len_sc (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, pascalStep, ih]

private lemma pascalRow_getD_sc (n k : ℕ) : (pascalRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k => simp [pascalRow]
  | succ n ih =>
    simp only [pascalRow, pascalStep]
    have hlen : (pascalRow n).length = n + 1 := pascalRow_len_sc n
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
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
            List.getElem?_eq_none (by simp; omega : ([0] : List ℕ).length ≤ k - (pascalRow n).length),
            List.getElem?_eq_none h1]
    rw [hL]
    cases k with
    | zero =>
      have h0 := ih 0; rw [Nat.choose_zero_right] at h0; simpa [List.getD_eq_getElem?_getD] using h0
    | succ k =>
      rw [List.getD_cons_succ, ih (k + 1), ih k, ← Nat.succ_eq_add_one k, Nat.choose_succ_succ n k]; omega

private lemma pascalTable_getD_sc (a n k : ℕ) (hn : n ≤ a) :
    ((pascalTable a).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTable
  have hget : ((List.range (a + 1)).map pascalRow).getD n [] = pascalRow n := by
    simp [List.getD_eq_getElem?_getD, show n < a + 1 by omega]
  rw [hget, pascalRow_getD_sc]


private lemma maxWtCodim1Fast_eq_sc (a w : ℕ) :
    maxWtCodim1Fast (pascalTable a) a w = maxWtCodim1 a w := by
  unfold maxWtCodim1Fast maxWtCodim1
  split_ifs with h
  · rfl
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < a - 1 := List.mem_range.mp hi
    unfold codim1SumFast codim1Sum; dsimp only; congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [pascalTable_getD_sc a (i + 1) (2 * j) (by omega),
        pascalTable_getD_sc a (a - (i + 1)) (w - 2 * j) (by omega)]

private def supSumPrefixSC (a : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    let u := 2 * i + 3
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)).sum

private lemma r6AbelSum_eq_map_sum_sc (nOdd dNum dDen : ℕ) (M : ℕ → ℕ) :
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
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma cumKBound_eq_supSum_sc (a : ℕ) (s : List ℕ) (k : ℕ) :
    cumKBound a s (2 * k + 3) =
      let jw := (s.filter (· ≤ 2 * k + 3)).length
      if jw == 0 then 0 else min (2 ^ jw) (supSumPrefixSC a s (k + 1)) := by
  unfold cumKBound supSumPrefixSC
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
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma list_range_drop_cons_sc {n k : ℕ} (hk : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  have hklen : k < (List.range n).length := by simp [hk]
  rw [← List.getElem_cons_drop hklen]; simp


private lemma cumKBound_mono_filter_sc (a : ℕ) {s1 s2 : List ℕ}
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
    dsimp only [f1, f2]; have hu := hs u
    by_cases h1 : (s1.filter (· ≤ u)).length = 0
    · simp [h1]
    · have h2 : (s2.filter (· ≤ u)).length ≠ 0 := by omega
      simp only [h1, h2, beq_iff_eq, ↓reduceIte]
      exact min_le_min (Nat.pow_le_pow_right (by omega) hu)
        (Nat.mul_le_mul_left 2 (hyperplaneCapFromB01_mono_sc (min_le_right _ _) (Nat.sub_le_sub_left hu a)))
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
    rw [he1, he2]; exact hfold_mono _ f1 f2 0 0 le_rfl hf
  by_cases hw1 : (s1.filter (· ≤ w)).length = 0
  · simp [hw1]
  · have hw2 : (s2.filter (· ≤ w)).length ≠ 0 := by have := hs w; omega
    simp only [hw1, hw2, beq_iff_eq, ↓reduceIte]
    simp only [beq_iff_eq] at hsup1
    exact min_le_min (Nat.pow_le_pow_right (by omega) (hs w)) hsup1

private lemma filter_append_replicate_three_sc {rem : ℕ} (w : ℕ) (hw : 3 ≤ w) (acc : List ℕ) (u : ℕ) :
    (((List.replicate rem 3 ++ (w :: acc)).filter (· ≤ u)).length) ≤
      (((List.replicate (rem + 1) 3 ++ acc).filter (· ≤ u)).length) := by
  simp only [List.filter_append, List.length_append, List.filter_cons, List.replicate_succ]
  by_cases hwu : w ≤ u
  · have h3u : 3 ≤ u := by omega
    simp [hwu, h3u]; omega
  · simp only [hwu, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp

private lemma r6AbelSum_mono_sc {nOdd dNum dDen : ℕ} {M1 M2 : ℕ → ℕ}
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


private lemma wt3ConeScan_le (jw w3m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt3ConeScan jw w3m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt3ConeScan; split_ifs with hle _
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur
    · omega
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur

private lemma wt3ConeCap_le (jw w3 w3m sMax w T p : ℕ) :
    wt3ConeCap jw w3 w3m sMax w T p ≤ w3 := by
  unfold wt3ConeCap
  split_ifs
  · exact le_rfl
  · dsimp only
    cases (coneWt3Table jw).getLast? with
    | none => exact le_rfl
    | some pLo =>
      rcases pLo with ⟨qLo, capLo⟩
      dsimp only
      split_ifs
      · exact wt3ConeScan_le jw w3m sMax w T p _ w3
      · exact le_rfl

private lemma wt5ConeScan_le (jw w5m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt5ConeScan jw w5m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt5ConeScan; split_ifs with hle _
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur
    · omega
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur

private lemma wt5ConeCap_le (jw w5 w5m sMax w T p : ℕ) :
    wt5ConeCap jw w5 w5m sMax w T p ≤ w5 := by
  unfold wt5ConeCap; split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
  · exact min_le_left _ _
  · exact wt5ConeScan_le jw w5m sMax w T p _ w5
  · exact le_rfl

private def coneAccSum (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  acc.1 + acc.2.1 + acc.2.2.2.1 + acc.2.2.2.2.2

private lemma coneAccSum_merge (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    coneAccSum (mergeConeAcc a b m) = coneAccSum a + m * coneAccSum b := by
  rcases a with ⟨a1, a3, a3m, a5, a5m, ao⟩
  rcases b with ⟨b1, b3, b3m, b5, b5m, bo⟩
  simp only [mergeConeAcc, coneAccSum]; ring

private lemma countOddSpecConeAux_sum_le_r6 (s : List ℕ) :
    ∀ (L rem w T p suppK sumSC2 : ℕ) (par allUnit : Bool),
      coneAccSum (countOddSpecConeAux s L rem w T p suppK sumSC2 par allUnit) ≤
        r6CountOddAux s L rem w T p par := by
  induction s with
  | nil =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    cases par
    · simp [coneAccSum]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [coneAccSum]
  | cons si rest ih =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    have hloop : ∀ (fuel c : ℕ) (accC : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (accR : ℕ),
        coneAccSum accC ≤ accR →
        coneAccSum (countOddSpecConeLoop si rest L rem w T p suppK sumSC2 par allUnit
          (fun rem' sK' sSC' par' u' => countOddSpecConeAux rest L rem' w T p sK' sSC' par' u')
          fuel c accC) ≤
        r6CountLoop (fun r par' => r6CountOddAux rest L r w T p par') L si rem w T p par fuel c accR := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ hle; exact hle
      | succ fuel ihL =>
        intro c accC accR hle
        unfold countOddSpecConeLoop r6CountLoop
        dsimp only
        split_ifs
        · refine ihL (c + 1) _ _ ?_
          rw [coneAccSum_merge]
          exact Nat.add_le_add hle (Nat.mul_le_mul_left 2 (ih L _ w T p _ _ _ _))
        · exact hle
    exact hloop rem 1 _ _ (ih L rem w T p suppK sumSC2 par allUnit)

private lemma countOddSpecCone_le_r6 (s : List ℕ) (L w T p : ℕ) :
    countOddSpecCone s L w T p ≤ r6CountOddAux s L (1000 * w) w T p false := by
  unfold countOddSpecCone
  dsimp only
  split_ifs with h0
  · exact Nat.zero_le _
  · rcases hres : countOddSpecConeAux s L (1000 * w) w T p 0 0 false true with ⟨c1, w3, w3m, w5, w5m, co⟩
    dsimp only
    have h3 := wt3ConeCap_le s.length w3 w3m (s.getD (s.length - 1) 0) w T p
    have h5 := wt5ConeCap_le s.length w5 w5m (s.getD (s.length - 1) 0) w T p
    have hsum := countOddSpecConeAux_sum_le_r6 s L (1000 * w) w T p 0 0 false true
    rw [hres] at hsum
    dsimp only [coneAccSum] at hsum
    omega


private lemma peelLe_eq (w : ℕ) (sRem : List ℕ) (hs : sRem.Pairwise (· ≤ ·)) (acc : ℕ) :
    (peelLe w sRem acc).1 = acc + (sRem.filter (· ≤ w)).length ∧
    (peelLe w sRem acc).2 = sRem.filter (fun x => !(decide (x ≤ w))) := by
  induction sRem generalizing acc with
  | nil => simp [peelLe]
  | cons x xs ih =>
    have hx_le : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hs).1
    have hxs : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
    unfold peelLe
    by_cases hxw : x ≤ w
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, Bool.not_true]
      obtain ⟨h1, h2⟩ := ih hxs (acc + 1)
      exact ⟨by omega, h2⟩
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_false, Bool.not_false]
      have hfil0 : xs.filter (· ≤ w) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx_le y hy; simp; omega
      have hfil1 : xs.filter (fun y => !(decide (y ≤ w))) = xs :=
        List.filter_eq_self.mpr fun y hy => by have := hx_le y hy; simp; omega
      simp [hfil0, hfil1]

private lemma filter_step_le_length (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (· ≤ wPrev)).length +
      ((s.filter (fun x => !(decide (x ≤ wPrev)))).filter (· ≤ w)).length =
    (s.filter (· ≤ w)).length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : x ≤ w
      · simp only [h1, h2, decide_false, decide_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_cons]
        omega
      · simp only [h1, h2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih

private lemma filter_step_gt_eq (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (fun x => !(decide (x ≤ wPrev)))).filter (fun x => !(decide (x ≤ w))) =
    s.filter (fun x => !(decide (x ≤ w))) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp [h1, h2, ih]
    · by_cases h2 : x ≤ w
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]

private lemma mkOddPrecompUltra_caps_getD (r a w ju : ℕ) (hju : ju ≤ r) :
    (((List.range (r + 1)).map fun j =>
        if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
          (((pascalTable a).getD a []).getD w 0)
          (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))).getD ju 0) =
      if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) w) := by
  have hlt : ju < r + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  change (if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneCapFromB01 (a - ju)
    (((pascalTable a).getD a []).getD w 0)
    (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))) = _
  rw [pascalTable_getD_sc a a w le_rfl, maxWtCodim1Fast_eq_sc a w]; split_ifs <;> rfl

private lemma abelPureKUltra_sound_aux {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) :
    ∀ m k sRem juPrev supAcc abelAcc,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop k) sRem juPrev supAcc abelAcc = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        cumKBound a s w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
  intro m; induction m with
  | zero =>
    intro k sRem juPrev supAcc abelAcc hkm _ _ _ hret
    have hk : (nOdd - 1) / 2 ≤ k := by omega
    rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
    rw [List.drop_eq_nil_of_le (by simpa using hk)]
    simp only [abelPureKUltra, decide_eq_true_eq] at hret
    simpa using hret
  | succ m ih =>
    intro k sRem juPrev supAcc abelAcc hkm hsRem hjuPrev hsup hret
    have hk_lt : k < (nOdd - 1) / 2 := by omega
    have hdropR := list_range_drop_cons_sc hk_lt
    have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
        (2 * k + 3,
          (List.range (r + 1)).map (fun j =>
            if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
      dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
    rw [hdropP] at hret; unfold abelPureKUltra at hret
    rw [hdropR, List.map_cons, List.sum_cons]
    have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
    obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
    rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
    rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
    have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
      rw [hpeel1, zero_add, hjuPrev, hsRem]
      exact filter_step_le_length s (by omega)
    have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
      rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
    have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
      le_trans (List.length_filter_le _ _) hs_len
    have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    dsimp only at hret
    rw [hpeel_eq] at hret
    dsimp only at hret
    rw [hju_eq, hsNext_eq] at hret
    by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
    · simp only [hj0, ↓reduceIte] at hret
      have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
      have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju0]
      have hcum0 : cumKBound a s (2 * k + 3) = 0 := by rw [cumKBound_eq_supSum_sc]; simp [hju0]
      have hstep := ih (k + 1) _ 0 supAcc abelAcc (by omega)
        (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hret
      dsimp only; rw [hcum0, zero_mul, zero_add]; exact hstep
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
      have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
      have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
      simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
      rw [hcap] at hret
      have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
          supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju_nz]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
        rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
      by_cases hov : rhs < abelAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) *
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)
      · simp [hov] at hret
      · simp only [hov, ↓reduceIte] at hret
        have hstep := ih (k + 1) _ _ _ _ (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hret
        dsimp only; rw [hcum_eq, ← add_assoc]; exact hstep

private lemma abelPureKUltra_sound {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelPureKUltra rhs (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 = true) :
    r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ rhs := by
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := abelPureKUltra_sound_aux (nOdd := nOdd) hs_len hs_sort ((nOdd - 1) / 2) 0 s 0 0 0
    (by simp) (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma abelLazyUltra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ} {useCone : Bool}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyUltra s T p rhs useCone (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd1_le_cum : ∀ w, Md1 w ≤ cumKBound a s w := fun w => by
    dsimp only [Md1]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyUltra s T p rhs useCone ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        Md1 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyUltra, decide_eq_true_eq] at hret
      simpa using hret
    | succ m ih =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm hsRem hjuPrev hsup hlast hret
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
          (2 * k + 3,
            (List.range (r + 1)).map (fun j =>
              if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                  (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
            (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP] at hret; unfold abelLazyUltra at hret
      rw [hdropR, List.map_cons, List.sum_cons]
      have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
      obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
      rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
      rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
      have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
        rw [hpeel1, zero_add, hjuPrev, hsRem]
        exact filter_step_le_length s (by omega)
      have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
        rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
      have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
        le_trans (List.length_filter_le _ _) (le_of_eq hs_len)
      have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      dsimp only at hret
      rw [hpeel_eq] at hret
      dsimp only at hret
      rw [hju_eq, hsNext_eq] at hret
      by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
      · simp only [hj0, ↓reduceIte] at hret
        have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
        have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju0]
        have hMd0 : Md1 (2 * k + 3) = 0 := by dsimp only [Md1]; simp [hju0]
        have hstep := ih (k + 1) _ 0 supAcc abelAcc lastJu lastL (by omega)
          (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hlast hret
        dsimp only; rw [hMd0, zero_mul, zero_add]; exact hstep
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
        have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
        have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
        simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
        rw [hcap] at hret
        have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
            supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju_nz]
        have hcum_eq : cumKBound a s (2 * k + 3) =
            min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
          rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
        set cu := min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
        by_cases hearly : abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1))
            (s.filter (fun x => !(decide (x ≤ 2 * k + 3)))) (s.filter (· ≤ 2 * k + 3)).length
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
            (abelAcc + cu * abelWeightCoeff nOdd dNum dDen (2 * k + 3)) = true
        · have hpk := abelPureKUltra_sound_aux (le_of_eq hs_len) hs_sort m (k + 1) _ _ _ _
            (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hearly
          have htail_le : (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              Md1 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd1_le_cum _)) ihxs
          have hhd_le : Md1 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd1_le_cum _
          have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hhd_le
          dsimp only at hpk ⊢; omega
        · simp only [hearly, Bool.false_eq_true, ↓reduceIte] at hret
          set ju := (s.filter (· ≤ 2 * k + 3)).length
          have hL_eq : (if ju == lastJu then lastL else r6EigL ju p T) = r6EigL ju p T := by
            by_cases hje : (ju == lastJu) = true
            · have heq : ju = lastJu := by simpa using hje
              simp only [hje, ↓reduceIte]
              rcases hlast with h0 | hL
              · omega
              · rw [hL, heq]
            · simp [hje]
          have hLs_get : Ls.getD ju 0 = r6EigL ju p T := by
            dsimp only [Ls]
            have hlt : ju < r + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
            change (if (ju == 0) = true then 0 else r6EigL ju p T) = r6EigL ju p T
            have hne : (ju == 0) = false := beq_false_of_ne hju_nz
            simp [hne]
          rw [hL_eq] at hret
          set L := r6EigL ju p T
          set mw := if L == 0 then cu
            else if !useCone then min cu (r6CountOddAux (s.take ju) L (1000 * (2 * k + 3)) (2 * k + 3) T p false)
            else min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_le_mw : Md1 (2 * k + 3) ≤ mw := by
            dsimp only [Md1, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) ≤ _
            rw [hLs_get, hcum_eq]
            by_cases hL0 : (L == 0) = true
            · simp [hL0]
            · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
              cases useCone
              · simp only [Bool.not_false, ↓reduceIte]
                exact min_le_min le_rfl (countOddSpecCone_le_r6 (s.take ju) L (2 * k + 3) T p)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
          change (if rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) then false else _) = true at hret
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hMd_le_mw
            dsimp only at hstep ⊢; omega
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := hgen ((nOdd - 1) / 2) 0 s 0 0 0 0 0 (by simp)
    (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (Or.inl rfl) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  dsimp only
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0


private lemma dfsGoUltra_spec (step : ℕ → Bool) (rem a T sumSf prodSf : ℕ) :
    ∀ k maxW,
      dfsGoUltra step rem a T sumSf prodSf k maxW = true →
      ∀ i < k,
        (prodSf * (maxW - 2 * i) ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * (maxW - 2 * i) < a) ∨
        step (maxW - 2 * i) = true := by
  intro k; induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro maxW hgo i hi
    unfold dfsGoUltra at hgo
    by_cases hbr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · left
      have hw_le : maxW - 2 * i ≤ maxW := Nat.sub_le _ _
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbr
      rcases hbr with h1 | h2
      · left; exact le_trans (Nat.mul_le_mul_left prodSf (Nat.pow_le_pow_left hw_le _)) h1
      · right; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_le) sumSf) h2
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hgo
      by_cases hst : step maxW = true
      · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        cases i with
        | zero => right; simpa using hst
        | succ i' =>
          have hsub : maxW - 2 * (i' + 1) = (maxW - 2) - 2 * i' := by omega
          rw [hsub]
          exact ih (maxW - 2) hgo i' (by omega)
      · have hstf : step maxW = false := Bool.eq_false_iff.mpr hst
        simp [hstf] at hgo


/-- Per-profile certificate for `SpecConeV3`: disjoint Branch A (`𝔽₂`-coset dedup) OR Branch B (`[3,3,3]`-hybrid). -/
inductive ProfileCertV3 where
  | branchA (wCerts : List (ℕ × ℕ × V3Cert))
  | branchB333 (wCerts : List (ℕ × ℕ × V3Cert))

/-- Table mapping surviving profiles `s` to their `SpecConeV3` branch certificate. -/
abbrev ProfileV3CertsExt := List (List ℕ × ProfileCertV3)

def lookupV3CertsExt : ProfileV3CertsExt → List ℕ → Option ProfileCertV3
  | [], _ => none
  | (s0, pc) :: rest, s => if s0 == s then some pc else lookupV3CertsExt rest s

/-- Verify every `(w, cap, cert)` entry in `wCerts` via Branch A `checkV3F2Cert`. -/
def checkWCertsF2 (s : List ℕ) (T p : ℕ) (wCerts : List (ℕ × ℕ × V3Cert)) : Bool :=
  wCerts.all fun (w, cap, cert) =>
    let jw := (s.filter (· ≤ w)).length
    let L := r6EigL jw p T
    decide (0 < L) && checkV3F2Cert (s.take jw) L w T p cap cert

/-- Pure-`ℕ` Branch B (`[3, 3, 3]`-hybrid) Abel check on `O \ O₃` via raw `V3 - 6`. -/
def checkAbelB333 (s : List ℕ) (a T dNum dDen p : ℕ) (wCerts : List (ℕ × ℕ × V3Cert)) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let r := s.length
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let ws := (List.range ((nOdd - 1) / 2)).map (fun i => 2 * i + 3)
  let allLPos := ws.all fun w =>
    let jw := (s.filter (· ≤ w)).length
    decide (jw ≤ 3) || decide (0 < Ls.getD jw 0)
  if !allLPos then false
  else
    let MdB : ℕ → ℕ := fun w =>
      let jw := (s.filter (· ≤ w)).length
      if jw ≤ 3 then 0
      else
        let L := Ls.getD jw 0
        let tot := match lookupV3Cap wCerts w with
          | some cap => cap
          | none => countOddSpecCone (s.take jw) L w T p
        tot - 6
    decide (8 * r6AbelSum nOdd dNum dDen MdB + 14 * dDen * 2 ^ nOdd ≤ 3 * dNum * 2 ^ nOdd)

/-- Sequence-level ultra verifier for `SpecConeV3`: delegates to `checkSeqProfileSCConeUltra`,
falling back to `.branchA` (`𝔽₂`-dedup) OR `.branchB333` (`[3,3,3]`-hybrid) for surviving profiles. -/
def checkSeqProfileSCConeV3Ultra (a T dNum dDen rhs p : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (certs : ProfileV3CertsExt) (s : List ℕ) : Bool :=
  if checkSeqProfileSCConeUltra a T dNum dDen rhs p pre s then true
  else if 4 * T < p then false
  else
    match lookupV3CertsExt certs s with
    | none => false
    | some (.branchA wCerts) =>
      checkWCertsF2 s T p wCerts &&
      abelLazyV2Ultra s T p rhs wCerts pre s 0 0 0 0 0
    | some (.branchB333 wCerts) =>
      decide (4 ≤ s.length) && decide (s.take 3 = [3, 3, 3]) &&
      checkWCerts s T p wCerts &&
      checkAbelB333 s a T dNum dDen p wCerts

def checkProfileSCConeV3AuxUltra (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (certs : ProfileV3CertsExt) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV3Ultra a T dNum dDen rhs prodSf pre certs acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && abelPureKUltra rhs pre (List.replicate (rem + 1) 3 ++ acc) 0 0 0 then true
    else
      dfsGoUltra
        (fun w => checkProfileSCConeV3AuxUltra r a T dNum dDen rhs pre certs rem w (sumSf + w) (prodSf * w) (w :: acc))
        rem a T sumSf prodSf ((maxW - 1) / 2) maxW

/-- Ultra-fast kernel-verified `SpecConeV3` profile verifier for `(r, a, T, dNum, dDen, certs)`. -/
def checkProfileSCConeV3Ultra (r a T dNum dDen : ℕ) (certs : ProfileV3CertsExt) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecompUltra r a nOdd dNum dDen
  checkProfileSCConeV3AuxUltra r a T dNum dDen rhs pre certs r nOdd 0 1 []

/-- Specification-level sequence verifier for `SpecConeV3`. -/
def checkSeqProfileSCConeV3 (a T dNum dDen : ℕ) (certs : ProfileV3CertsExt) (s : List ℕ) : Bool :=
  if checkSeqProfileSCCone a T dNum dDen s then true
  else
    let p := s.foldl (· * ·) 1
    if p ≤ T || 4 * T < p then false
    else
      match lookupV3CertsExt certs s with
      | none => false
      | some (.branchA wCerts) =>
        if !checkWCertsF2 s T p wCerts then false
        else
          let nOdd := if a % 2 == 1 then a else a - 1
          let r := s.length
          let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
          let MdV3A : ℕ → ℕ := fun w =>
            let jw := (s.filter (· ≤ w)).length
            let cu := cumKBound a s w
            if jw == 0 then 0
            else
              let L := Ls.getD jw 0
              if L == 0 then cu
              else
                match lookupV3Cap wCerts w with
                | some cap => min cu cap
                | none => min cu (countOddSpecCone (s.take jw) L w T p)
          decide (r6AbelSum nOdd dNum dDen MdV3A ≤ dNum * 2 ^ nOdd)
      | some (.branchB333 wCerts) =>
        decide (4 ≤ s.length) && decide (s.take 3 = [3, 3, 3]) &&
        checkWCerts s T p wCerts &&
        checkAbelB333 s a T dNum dDen p wCerts

def checkProfileSCConeV3Aux (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3CertsExt) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV3 a T dNum dDen certs acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let ws := (List.range ((maxW - 1) / 2)).map (fun i => maxW - 2 * i)
      ws.all fun w =>
        checkProfileSCConeV3Aux r a T dNum dDen nOdd certs rem w (sumSf + w) (prodSf * w) (w :: acc)

def checkProfileSCConeV3 (r a T dNum dDen : ℕ) (certs : ProfileV3CertsExt) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  checkProfileSCConeV3Aux r a T dNum dDen nOdd certs r nOdd 0 1 []

/-! ### Ultra-to-Spec Equivalence (`checkProfileSCConeV3_of_ultra`) -/

private lemma checkProfileSCConeV3Aux_true_of_pureK_le (r a T dNum dDen nOdd : ℕ)
    (certs : ProfileV3CertsExt) (hnOdd : nOdd = if a % 2 == 1 then a else a - 1) :
    ∀ rem maxW sumSf prodSf acc,
      r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ acc)) ≤ dNum * 2 ^ nOdd →
      checkProfileSCConeV3Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc hle
    unfold checkProfileSCConeV3Aux
    by_cases h1 : (sumSf < a || prodSf ≤ T) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        unfold checkSeqProfileSCConeV3
        have hsc : checkSeqProfileSCCone a T dNum dDen acc = true := by
          unfold checkSeqProfileSCCone
          by_cases hp : acc.foldl (· * ·) 1 ≤ T
          · simp [hp]
          · simp only [hp, ↓reduceIte, ← hnOdd]; simp at hle; simp [hle]
        simp [hsc]
  | succ rem ih =>
    intro maxW sumSf prodSf acc hle
    unfold checkProfileSCConeV3Aux
    by_cases h1 : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
      have hw3 : 3 ≤ maxW - 2 * i := by omega
      have hmono : r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ ((maxW - 2 * i) :: acc))) ≤
          r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate (rem + 1) 3 ++ acc)) :=
        r6AbelSum_mono_sc fun u => cumKBound_mono_filter_sc a (fun v => filter_append_replicate_three_sc (rem := rem) (maxW - 2 * i) hw3 acc v) u
      exact ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc)
        (le_trans hmono hle)

private lemma checkProfileSCConeV3Aux_true_of_pruned {r a T dNum dDen nOdd rem w sumSf prodSf : ℕ}
    {certs : ProfileV3CertsExt} {acc : List ℕ}
    (h : prodSf * w * w ^ rem ≤ T ∨ sumSf + w + rem * w < a) :
    checkProfileSCConeV3Aux r a T dNum dDen nOdd certs rem w (sumSf + w) (prodSf * w) (w :: acc) = true := by
  cases rem with
  | zero =>
    unfold checkProfileSCConeV3Aux
    rcases h with h1 | h2
    · have : prodSf * w ≤ T := by simpa using h1
      simp [this]
    · have : sumSf + w < a := by simpa using h2
      simp [this]
  | succ rem' =>
    unfold checkProfileSCConeV3Aux
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma abelLazyV2Ultra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ}
    {wCerts : List (ℕ × ℕ × V3Cert)}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyV2Ultra s T p rhs wCerts (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else
          match lookupV3Cap wCerts w with
          | some cap => min cu cap
          | none => min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let MdV2 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else
        match lookupV3Cap wCerts w with
        | some cap => min cu cap
        | none => min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd_le_cum : ∀ w, MdV2 w ≤ cumKBound a s w := fun w => by
    dsimp only [MdV2]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · cases lookupV3Cap wCerts w <;> exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyV2Ultra s T p rhs wCerts ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        MdV2 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyV2Ultra, decide_eq_true_eq] at hret
      simpa using hret
    | succ m ih =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm hsRem hjuPrev hsup hlast hret
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
          (2 * k + 3,
            (List.range (r + 1)).map (fun j =>
              if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                  (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
            (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP] at hret; unfold abelLazyV2Ultra at hret
      rw [hdropR, List.map_cons, List.sum_cons]
      have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
      obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
      rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
      rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
      have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
        rw [hpeel1, zero_add, hjuPrev, hsRem]
        exact filter_step_le_length s (by omega)
      have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
        rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
      have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
        le_trans (List.length_filter_le _ _) (le_of_eq hs_len)
      have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      dsimp only at hret
      rw [hpeel_eq] at hret
      dsimp only at hret
      rw [hju_eq, hsNext_eq] at hret
      by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
      · simp only [hj0, ↓reduceIte] at hret
        have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
        have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju0]
        have hMd0 : MdV2 (2 * k + 3) = 0 := by dsimp only [MdV2]; simp [hju0]
        have hstep := ih (k + 1) _ 0 supAcc abelAcc lastJu lastL (by omega)
          (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hlast hret
        dsimp only; rw [hMd0, zero_mul, zero_add]; exact hstep
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
        have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
        have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
        simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
        rw [hcap] at hret
        have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
            supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju_nz]
        have hcum_eq : cumKBound a s (2 * k + 3) =
            min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
          rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
        set cu := min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
        by_cases hearly : abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1))
            (s.filter (fun x => !(decide (x ≤ 2 * k + 3)))) (s.filter (· ≤ 2 * k + 3)).length
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
            (abelAcc + cu * abelWeightCoeff nOdd dNum dDen (2 * k + 3)) = true
        · have hpk := abelPureKUltra_sound_aux (le_of_eq hs_len) hs_sort m (k + 1) _ _ _ _
            (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hearly
          have htail_le : (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              MdV2 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd_le_cum _)) ihxs
          have hhd_le : MdV2 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd_le_cum _
          have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hhd_le
          dsimp only at hpk ⊢; omega
        · simp only [hearly, Bool.false_eq_true, ↓reduceIte] at hret
          set ju := (s.filter (· ≤ 2 * k + 3)).length
          have hL_eq : (if ju == lastJu then lastL else r6EigL ju p T) = r6EigL ju p T := by
            by_cases hje : (ju == lastJu) = true
            · have heq : ju = lastJu := by simpa using hje
              simp only [hje, ↓reduceIte]
              rcases hlast with h0 | hL
              · omega
              · rw [hL, heq]
            · simp [hje]
          have hLs_get : Ls.getD ju 0 = r6EigL ju p T := by
            dsimp only [Ls]
            have hlt : ju < r + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
            change (if (ju == 0) = true then 0 else r6EigL ju p T) = r6EigL ju p T
            have hne : (ju == 0) = false := beq_false_of_ne hju_nz
            simp [hne]
          rw [hL_eq] at hret
          set L := r6EigL ju p T
          set mw := if L == 0 then cu
            else
              match lookupV3Cap wCerts (2 * k + 3) with
              | some cap => min cu cap
              | none => min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_eq_mw : MdV2 (2 * k + 3) = mw := by
            dsimp only [MdV2, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else match lookupV3Cap wCerts (2 * k + 3) with
                | some cap => min (cumKBound a s (2 * k + 3)) cap
                | none => min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) = _
            rw [hLs_get, hcum_eq]
          change (if rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) then false else _) = true at hret
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            dsimp only at hstep ⊢
            change abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) + _ ≤ rhs at hstep
            rw [hMd_eq_mw]; omega
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := hgen ((nOdd - 1) / 2) 0 s 0 0 0 0 0 (by simp)
    (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (Or.inl rfl) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  dsimp only
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma checkSeqProfileSCCone_of_ultra {r a T dNum dDen nOdd prodSf : ℕ} {acc : List ℕ}
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1)
    (hacc_len : acc.length = r) (hprod : prodSf = acc.prod)
    (hsort : acc.Pairwise (· ≤ ·)) (h3 : ∀ x ∈ acc, 3 ≤ x)
    (hu : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf (mkOddPrecompUltra r a nOdd dNum dDen) acc = true) :
    checkSeqProfileSCCone a T dNum dDen acc = true := by
  unfold checkSeqProfileSCConeUltra at hu; unfold checkSeqProfileSCCone
  have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
  dsimp only at hu ⊢; rw [hfp, ← hnOdd]
  by_cases h1 : prodSf ≤ T
  · simp [h1]
  · simp only [h1, ↓reduceIte] at hu ⊢
    by_cases hpk : abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 = true
    · have hpk' := abelPureKUltra_sound (le_of_eq hacc_len) hsort h3 hpk
      simp [hpk']
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases h2 : r6AbelSum nOdd dNum dDen (cumKBound a acc) ≤ dNum * 2 ^ nOdd
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3' : 4 * T < prodSf
        · simpa [h3'] using hu
        · simp only [h3', ↓reduceIte] at hu ⊢
          by_cases hl0 : abelLazyUltra acc T prodSf (dNum * 2 ^ nOdd) false
              (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 0 0 = true
          · have hl0' := abelLazyUltra_sound hacc_len hsort h3 hl0
            rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hl0'
          · simp only [hl0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hu
            rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
            rcases hu with hl1 | hrr
            · exact Or.inl (abelLazyUltra_sound hacc_len hsort h3 hl1)
            · exact Or.inr hrr


theorem checkProfileSCConeV3_of_ultra {r a T dNum dDen : ℕ} {certs : ProfileV3CertsExt}
    (h : checkProfileSCConeV3Ultra r a T dNum dDen certs = true) :
    checkProfileSCConeV3 r a T dNum dDen certs = true := by
  unfold checkProfileSCConeV3Ultra at h; unfold checkProfileSCConeV3
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      rem + acc.length = r →
      prodSf = acc.prod →
      acc.Pairwise (· ≤ ·) →
      (∀ x ∈ acc, maxW ≤ x) →
      (∀ x ∈ acc, 3 ≤ x) →
      checkProfileSCConeV3AuxUltra r a T dNum dDen (dNum * 2 ^ nOdd)
        (mkOddPrecompUltra r a nOdd dNum dDen) certs rem maxW sumSf prodSf acc = true →
      checkProfileSCConeV3Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true := by
    intro rem; induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hlen hprod hsort _ h3 hu
      unfold checkProfileSCConeV3AuxUltra at hu; unfold checkProfileSCConeV3Aux
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          unfold checkSeqProfileSCConeV3Ultra at hu; unfold checkSeqProfileSCConeV3
          have hacc_len : acc.length = r := by omega
          by_cases hsc : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf
              (mkOddPrecompUltra r a nOdd dNum dDen) acc = true
          · have hsc' := checkSeqProfileSCCone_of_ultra rfl hacc_len hprod hsort h3 hsc
            simp [hsc']
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hu
            by_cases hsc2 : checkSeqProfileSCCone a T dNum dDen acc = true
            · simp [hsc2]
            · simp only [hsc2, Bool.false_eq_true, ↓reduceIte]
              have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
              rw [hfp]
              have hnot_pT : ¬ prodSf ≤ T := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
              by_cases h4T : 4 * T < prodSf
              · simp [h4T] at hu
              · have hcondF : (decide (prodSf ≤ T) || decide (4 * T < prodSf)) = false := by
                  simp [hnot_pT, h4T]
                simp only [h4T, ↓reduceIte] at hu
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
                cases hlu : lookupV3CertsExt certs acc with
                | none => rw [hlu] at hu; simp at hu
                | some pc =>
                  rw [hlu] at hu
                  cases pc with
                  | branchA wCerts =>
                    simp only [Bool.and_eq_true] at hu
                    obtain ⟨hwc, hab⟩ := hu
                    simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                    have hab' := abelLazyV2Ultra_sound hacc_len hsort h3 hab
                    simpa only [nOdd, hacc_len] using hab'
                  | branchB333 wCerts =>
                    exact hu
    | succ rem ih =>
      intro maxW sumSf prodSf acc hlen hprod hsort hmax h3 hu
      unfold checkProfileSCConeV3AuxUltra at hu; unfold checkProfileSCConeV3Aux
      by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
      · simp [hpr]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hpk : (decide (rem + 1 ≤ 2) &&
            abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen)
              (List.replicate (rem + 1) 3 ++ acc) 0 0 0) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hpk
          have hrep_len : (List.replicate (rem + 1) 3 ++ acc).length ≤ r := by simp; omega
          have hrep_sort : (List.replicate (rem + 1) 3 ++ acc).Pairwise (· ≤ ·) := by
            rw [List.pairwise_append]
            refine ⟨by simp [List.pairwise_replicate], hsort, fun x hx y hy => ?_⟩
            have hx3 : x = 3 := (List.mem_replicate.mp hx).2
            rw [hx3]; exact h3 y hy
          have hrep_3 : ∀ x ∈ List.replicate (rem + 1) 3 ++ acc, 3 ≤ x := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · rw [(List.mem_replicate.mp h1).2]
            · exact h3 x h2
          have hpk' := abelPureKUltra_sound hrep_len hrep_sort hrep_3 hpk.2
          have hres := checkProfileSCConeV3Aux_true_of_pureK_le r a T dNum dDen nOdd certs rfl (rem + 1) maxW sumSf prodSf acc hpk'
          unfold checkProfileSCConeV3Aux at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
          rw [List.all_eq_true]
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
          rcases dfsGoUltra_spec _ rem a T sumSf prodSf ((maxW - 1) / 2) maxW hu i hi_lt with hpr_i | hstep_i
          · refine checkProfileSCConeV3Aux_true_of_pruned (w := maxW - 2 * i) ?_
            rcases hpr_i with h1 | h2
            · left; rwa [pow_succ', ← mul_assoc] at h1
            · right; rw [add_mul, one_mul, ← add_assoc] at h2; omega
          · set w0 := maxW - 2 * i
            have hw3 : 3 ≤ w0 := by omega
            have hw_le_max : w0 ≤ maxW := Nat.sub_le _ _
            refine ih w0 (sumSf + w0) (prodSf * w0) (w0 :: acc) (by simp; omega)
              (by rw [List.prod_cons, hprod, mul_comm])
              (List.pairwise_cons.mpr ⟨fun y hy => le_trans hw_le_max (hmax y hy), hsort⟩)
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans hw_le_max (hmax y hy'))
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hw3; exact h3 y hy')
              hstep_i
  exact haux r nOdd 0 1 [] (by simp) (by simp) List.Pairwise.nil (fun _ hx => by simp at hx) (fun _ hx => by simp at hx) h

private lemma checkProfileSCConeV3Aux_spec (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3CertsExt) :
    ∀ rem maxW sumSf prodSf acc,
      Odd maxW →
      checkProfileSCConeV3Aux r a T dNum dDen nOdd certs rem maxW sumSf prodSf acc = true →
      ∀ pref : List ℕ,
        pref.length = rem →
        (∀ w ∈ pref, Odd w ∧ 3 ≤ w ∧ w ≤ maxW) →
        pref.Pairwise (· ≤ ·) →
        (pref ++ acc).length = r →
        sumSf = acc.sum →
        prodSf = acc.prod →
        a ≤ (pref ++ acc).sum →
        T < (pref ++ acc).prod →
        ¬ (a % 2 == 1 && 2 ≤ r && (pref ++ acc).getD (r - 2) 0 == a) →
        checkSeqProfileSCConeV3 a T dNum dDen certs (pref ++ acc) = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pref hlen _ _ _ hsum hprod ha_sum hT_prod hnot2
    have hp_nil : pref = [] := List.eq_nil_of_length_eq_zero hlen
    subst hp_nil; simp only [List.nil_append] at ha_sum hT_prod hnot2 ⊢
    unfold checkProfileSCConeV3Aux at hchk
    have h1 : (sumSf < a || prodSf ≤ T) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = false := Bool.eq_false_iff.mpr hnot2
    rw [h2] at hchk; simpa using hchk
  | succ rem ih =>
    intro maxW sumSf prodSf acc hmax_odd hchk pref hlen hmem hpw htot hsum hprod ha_sum hT_prod hnot2
    unfold checkProfileSCConeV3Aux at hchk
    have hpref_sum : pref.sum ≤ (rem + 1) * maxW := by
      have := list_sum_le_mul_sc pref maxW (fun w hw => (hmem w hw).2.2); rw [hlen] at this; exact this
    have hpref_prod : pref.prod ≤ maxW ^ (rem + 1) := by
      have := list_prod_le_pow_sc pref maxW (fun w hw => (hmem w hw).2.2); rw [hlen] at this; exact this
    have hnot_pr : ¬ (prodSf * maxW ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * maxW < a) := by
      rw [List.sum_append] at ha_sum
      rw [List.prod_append] at hT_prod
      rintro (hp | hs)
      · have : (pref ++ acc).prod ≤ prodSf * maxW ^ (rem + 1) := by
          rw [List.prod_append, hprod, mul_comm]; exact Nat.mul_le_mul_left _ hpref_prod
        rw [List.prod_append] at this; omega
      · omega
    have h1 : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨fun h => hnot_pr (Or.inl h), fun h => hnot_pr (Or.inr h)⟩
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    have hne : pref ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rcases List.eq_nil_or_concat pref with rfl | ⟨p', w, rfl⟩
    · exact absurd rfl hne
    rw [List.concat_eq_append] at hlen hmem hpw htot ha_sum hT_prod hnot2 ⊢
    have hw_mem : w ∈ p' ++ [w] := by simp
    obtain ⟨hw_odd, hw3, hw_le⟩ := hmem w hw_mem
    have hw_in_ws : w ∈ (List.range ((maxW - 1) / 2)).map (fun i => maxW - 2 * i) := by
      obtain ⟨k1, hk1⟩ := hmax_odd; obtain ⟨k2, hk2⟩ := hw_odd
      refine List.mem_map.mpr ⟨k1 - k2, List.mem_range.mpr (by omega), by omega⟩
    have hchk_w := hchk w hw_in_ws
    have hp'_pw : p'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw).1
    have hp'_le_w : ∀ x ∈ p', x ≤ w := fun x hx => (List.pairwise_append.mp hpw).2.2 x hx w (by simp)
    have hres := ih w (sumSf + w) (prodSf * w) (w :: acc) hw_odd hchk_w p'
      (by simp at hlen; omega)
      (fun x hx => ⟨(hmem x (by simp [hx])).1, (hmem x (by simp [hx])).2.1, hp'_le_w x hx⟩)
      hp'_pw (by simpa [List.append_assoc] using htot)
      (by simp [hsum, add_comm]) (by simp [hprod, mul_comm])
      (by simpa [List.append_assoc] using ha_sum) (by simpa [List.append_assoc] using hT_prod)
      (by simpa [List.append_assoc] using hnot2)
    simpa [List.append_assoc] using hres

private lemma lookupV3Cap_mem {wCerts : List (ℕ × ℕ × V3Cert)} {w cap : ℕ}
    (h : lookupV3Cap wCerts w = some cap) :
    ∃ cert : V3Cert, (w, cap, cert) ∈ wCerts := by
  induction wCerts with
  | nil => simp [lookupV3Cap] at h
  | cons entry rest ih =>
    rcases entry with ⟨w0, cap0, cert0⟩
    unfold lookupV3Cap at h
    by_cases heq : (w0 == w) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hw : w0 = w := beq_iff_eq.mp heq
      subst hw; subst h; exact ⟨cert0, List.mem_cons_self⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨cert, hmem⟩ := ih h
      exact ⟨cert, List.mem_cons_of_mem _ hmem⟩

private lemma normGram_posDef_det_quad {jw a : ℕ}
    (hjf : Fin jw → Fin a → ℤ) (s' : Fin jw → ℕ)
    (hs'_pos : ∀ k : Fin jw, 0 < s' k)
    (hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ))
    (hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k))) :
    let e : Fin jw → Fin a → ℝ := fun k t => vecR (hjf k) t / Real.sqrt (s' k : ℝ)
    let M : Matrix (Fin jw) (Fin jw) ℝ := gramMat e
    M.PosDef ∧
    (∀ i : Fin jw, M i i = 1) ∧
    M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) ∧
    (∀ c : Fin jw → ℤ,
      ∑ i : Fin jw, ∑ k : Fin jw,
        (Real.sqrt (s' i : ℝ) * (c i : ℝ)) * M i k * (Real.sqrt (s' k : ℝ) * (c k : ℝ)) =
      normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k))) := by
  intro e M
  have hsqrt_pos : ∀ k : Fin jw, 0 < Real.sqrt (s' k : ℝ) := fun k =>
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hs'_pos k))
  have hsqrt_ne : ∀ k : Fin jw, Real.sqrt (s' k : ℝ) ≠ 0 := fun k => ne_of_gt (hsqrt_pos k)
  have hM_symm : M.IsHermitian := by
    ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, M, gramMat, Matrix.of_apply, dotVec]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hM_quad : ∀ y : Fin jw → ℝ,
      ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k = normSq (∑ i : Fin jw, y i • e i) := fun y => by
    unfold normSq dotVec
    have hL : ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k =
        ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := by
      calc ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k
          = ∑ i : Fin jw, ∑ k : Fin jw, ∑ t : Fin a, (y i * e i t) * (y k * e k t) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [M, gramMat, Matrix.of_apply, dotVec, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ i : Fin jw, ∑ t : Fin a, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun y hy => ?_⟩
    have hdp : star y ⬝ᵥ M.mulVec y = ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdp, hM_quad y]
    have hcomb_ne : (∑ i : Fin jw, y i • e i) ≠ 0 := by
      intro h0
      have hcomb2 : ∑ i : Fin jw, (y i / Real.sqrt (s' i : ℝ)) • vecR (hjf i) = 0 := by
        rw [← h0]; funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hall0 := Fintype.linearIndependent_iff.mp hjf_liR (fun i => y i / Real.sqrt (s' i : ℝ)) hcomb2
      apply hy; funext i
      have hi0 := hall0 i
      exact (div_eq_zero_iff.mp hi0).resolve_right (hsqrt_ne i)
    have hex : ∃ t : Fin a, (∑ i : Fin jw, y i • e i) t ≠ 0 := by
      by_contra hall; push Not at hall; exact hcomb_ne (funext hall)
    obtain ⟨t0, ht0⟩ := hex
    unfold normSq dotVec
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ (∑ i : Fin jw, y i • e i) t * (∑ i : Fin jw, y i • e i) t :=
      fun _ _ => mul_self_nonneg _
    have hpos0 : 0 < (∑ i : Fin jw, y i • e i) t0 * (∑ i : Fin jw, y i • e i) t0 :=
      mul_self_pos.mpr ht0
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn (Finset.mem_univ t0))
  have hM_diag : ∀ i : Fin jw, M i i = 1 := fun i => by
    have h1 : M i i = normSq (vecR (hjf i)) / (s' i : ℝ) := by
      simp only [M, gramMat, Matrix.of_apply, dotVec, e, normSq]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp [hsqrt_ne i]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_right₀ _ (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
    rw [h1, hnorm_hjf i, div_self (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
  have hM_det : M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
    let D : Matrix (Fin jw) (Fin jw) ℝ := Matrix.diagonal fun k => (Real.sqrt (s' k : ℝ))⁻¹
    have hfact : M = D * gramMat (fun k => vecR (hjf k)) * D := by
      ext i k
      simp only [M, D, gramMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dotVec, e,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_sq : (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) =
        (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (gramMat (fun k => vecR (hjf k))).det *
            (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)
        = (gramMat (fun k => vecR (hjf k))).det *
            ((∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)) := by ring
      _ = (gramMat (fun k => vecR (hjf k))).det * (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by rw [hprod_sq]
      _ = _ := by rw [div_eq_mul_inv]
  refine ⟨hM_pd, hM_diag, hM_det, fun c => ?_⟩
  rw [hM_quad]
  congr 1; funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hsqrt_ne k]


private lemma card_sdiff_filter_le {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] (hBA : B ⊆ A) {k : ℕ} (hk : k ≤ (B.filter P).card) :
    ((A \ B).filter P).card ≤ (A.filter P).card - k := by
  have hfilt : (A \ B).filter P = (A.filter P) \ (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hsub : B.filter P ⊆ A.filter P := Finset.filter_subset_filter P hBA
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hfilt] at hadd
  omega

/-- **Complete Soundness of `checkProfileSCConeV3` (`rankR_profile_det_le_of_checkConeV3`):**
Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup Branch A + disjoint `[3,3,3]`-hybrid Branch B) upgrade! -/
theorem rankR_profile_det_le_of_checkConeV3 {a r T dNum dDen : ℕ} {certs : ProfileV3CertsExt}
    (hr1 : 1 ≤ r) (hra : r + 1 ≤ a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hchk : checkProfileSCConeV3 r a T dNum dDen certs = true)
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
      have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj hx_ter (by omega)
      rw [h0] at hx_odd; simp [l1Weight] at hx_odd
    have hle_a : l1Weight x ≤ a := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hx_ter).1)]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hle_nOdd : l1Weight x ≤ nOdd := by
      dsimp only [nOdd]
      by_cases ha : a % 2 = 1
      · simp [ha]; exact hle_a
      · have hne : l1Weight x ≠ a := by intro heq; obtain ⟨m, hm⟩ := hx_odd; omega
        simp [ha]; omega
    exact ⟨hx_odd, hge3, hle_nOdd⟩
  have h3a : 3 ≤ a := by
    have h0 := hO_wt (h ⟨0, hr1⟩) (hh_O ⟨0, hr1⟩)
    dsimp only [nOdd] at h0; split_ifs at h0 <;> omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]; by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hnOdd_ge3 : 3 ≤ nOdd := by dsimp only [nOdd]; by_cases ha : a % 2 = 1 <;> simp [ha] <;> omega
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hh_liR : LinearIndependent ℝ (fun k => vecR (h k)) := linearIndependent_real_of_rat hh_li
  have hhad_h : (gramMat (fun k => vecR (h k))).det ≤ (p : ℝ) := by
    have h1 := gramMat_det_le_prod_normSq (fun k => vecR (h k))
    have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
    simp only [hnorm] at h1; simpa [p] using h1
  by_cases hpT : p ≤ T
  · refine ⟨h, hh_liR, hh_orth, rfl, le_trans hhad_h ?_⟩; exact_mod_cast hpT
  have hT_lt_p : T < p := by omega
  obtain ⟨b, d, hd1, hb_liQ, hb_orth, _, hb_spanR, _, hdet_eq, hprim⟩ :=
    exists_saturated_basis_with_index (by omega : r ≤ a) hh_li hh_orth
  have hb_liR : LinearIndependent ℝ (fun k => vecR (b k)) := linearIndependent_real_of_rat hb_liQ
  by_cases hdet_b : (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ)
  · exact ⟨b, hb_liR, hb_orth, hb_spanR, hdet_b⟩
  by_cases hex_full : ∃ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) ∧ LinearIndependent ℝ (fun k => vecR (g k)) ∧
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (g k))).det ≤ (T : ℝ)
  · obtain ⟨g, hg_rels, hg_liR, hg_spanR, hg_det⟩ := hex_full
    exact ⟨g, hg_liR, fun k => (mem_ternaryRels.mp (hg_rels k)).2, hg_spanR, hg_det⟩
  have hno_det_full : ∀ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) → LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) →
      (T : ℝ) < (gramMat (fun k => vecR (g k))).det := fun g hg1 hg2 hg3 => by
    by_contra hle; exact hex_full ⟨g, hg1, hg2, hg3, not_lt.mp hle⟩
  exfalso
  have hdet_b_gt : (T : ℝ) < (gramMat (fun k => vecR (b k))).det := lt_of_not_ge hdet_b
  have ha_le_sum : a ≤ s.sum := by
    have hcov : (Finset.univ : Finset (Fin a)) ⊆ Finset.univ.biUnion (fun k : Fin r => supp (h k)) := by
      intro i _; obtain ⟨k, hk⟩ := hh_full i
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hcard : a ≤ ∑ k : Fin r, (supp (h k)).card := by
      calc a = (Finset.univ : Finset (Fin a)).card := by simp
        _ ≤ (Finset.univ.biUnion (fun k : Fin r => supp (h k))).card := Finset.card_le_card hcov
        _ ≤ ∑ k : Fin r, (supp (h k)).card := Finset.card_biUnion_le
    have hsupp_eq : ∀ k : Fin r, (supp (h k)).card = sFn k := fun k =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1)
    simp only [hsupp_eq] at hcard; dsimp only [s]; simpa [List.sum_ofFn] using hcard
  have hno_two_full : ¬ (a % 2 == 1 && 2 ≤ r && s.getD (r - 2) 0 == a) := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
    obtain ⟨⟨_, hr2⟩, hs_r2⟩ := hbad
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
      change sFn ⟨r - 2, hr2_lt⟩ ≤ sFn ⟨r - 1, hr1_lt⟩ at hge; omega
    have hfull_supp : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels v → l1Weight z = a → suppVec z = fun _ => (1 : ZMod 2) := by
      intro z hz hwa
      have hcard : (supp z).card = a := by
        rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1)]; exact hwa
      have hsub : supp z = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
      funext i
      have hne : z i ≠ 0 := (Finset.mem_filter.mp (hsub ▸ Finset.mem_univ i : i ∈ supp z)).2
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
      intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      let diff : Fin r → ℚ := fun k => (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) - if k.1 = r - 1 then 1 else 0
      have hcomb : ∑ k : Fin r, diff k • vecQ (h k) = 0 := by
        have hL : ∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          have hL_eq : vecQ (h ⟨r - 1, hr1_lt⟩) = ∑ k : Fin (r - 1), c k • vecQ (h ⟨k.1, by omega⟩) := by
            funext t; simpa [vecQ, Finset.sum_apply] using (congrFun hc t).symm
          rw [hL_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < r - 1)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < r - 1),
              (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (r - 1)))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        have hR : ∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · simp
          · intro k _ hne; have hne' : k.1 ≠ r - 1 := fun heq => hne (Fin.ext heq); simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsub : ∑ k : Fin r, diff k • vecQ (h k) =
            (∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k)) -
            (∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [diff]; rw [sub_smul]
        rw [hsub, hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb ⟨r - 1, hr1_lt⟩
      simp [diff] at hd0
    obtain ⟨x, hx_rel, hx_odd, hx_wt, hx_nmem⟩ := RankFourBounds.greedy_no_two_full_odd_rows hv_pos hv_inj Ssub
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).2 hsupp_eq hz1_mem hz2_nmem
    have hgre := hh_greedy ⟨r - 1, hr1_lt⟩ x (Finset.mem_filter.mpr ⟨hx_rel, hx_odd⟩) hx_nmem
    change sFn ⟨r - 1, hr1_lt⟩ ≤ l1Weight x at hgre
    change l1Weight x + 3 ≤ sFn ⟨r - 2, hr2_lt⟩ at hx_wt
    omega
  have hs_pw : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj; simp only [s, List.getElem_ofFn]
    exact hh_mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hs_prod_eq : s.prod = p := by simpa [s, p] using List.prod_ofFn
  have hchk_seq : checkSeqProfileSCConeV3 a T dNum dDen certs s = true := by
    unfold checkProfileSCConeV3 at hchk
    have hspec := checkProfileSCConeV3Aux_spec r a T dNum dDen nOdd certs r nOdd 0 1 [] hnOdd_odd hchk s
      (by simp [s]) (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨k, rfl⟩ := hw; exact hO_wt (h k) (hh_O k))
      hs_pw (by simp [s]) (by simp) (by simp) (by simpa using ha_le_sum) (by simpa [hs_prod_eq] using hT_lt_p) (by simpa using hno_two_full)
    simpa using hspec
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, hK_sub, hK_uniq, hK_impl⟩ := universal_support_dedup_riesz_le hv_pos hv_inj hδ0
  have hK_uniq' : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := fun x hx y hy hsp => by
    rcases hK_uniq x hx y hy hsp with rfl | hne
    · exact Or.inl rfl
    · right; rw [hne, neg_neg]
  have hK_gt : δ < ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; exact absurd (hK_impl (not_lt.mp hle)) (not_le.mpr hriesz)
  have hprefix_span : ∀ w (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ w →
      let jw := ((List.ofFn sFn).filter (· ≤ w)).length
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin jw => vecQ (h ⟨k.1, by
        have := (filter_le_length_iff_mono_sc sFn hh_mono w).1; omega⟩)) := by
    intro w x hxO hxw jw
    obtain ⟨hjw_le, hjw_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono w
    change jw ≤ r at hjw_le
    by_cases hjw_r : jw = r
    · have hsp := hh_span x hxO; rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp; refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩; rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · have hjw_lt : jw < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨jw, hjw_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hgt : w < sFn ⟨jw, hjw_lt⟩ := by
        by_contra hle; exact (by simp : ¬ (⟨jw, hjw_lt⟩ : Fin r).1 < jw) ((hjw_iff ⟨jw, hjw_lt⟩).mpr (by omega))
      change sFn ⟨jw, hjw_lt⟩ ≤ l1Weight x at hgre; omega
  have hcap_cum : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a s w := fun w _ _ _ =>
    card_K_le_cumKBound_sc hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq' w
  have hfold_p : s.foldl (· * ·) 1 = p := by rw [foldl_mul_eq_prod_sc, hs_prod_eq]
  have hp_not_le : ¬ p ≤ T := by omega
  have hlen_s : s.length = r := List.length_ofFn
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  have hp_posN : 0 < p := Finset.prod_pos fun k _ => by
    have := (hO_wt (h k) (hh_O k)).2.1; dsimp only [sFn]; omega
  -- Helper: integer coordinate extraction + quadratic/L/coord bounds for ANY subset `S ⊆ O.filter (l1Weight · ≤ w)` when `d = 1`!
  have h_extract_d1 : ∀ (hd1' : d = 1) (w : ℕ) (S : Finset (Fin a → ℤ)),
      (∀ x ∈ S, x ∈ O ∧ l1Weight x ≤ w) →
      let jw := (s.filter (· ≤ w)).length
      0 < jw →
      let L := Ls.getD jw 0
      0 < L →
      let hjf : Fin jw → Fin a → ℤ := fun k => h ⟨k.1, by have hle := (filter_le_length_iff_mono_sc sFn hh_mono w).1; have hk := k.2; dsimp only [jw, s] at hk; omega⟩
      let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have hle := (filter_le_length_iff_mono_sc sFn hh_mono w).1; have hk := k.2; dsimp only [jw, s] at hk; omega⟩
      ∃ Cset : Finset (Fin jw → ℤ),
        S.card = Cset.card ∧
        (∀ x ∈ S, ∃ c ∈ Cset, x = ∑ k : Fin jw, c k • hjf k) ∧
        (∀ c ∈ Cset, ∃ x ∈ S, x = ∑ k : Fin jw, c k • hjf k) ∧
        (∀ k : Fin jw, 0 < s' k) ∧
        (∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2) ∧
        (∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ)) ∧
        LinearIndependent ℝ (fun k => vecR (hjf k)) ∧
        (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) ∧
        (∀ c ∈ Cset,
          (∑ k : Fin jw, (c k).natAbs) % 2 = 1 ∧
          L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w ∧
          (∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p) ∧
          normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ)) := by
    intro hd1' w S hS_sub jw hjw_pos L hL_pos hjf s'
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
    have hdetH_gt_T : (T : ℝ) < (gramMat (fun k => vecR (h k))).det := by
      rw [hdet_eq, hd1']; simpa using hdet_b_gt
    have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
      dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      have hj0 : jw ≠ 0 := by omega
      simp [hj0]
    have hL_ok : r6EigOk jw p T L = true := by dsimp only [L]; rw [hgetL_eq]; exact r6EigL_ok (by omega) p T
    have hdet_pre : (T : ℝ) < (gramMat (fun k => vecR (hjf k))).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ) := by
      have hfisch := gramMat_det_le_prefix_mul_suffix hjw_le (fun k => vecR (h k))
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hfisch; exact lt_of_lt_of_le hdetH_gt_T hfisch
    have hprod_split : (∏ k : Fin jw, (s' k : ℝ)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) = (p : ℝ) := by
      have hpre_eq : (∏ k : Fin jw, (s' k : ℝ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ (jw ≤ k.1)), (sFn k : ℝ) := by
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hpre_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]; dsimp only [p]; push_cast; rfl
    have hs'_pos : ∀ k : Fin jw, 0 < s' k := fun k => by
      have := (hO_wt (h ⟨k.1, by omega⟩) (hh_O ⟨k.1, by omega⟩)).2.1; dsimp only [s', sFn]; omega
    have hs'_posR : ∀ k : Fin jw, (0 : ℝ) < (s' k : ℝ) := fun k => Nat.cast_pos.mpr (hs'_pos k)
    have hprod_pre_pos : (0 : ℝ) < ∏ k : Fin jw, (s' k : ℝ) := Finset.prod_pos fun k _ => hs'_posR k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_posN
    have hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hprod_pre_pos]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdet_pre) (le_of_lt hprod_pre_pos)
      calc (T : ℝ) * ∏ k : Fin jw, (s' k : ℝ) = (∏ k : Fin jw, (s' k : ℝ)) * (T : ℝ) := mul_comm _ _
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
      have hineq : L * (1000 * jw - L) ^ (jw - 1) * p ≤ T * 1000 ^ jw * (jw - 1) ^ (jw - 1) := hL_ok.2.resolve_left hj1
      have hj2 : 2 ≤ jw := by omega
      have hineqR : ((L : ℝ) * ((1000 * jw - L : ℕ) : ℝ) ^ (jw - 1)) * (p : ℝ) ≤
          (T : ℝ) * (1000 : ℝ) ^ jw * ((jw - 1 : ℕ) : ℝ) ^ (jw - 1) := by exact_mod_cast hineq
      have hsub1 : ((1000 * jw - L : ℕ) : ℝ) = 1000 * (jw : ℝ) - (L : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((jw - 1 : ℕ) : ℝ) = (jw : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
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
              (1000 * (jw : ℝ) - (L : ℝ)) / (1000 * ((jw : ℝ) - 1)) := by field_simp [ne_of_gt hj1_pos]
          rw [hdiv, div_pow, mul_pow, h1000]; ring
        rw [hrewrite, div_le_div_iff₀ hden_pos hp_pos]; linarith
      exact le_trans hle_Tp hratio
    have hcoef_ex : ∀ x ∈ S, ∃ c : Fin jw → ℤ, x = ∑ k : Fin jw, c k • hjf k := fun x hx => by
      have hxO := (hS_sub x hx).1
      obtain ⟨cr, hcr⟩ := hprim hd1' x (hh_span x hxO)
      have hsp := hprefix_span w x hxO (hS_sub x hx).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨cq, hcq⟩ := hsp
      have hcr_zero : ∀ k : Fin r, jw ≤ k.1 → cr k = 0 := fun k hk => by
        let diff : Fin r → ℚ := fun a => (cr a : ℚ) - if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0
        have hcomb : ∑ a : Fin r, diff a • vecQ (h a) = 0 := by
          have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (h a) = vecQ x := by funext i; rw [hcr]; simp [vecQ, Finset.sum_apply]
          have hR : ∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = vecQ x := by
            rw [← hcq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw),
                (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = 0 :=
              Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun b _ => ⟨⟨b.1, by have hb2 := b.2; dsimp only [jw, s] at hjw_le hb2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
          have hsub : ∑ a : Fin r, diff a • vecQ (h a) =
              (∑ a : Fin r, (cr a : ℚ) • vecQ (h a)) -
              (∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; rw [sub_smul]
          rw [hsub, hL, hR, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb k
        have hnot : ¬ k.1 < jw := by omega
        simp only [diff, hnot, ↓reduceDIte, sub_zero] at hd0; exact Int.cast_eq_zero.mp hd0
      refine ⟨fun k => cr ⟨k.1, by have hk := k.2; omega⟩, ?_⟩
      rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw), cr a • h a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hcr_zero a (by have := (Finset.mem_filter.mp ha).2; omega), zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
    let Cset : Finset (Fin jw → ℤ) := S.attach.image fun x => (hcoef_ex x.1 x.2).choose
    have hcard_eq : S.card = Cset.card := by
      have h1 : Cset.card = S.attach.card := Finset.card_image_of_injOn fun x _ y _ heq => by
        apply Subtype.ext; rw [(hcoef_ex x.1 x.2).choose_spec, (hcoef_ex y.1 y.2).choose_spec, heq]
      rw [h1, Finset.card_attach]
    have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
    have hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k)) :=
      hh_liR.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hs'_mono : ∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2 := fun k1 k2 hk =>
      hh_mono ⟨k1.1, by omega⟩ ⟨k2.1, by omega⟩ (Fin.mk_le_mk.mpr hk)
    refine ⟨Cset, hcard_eq,
      fun x hx => ⟨(hcoef_ex x hx).choose, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, (hcoef_ex x hx).choose_spec⟩,
      fun c hc => by obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨x, hx, (hcoef_ex x hx).choose_spec⟩,
      hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, ?_⟩
    intro c hc
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc
    let c := (hcoef_ex x hx).choose
    have hx_eq : x = ∑ k : Fin jw, c k • hjf k := (hcoef_ex x hx).choose_spec
    have hxO := (hS_sub x hx).1
    have hwx := (hS_sub x hx).2
    have hcomb_eq : (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) = vecR x := by funext i; rw [hx_eq]; simp [vecR, Finset.sum_apply]
    have hpar : (∑ k : Fin jw, (c k).natAbs) % 2 = 1 := by
      have hsum_mod : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = 1 := by
        have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hm : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((l1Weight x : ℕ) : ZMod 2) := by
          unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by rcases hx_ter i with h' | h' | h' <;> simp [h']
        rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hxO).2
        rw [hm']; push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hsum_eq : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) := by
        have hZ : (∑ i : Fin a, x i : ℤ) = ∑ k : Fin jw, c k * (∑ i : Fin a, hjf k i) := by
          conv_lhs => rw [hx_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hZ]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_k : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = 1 := by
          have hk_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
          have hm : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = ((l1Weight (hjf k) : ℕ) : ZMod 2) := by
            unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by
              dsimp only [hjf]; rcases hk_ter i with h' | h' | h' <;> rw [h'] <;> decide
          rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).2
          rw [hm']; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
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
    have hnorm_le : normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ) := by
      rw [hcomb_eq, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact_mod_cast hwx
    have hquad : L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w := by
      have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ jw)
        (fun k => vecR (hjf k)) (fun k => (s' k : ℝ)) hs'_posR hnorm_hjf hℓ_pos hℓ_le1 hη (fun k => (c k : ℝ))
      have hsq_eq : ∑ k : Fin jw, (s' k : ℝ) * (c k : ℝ) ^ 2 = ((∑ k : Fin jw, s' k * (c k).natAbs ^ 2 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
        have hsq : ((c k).natAbs : ℝ) ^ 2 = (c k : ℝ) ^ 2 := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact hsq.symm
      rw [hsq_eq] at hwq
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
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2, hjf])
      rw [hcombr, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1] at hcr
      have hci : cr ⟨i.1, by omega⟩ = (c i : ℝ) := by simp [cr, i.2]
      rw [hci] at hcr
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hcr
      have hprod_erase : (s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ) = (p : ℝ) := by
        dsimp only [s', p]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun k => (sFn k : ℝ)) (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left hcr (le_of_lt (hs'_posR i))
      have hR : ((c i).natAbs ^ 2 * T * s' i : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hcsq : ((c i).natAbs ^ 2 : ℝ) = (c i : ℝ) ^ 2 := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
        have h1 : (s' i : ℝ) * ((c i : ℝ) ^ 2 * (T : ℝ)) ≤ (s' i : ℝ) * ((c i : ℝ) ^ 2 * (gramMat (fun k => vecR (h k))).det) := by gcongr
        have h2 : (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) ≤ (w : ℝ) * (p : ℝ) := by
          calc (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ))
              = (l1Weight x : ℝ) * ((s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) := by ring
            _ = (l1Weight x : ℝ) * (p : ℝ) := by rw [hprod_erase]
            _ ≤ (w : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hwxR (le_of_lt hp_pos)
        rw [hcsq]; linarith
      exact_mod_cast hR
    exact ⟨hpar, hquad, hcoord, hnorm_le⟩
  have h_d1_of_4T : p ≤ 4 * T → d = 1 := fun hp_le_4T => by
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
  -- Now dispatch `checkSeqProfileSCConeV3`: V0, Branch A (`𝔽₂`-dedup), OR Branch B (`[3,3,3]`-hybrid)!
  unfold checkSeqProfileSCConeV3 at hchk_seq
  by_cases hsc : checkSeqProfileSCCone a T dNum dDen s = true
  · -- V0 path (exact same as V2!)
    unfold checkSeqProfileSCCone at hsc
    rw [hfold_p] at hsc; simp only [hp_not_le, ↓reduceIte] at hsc
    change (if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd then true
      else if 4 * T < p then checkSeqRR_20 a T dNum dDen s else _) = true at hsc
    by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
    · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
        (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
      linarith
    simp only [hcum, ↓reduceIte] at hsc
    by_cases hrr : checkSeqRR_20 a T dNum dDen s = true
    · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
        hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hno_det_full hrr
      linarith
    by_cases h4T : 4 * T < p
    · simp [h4T, hrr] at hsc
    simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hsc
    have hd_eq1 : d = 1 := h_d1_of_4T (by omega)
    let Md0 : ℕ → ℕ := fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0 else let L := Ls.getD jw 0; if L == 0 then cu else min cu (countOddSpecCone (s.take jw) L w T p)
    have hcap0 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ Md0 w := fun w hw1 hw2 hw3 => by
      have hcu := hcap_cum w hw1 hw2 hw3
      dsimp only [Md0]; set jw := (s.filter (· ≤ w)).length
      by_cases hj0 : jw = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte]
        have h0 : cumKBound a s w = 0 := by unfold cumKBound; change (if jw == 0 then 0 else _) = 0; simp [hj0]
        omega
      simp only [hj0, beq_iff_eq, ↓reduceIte]; set L := Ls.getD jw 0
      by_cases hL0 : L = 0
      · simp only [hL0, ↓reduceIte]; exact hcu
      simp only [hL0, ↓reduceIte]; refine le_min hcu ?_
      have hjw_pos : 0 < (s.filter (· ≤ w)).length := Nat.pos_of_ne_zero hj0
      have hL_pos : 0 < Ls.getD (s.filter (· ≤ w)).length 0 := Nat.pos_of_ne_zero hL0
      obtain ⟨Cset, hcard, _, _, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
        h_extract_d1 hd_eq1 w (K.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨hK_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hjw_pos hL_pos
      have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
      have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
        apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
      rw [htake_eq, hcard]
      exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR (by omega) (by omega) hp_posN hratio Cset hCprops
    have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) Md0 hcap0 (by simpa only [nOdd, Ls, hlen_s] using hsc)
    linarith
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hchk_seq
    rw [hfold_p] at hchk_seq
    by_cases h4T : 4 * T < p
    · simp [h4T] at hchk_seq
    have hcondF : (decide (p ≤ T) || decide (4 * T < p)) = false := by simp [hp_not_le, h4T]
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hchk_seq
    have hd_eq1 : d = 1 := h_d1_of_4T (by omega)
    cases hlu : lookupV3CertsExt certs s with
    | none => rw [hlu] at hchk_seq; simp at hchk_seq
    | some pc =>
      rw [hlu] at hchk_seq
      cases pc with
      | branchA wCerts =>
        -- **BRANCH A: Exact `𝔽₂`-Coset Support Deduplication on `K`!**
        by_cases hwc : checkWCertsF2 s T p wCerts = true
        · simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk_seq
          let MdA : ℕ → ℕ := fun w =>
            let jw := (s.filter (· ≤ w)).length
            let cu := cumKBound a s w
            if jw == 0 then 0 else let L := Ls.getD jw 0; if L == 0 then cu else
              match lookupV3Cap wCerts w with | some cap => min cu cap | none => min cu (countOddSpecCone (s.take jw) L w T p)
          have hcapA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ MdA w := fun w hw1 hw2 hw3 => by
            have hcu := hcap_cum w hw1 hw2 hw3
            dsimp only [MdA]; set jw := (s.filter (· ≤ w)).length
            by_cases hj0 : jw = 0
            · simp only [hj0, beq_self_eq_true, ↓reduceIte]
              have h0 : cumKBound a s w = 0 := by unfold cumKBound; change (if jw == 0 then 0 else _) = 0; simp [hj0]
              omega
            simp only [hj0, beq_iff_eq, ↓reduceIte]; set L := Ls.getD jw 0
            by_cases hL0 : L = 0
            · simp only [hL0, ↓reduceIte]; exact hcu
            simp only [hL0, ↓reduceIte]
            have hjw_pos : 0 < (s.filter (· ≤ w)).length := Nat.pos_of_ne_zero hj0
            have hL_pos : 0 < Ls.getD (s.filter (· ≤ w)).length 0 := Nat.pos_of_ne_zero hL0
            obtain ⟨Cset, hcard, _, hc_to_x, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
              h_extract_d1 hd_eq1 w (K.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨hK_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hjw_pos hL_pos
            have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
            have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
              apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
            cases hcap_opt : lookupV3Cap wCerts w with
            | none =>
              refine le_min hcu ?_; rw [htake_eq, hcard]
              exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR (by omega) (by omega) hp_posN hratio Cset hCprops
            | some cap =>
              refine le_min hcu ?_; rw [hcard]
              obtain ⟨cert, hcert_mem⟩ := lookupV3Cap_mem hcap_opt
              have hwc_entry := List.all_eq_true.mp hwc (w, cap, cert) hcert_mem
              dsimp only at hwc_entry
              have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
                dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp [hj0]
              rw [← hgetL_eq, htake_eq] at hwc_entry
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc_entry
              -- Prove `hCset_f2`: `parVec c₁ = parVec c₂ → c₁ = ±c₂` via `hK_uniq'` + `hh_li`!
              have hCset_f2 : ∀ c₁ ∈ Cset, ∀ c₂ ∈ Cset, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂ := by
                intro c₁ hc₁ c₂ hc₂ hp
                obtain ⟨x₁, hx₁, hx₁_eq⟩ := hc_to_x c₁ hc₁
                obtain ⟨x₂, hx₂, hx₂_eq⟩ := hc_to_x c₂ hc₂
                have hsupp : suppVec x₁ = suppVec x₂ := by
                  funext t
                  simp only [suppVec, hx₁_eq, hx₂_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hpk := congrFun hp k
                  simp only [parVec, decide_eq_decide] at hpk
                  have hz2 : ∀ z : ℤ, (z : ZMod 2) = if z.natAbs % 2 = 1 then 1 else 0 := fun z => by
                    rcases Int.natAbs_eq z with h | h
                    · conv_lhs => rw [h]
                      rw [Int.cast_natCast]
                      rcases Nat.mod_two_eq_zero_or_one z.natAbs with hm | hm
                      · simp [hm, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm)]
                      · simp only [hm, ↓reduceIte]
                        have hdiv : z.natAbs = 2 * (z.natAbs / 2) + 1 := by omega
                        rw [hdiv]; push_cast
                        have h2 : (2 : ZMod 2) = 0 := by decide
                        simp [h2]
                    · conv_lhs => rw [h]
                      rw [Int.cast_neg, Int.cast_natCast]
                      have hneg : ∀ y : ZMod 2, -y = y := by decide
                      rw [hneg]
                      rcases Nat.mod_two_eq_zero_or_one z.natAbs with hm | hm
                      · simp [hm, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm)]
                      · simp only [hm, ↓reduceIte]
                        have hdiv : z.natAbs = 2 * (z.natAbs / 2) + 1 := by omega
                        rw [hdiv]; push_cast
                        have h2 : (2 : ZMod 2) = 0 := by decide
                        simp [h2]
                  rw [hz2 (c₁ k), hz2 (c₂ k)]; simp only [hpk]
                have hli_jw : LinearIndependent ℚ (fun k : Fin jw => vecQ (h ⟨k.1, by omega⟩)) :=
                  hh_li.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
                    (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
                rcases hK_uniq' x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hsupp with heq | hneg
                · left; funext k
                  have hcomb : ∑ i : Fin jw, ((c₁ i : ℚ) - (c₂ i : ℚ)) • vecQ (h ⟨i.1, by omega⟩) = 0 := by
                    funext t; have ht : x₁ t = x₂ t := congrFun heq t; rw [hx₁_eq, hx₂_eq] at ht
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
                    have htQ : (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) =
                        ∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ) := by exact_mod_cast ht
                    calc ∑ i : Fin jw, ((c₁ i : ℚ) - (c₂ i : ℚ)) * (h ⟨i.1, by omega⟩ t : ℚ)
                        = (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) -
                          (∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by
                            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                      _ = 0 := sub_eq_zero.mpr htQ
                  exact Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_jw _ hcomb k))
                · right; funext k
                  have hcomb : ∑ i : Fin jw, ((c₁ i : ℚ) + (c₂ i : ℚ)) • vecQ (h ⟨i.1, by omega⟩) = 0 := by
                    funext t; have ht : x₁ t = -(x₂ t) := congrFun hneg t; rw [hx₁_eq, hx₂_eq] at ht
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
                    have htQ : (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) =
                        -(∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by exact_mod_cast ht
                    calc ∑ i : Fin jw, ((c₁ i : ℚ) + (c₂ i : ℚ)) * (h ⟨i.1, by omega⟩ t : ℚ)
                        = (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) +
                          (∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by
                            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                      _ = 0 := by linarith
                  exact Int.cast_injective (eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.mp hli_jw _ hcomb k))
              obtain ⟨hM_pd, hM_diag, hM_det, hM_quad⟩ := normGram_posDef_det_quad _ _ hs'_pos hnorm_hjf hjf_liR
              refine checkV3F2Cert_sound hp_posN (by omega) hs'_pos hwc_entry.2 hM_pd hM_diag (by rw [hM_det]; exact hratio)
                hCset_f2 (fun c hc => (hCprops c hc).1)
                (fun c hc => by rw [hM_quad c]; exact (hCprops c hc).2.2.2)
                (fun c hc => (hCprops c hc).2.1) (fun c hc => (hCprops c hc).2.2.1)
                (fun c hc => Or.inr (fischerSupportOk_sound _ _ hs'_pos hnorm_hjf hp_posN (by omega) hratio c (hCprops c hc).2.2.2))
          have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
            (fun x hx => hO_wt x (hK_sub hx)) MdA hcapA (by simpa only [nOdd, Ls, hlen_s] using hchk_seq)
          linarith
        · have hwcf : checkWCertsF2 s T p wCerts = false := Bool.eq_false_iff.mpr hwc
          simp [hwcf] at hchk_seq
      | branchB333 wCerts =>
        -- **BRANCH B: Disjoint `[3, 3, 3]` Even-Relation Cancellation (`riesz_T3_bound`) + Raw `V3 - 6`!**
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_seq
        obtain ⟨⟨⟨hr4, htake3⟩, hwc⟩, habelB⟩ := hchk_seq
        rw [hlen_s] at hr4
        have hh3_wt : ∀ k : Fin 3, l1Weight (h ⟨k.1, by omega⟩) = 3 := fun k => by
          have hk_lt1 : k.1 < (s.take 3).length := by simp [s]; omega
          have hk_lt2 : k.1 < ([3, 3, 3] : List ℕ).length := by simp
          have hk_get : (s.take 3)[k.1]'hk_lt1 = sFn ⟨k.1, by omega⟩ := by simp [s]
          have h3_get : ([3, 3, 3] : List ℕ)[k.1]'hk_lt2 = 3 := by fin_cases k <;> rfl
          have heq : (s.take 3)[k.1]'hk_lt1 = ([3, 3, 3] : List ℕ)[k.1]'hk_lt2 := by
            simp only [htake3]
          rw [hk_get, h3_get] at heq; exact heq
        let h3 : Fin 3 → Fin a → ℤ := fun k => h ⟨k.1, by omega⟩
        have hh3_rels : ∀ k : Fin 3, h3 k ∈ ternaryRels v := fun k => (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1
        have hh3_li : LinearIndependent ℚ (fun k : Fin 3 => vecQ (h3 k)) :=
          hh_li.comp (fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin r))
            (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        have hT3 := (riesz_T3_bound h3a hv_pos hv_inj hh3_rels hh3_wt hh3_li hδ0).1
        let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h3 k))
        let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
        let O3 := T3.filter fun x => Odd (l1Weight x)
        let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
        have hO3_sub : O3 ⊆ O := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        have hE3_sub : E3 ⊆ E := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
        have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
        have hE_ge : ∑ x ∈ E3, wfn (l1Weight x) ≤ ∑ x ∈ E, wfn (l1Weight x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hE3_sub (fun _ _ _ => by dsimp only [wfn]; positivity)
        have hO_sdiff_gt : δ < (5 / 8 : ℝ) * δ + 7 / 4 + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
          change δ < (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) at hriesz
          linarith
        -- Unpack `checkAbelB333`
        unfold checkAbelB333 at habelB
        simp only [hlen_s] at habelB
        set ws := (List.range ((nOdd - 1) / 2)).map (fun i => 2 * i + 3)
        set allLPos := ws.all fun w => let jw := (s.filter (· ≤ w)).length; decide (jw ≤ 3) || decide (0 < Ls.getD jw 0)
        by_cases hallL : allLPos = false
        · simp [hallL] at habelB
        have hallLT : allLPos = true := Bool.eq_true_of_not_eq_false hallL
        simp only [hallLT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at habelB
        let MdB : ℕ → ℕ := fun w =>
          let jw := (s.filter (· ≤ w)).length
          if jw ≤ 3 then 0 else let L := Ls.getD jw 0
          let tot := match lookupV3Cap wCerts w with | some cap => cap | none => countOddSpecCone (s.take jw) L w T p
          tot - 6
        -- Show `6 ≤ (O3.filter (l1Weight · ≤ w)).card` for all `3 ≤ w` via `{±h 0, ±h 1, ±h 2}`!
        have hO3_ge6 : ∀ w, 3 ≤ w → 6 ≤ (O3.filter fun x => l1Weight x ≤ w).card := fun w hw3 => by
          let six : Finset (Fin a → ℤ) := {h3 0, -h3 0, h3 1, -h3 1, h3 2, -h3 2}
          have hneg_mem : ∀ k : Fin 3, -h3 k ∈ O3 ∧ l1Weight (-h3 k) = 3 := fun k => by
            have hwt_neg : l1Weight (-h3 k) = 3 := by
              rw [show l1Weight (-h3 k) = l1Weight (h3 k) from by unfold l1Weight; simp [Int.natAbs_neg], hh3_wt k]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩, ?_⟩, by rw [hwt_neg]; exact ⟨1, by omega⟩⟩, hwt_neg⟩
            · rcases (mem_ternaryRels.mp (hh3_rels k)).1 i with h' | h' | h' <;> simp [h']
            · have ho := (mem_ternaryRels.mp (hh3_rels k)).2
              have hs : ∑ i : Fin a, (-h3 k) i * (v i : ℤ) = -(∑ i : Fin a, h3 k i * (v i : ℤ)) := by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
              rw [hs, ho, neg_zero]
            · have hvec : vecQ (-h3 k) = -vecQ (h3 k) := by funext i; simp [vecQ]
              rw [hvec]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨k, rfl⟩)
          have hpos_mem : ∀ k : Fin 3, h3 k ∈ O3 ∧ l1Weight (h3 k) = 3 := fun k =>
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh3_rels k, Submodule.subset_span ⟨k, rfl⟩⟩, by rw [hh3_wt k]; exact ⟨1, by omega⟩⟩, hh3_wt k⟩
          have hsub6 : six ⊆ O3.filter fun x => l1Weight x ≤ w := by
            intro x hx
            simp only [six, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 0).1, by rw [(hpos_mem 0).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 0).1, by rw [(hneg_mem 0).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 1).1, by rw [(hpos_mem 1).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 1).1, by rw [(hneg_mem 1).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 2).1, by rw [(hpos_mem 2).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 2).1, by rw [(hneg_mem 2).2]; exact hw3⟩
          have hne_pm : ∀ (k1 k2 : Fin 3) (s1 s2 : ℤ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
              (k1 ≠ k2 ∨ s1 ≠ s2) → s1 • h3 k1 ≠ s2 • h3 k2 := fun k1 k2 s1 s2 hs1 hs2 hdiff heq => by
            let c : Fin 3 → ℚ := fun k => (if k = k1 then (s1 : ℚ) else 0) - (if k = k2 then (s2 : ℚ) else 0)
            have hcomb : ∑ k : Fin 3, c k • vecQ (h3 k) = 0 := by
              funext t; have ht : (s1 • h3 k1) t = (s2 • h3 k2) t := congrFun heq t
              simp only [Pi.smul_apply, smul_eq_mul] at ht
              have htQ : (s1 : ℚ) * (h3 k1 t : ℚ) = (s2 : ℚ) * (h3 k2 t : ℚ) := by exact_mod_cast ht
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, c, sub_mul, Finset.sum_sub_distrib]
              rw [Finset.sum_eq_single k1 (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
                  Finset.sum_eq_single k2 (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
              simp [htQ]
            have hc0 := Fintype.linearIndependent_iff.mp hh3_li c hcomb k1
            rcases hdiff with hkne | hsne
            · simp only [c, ↓reduceIte, hkne, sub_zero] at hc0
              rcases hs1 with rfl | rfl <;> norm_num at hc0
            · by_cases hkeq : k1 = k2
              · subst hkeq
                simp only [c, ↓reduceIte] at hc0
                rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | exact absurd rfl hsne | norm_num at hc0
              · simp only [c, ↓reduceIte, hkeq, sub_zero] at hc0
                rcases hs1 with rfl | rfl <;> norm_num at hc0
          have hcard6 : six.card = 6 := by
            have h1 : ∀ a b : Fin 3, a ≠ b → h3 a ≠ h3 b ∧ h3 a ≠ -h3 b ∧ -h3 a ≠ h3 b ∧ -h3 a ≠ -h3 b := fun a b hab =>
              ⟨by simpa using hne_pm a b 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl hab),
               by simpa using hne_pm a b 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl hab),
               by simpa using hne_pm a b (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl hab),
               by simpa using hne_pm a b (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl hab)⟩
            have h2 : ∀ a : Fin 3, h3 a ≠ -h3 a := fun a => by simpa using hne_pm a a 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr (by omega))
            have h01 := h1 0 1 (by decide); have h02 := h1 0 2 (by decide); have h12 := h1 1 2 (by decide)
            simp [six, Finset.card_insert_of_notMem, h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
              h02.1, h02.2.1, h02.2.2.1, h02.2.2.2, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2, h2 0, h2 1, h2 2]
          exact hcard6 ▸ Finset.card_le_card hsub6
        have hcapB : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → ((O \ O3).filter fun x => l1Weight x ≤ w).card ≤ MdB w := fun w hw1 hw2 hw3 => by
          dsimp only [MdB]; set jw := (s.filter (· ≤ w)).length
          by_cases hj3 : jw ≤ 3
          · simp only [hj3, ↓reduceIte]
            have hemp : (O \ O3).filter (fun x => l1Weight x ≤ w) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              have hx_sdiff := (Finset.mem_filter.mp hx).1
              have hxO := (Finset.mem_sdiff.mp hx_sdiff).1
              have hxnO3 := (Finset.mem_sdiff.mp hx_sdiff).2
              have hsp := hprefix_span w x hxO (Finset.mem_filter.mp hx).2
              have hxV3 : vecQ x ∈ V3 := by
                rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
                obtain ⟨c, hc⟩ := hsp
                refine ⟨fun k => if hk : k.1 < jw then c ⟨k.1, hk⟩ else 0, ?_⟩
                rw [← hc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 3 => k.1 < jw)]
                have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => ¬ k.1 < jw),
                    (if hk : k.1 < jw then c ⟨k.1, hk⟩ else 0) • vecQ (h3 k) = 0 :=
                  Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
                rw [h0, add_zero]
                refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
                  (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                  (fun b _ => ⟨⟨b.1, by have hb2 := b.2; dsimp only [jw, s] at hj3 hb2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                  (fun k hk => by simp [(Finset.mem_filter.mp hk).2, h3])
              exact hxnO3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hxV3⟩, (Finset.mem_filter.mp hxO).2⟩)
            rw [hemp]; simp
          simp only [hj3, ↓reduceIte]
          have hw_in_ws : w ∈ ws := by
            obtain ⟨t, ht⟩ := hw1; refine List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
          have hL_pos : 0 < Ls.getD jw 0 := by
            have hall := List.all_eq_true.mp hallLT w hw_in_ws
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
            exact hall.resolve_left hj3
          have hsdiff_card : ((O \ O3).filter fun x => l1Weight x ≤ w).card ≤ (O.filter fun x => l1Weight x ≤ w).card - 6 :=
            card_sdiff_filter_le O O3 (fun x => l1Weight x ≤ w) hO3_sub (hO3_ge6 w hw2)
          refine le_trans hsdiff_card (Nat.sub_le_sub_right ?_ 6)
          obtain ⟨Cset, hcard, _, _, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
            h_extract_d1 hd_eq1 w (O.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) (by omega) hL_pos
          have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
          have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
            apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
          cases hcap_opt : lookupV3Cap wCerts w with
          | none =>
            rw [htake_eq, hcard]
            exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR hL_pos (by omega) hp_posN hratio Cset hCprops
          | some cap =>
            rw [hcard]
            obtain ⟨cert, hcert_mem⟩ := lookupV3Cap_mem hcap_opt
            have hwc_entry := List.all_eq_true.mp hwc (w, cap, cert) hcert_mem
            dsimp only at hwc_entry
            have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
              dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
              have hj0 : jw ≠ 0 := by omega
              simp [hj0]
            rw [← hgetL_eq, htake_eq] at hwc_entry
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc_entry
            obtain ⟨hM_pd, hM_diag, hM_det, hM_quad⟩ := normGram_posDef_det_quad _ _ hs'_pos hnorm_hjf hjf_liR
            exact checkV3Cert_sound hp_posN hL_pos hs'_pos hwc_entry.2 hM_pd hM_diag (by rw [hM_det]; exact hratio)
              (fun c hc => (hCprops c hc).1) (fun c hc => by rw [hM_quad c]; exact (hCprops c hc).2.2.2)
              (fun c hc => (hCprops c hc).2.1) (fun c hc => (hCprops c hc).2.2.1)
              (fun c hc => Or.inr (fischerSupportOk_sound _ _ hs'_pos hnorm_hjf hp_posN (by omega) hratio c (hCprops c hc).2.2.2))
        have hleB := r6AbelSum_le_riesz_333 hnOdd_ge3 hnOdd_odd hdNum hdDen hδ (O \ O3)
          (fun x hx => hO_wt x (Finset.mem_sdiff.mp hx).1) MdB hcapB (by simpa only [nOdd, Ls, MdB] using habelB)
        linarith

end ProfileV3ExtVerifier

/-! ## §4. Kernel-Verified `scCapConeV3_{15..20}` Tables, Audits, Dominance & Drop-In Soundness -/

section VerifiedTablesV3

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 15`, `k = 16`, `r = 4..9`, `a = r+1..15`), computed at `rieszDelta 15 >= 5137/1000`. -/
def scCapConeV3_15 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 280), (8, 360), (9, 360), (10, 360), (11, 360), (12, 360), (13, 360), (14, 360), (15, 360)]
  | 5 => lookupCap a [(6, 1234), (7, 1727), (8, 2518), (9, 3465), (10, 3465), (11, 3960), (12, 3960), (13, 4680), (14, 4680), (15, 5396)]
  | 6 => lookupCap a [(7, 10706), (8, 16276), (9, 24987), (10, 32838), (11, 37808), (12, 44101), (13, 62915), (14, 62915), (15, 70194)]
  | 7 => lookupCap a [(8, 123379), (9, 231114), (10, 335071), (11, 551463), (12, 819927), (13, 819927), (14, 946312), (15, 1127591)]
  | 8 => lookupCap a [(9, 2230263), (10, 3346545), (11, 5690262), (12, 15944050), (13, 15944050), (14, 15944050), (15, 16913858)]
  | 9 => lookupCap a [(10, 30118897), (11, 51546446), (12, 175384541), (13, 207272639), (14, 352288711), (15, 352288711)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 16`, `k = 17`, `r = 4..9`, `a = r+1..16`), computed at `rieszDelta 16 >= 6308/1000`. -/
def scCapConeV3_16 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 232), (8, 280), (9, 280), (10, 280), (11, 280), (12, 280), (13, 280), (14, 280), (15, 280), (16, 280)]
  | 5 => lookupCap a [(6, 1125), (7, 1676), (8, 2518), (9, 2554), (10, 3238), (11, 3238), (12, 3238), (13, 3640), (14, 3640), (15, 4200), (16, 4200)]
  | 6 => lookupCap a [(7, 10706), (8, 14902), (9, 22471), (10, 29413), (11, 29522), (12, 29522), (13, 42086), (14, 47316), (15, 54595), (16, 62995)]
  | 7 => lookupCap a [(8, 123379), (9, 202234), (10, 295105), (11, 487155), (12, 654733), (13, 654733), (14, 654733), (15, 709734), (16, 944912)]
  | 8 => lookupCap a [(9, 1893700), (10, 3346545), (11, 4693851), (12, 15944050), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050)]
  | 9 => lookupCap a [(10, 30118897), (11, 45457338), (12, 175384541), (13, 207272639), (14, 218618810), (15, 352288711), (16, 352288711)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 17`, `k = 18`, `r = 4..11`, `a = r+1..17`), computed at `rieszDelta 17 >= 7581/1000`. -/
def scCapConeV3_17 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 214), (8, 214), (9, 214), (10, 214), (11, 214), (12, 214), (13, 214), (14, 214), (15, 214), (16, 214), (17, 214)]
  | 5 => lookupCap a [(6, 1125), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2552), (12, 2552), (13, 2777), (14, 2777), (15, 3204), (16, 3204), (17, 3631)]
  | 6 => lookupCap a [(7, 10706), (8, 12374), (9, 21722), (10, 23241), (11, 24154), (12, 28064), (13, 33167), (14, 39197), (15, 41643), (16, 48050), (17, 54456)]
  | 7 => lookupCap a [(8, 104914), (9, 179499), (10, 269420), (11, 324361), (12, 503474), (13, 503474), (14, 509553), (15, 587945), (16, 720741), (17, 816840)]
  | 8 => lookupCap a [(9, 1852972), (10, 2711458), (11, 3762808), (12, 15944050), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050)]
  | 9 => lookupCap a [(10, 30118145), (11, 42641985), (12, 175384541), (13, 207272639), (14, 209677651), (15, 239160737), (16, 239160737), (17, 271048835)]
  | 10 => lookupCap a [(11, 405928360), (12, 1929229941), (13, 2279999022), (14, 2725809459), (15, 9891420534), (16, 9891420534), (17, 9891420534)]
  | 11 => lookupCap a [(12, 21221529351), (13, 25079989233), (14, 35435522955), (15, 148371308004), (16, 148371308004), (17, 205094381560)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 18`, `k = 19`, `r = 4..11`, `a = r+1..18`), computed at `rieszDelta 18 >= 8956/1000`. -/
def scCapConeV3_18 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 203), (8, 203), (9, 203), (10, 203), (11, 203), (12, 203), (13, 203), (14, 203), (15, 203), (16, 203), (17, 203), (18, 203)]
  | 5 => lookupCap a [(6, 829), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2518), (12, 2518), (13, 2628), (14, 2628), (15, 3032), (16, 3032), (17, 3436), (18, 3436)]
  | 6 => lookupCap a [(7, 8633), (8, 11800), (9, 19294), (10, 18922), (11, 22560), (12, 22560), (13, 25803), (14, 34158), (15, 39413), (16, 45477), (17, 51540), (18, 58412)]
  | 7 => lookupCap a [(8, 90741), (9, 166307), (10, 264236), (11, 302583), (12, 401187), (13, 401187), (14, 444052), (15, 512368), (16, 682146), (17, 773099), (18, 993003)]
  | 8 => lookupCap a [(9, 1852972), (10, 2470313), (11, 3328411), (12, 11093560), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050), (18, 16881042)]
  | 9 => lookupCap a [(10, 24924259), (11, 36811986), (12, 126522918), (13, 207272639), (14, 207272639), (15, 239160737), (16, 239160737), (17, 271048835), (18, 286977705)]
  | 10 => lookupCap a [(11, 335463223), (12, 1391752098), (13, 2279999022), (14, 2694544298), (15, 9891420534), (16, 9891420534), (17, 9891420534), (18, 9891420534)]
  | 11 => lookupCap a [(12, 15309273074), (13, 25079989233), (14, 35029075871), (15, 148371308004), (16, 148371308004), (17, 168154149071), (18, 168154149071)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 19`, `k = 20`, `r = 4..11`, `a = r+1..19`), computed at `rieszDelta 19 >= 10431/1000`. -/
def scCapConeV3_19 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1415), (8, 1676), (9, 2145), (10, 2145), (11, 2145), (12, 2145), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148)]
  | 6 => lookupCap a [(7, 8593), (8, 11365), (9, 18101), (10, 18216), (11, 18623), (12, 20208), (13, 23815), (14, 27998), (15, 36855), (16, 37275), (17, 42245), (18, 47878), (19, 53510)]
  | 7 => lookupCap a [(8, 82079), (9, 145738), (10, 252717), (11, 280967), (12, 376502), (13, 376502), (14, 425532), (15, 490998), (16, 637875), (17, 722925), (18, 813912), (19, 909667)]
  | 8 => lookupCap a [(9, 1586924), (10, 2343132), (11, 3186636), (12, 8618914), (13, 11093560), (14, 11093560), (15, 11093560), (16, 11093560), (17, 11093560), (18, 15785469), (19, 15785469)]
  | 9 => lookupCap a [(10, 24168572), (11, 36811986), (12, 101249043), (13, 175384541), (14, 207272639), (15, 207272639), (16, 207272639), (17, 207272639), (18, 268352973), (19, 299923911)]
  | 10 => lookupCap a [(11, 331307867), (12, 1329709922), (13, 2279999022), (14, 2694544298), (15, 8256205487), (16, 8256205487), (17, 8256205487), (18, 8256205487), (19, 8256205487)]
  | 11 => lookupCap a [(12, 14626809133), (13, 25079989233), (14, 35029075871), (15, 143849819204), (16, 148371308004), (17, 168154149071), (18, 168154149071), (19, 181215645871)]
  | _ => 0

/-- Kernel-verified Spectral-Cone v3 (`F2`-coset dedup + `[3,3,3]`-hybrid) Gram-determinant caps
(`n = 20`, `k = 21`, `r = 4..11`, `a = r+1..20`), computed at `rieszDelta 20 >= 12008/1000`. -/
def scCapConeV3_20 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 135), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0), (20, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1218), (8, 1495), (9, 1799), (10, 1799), (11, 1823), (12, 1823), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148), (20, 3148)]
  | 6 => lookupCap a [(7, 8523), (8, 9261), (9, 16465), (10, 16734), (11, 17396), (12, 17396), (13, 19768), (14, 27998), (15, 32305), (16, 37275), (17, 42245), (18, 47878), (19, 53510), (20, 59806)]
  | 7 => lookupCap a [(8, 82079), (9, 126198), (10, 240151), (11, 270906), (12, 376502), (13, 376502), (14, 376502), (15, 419961), (16, 559120), (17, 633669), (18, 813912), (19, 909667), (20, 1136296)]
  | 8 => lookupCap a [(9, 1441201), (10, 2161357), (11, 3019395), (12, 7504725), (13, 8618914), (14, 8618914), (15, 8618914), (16, 8618914), (17, 9505025), (18, 13836500), (19, 15464323), (20, 21589618)]
  | 9 => lookupCap a [(10, 24167989), (11, 36811065), (12, 87068621), (13, 145876414), (14, 175384541), (15, 175384541), (16, 175384541), (17, 175384541), (18, 235220488), (19, 262893486), (20, 410202727)]
  | 10 => lookupCap a [(11, 331299585), (12, 1003020502), (13, 1896393379), (14, 2279999022), (15, 5909428270), (16, 5909428270), (17, 5909428270), (18, 5909428270), (19, 5909428270), (20, 7793851812)]
  | 11 => lookupCap a [(12, 12089447976), (13, 21777604680), (14, 29639987275), (15, 109915364292), (16, 128588466937), (17, 128588466937), (18, 128588466937), (19, 128588466937), (20, 148083184410)]
  | _ => 0

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 15` (`k = 16`) -/

def certsV3_15_6_8 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 15, [.active 0 0 [⟨13, 10769, false, 97, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 20, [.active 0 0 [⟨15, 11667, false, 129, 0, 100⟩, ⟨17, 15223, false, 108, 0, 100⟩, ⟨19, 18295, false, 90, 0, 100⟩] [] (.global [[0, 1, 2]])])])
]
theorem scCapConeV3_15_6_8_ok : checkProfileSCConeV3Ultra 6 8 (scCapConeV3_15 6 8) 5137 1000 certsV3_15_6_8 = true := by decide +kernel

def certsV3_15_6_9 : ProfileV3CertsExt := [
  ([3, 5, 7, 7, 7, 9], .branchA [(7, 25, [.active 0 0 [⟨17, 13360, false, 158, 0, 100⟩, ⟨19, 16646, false, 139, 0, 100⟩, ⟨21, 19550, false, 120, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(9, 28, [.active 0 0 [⟨13, 10864, false, 60, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(9, 43, [.active 0 0 [⟨15, 9149, false, 116, 0, 100⟩, ⟨17, 14509, false, 93, 0, 100⟩, ⟨19, 18208, false, 745, 0, 1000⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 9], .branchA [(7, 29, [.active 0 0 [⟨15, 12075, false, 134, 0, 100⟩, ⟨17, 15461, false, 110, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 28, [.active 0 0 [⟨17, 11023, false, 169, 0, 100⟩, ⟨21, 18419, false, 138, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 42, [.infeasLow 0 374 251 100, .active 374 452 [⟨19, 11490, false, 186, 0, 100⟩, ⟨21, 16134, false, 174, 0, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [⟨17, 14962, 0, 151, 212, 100⟩, ⟨19, 17857, 0, 128, 202, 100⟩, ⟨21, 20583, 0, 110, 194, 100⟩, ⟨31, 30999, 0, 111, 194, 100⟩, ⟨33, 32999, 0, 112, 195, 100⟩] (.global [[2, 4]]), .active 452 491 [⟨17, 4964, false, 4462, 5777, 1000⟩, ⟨19, 11524, false, 192, 16, 100⟩, ⟨21, 16134, false, 174, 0, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [⟨17, 14384, 0, 165, 192, 100⟩, ⟨19, 17356, 0, 143, 183, 100⟩, ⟨21, 20104, 0, 124, 175, 100⟩, ⟨31, 30999, 0, 110, 169, 100⟩, ⟨33, 32999, 0, 111, 170, 100⟩] (.global [[2, 4]]), .active 491 530 [⟨17, 6812, false, 354, 350, 100⟩, ⟨19, 11779, false, 205, 46, 100⟩, ⟨21, 16134, false, 174, 0, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [⟨17, 13825, 0, 177, 173, 100⟩, ⟨19, 16901, 0, 156, 165, 100⟩, ⟨21, 19687, 0, 136, 158, 100⟩, ⟨31, 30999, 0, 109, 147, 100⟩, ⟨33, 32999, 0, 110, 148, 100⟩] (.global [[2, 4]]), .active 530 687 [⟨17, 7924, false, 327, 279, 100⟩, ⟨19, 12103, false, 214, 66, 100⟩, ⟨21, 16134, false, 174, 0, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [⟨17, 11812, 1, 246, 17, 100⟩, ⟨19, 15320, 0, 186, 109, 100⟩, ⟨21, 18360, 0, 169, 104, 100⟩, ⟨31, 30999, 0, 105, 85, 100⟩, ⟨33, 32999, 0, 106, 86, 100⟩] (.global [[2, 4]]), .active 687 1000 [⟨17, 10303, false, 303, 205, 100⟩, ⟨19, 13329, false, 234, 105, 100⟩, ⟨21, 16355, false, 191, 42, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [⟨17, 11789, 1, 253, 0, 100⟩, ⟨19, 14762, 1, 225, 0, 100⟩, ⟨21, 17501, 1, 200, 0, 100⟩, ⟨31, 30179, 0, 119, 24, 100⟩, ⟨33, 32619, 0, 108, 22, 100⟩] (.global []), .active 1000 0 [⟨17, 12514, false, 278, 158, 100⟩, ⟨19, 15016, false, 232, 112, 100⟩, ⟨21, 17519, false, 199, 79, 100⟩, ⟨31, 30029, false, 116, 0, 100⟩, ⟨33, 32491, false, 106, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 21, [.active 0 0 [⟨15, 13170, false, 101, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 27, [.active 0 0 [⟨15, 9841, false, 151, 0, 100⟩, ⟨17, 14104, false, 131, 0, 100⟩, ⟨19, 17303, false, 113, 0, 100⟩, ⟨21, 20209, false, 97, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_15_6_9_ok : checkProfileSCConeV3Ultra 6 9 (scCapConeV3_15 6 9) 5137 1000 certsV3_15_6_9 = true := by decide +kernel

def certsV3_15_6_10 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 9], .branchA [(7, 27, [.active 0 0 [⟨17, 12323, false, 174, 0, 100⟩, ⟨21, 18907, false, 138, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 9], .branchA [(9, 49, [.active 0 0 [⟨17, 12883, false, 116, 0, 100⟩, ⟨19, 16869, false, 96, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 287 373 100, .active 287 465 [⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 16644, 0, 218, 232, 100⟩, ⟨35, 34623, 0, 126, 192, 100⟩] (.k1 []), .active 465 487 [⟨21, 9981, false, 429, 487, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 16236, 0, 223, 218, 100⟩, ⟨35, 34414, 0, 132, 181, 100⟩] (.k1 []), .active 487 489 [⟨21, 10566, false, 420, 452, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 16198, 0, 224, 217, 100⟩, ⟨35, 34396, 0, 133, 180, 100⟩] (.k1 []), .active 489 492 [⟨21, 10615, false, 419, 450, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 16142, 0, 224, 215, 100⟩, ⟨35, 34369, 0, 133, 178, 100⟩] (.k1 []), .active 492 498 [⟨21, 10688, false, 418, 446, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 16028, 0, 225, 212, 100⟩, ⟨35, 34315, 0, 135, 175, 100⟩] (.k1 []), .active 498 509 [⟨21, 10829, false, 417, 438, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 15816, 0, 227, 205, 100⟩, ⟨35, 34220, 0, 138, 170, 100⟩] (.k1 []), .active 509 554 [⟨21, 11074, false, 414, 427, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 14903, 0, 234, 181, 100⟩, ⟨35, 33862, 0, 149, 150, 100⟩] (.k1 []), .active 554 643 [⟨21, 11941, false, 408, 389, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 14602, 1, 308, 0, 100⟩, ⟨35, 33267, 0, 165, 118, 100⟩] (.k1 []), .active 643 1000 [⟨21, 13226, false, 402, 344, 100⟩, ⟨35, 31501, false, 175, 0, 100⟩] [⟨21, 14602, 1, 308, 0, 100⟩, ⟨35, 32162, 1, 193, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16030, false, 376, 245, 100⟩, ⟨35, 32061, false, 188, 57, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨21, 15002, false, 184, 0, 100⟩, ⟨33, 31951, false, 120, 0, 100⟩, ⟨35, 34380, false, 111, 0, 100⟩] [] (.global [[1, 3]])])])
]
theorem scCapConeV3_15_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_15 6 10) 5137 1000 certsV3_15_6_10 = true := by decide +kernel

def certsV3_15_6_11 : ProfileV3CertsExt := [
  ([3, 3, 7, 9, 9, 11], .branchA [(9, 26, [.active 0 0 [⟨19, 16148, false, 117, 0, 100⟩, ⟨21, 19501, false, 98, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 11], .branchA [(11, 50, [.active 0 0 [⟨17, 14286, false, 69, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 11], .branchA [(7, 25, [.active 0 0 [⟨15, 12835, false, 117, 0, 100⟩, ⟨17, 16107, false, 94, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 9, 9, 9, 9], .branchA [(9, 34, [.active 0 0 [⟨21, 18371, false, 112, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 9, 9, 9], .branchA [(9, 27, [.active 0 0 [⟨15, 12576, false, 80, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 9], .branchA [(7, 22, [.active 0 0 [⟨17, 14414, false, 137, 0, 100⟩, ⟨21, 20358, false, 99, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 314 328 100, .active 314 485 [⟨35, 32759, false, 150, 0, 100⟩] [⟨21, 17866, 0, 193, 207, 100⟩, ⟨35, 34999, 0, 113, 174, 100⟩] (.k1 []), .active 485 657 [⟨21, 11795, false, 306, 230, 100⟩, ⟨35, 32759, false, 150, 0, 100⟩] [⟨21, 15716, 1, 264, 23, 100⟩, ⟨35, 34184, 0, 134, 103, 100⟩] (.k1 []), .active 657 1000 [⟨21, 14120, false, 315, 213, 100⟩, ⟨35, 32759, false, 150, 0, 100⟩] [⟨21, 15682, 1, 274, 0, 100⟩, ⟨35, 33025, 1, 157, 5, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16441, false, 305, 178, 100⟩, ⟨35, 32883, false, 153, 25, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV3_15_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_15 6 11) 5137 1000 certsV3_15_6_11 = true := by decide +kernel

def certsV3_15_6_12 : ProfileV3CertsExt := [
  ([3, 3, 5, 11, 11, 11], .branchA [(11, 39, [.active 0 0 [⟨19, 12273, false, 118, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 9, 9, 11], .branchA [(9, 20, [.active 0 0 [⟨15, 11468, false, 104, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 9, 9, 9, 9], .branchA [(9, 34, [.active 0 0 [⟨15, 7828, false, 120, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_15_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_15 6 12) 5137 1000 certsV3_15_6_12 = true := by decide +kernel

def certsV3_15_7_9 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨17, 11749, false, 163, 0, 100⟩, ⟨21, 18726, false, 131, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7, 9], .branchA [(7, 42, [.active 0 0 [⟨19, 12438, false, 181, 0, 100⟩, ⟨21, 16552, false, 169, 0, 100⟩, ⟨31, 30268, false, 110, 0, 100⟩, ⟨33, 32730, false, 101, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7, 9], .branchA [(7, 21, [.active 0 0 [⟨15, 13597, false, 92, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 9], .branchA [(7, 34, [.active 0 0 [⟨15, 10561, false, 144, 0, 100⟩, ⟨17, 14486, false, 124, 0, 100⟩, ⟨19, 17628, false, 106, 0, 100⟩] [] (.global [])])]),
  ([5, 7, 7, 7, 7, 7, 7], .branchA [(7, 48, [.infeasLow 0 352 258 100, .active 352 514 [⟨21, 14507, false, 176, 0, 100⟩, ⟨33, 31884, false, 116, 0, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [⟨19, 16019, 0, 161, 163, 100⟩, ⟨21, 18966, 0, 144, 157, 100⟩, ⟨33, 32999, 0, 104, 144, 100⟩, ⟨35, 34999, 0, 106, 145, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 667, [(0, 250, [[1, 3]])]), (667, 833, [(0, 223, [[1, 3]])]), (833, 1000, [(0, 140, [])])])]), .active 514 554 [⟨19, 10643, false, 257, 164, 100⟩, ⟨21, 14599, false, 187, 29, 100⟩, ⟨33, 31884, false, 116, 0, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [⟨19, 15476, 0, 170, 145, 100⟩, ⟨21, 18524, 0, 1536, 1401, 1000⟩, ⟨33, 32999, 0, 103, 125, 100⟩, ⟨35, 34999, 0, 105, 125, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [[1, 3]])]), (333, 500, [(0, 250, [[1, 3]])]), (500, 583, [(0, 250, [[1, 3]])]), (583, 667, [(0, 244, [[1, 3]])]), (667, 750, [(0, 223, [[1, 3]])]), (750, 833, [(0, 188, [[1, 3]])]), (833, 1000, [(0, 140, [[1, 3]])])])]), .active 554 595 [⟨19, 11262, false, 258, 161, 100⟩, ⟨21, 14801, false, 196, 50, 100⟩, ⟨33, 31884, false, 116, 0, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [⟨19, 14930, 0, 177, 129, 100⟩, ⟨21, 18101, 0, 161, 125, 100⟩, ⟨33, 32999, 0, 103, 108, 100⟩, ⟨35, 34999, 0, 104, 109, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 375, [(250, 1000, [(0, 250, [])])]), (375, 500, [(375, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 595 676 [⟨19, 11787, false, 260, 160, 100⟩, ⟨21, 15046, false, 204, 66, 100⟩, ⟨33, 31884, false, 116, 0, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [⟨19, 14025, 1, 220, 19, 100⟩, ⟨21, 17340, 0, 172, 98, 100⟩, ⟨33, 32999, 0, 101, 81, 100⟩, ⟨35, 34999, 0, 103, 81, 100⟩] (.global [[1, 3]]), .active 676 1000 [⟨19, 12625, false, 263, 158, 100⟩, ⟨21, 15546, false, 213, 85, 100⟩, ⟨33, 31884, false, 116, 0, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [⟨19, 13992, 1, 228, 0, 100⟩, ⟨21, 16836, 1, 206, 0, 100⟩, ⟨33, 31997, 0, 118, 20, 100⟩, ⟨35, 34425, 0, 109, 18, 100⟩] (.global []), .active 1000 0 [⟨19, 14716, false, 252, 138, 100⟩, ⟨21, 17169, false, 216, 102, 100⟩, ⟨33, 31885, false, 116, 2, 100⟩, ⟨35, 34328, false, 108, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_15_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_15 7 9) 5137 1000 certsV3_15_7_9 = true := by decide +kernel

def certsV3_15_7_10 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 9, 9], .branchA [(7, 27, [.active 0 0 [⟨17, 14216, false, 141, 0, 100⟩, ⟨21, 20194, false, 103, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 9], .branchA [(7, 43, [.infeasLow 0 311 332 100, .active 311 483 [⟨35, 32628, false, 153, 0, 100⟩] [⟨21, 17740, 0, 196, 209, 100⟩, ⟨35, 34999, 0, 113, 175, 100⟩] (.k1 []), .active 483 655 [⟨21, 11585, false, 318, 253, 100⟩, ⟨35, 32628, false, 153, 0, 100⟩] [⟨21, 15595, 1, 269, 21, 100⟩, ⟨35, 34086, 0, 137, 105, 100⟩] (.k1 []), .active 655 1000 [⟨21, 14009, false, 324, 226, 100⟩, ⟨35, 32628, false, 153, 0, 100⟩] [⟨21, 15569, 1, 277, 0, 100⟩, ⟨35, 32925, 1, 161, 4, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16391, false, 313, 184, 100⟩, ⟨35, 32783, false, 156, 28, 100⟩] [] (.k1 [])])]),
  ([7, 7, 7, 7, 7, 7, 7], .branchA [(9, 122, [.active 0 0 [⟨35, 31945, false, 137, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 7], .branchA [(9, 126, [.active 0 0 [⟨21, 15658, false, 139, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_15_7_10_ok : checkProfileSCConeV3Ultra 7 10 (scCapConeV3_15 7 10) 5137 1000 certsV3_15_7_10 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 16` (`k = 17`) -/

def certsV3_16_6_8 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 19, [.active 0 0 [⟨13, 8708, false, 128, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 7], .branchA [(7, 25, [.active 0 0 [⟨13, 12262, false, 68, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_6_8_ok : checkProfileSCConeV3Ultra 6 8 (scCapConeV3_16 6 8) 6308 1000 certsV3_16_6_8 = true := by decide +kernel

def certsV3_16_6_9 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 12, [.active 0 0 [⟨13, 12347, false, 70, 0, 100⟩] [] (.global [])]), (9, 39, [.active 0 0 [⟨15, 12004, false, 88, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 25, [.active 0 0 [⟨13, 8911, false, 139, 0, 100⟩, ⟨15, 13077, false, 111, 0, 100⟩, ⟨17, 16327, false, 89, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 36, [.infeasLow 0 392 233 100, .active 392 544 [⟨21, 17124, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 14416, 0, 162, 160, 100⟩, ⟨21, 20151, 0, 120, 145, 100⟩, ⟨31, 30999, 0, 108, 140, 100⟩] (.global []), .active 544 582 [⟨17, 9056, false, 260, 158, 100⟩, ⟨21, 17124, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 13953, 0, 171, 145, 100⟩, ⟨21, 19801, 0, 130, 131, 100⟩, ⟨31, 30999, 0, 107, 123, 100⟩] (.global []), .active 582 620 [⟨17, 9635, false, 259, 151, 100⟩, ⟨21, 17124, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 13501, 0, 179, 131, 100⟩, ⟨21, 19489, 0, 139, 118, 100⟩, ⟨31, 30999, 0, 106, 108, 100⟩] (.global []), .active 620 696 [⟨17, 10110, false, 2585, 1484, 1000⟩, ⟨21, 17124, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 12603, 0, 190, 107, 100⟩, ⟨21, 18945, 0, 152, 96, 100⟩, ⟨31, 30999, 0, 104, 82, 100⟩] (.global []), .active 696 1000 [⟨17, 10872, false, 259, 145, 100⟩, ⟨21, 17136, false, 164, 9, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 12357, 1, 232, 0, 100⟩, ⟨21, 17985, 1, 179, 0, 100⟩, ⟨31, 30755, 0, 103, 21, 100⟩] (.global []), .active 1000 0 [⟨17, 12791, false, 245, 128, 100⟩, ⟨21, 17907, false, 175, 58, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 28, [.active 0 0 [⟨15, 11412, false, 1333, 0, 1000⟩, ⟨17, 15037, false, 112, 0, 100⟩, ⟨19, 18122, false, 94, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 36, [.active 0 0 [⟨17, 12365, false, 157, 0, 100⟩, ⟨19, 16009, false, 140, 0, 100⟩, ⟨21, 19042, false, 124, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_6_9_ok : checkProfileSCConeV3Ultra 6 9 (scCapConeV3_16 6 9) 6308 1000 certsV3_16_6_9 = true := by decide +kernel

def certsV3_16_6_10 : ProfileV3CertsExt := [
  ([3, 5, 7, 7, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨15, 12090, false, 134, 0, 100⟩, ⟨17, 15472, false, 110, 0, 100⟩, ⟨19, 18480, false, 91, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7], .branchA [(7, 59, [.active 0 0 [⟨35, 30380, false, 191, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 52, [.infeasLow 0 332 302 100, .active 332 499 [⟨33, 31021, false, 142, 0, 100⟩, ⟨35, 33470, false, 133, 0, 100⟩] [⟨19, 15527, 0, 193, 198, 100⟩, ⟨21, 18496, 0, 175, 191, 100⟩, ⟨33, 32999, 0, 111, 165, 100⟩, ⟨35, 34999, 0, 113, 166, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 125, [[1, 3]]), (125, 250, [[1, 3]])]), (667, 1000, [(0, 223, [])])])]), .active 499 666 [⟨19, 9333, false, 349, 318, 100⟩, ⟨21, 13087, false, 249, 117, 100⟩, ⟨33, 31021, false, 142, 0, 100⟩, ⟨35, 33470, false, 133, 0, 100⟩] [⟨19, 13452, 1, 269, 13, 100⟩, ⟨21, 16645, 0, 206, 122, 100⟩, ⟨33, 32379, 0, 126, 98, 100⟩, ⟨35, 34756, 0, 116, 95, 100⟩] (.global []), .active 666 1000 [⟨19, 11941, false, 333, 243, 100⟩, ⟨21, 14754, false, 269, 147, 100⟩, ⟨33, 31021, false, 142, 0, 100⟩, ⟨35, 33470, false, 133, 0, 100⟩] [⟨19, 13441, 1, 275, 0, 100⟩, ⟨21, 16294, 1, 251, 0, 100⟩, ⟨33, 31232, 1, 148, 7, 100⟩, ⟨35, 33650, 0, 137, 27, 100⟩] (.global []), .active 1000 0 [⟨19, 14350, false, 311, 186, 100⟩, ⟨21, 16742, false, 267, 141, 100⟩, ⟨33, 31092, false, 144, 18, 100⟩, ⟨35, 33484, false, 133, 8, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_16 6 10) 6308 1000 certsV3_16_6_10 = true := by decide +kernel

def certsV3_16_6_11 : ProfileV3CertsExt := [
  ([3, 3, 5, 9, 9, 11], .branchA [(9, 24, [.active 0 0 [⟨15, 8640, false, 131, 0, 100⟩, ⟨17, 14211, false, 106, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 11], .branchA [(7, 14, [.active 0 0 [⟨13, 9594, false, 152, 0, 100⟩, ⟨17, 16470, false, 92, 0, 100⟩] [] (.global [])]), (11, 46, [.active 0 0 [⟨21, 14512, false, 129, 0, 100⟩, ⟨23, 19001, false, 113, 0, 100⟩, ⟨25, 22551, false, 99, 0, 100⟩, ⟨27, 25778, false, 87, 0, 100⟩] [] (.global [[0, 1, 2]])]), (9, 30, [.active 0 0 [⟨17, 12089, false, 137, 0, 100⟩, ⟨19, 16222, false, 116, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 11], .branchA [(7, 26, [.active 0 0 [⟨13, 10451, false, 112, 0, 100⟩, ⟨15, 14132, false, 85, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 9, 9, 9, 9], .branchA [(9, 57, [.active 0 0 [⟨27, 23810, false, 1358, 0, 1000⟩, ⟨33, 32051, false, 104, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 9, 9, 9], .branchA [(9, 43, [.active 0 0 [⟨19, 14780, false, 127, 0, 100⟩, ⟨21, 18442, false, 110, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 43, [.active 0 0 [⟨15, 12703, false, 78, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 9], .branchA [(7, 30, [.active 0 0 [⟨21, 17770, false, 165, 0, 100⟩, ⟨31, 30944, false, 98, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨15, 12147, false, 133, 0, 100⟩, ⟨17, 15518, false, 109, 0, 100⟩, ⟨19, 18524, false, 90, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7], .branchA [(7, 59, [.active 0 0 [⟨35, 30420, false, 191, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 52, [.infeasLow 0 333 300 100, .active 333 499 [⟨21, 10779, false, 200, 0, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 15569, 0, 192, 198, 100⟩, ⟨21, 18529, 0, 174, 190, 100⟩, ⟨33, 32999, 0, 111, 165, 100⟩, ⟨35, 34999, 0, 113, 166, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 125, [[1, 3]]), (125, 250, [[1, 3]])]), (667, 1000, [(0, 223, [])])])]), .active 499 666 [⟨19, 9370, false, 345, 311, 100⟩, ⟨21, 13139, false, 246, 113, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 13484, 1, 268, 14, 100⟩, ⟨21, 16692, 0, 205, 122, 100⟩, ⟨33, 32407, 0, 125, 98, 100⟩, ⟨35, 34784, 0, 115, 95, 100⟩] (.global []), .active 666 1000 [⟨19, 11962, false, 330, 239, 100⟩, ⟨21, 14781, false, 267, 145, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 13471, 1, 274, 0, 100⟩, ⟨21, 16320, 1, 250, 0, 100⟩, ⟨33, 31261, 0, 147, 29, 100⟩, ⟨35, 33679, 0, 137, 27, 100⟩] (.global []), .active 1000 0 [⟨19, 14362, false, 310, 184, 100⟩, ⟨21, 16756, false, 265, 140, 100⟩, ⟨33, 31118, false, 143, 18, 100⟩, ⟨35, 33512, false, 133, 7, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_16 6 11) 6308 1000 certsV3_16_6_11 = true := by decide +kernel

def certsV3_16_6_12 : ProfileV3CertsExt := [
  ([3, 3, 5, 7, 11, 11], .branchA [(7, 10, [.active 0 0 [⟨11, 7260, false, 131, 0, 100⟩, ⟨13, 11789, false, 91, 0, 100⟩] [] (.global [[0, 1]])]), (11, 57, [.active 0 0 [⟨19, 14630, false, 99, 0, 100⟩, ⟨21, 18916, false, 81, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 11], .branchA [(11, 42, [.active 0 0 [⟨19, 12272, false, 118, 0, 100⟩, ⟨21, 17418, false, 100, 0, 100⟩, ⟨23, 21181, false, 85, 0, 100⟩] [] (.global [])]), (9, 29, [.active 0 0 [⟨15, 8640, false, 131, 0, 100⟩, ⟨17, 14211, false, 106, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 11], .branchA [(11, 46, [.active 0 0 [⟨21, 14512, false, 129, 0, 100⟩, ⟨23, 19001, false, 113, 0, 100⟩, ⟨25, 22551, false, 99, 0, 100⟩, ⟨27, 25778, false, 87, 0, 100⟩] [] (.global [[0, 1, 2]])]), (7, 14, [.active 0 0 [⟨13, 9594, false, 152, 0, 100⟩, ⟨17, 16470, false, 92, 0, 100⟩] [] (.global [])]), (9, 30, [.active 0 0 [⟨17, 12089, false, 137, 0, 100⟩, ⟨19, 16222, false, 116, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 11], .branchA [(7, 26, [.active 0 0 [⟨13, 10451, false, 112, 0, 100⟩, ⟨15, 14132, false, 85, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 9, 9, 9, 9], .branchA [(9, 57, [.active 0 0 [⟨27, 23810, false, 1358, 0, 1000⟩, ⟨33, 32051, false, 104, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 9, 9, 9], .branchA [(9, 43, [.active 0 0 [⟨19, 14780, false, 127, 0, 100⟩, ⟨21, 18442, false, 110, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 43, [.active 0 0 [⟨15, 12703, false, 78, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 9], .branchA [(7, 30, [.active 0 0 [⟨21, 17770, false, 165, 0, 100⟩, ⟨31, 30944, false, 98, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨15, 12147, false, 133, 0, 100⟩, ⟨17, 15518, false, 109, 0, 100⟩, ⟨19, 18524, false, 90, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7], .branchA [(7, 59, [.active 0 0 [⟨35, 30420, false, 191, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 52, [.infeasLow 0 333 300 100, .active 333 499 [⟨21, 10779, false, 200, 0, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 15569, 0, 192, 198, 100⟩, ⟨21, 18529, 0, 174, 190, 100⟩, ⟨33, 32999, 0, 111, 165, 100⟩, ⟨35, 34999, 0, 113, 166, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 125, [[1, 3]]), (125, 250, [[1, 3]])]), (667, 1000, [(0, 223, [])])])]), .active 499 666 [⟨19, 9370, false, 345, 311, 100⟩, ⟨21, 13139, false, 246, 113, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 13484, 1, 268, 14, 100⟩, ⟨21, 16692, 0, 205, 122, 100⟩, ⟨33, 32407, 0, 125, 98, 100⟩, ⟨35, 34784, 0, 115, 95, 100⟩] (.global []), .active 666 1000 [⟨19, 11962, false, 330, 239, 100⟩, ⟨21, 14781, false, 267, 145, 100⟩, ⟨33, 31053, false, 142, 0, 100⟩, ⟨35, 33500, false, 132, 0, 100⟩] [⟨19, 13471, 1, 274, 0, 100⟩, ⟨21, 16320, 1, 250, 0, 100⟩, ⟨33, 31261, 0, 147, 29, 100⟩, ⟨35, 33679, 0, 137, 27, 100⟩] (.global []), .active 1000 0 [⟨19, 14362, false, 310, 184, 100⟩, ⟨21, 16756, false, 265, 140, 100⟩, ⟨33, 31118, false, 143, 18, 100⟩, ⟨35, 33512, false, 133, 7, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_16 6 12) 6308 1000 certsV3_16_6_12 = true := by decide +kernel

def certsV3_16_7_9 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7, 9], .branchA [(7, 36, [.infeasLow 0 392 233 100, .active 392 544 [⟨21, 17123, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 14416, 0, 162, 160, 100⟩, ⟨21, 20150, 0, 120, 145, 100⟩, ⟨31, 30999, 0, 108, 140, 100⟩] (.global []), .active 544 582 [⟨17, 9056, false, 260, 158, 100⟩, ⟨21, 17123, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 13953, 0, 171, 145, 100⟩, ⟨21, 19801, 0, 130, 131, 100⟩, ⟨31, 30999, 0, 107, 123, 100⟩] (.global []), .active 582 620 [⟨17, 9635, false, 259, 151, 100⟩, ⟨21, 17123, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 13501, 0, 179, 131, 100⟩, ⟨21, 19488, 0, 139, 118, 100⟩, ⟨31, 30999, 0, 106, 108, 100⟩] (.global []), .active 620 696 [⟨17, 10109, false, 259, 149, 100⟩, ⟨21, 17123, false, 161, 0, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 12603, 0, 190, 107, 100⟩, ⟨21, 18945, 0, 152, 96, 100⟩, ⟨31, 30999, 0, 104, 82, 100⟩] (.global []), .active 696 1000 [⟨17, 10871, false, 259, 145, 100⟩, ⟨21, 17135, false, 164, 9, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [⟨17, 12357, 1, 232, 0, 100⟩, ⟨21, 17985, 1, 179, 0, 100⟩, ⟨31, 30755, 0, 103, 21, 100⟩] (.global []), .active 1000 0 [⟨17, 12791, false, 245, 128, 100⟩, ⟨21, 17907, false, 175, 58, 100⟩, ⟨31, 30633, false, 101, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨15, 11411, false, 133, 0, 100⟩, ⟨17, 15037, false, 112, 0, 100⟩, ⟨19, 18122, false, 94, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 9], .branchA [(7, 36, [.active 0 0 [⟨17, 12364, false, 157, 0, 100⟩, ⟨19, 16008, false, 140, 0, 100⟩, ⟨21, 19041, false, 124, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7, 7], .branchA [(7, 34, [.active 0 0 [⟨17, 13604, false, 132, 0, 100⟩, ⟨21, 19906, false, 100, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7, 7], .branchA [(7, 49, [.active 0 0 [⟨19, 14459, false, 154, 0, 100⟩, ⟨21, 17857, false, 140, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_16_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_16 7 9) 6308 1000 certsV3_16_7_9 = true := by decide +kernel

def certsV3_16_7_10 : ProfileV3CertsExt := [
  ([7, 7, 7, 7, 7, 7, 9], .branchA [(7, 52, [.infeasLow 0 286 374 100, .active 286 464 [⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 16644, 0, 218, 233, 100⟩, ⟨35, 34622, 0, 126, 193, 100⟩] (.k1 []), .active 464 486 [⟨21, 9941, false, 4304, 4918, 1000⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 16235, 0, 223, 219, 100⟩, ⟨35, 34413, 0, 132, 181, 100⟩] (.k1 []), .active 486 488 [⟨21, 10531, false, 422, 456, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 16197, 0, 224, 218, 100⟩, ⟨35, 34395, 0, 133, 180, 100⟩] (.k1 []), .active 488 491 [⟨21, 10580, false, 421, 454, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 16140, 0, 224, 216, 100⟩, ⟨35, 34367, 0, 134, 179, 100⟩] (.k1 []), .active 491 497 [⟨21, 10653, false, 420, 450, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 16026, 0, 226, 212, 100⟩, ⟨35, 34314, 0, 135, 176, 100⟩] (.k1 []), .active 497 508 [⟨21, 10795, false, 418, 442, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 15814, 0, 228, 206, 100⟩, ⟨35, 34218, 0, 138, 171, 100⟩] (.k1 []), .active 508 553 [⟨21, 11043, false, 416, 430, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 14897, 0, 234, 182, 100⟩, ⟨35, 33859, 0, 149, 151, 100⟩] (.k1 []), .active 553 643 [⟨21, 11915, false, 409, 392, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 14590, 1, 308, 0, 100⟩, ⟨35, 33257, 0, 165, 118, 100⟩] (.k1 []), .active 643 1000 [⟨21, 13219, false, 403, 346, 100⟩, ⟨35, 31487, false, 175, 0, 100⟩] [⟨21, 14590, 1, 308, 0, 100⟩, ⟨35, 32154, 1, 194, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16027, false, 377, 246, 100⟩, ⟨35, 32054, false, 189, 58, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], .branchA [(7, 45, [.active 0 0 [⟨21, 14971, false, 185, 0, 100⟩, ⟨33, 31939, false, 120, 0, 100⟩, ⟨35, 34367, false, 111, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 7], .branchA [(7, 44, [.infeasLow 0 330 284 100, .active 330 413 [⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 19443, 0, 135, 220, 100⟩, ⟨35, 34999, 0, 108, 209, 100⟩] (.k1 []), .active 413 434 [⟨21, 11652, false, 222, 90, 100⟩, ⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 19127, 0, 143, 207, 100⟩, ⟨35, 34999, 0, 107, 193, 100⟩] (.k1 []), .active 434 455 [⟨21, 12040, false, 226, 98, 100⟩, ⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 18827, 0, 150, 195, 100⟩, ⟨35, 34999, 0, 107, 179, 100⟩] (.k1 []), .active 455 497 [⟨21, 12385, false, 230, 106, 100⟩, ⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 18259, 0, 162, 172, 100⟩, ⟨35, 34999, 0, 106, 154, 100⟩] (.k1 []), .active 497 665 [⟨21, 12989, false, 237, 119, 100⟩, ⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 16228, 0, 189, 106, 100⟩, ⟨35, 34744, 0, 109, 86, 100⟩] (.k1 []), .active 665 1000 [⟨21, 14743, false, 255, 144, 100⟩, ⟨35, 33537, false, 126, 0, 100⟩] [⟨21, 16138, 1, 229, 0, 100⟩, ⟨35, 33663, 0, 128, 21, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16779, false, 252, 135, 100⟩, ⟨35, 33558, false, 126, 9, 100⟩] [] (.k1 [])]), (9, 101, [.active 0 0 [⟨35, 30217, false, 160, 0, 100⟩, ⟨49, 47937, false, 113, 0, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV3_16_7_10_ok : checkProfileSCConeV3Ultra 7 10 (scCapConeV3_16 7 10) 6308 1000 certsV3_16_7_10 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 17` (`k = 18`) -/

def certsV3_17_6_10 : ProfileV3CertsExt := [
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 30, [.active 0 0 [⟨17, 12855, false, 116, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 26, [.active 0 0 [⟨13, 9696, false, 127, 0, 100⟩, ⟨15, 13560, false, 99, 0, 100⟩] [] (.global [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 60, [.active 0 0 [⟨33, 28820, false, 184, 0, 100⟩, ⟨35, 31413, false, 176, 0, 100⟩, ⟨41, 38749, false, 154, 0, 100⟩, ⟨55, 54789, false, 110, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 37, [.active 0 0 [⟨21, 17559, false, 154, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 53, [.infeasLow 0 356 271 100, .active 356 517 [⟨21, 14809, false, 186, 0, 100⟩, ⟨31, 29402, false, 131, 0, 100⟩, ⟨33, 31874, false, 122, 0, 100⟩] [⟨17, 13108, 0, 193, 187, 100⟩, ⟨19, 16349, 0, 172, 179, 100⟩, ⟨21, 19191, 0, 153, 171, 100⟩, ⟨31, 30999, 0, 109, 154, 100⟩, ⟨33, 32999, 0, 111, 155, 100⟩] (.global []), .active 517 678 [⟨17, 6881, false, 415, 448, 100⟩, ⟨19, 10859, false, 263, 153, 100⟩, ⟨21, 14837, false, 193, 17, 100⟩, ⟨31, 29402, false, 131, 0, 100⟩, ⟨33, 31874, false, 122, 0, 100⟩] [⟨17, 11152, 1, 274, 1, 100⟩, ⟨19, 14454, 0, 201, 116, 100⟩, ⟨21, 17696, 0, 185, 112, 100⟩, ⟨31, 30673, 0, 114, 91, 100⟩, ⟨33, 32999, 0, 107, 88, 100⟩] (.global []), .active 678 1000 [⟨17, 9773, false, 354, 277, 100⟩, ⟨19, 12701, false, 272, 157, 100⟩, ⟨21, 15629, false, 221, 82, 100⟩, ⟨31, 29402, false, 131, 0, 100⟩, ⟨33, 31874, false, 122, 0, 100⟩] [⟨17, 11152, 1, 274, 0, 100⟩, ⟨19, 14222, 1, 247, 0, 100⟩, ⟨21, 16997, 1, 222, 0, 100⟩, ⟨31, 29587, 0, 136, 27, 100⟩, ⟨33, 32031, 0, 125, 25, 100⟩] (.global []), .active 1000 0 [⟨17, 12259, false, 316, 194, 100⟩, ⟨19, 14711, false, 263, 141, 100⟩, ⟨21, 17163, false, 226, 103, 100⟩, ⟨31, 29422, false, 132, 9, 100⟩, ⟨33, 31874, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 31, [.active 0 0 [⟨15, 12011, false, 124, 0, 100⟩, ⟨17, 15485, false, 103, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨17, 12983, false, 149, 0, 100⟩, ⟨19, 16433, false, 132, 0, 100⟩, ⟨21, 19410, false, 116, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_17_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_17 6 10) 7581 1000 certsV3_17_6_10 = true := by decide +kernel

def certsV3_17_6_11 : ProfileV3CertsExt := [
  ([3, 3, 5, 7, 9, 11], .branchA [(7, 10, [.active 0 0 [⟨11, 7259, false, 131, 0, 100⟩, ⟨13, 11789, false, 91, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 17, [.active 0 0 [⟨13, 9946, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 11], .branchA [(7, 26, [.active 0 0 [⟨15, 11064, false, 152, 0, 100⟩, ⟨17, 14719, false, 1294, 0, 1000⟩, ⟨19, 17775, false, 109, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 40, [.active 0 0 [⟨17, 13872, false, 102, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 38, [.active 0 0 [⟨17, 11321, false, 131, 0, 100⟩, ⟨19, 15890, false, 112, 0, 100⟩, ⟨21, 19351, false, 95, 0, 100⟩] [] (.global [])]), (11, 61, [.active 0 0 [⟨21, 14511, false, 129, 0, 100⟩, ⟨23, 19001, false, 113, 0, 100⟩, ⟨25, 22550, false, 99, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 9], .branchA [(7, 31, [.active 0 0 [⟨17, 12834, false, 167, 0, 100⟩, ⟨19, 16259, false, 148, 0, 100⟩, ⟨21, 19206, false, 130, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 24, [.active 0 0 [⟨13, 10450, false, 112, 0, 100⟩, ⟨15, 14132, false, 85, 0, 100⟩] [] (.global [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 60, [.active 0 0 [⟨33, 29218, false, 178, 0, 100⟩, ⟨35, 31776, false, 170, 0, 100⟩, ⟨41, 39057, false, 147, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 37, [.active 0 0 [⟨17, 9566, false, 175, 0, 100⟩, ⟨21, 18026, false, 146, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 53, [.infeasLow 0 365 261 100, .active 365 682 [⟨21, 15562, false, 180, 0, 100⟩, ⟨31, 29735, false, 123, 0, 100⟩, ⟨33, 32200, false, 113, 0, 100⟩] [⟨17, 11504, 1, 259, 10, 100⟩, ⟨19, 14941, 0, 193, 113, 100⟩, ⟨21, 18062, 0, 176, 108, 100⟩, ⟨31, 30958, 0, 106, 87, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩] (.global [[2, 4]]), .active 682 1000 [⟨17, 10039, false, 326, 237, 100⟩, ⟨19, 13019, false, 251, 128, 100⟩, ⟨21, 16000, false, 205, 59, 100⟩, ⟨31, 29735, false, 123, 0, 100⟩, ⟨33, 32200, false, 113, 0, 100⟩] [⟨17, 11496, 1, 263, 0, 100⟩, ⟨19, 14511, 1, 235, 0, 100⟩, ⟨21, 17264, 1, 210, 0, 100⟩, ⟨31, 29900, 0, 127, 25, 100⟩, ⟨33, 32341, 0, 116, 23, 100⟩] (.global []), .active 1000 0 [⟨17, 12390, false, 296, 174, 100⟩, ⟨19, 14868, false, 246, 125, 100⟩, ⟨21, 17346, false, 211, 90, 100⟩, ⟨31, 29736, false, 123, 2, 100⟩, ⟨33, 32200, false, 113, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 31, [.active 0 0 [⟨15, 12640, false, 112, 0, 100⟩, ⟨17, 16005, false, 91, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨15, 8330, false, 159, 0, 100⟩, ⟨17, 13605, false, 140, 0, 100⟩, ⟨19, 16900, false, 122, 0, 100⟩, ⟨21, 19831, false, 106, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_17_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_17 6 11) 7581 1000 certsV3_17_6_11 = true := by decide +kernel

def certsV3_17_6_12 : ProfileV3CertsExt := [
  ([3, 3, 5, 7, 11, 11], .branchA [(7, 15, [.active 0 0 [⟨13, 10989, false, 114, 0, 100⟩, ⟨15, 14465, false, 84, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 40, [.active 0 0 [⟨15, 13852, false, 62, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 36, [.active 0 0 [⟨15, 11002, false, 100, 0, 100⟩, ⟨17, 15480, false, 78, 0, 100⟩] [] (.global [])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 60, [.active 0 0 [⟨33, 30616, false, 151, 0, 100⟩, ⟨35, 33082, false, 143, 0, 100⟩, ⟨41, 40228, false, 118, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 37, [.active 0 0 [⟨17, 13417, false, 143, 0, 100⟩, ⟨21, 19699, false, 109, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨19, 14345, false, 165, 0, 100⟩, ⟨21, 17734, false, 151, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_17_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_17 6 12) 7581 1000 certsV3_17_6_12 = true := by decide +kernel

def certsV3_17_7_9 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7, 9], .branchA [(7, 43, [.active 0 0 [⟨21, 15244, false, 1824, 0, 1000⟩, ⟨31, 29587, false, 127, 0, 100⟩, ⟨33, 32054, false, 117, 0, 100⟩, ⟨35, 34482, false, 108, 0, 100⟩] [] (.k2 [(0, 125, [(0, 1000, [(0, 250, [[1, 3]])])]), (125, 187, [(125, 1000, [(0, 250, [])])]), (187, 250, [(187, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7, 9], .branchA [(7, 35, [.active 0 0 [⟨17, 13337, false, 144, 0, 100⟩, ⟨19, 16694, false, 127, 0, 100⟩, ⟨21, 19643, false, 110, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 9], .branchA [(7, 44, [.active 0 0 [⟨19, 14258, false, 166, 0, 100⟩, ⟨21, 17672, false, 152, 0, 100⟩, ⟨29, 28523, false, 102, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7, 7], .branchA [(7, 41, [.active 0 0 [⟨17, 11103, false, 157, 0, 100⟩, ⟨21, 18529, false, 128, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 7], .branchA [(7, 49, [.active 0 0 [⟨15, 10044, false, 13965, 0, 10000⟩, ⟨17, 14264, false, 121, 0, 100⟩, ⟨19, 17480, false, 104, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_17_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_17 7 9) 7581 1000 certsV3_17_7_9 = true := by decide +kernel

def certsV3_17_7_10 : ProfileV3CertsExt := [
  ([7, 7, 7, 7, 7, 7, 9], .branchA [(7, 61, [.active 0 0 [⟨35, 30570, false, 189, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 9], .branchA [(7, 53, [.infeasLow 0 336 296 100, .active 336 502 [⟨21, 12170, false, 198, 0, 100⟩, ⟨33, 31171, false, 139, 0, 100⟩, ⟨35, 33615, false, 130, 0, 100⟩] [⟨19, 15679, 0, 190, 195, 100⟩, ⟨21, 18620, 0, 171, 187, 100⟩, ⟨33, 32999, 0, 111, 163, 100⟩, ⟨35, 34999, 0, 112, 164, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 62, [[1, 3]]), (62, 125, [[1, 3]]), (125, 250, [[1, 3]])])])]), .active 502 668 [⟨19, 9583, false, 332, 285, 100⟩, ⟨21, 13374, false, 238, 97, 100⟩, ⟨33, 31171, false, 139, 0, 100⟩, ⟨35, 33615, false, 130, 0, 100⟩] [⟨19, 13600, 1, 263, 17, 100⟩, ⟨21, 16844, 0, 202, 120, 100⟩, ⟨33, 32499, 0, 122, 96, 100⟩, ⟨35, 34877, 0, 112, 93, 100⟩] (.global []), .active 668 1000 [⟨19, 12065, false, 322, 226, 100⟩, ⟨21, 14897, false, 260, 135, 100⟩, ⟨33, 31171, false, 139, 0, 100⟩, ⟨35, 33615, false, 130, 0, 100⟩] [⟨19, 13581, 1, 270, 0, 100⟩, ⟨21, 16417, 1, 246, 0, 100⟩, ⟨33, 31371, 0, 144, 29, 100⟩, ⟨35, 33787, 0, 133, 27, 100⟩] (.global []), .active 1000 0 [⟨19, 14408, false, 303, 178, 100⟩, ⟨21, 16810, false, 259, 134, 100⟩, ⟨33, 31218, false, 140, 15, 100⟩, ⟨35, 33620, false, 130, 5, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 7], .branchA [(7, 52, [.infeasLow 0 311 310 100, .active 311 483 [⟨35, 32746, false, 143, 0, 100⟩] [⟨21, 17474, 0, 179, 186, 100⟩, ⟨35, 34999, 0, 106, 162, 100⟩] (.k1 []), .active 483 655 [⟨21, 11620, false, 297, 237, 100⟩, ⟨35, 32746, false, 143, 0, 100⟩] [⟨21, 15432, 1, 247, 10, 100⟩, ⟨35, 34093, 0, 127, 94, 100⟩] (.k1 []), .active 655 1000 [⟨21, 14057, false, 302, 212, 100⟩, ⟨35, 32746, false, 143, 0, 100⟩] [⟨21, 15424, 1, 251, 0, 100⟩, ⟨35, 33001, 1, 148, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16453, false, 291, 172, 100⟩, ⟨35, 32906, false, 146, 27, 100⟩] [] (.k1 [])]), (9, 103, [.active 0 0 [⟨35, 28778, false, 174, 0, 100⟩, ⟨49, 46964, false, 130, 0, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV3_17_7_10_ok : checkProfileSCConeV3Ultra 7 10 (scCapConeV3_17 7 10) 7581 1000 certsV3_17_7_10 = true := by decide +kernel

def certsV3_17_7_11 : ProfileV3CertsExt := [
  ([3, 3, 7, 9, 9, 9, 11], .branchA [(9, 57, [.active 0 0 [⟨19, 14753, false, 128, 0, 100⟩, ⟨21, 18421, false, 111, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 9, 11], .branchA [(7, 26, [.active 0 0 [⟨15, 12129, false, 133, 0, 100⟩, ⟨17, 15504, false, 109, 0, 100⟩, ⟨19, 18510, false, 90, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 11], .branchA [(7, 60, [.active 0 0 [⟨35, 30407, false, 191, 0, 100⟩] [] (.k1 [])])]),
  ([5, 7, 7, 7, 7, 7, 11], .branchA [(7, 53, [.infeasLow 0 333 300 100, .active 333 499 [⟨33, 31043, false, 142, 0, 100⟩, ⟨35, 33491, false, 133, 0, 100⟩] [⟨19, 15556, 0, 1928, 1977, 1000⟩, ⟨21, 18519, 0, 175, 190, 100⟩, ⟨33, 32999, 0, 111, 165, 100⟩, ⟨35, 34999, 0, 113, 166, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 125, [[1, 3]]), (125, 250, [[1, 3]])]), (667, 1000, [(0, 223, [])])])]), .active 499 666 [⟨19, 9358, false, 346, 313, 100⟩, ⟨21, 13123, false, 247, 114, 100⟩, ⟨33, 31043, false, 142, 0, 100⟩, ⟨35, 33491, false, 133, 0, 100⟩] [⟨19, 13474, 1, 268, 14, 100⟩, ⟨21, 16677, 0, 205, 122, 100⟩, ⟨33, 32398, 0, 125, 98, 100⟩, ⟨35, 34775, 0, 115, 95, 100⟩] (.global []), .active 666 1000 [⟨19, 11956, false, 331, 240, 100⟩, ⟨21, 14772, false, 268, 146, 100⟩, ⟨33, 31043, false, 142, 0, 100⟩, ⟨35, 33491, false, 133, 0, 100⟩] [⟨19, 13461, 1, 274, 0, 100⟩, ⟨21, 16312, 1, 250, 0, 100⟩, ⟨33, 31251, 0, 147, 29, 100⟩, ⟨35, 33670, 0, 137, 27, 100⟩] (.global []), .active 1000 0 [⟨19, 14358, false, 310, 185, 100⟩, ⟨21, 16751, false, 266, 140, 100⟩, ⟨33, 31110, false, 143, 18, 100⟩, ⟨35, 33503, false, 133, 8, 100⟩] [] (.global [])])]),
  ([3, 3, 9, 9, 9, 9, 9], .branchA [(9, 70, [.active 0 0 [⟨21, 17211, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 9, 9], .branchA [(7, 20, [.active 0 0 [⟨17, 13783, false, 150, 0, 100⟩, ⟨21, 19855, false, 112, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 9, 9], .branchA [(9, 104, [.active 0 0 [⟨19, 14845, false, 119, 0, 100⟩, ⟨21, 18550, false, 103, 0, 100⟩, ⟨23, 21775, false, 89, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 9], .branchA [(7, 44, [.infeasLow 0 304 343 100, .active 304 478 [⟨35, 32347, false, 159, 0, 100⟩] [⟨21, 17479, 0, 202, 215, 100⟩, ⟨35, 34999, 0, 113, 178, 100⟩] (.k1 []), .active 478 652 [⟨21, 11141, false, 344, 306, 100⟩, ⟨35, 32347, false, 159, 0, 100⟩] [⟨21, 15339, 1, 280, 14, 100⟩, ⟨35, 33873, 0, 145, 108, 100⟩] (.k1 []), .active 652 1000 [⟨21, 13795, false, 343, 254, 100⟩, ⟨35, 32347, false, 159, 0, 100⟩] [⟨21, 15327, 1, 286, 0, 100⟩, ⟨35, 32721, 1, 169, 1, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16291, false, 328, 199, 100⟩, ⟨35, 32582, false, 164, 35, 100⟩] [] (.k1 [])]), (9, 121, [.active 0 0 [⟨35, 27565, false, 183, 0, 100⟩, ⟨37, 30637, false, 177, 0, 100⟩, ⟨49, 46253, false, 142, 0, 100⟩, ⟨51, 48654, false, 137, 0, 100⟩, ⟨63, 62609, false, 107, 0, 100⟩, ⟨65, 64888, false, 102, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_17_7_11_ok : checkProfileSCConeV3Ultra 7 11 (scCapConeV3_17 7 11) 7581 1000 certsV3_17_7_11 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 18` (`k = 19`) -/

def certsV3_18_6_10 : ProfileV3CertsExt := [
  ([3, 3, 3, 9, 9, 9], .branchB333 []),
  ([3, 3, 5, 7, 9, 9], .branchA [(7, 14, [.active 0 0 [⟨13, 11101, false, 111, 0, 100⟩, ⟨15, 14570, false, 81, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 9, 9], .branchA [(5, 11, [.active 0 0 [⟨13, 12361, false, 108, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 16, [.active 0 0 [⟨13, 8975, false, 138, 0, 100⟩, ⟨17, 16360, false, 88, 0, 100⟩] [] (.k2 [(0, 125, [(0, 1125, [(0, 500, [])])]), (125, 187, [(125, 1187, [(0, 500, [])])]), (187, 250, [(187, 1250, [(0, 500, [])])]), (250, 312, [(250, 1312, [(0, 500, [])])]), (312, 375, [(312, 1375, [(0, 500, [])])]), (375, 500, [(375, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 25, [.active 0 0 [⟨15, 10138, false, 164, 0, 100⟩, ⟨17, 14166, false, 142, 0, 100⟩, ⟨19, 17294, false, 122, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 5, 5, 5, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨13, 12151, false, 74, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨21, 14070, false, 191, 0, 100⟩, ⟨31, 29131, false, 138, 0, 100⟩, ⟨33, 31611, false, 128, 0, 100⟩, ⟨35, 34043, false, 119, 0, 100⟩] [] (.global [[1, 3]])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.active 0 0 [⟨31, 27524, false, 171, 0, 100⟩, ⟨33, 30101, false, 162, 0, 100⟩, ⟨39, 37421, false, 137, 0, 100⟩, ⟨41, 39779, false, 1294, 0, 1000⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 37, [.active 0 0 [⟨17, 12413, false, 157, 0, 100⟩, ⟨19, 16040, false, 140, 0, 100⟩, ⟨21, 19069, false, 124, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 48, [.infeasLow 0 390 235 100, .active 390 542 [⟨19, 13226, false, 176, 0, 100⟩, ⟨21, 16992, false, 163, 0, 100⟩, ⟨29, 28043, false, 113, 0, 100⟩, ⟨31, 30545, false, 103, 0, 100⟩] [⟨15, 10669, 0, 187, 171, 100⟩, ⟨17, 14333, 0, 164, 162, 100⟩, ⟨19, 17323, 0, 142, 154, 100⟩, ⟨21, 20083, 0, 123, 147, 100⟩, ⟨29, 28999, 0, 106, 141, 100⟩, ⟨31, 30999, 0, 108, 141, 100⟩] (.global [[0, 3, 5]]), .active 542 695 [⟨15, 4535, false, 526, 649, 100⟩, ⟨17, 8887, false, 269, 173, 100⟩, ⟨19, 13238, false, 180, 10, 100⟩, ⟨21, 16992, false, 163, 0, 100⟩, ⟨29, 28043, false, 113, 0, 100⟩, ⟨31, 30545, false, 103, 0, 100⟩] [⟨15, 8867, 1, 268, 0, 100⟩, ⟨17, 12455, 0, 192, 108, 100⟩, ⟨19, 15929, 0, 173, 102, 100⟩, ⟨21, 18861, 0, 154, 97, 100⟩, ⟨29, 28999, 0, 102, 82, 100⟩, ⟨31, 30999, 0, 104, 83, 100⟩] (.k2 [(0, 250, [(0, 1250, [(0, 500, [[0, 3]])])]), (250, 500, [(250, 1500, [(0, 500, [[3, 5]])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])]), .active 695 1000 [⟨15, 7674, false, 372, 308, 100⟩, ⟨17, 10788, false, 265, 153, 100⟩, ⟨19, 13903, false, 206, 68, 100⟩, ⟨21, 17017, false, 168, 14, 100⟩, ⟨29, 28043, false, 113, 0, 100⟩, ⟨31, 30545, false, 103, 0, 100⟩] [⟨15, 8867, 1, 268, 0, 100⟩, ⟨17, 12277, 1, 235, 0, 100⟩, ⟨19, 15194, 1, 207, 0, 100⟩, ⟨21, 17914, 1, 182, 0, 100⟩, ⟨29, 28192, 0, 116, 23, 100⟩, ⟨31, 30670, 0, 105, 21, 100⟩] (.global []), .active 1000 0 [⟨15, 10199, false, 312, 194, 100⟩, ⟨17, 12749, false, 250, 132, 100⟩, ⟨19, 15298, false, 208, 90, 100⟩, ⟨21, 17848, false, 178, 61, 100⟩, ⟨29, 28043, false, 113, 0, 100⟩, ⟨31, 30545, false, 103, 0, 100⟩] [] (.global [])]), (9, 61, [.active 0 0 [⟨29, 24945, false, 152, 0, 100⟩, ⟨31, 27801, false, 142, 0, 100⟩, ⟨37, 35694, false, 115, 0, 100⟩, ⟨39, 38206, false, 107, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 30, [.active 0 0 [⟨13, 10288, false, 106, 0, 100⟩, ⟨15, 14095, false, 81, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_18_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_18 6 10) 8956 1000 certsV3_18_6_10 = true := by decide +kernel

def certsV3_18_6_11 : ProfileV3CertsExt := [
  ([3, 3, 5, 7, 9, 11], .branchA [(7, 12, [.active 0 0 [⟨13, 10716, false, 122, 0, 100⟩, ⟨15, 14216, false, 91, 0, 100⟩] [] (.global [[0, 1]])]), (11, 46, [.active 0 0 [⟨19, 10803, false, 125, 0, 100⟩, ⟨21, 16885, false, 107, 0, 100⟩, ⟨23, 20726, false, 91, 0, 100⟩] [] (.global [[0, 1]])]), (9, 27, [.active 0 0 [⟨17, 13810, false, 112, 0, 100⟩, ⟨19, 17501, false, 91, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 22, [.active 0 0 [⟨13, 8232, false, 146, 0, 100⟩, ⟨17, 16035, false, 96, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 35, [.active 0 0 [⟨17, 11943, false, 126, 0, 100⟩, ⟨21, 19659, false, 90, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 56, [.active 0 0 [⟨19, 14355, false, 132, 0, 100⟩, ⟨21, 18124, false, 116, 0, 100⟩, ⟨23, 21340, false, 100, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 19, [.active 0 0 [⟨13, 12428, false, 68, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 30, [.active 0 0 [⟨13, 9014, false, 137, 0, 100⟩, ⟨15, 13133, false, 110, 0, 100⟩, ⟨17, 16380, false, 87, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨21, 17176, false, 160, 0, 100⟩, ⟨31, 30669, false, 1004, 0, 1000⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.active 0 0 [⟨21, 14109, false, 190, 0, 100⟩, ⟨31, 29144, false, 137, 0, 100⟩, ⟨33, 31623, false, 128, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 47, [.active 0 0 [⟨17, 12442, false, 156, 0, 100⟩, ⟨19, 16059, false, 139, 0, 100⟩, ⟨21, 19085, false, 123, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_18_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_18 6 11) 8956 1000 certsV3_18_6_11 = true := by decide +kernel

def certsV3_18_6_12 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 11, 11], .branchB333 []),
  ([3, 5, 5, 5, 11, 11], .branchA [(5, 14, [.active 0 0 [⟨13, 10680, false, 183, 0, 100⟩, ⟨15, 13622, false, 152, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 5, 11, 11], .branchA [(7, 13, [.active 0 0 [⟨11, 8955, false, 94, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 11], .branchA [(7, 12, [.active 0 0 [⟨13, 10716, false, 122, 0, 100⟩, ⟨15, 14216, false, 91, 0, 100⟩] [] (.global [[0, 1]])]), (11, 46, [.active 0 0 [⟨19, 10803, false, 125, 0, 100⟩, ⟨21, 16885, false, 107, 0, 100⟩, ⟨23, 20726, false, 91, 0, 100⟩] [] (.global [[0, 1]])]), (9, 27, [.active 0 0 [⟨17, 13810, false, 112, 0, 100⟩, ⟨19, 17501, false, 91, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 22, [.active 0 0 [⟨13, 8232, false, 146, 0, 100⟩, ⟨17, 16035, false, 96, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 35, [.active 0 0 [⟨17, 11943, false, 126, 0, 100⟩, ⟨21, 19659, false, 90, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 56, [.active 0 0 [⟨19, 14355, false, 132, 0, 100⟩, ⟨21, 18124, false, 116, 0, 100⟩, ⟨23, 21340, false, 100, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 19, [.active 0 0 [⟨13, 12428, false, 68, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 30, [.active 0 0 [⟨13, 9014, false, 137, 0, 100⟩, ⟨15, 13133, false, 110, 0, 100⟩, ⟨17, 16380, false, 87, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨21, 17176, false, 160, 0, 100⟩, ⟨31, 30669, false, 1004, 0, 1000⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.active 0 0 [⟨21, 14109, false, 190, 0, 100⟩, ⟨31, 29144, false, 137, 0, 100⟩, ⟨33, 31623, false, 128, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 47, [.active 0 0 [⟨17, 12442, false, 156, 0, 100⟩, ⟨19, 16059, false, 139, 0, 100⟩, ⟨21, 19085, false, 123, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_18_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_18 6 12) 8956 1000 certsV3_18_6_12 = true := by decide +kernel

def certsV3_18_6_13 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 11, 13], .branchB333 [(7, 15, [.active 0 0 [⟨9, 8292, false, 38, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 11, 13], .branchA [(5, 14, [.active 0 0 [⟨13, 10407, false, 193, 0, 100⟩, ⟨15, 13409, false, 162, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 5, 11, 13], .branchA [(7, 15, [.active 0 0 [⟨11, 8203, false, 113, 0, 100⟩, ⟨13, 12390, false, 75, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 13], .branchA [(7, 12, [.active 0 0 [⟨13, 10195, false, 137, 0, 100⟩, ⟨15, 13778, false, 104, 0, 100⟩] [] (.global [[0, 1]])]), (9, 30, [.active 0 0 [⟨17, 13030, false, 125, 0, 100⟩, ⟨19, 16876, false, 103, 0, 100⟩, ⟨21, 20176, false, 85, 0, 100⟩] [] (.global [])]), (13, 63, [.active 0 0 [⟨25, 19131, false, 117, 0, 100⟩, ⟨27, 23178, false, 103, 0, 100⟩, ⟨29, 26685, false, 91, 0, 100⟩, ⟨31, 29950, false, 81, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 25, [.active 0 0 [⟨17, 15623, false, 106, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 11], .branchA [(7, 15, [.active 0 0 [⟨11, 8921, false, 95, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 22, [.active 0 0 [⟨13, 11172, false, 96, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 59, [.active 0 0 [⟨15, 11045, false, 100, 0, 100⟩, ⟨17, 15510, false, 77, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 56, [.active 0 0 [⟨17, 13382, false, 109, 0, 100⟩, ⟨19, 17248, false, 90, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨17, 11860, false, 162, 0, 100⟩, ⟨21, 18779, false, 130, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.active 0 0 [⟨19, 12573, false, 181, 0, 100⟩, ⟨21, 16622, false, 168, 0, 100⟩, ⟨31, 30311, false, 109, 0, 100⟩, ⟨33, 32773, false, 100, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_18_6_13_ok : checkProfileSCConeV3Ultra 6 13 (scCapConeV3_18 6 13) 8956 1000 certsV3_18_6_13 = true := by decide +kernel

def certsV3_18_7_9 : ProfileV3CertsExt := [
  ([3, 5, 7, 7, 7, 7, 9], .branchA [(7, 42, [.active 0 0 [⟨17, 11919, false, 162, 0, 100⟩, ⟨19, 15730, false, 145, 0, 100⟩, ⟨21, 18808, false, 130, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 9], .branchA [(7, 51, [.infeasLow 0 383 242 100, .active 383 537 [⟨19, 12644, false, 180, 0, 100⟩, ⟨21, 16660, false, 167, 0, 100⟩, ⟨29, 27830, false, 119, 0, 100⟩, ⟨31, 30334, false, 108, 0, 100⟩] [⟨15, 10323, 0, 192, 175, 100⟩, ⟨17, 14132, 0, 169, 167, 100⟩, ⟨19, 17153, 0, 148, 158, 100⟩, ⟨21, 19921, 0, 128, 151, 100⟩, ⟨29, 28999, 0, 106, 143, 100⟩, ⟨31, 30999, 0, 108, 144, 100⟩] (.k2 [(0, 1000, [(0, 500, [(0, 375, [])]), (500, 750, [(0, 469, [[0, 5]])]), (750, 1000, [(0, 500, [[0, 5]])]), (1000, 2000, [(0, 500, [])])])]), .active 537 691 [⟨15, 4203, false, 587, 765, 100⟩, ⟨17, 8483, false, 291, 213, 100⟩, ⟨19, 12763, false, 193, 31, 100⟩, ⟨21, 16660, false, 167, 0, 100⟩, ⟨29, 27830, false, 119, 0, 100⟩, ⟨31, 30334, false, 108, 0, 100⟩] [⟨15, 8593, 1, 275, 0, 100⟩, ⟨17, 12130, 1, 233, 24, 100⟩, ⟨19, 15695, 0, 178, 105, 100⟩, ⟨21, 18665, 0, 160, 100, 100⟩, ⟨29, 28999, 0, 103, 83, 100⟩, ⟨31, 30999, 0, 105, 84, 100⟩] (.k2 [(0, 125, [(0, 1125, [(0, 500, [])])]), (125, 250, [(125, 1250, [(0, 500, [])])]), (250, 500, [(250, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])]), .active 691 1000 [⟨15, 7499, false, 395, 340, 100⟩, ⟨17, 10578, false, 280, 173, 100⟩, ⟨19, 13658, false, 217, 82, 100⟩, ⟨21, 16738, false, 177, 24, 100⟩, ⟨29, 27830, false, 119, 0, 100⟩, ⟨31, 30334, false, 108, 0, 100⟩] [⟨15, 8593, 1, 275, 0, 100⟩, ⟨17, 12081, 1, 243, 0, 100⟩, ⟨19, 15019, 1, 214, 0, 100⟩, ⟨21, 17745, 1, 189, 0, 100⟩, ⟨29, 27990, 0, 122, 24, 100⟩, ⟨31, 30469, 0, 1106, 221, 1000⟩] (.global []), .active 1000 0 [⟨15, 10120, false, 326, 208, 100⟩, ⟨17, 12650, false, 261, 142, 100⟩, ⟨19, 15180, false, 218, 99, 100⟩, ⟨21, 17710, false, 186, 68, 100⟩, ⟨29, 27830, false, 119, 0, 100⟩, ⟨31, 30334, false, 108, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7, 9], .branchA [(7, 33, [.active 0 0 [⟨13, 9774, false, 114, 0, 100⟩, ⟨15, 13714, false, 89, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨21, 17584, false, 144, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 7], .branchA [(7, 49, [.active 0 0 [⟨17, 13037, false, 140, 0, 100⟩, ⟨19, 16518, false, 123, 0, 100⟩, ⟨21, 19521, false, 108, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_18_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_18 7 9) 8956 1000 certsV3_18_7_9 = true := by decide +kernel

def certsV3_18_7_10 : ProfileV3CertsExt := [
  ([5, 7, 7, 7, 7, 7, 9], .branchA [(7, 60, [.active 0 0 [⟨33, 31006, false, 143, 0, 100⟩, ⟨35, 33455, false, 134, 0, 100⟩, ⟨41, 40585, false, 109, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7, 9], .branchA [(7, 36, [.active 0 0 [⟨17, 14092, false, 132, 0, 100⟩, ⟨21, 20199, false, 97, 0, 100⟩] [] (.global [])])]),
  ([7, 7, 7, 7, 7, 7, 7], .branchA [(7, 54, [.infeasLow 0 307 316 100, .active 307 480 [⟨35, 32573, false, 146, 0, 100⟩] [⟨21, 17296, 0, 182, 190, 100⟩, ⟨35, 34999, 0, 106, 163, 100⟩] (.k1 []), .active 480 653 [⟨21, 11347, false, 312, 267, 100⟩, ⟨35, 32573, false, 146, 0, 100⟩] [⟨21, 15270, 1, 253, 6, 100⟩, ⟨35, 33956, 0, 131, 95, 100⟩] (.k1 []), .active 653 1000 [⟨21, 13923, false, 313, 228, 100⟩, ⟨35, 32573, false, 146, 0, 100⟩] [⟨21, 15267, 1, 255, 0, 100⟩, ⟨35, 32871, 1, 153, 0, 100⟩] (.k1 []), .active 1000 0 [⟨21, 16390, false, 300, 181, 100⟩, ⟨35, 32780, false, 150, 31, 100⟩] [] (.k1 [])]), (9, 117, [.active 0 0 [⟨35, 28438, false, 177, 0, 100⟩, ⟨49, 46756, false, 134, 0, 100⟩] [] (.k1 [])])])
]
theorem scCapConeV3_18_7_10_ok : checkProfileSCConeV3Ultra 7 10 (scCapConeV3_18 7 10) 8956 1000 certsV3_18_7_10 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 19` (`k = 20`) -/

def certsV3_19_6_10 : ProfileV3CertsExt := [
  ([3, 3, 3, 9, 9, 9], .branchB333 []),
  ([3, 3, 5, 7, 9, 9], .branchA [(7, 12, [.active 0 0 [⟨13, 10509, false, 128, 0, 100⟩, ⟨15, 14036, false, 96, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 21, [.active 0 0 [⟨13, 7669, false, 150, 0, 100⟩, ⟨17, 15867, false, 100, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 31, [.active 0 0 [⟨15, 8908, false, 174, 0, 100⟩, ⟨17, 13653, false, 153, 0, 100⟩, ⟨19, 16874, false, 133, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨13, 11436, false, 90, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 339 292 100, .active 339 421 [⟨21, 12847, false, 196, 0, 100⟩, ⟨31, 28797, false, 1455, 0, 1000⟩, ⟨33, 31290, false, 136, 0, 100⟩, ⟨35, 33730, false, 127, 0, 100⟩] [⟨17, 13987, 0, 180, 250, 100⟩, ⟨21, 19768, 0, 138, 231, 100⟩, ⟨31, 30999, 0, 111, 218, 100⟩, ⟨33, 32999, 0, 113, 219, 100⟩, ⟨35, 34999, 0, 115, 219, 100⟩] (.global [[1, 3]]), .active 421 462 [⟨17, 1099, false, 2398, 5232, 100⟩, ⟨21, 12897, false, 204, 22, 100⟩, ⟨31, 28797, false, 1455, 0, 1000⟩, ⟨33, 31290, false, 136, 0, 100⟩, ⟨35, 33730, false, 127, 0, 100⟩] [⟨17, 13192, 0, 195, 224, 100⟩, ⟨21, 19227, 0, 154, 207, 100⟩, ⟨31, 30999, 0, 110, 187, 100⟩, ⟨33, 32999, 0, 112, 188, 100⟩, ⟨35, 34999, 0, 113, 189, 100⟩] (.k2 [(0, 125, [(0, 333, [(0, 55, [[1, 3]]), (55, 111, [[1, 3]]), (111, 223, [[1, 3]])]), (333, 667, [(0, 250, [])]), (667, 1000, [(0, 223, [])])]), (125, 250, [(125, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 462 504 [⟨17, 4175, false, 692, 1082, 100⟩, ⟨21, 13210, false, 219, 58, 100⟩, ⟨31, 28797, false, 1455, 0, 1000⟩, ⟨33, 31290, false, 136, 0, 100⟩, ⟨35, 33730, false, 127, 0, 100⟩] [⟨17, 12321, 0, 206, 200, 100⟩, ⟨21, 18723, 0, 168, 185, 100⟩, ⟨31, 30999, 0, 109, 161, 100⟩, ⟨33, 32999, 0, 111, 162, 100⟩, ⟨35, 34999, 0, 112, 163, 100⟩] (.global []), .active 504 669 [⟨17, 5951, false, 525, 668, 100⟩, ⟨21, 13604, false, 230, 82, 100⟩, ⟨31, 28797, false, 1455, 0, 1000⟩, ⟨33, 31290, false, 136, 0, 100⟩, ⟨35, 33730, false, 127, 0, 100⟩] [⟨17, 10490, 1, 293, 0, 100⟩, ⟨21, 17003, 0, 199, 119, 100⟩, ⟨31, 30193, 0, 130, 98, 100⟩, ⟨33, 32599, 0, 119, 95, 100⟩, ⟨35, 34979, 0, 109, 92, 100⟩] (.global []), .active 669 1000 [⟨17, 9311, false, 409, 357, 100⟩, ⟨21, 15009, false, 254, 125, 100⟩, ⟨31, 28797, false, 1455, 0, 1000⟩, ⟨33, 31290, false, 136, 0, 100⟩, ⟨35, 33730, false, 127, 0, 100⟩] [⟨17, 10490, 1, 293, 0, 100⟩, ⟨21, 16516, 1, 242, 0, 100⟩, ⟨31, 29055, 1, 152, 5, 100⟩, ⟨33, 31482, 0, 141, 28, 100⟩, ⟨35, 33896, 0, 130, 26, 100⟩] (.global []), .active 1000 0 [⟨17, 12047, false, 355, 230, 100⟩, ⟨21, 16866, false, 253, 129, 100⟩, ⟨31, 28913, false, 148, 23, 100⟩, ⟨33, 31322, false, 136, 12, 100⟩, ⟨35, 33732, false, 127, 2, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨17, 11582, false, 165, 0, 100⟩, ⟨19, 15537, false, 149, 0, 100⟩, ⟨21, 18649, false, 133, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.infeasLow 0 379 246 100, .active 379 534 [⟨19, 12230, false, 183, 0, 100⟩, ⟨21, 16449, false, 170, 0, 100⟩, ⟨29, 27702, false, 122, 0, 100⟩, ⟨31, 30208, false, 111, 0, 100⟩] [⟨15, 10093, 0, 195, 178, 100⟩, ⟨17, 14009, 0, 173, 169, 100⟩, ⟨19, 17051, 0, 151, 161, 100⟩, ⟨21, 19825, 0, 131, 154, 100⟩, ⟨29, 28999, 0, 107, 145, 100⟩, ⟨31, 30999, 0, 108, 145, 100⟩] (.global [[0, 5]]), .active 534 689 [⟨15, 4008, false, 628, 843, 100⟩, ⟨17, 8247, false, 305, 239, 100⟩, ⟨19, 12485, false, 202, 45, 100⟩, ⟨21, 16449, false, 170, 0, 100⟩, ⟨29, 27702, false, 122, 0, 100⟩, ⟨31, 30208, false, 111, 0, 100⟩] [⟨15, 8420, 1, 279, 0, 100⟩, ⟨17, 11999, 1, 238, 21, 100⟩, ⟨19, 15546, 0, 182, 107, 100⟩, ⟨21, 18542, 0, 164, 102, 100⟩, ⟨29, 28916, 0, 105, 85, 100⟩, ⟨31, 30999, 0, 105, 85, 100⟩] (.global [[0, 4], [3, 5]]), .active 689 1000 [⟨15, 7401, false, 409, 359, 100⟩, ⟨17, 10460, false, 289, 186, 100⟩, ⟨19, 13518, false, 224, 91, 100⟩, ⟨21, 16576, false, 182, 31, 100⟩, ⟨29, 27702, false, 122, 0, 100⟩, ⟨31, 30208, false, 111, 0, 100⟩] [⟨15, 8420, 1, 279, 0, 100⟩, ⟨17, 11961, 1, 247, 0, 100⟩, ⟨19, 14913, 1, 219, 0, 100⟩, ⟨21, 17644, 1, 194, 0, 100⟩, ⟨29, 27869, 0, 125, 25, 100⟩, ⟨31, 30348, 0, 114, 23, 100⟩] (.global []), .active 1000 0 [⟨15, 10074, false, 335, 216, 100⟩, ⟨17, 12592, false, 268, 149, 100⟩, ⟨19, 15111, false, 223, 104, 100⟩, ⟨21, 17630, false, 191, 72, 100⟩, ⟨29, 27704, false, 122, 3, 100⟩, ⟨31, 30208, false, 111, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 35, [.active 0 0 [⟨13, 9436, false, 119, 0, 100⟩, ⟨15, 13488, false, 94, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_19_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_19 6 10) 10431 1000 certsV3_19_6_10 = true := by decide +kernel

def certsV3_19_6_11 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 9, 11], .branchB333 []),
  ([3, 5, 5, 5, 9, 11], .branchA [(5, 14, [.active 0 0 [⟨13, 10752, false, 180, 0, 100⟩, ⟨15, 13679, false, 149, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 5, 9, 11], .branchA [(7, 13, [.active 0 0 [⟨11, 9155, false, 89, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 28, [.active 0 0 [⟨17, 13593, false, 154, 0, 100⟩, ⟨21, 19715, false, 116, 0, 100⟩] [] (.global [])]), (11, 60, [.active 0 0 [⟨25, 16913, false, 157, 0, 100⟩, ⟨27, 21250, false, 145, 0, 100⟩, ⟨29, 24691, false, 134, 0, 100⟩, ⟨31, 27788, false, 123, 0, 100⟩, ⟨33, 30701, false, 113, 0, 100⟩, ⟨35, 33501, false, 104, 0, 100⟩, ⟨37, 36226, false, 95, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 7, 11], .branchA [(7, 20, [.active 0 0 [⟨13, 11359, false, 92, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 11], .branchA [(7, 30, [.active 0 0 [⟨15, 12321, false, 129, 0, 100⟩, ⟨17, 15661, false, 105, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 3, 9, 9, 9], .branchB333 []),
  ([3, 3, 5, 7, 9, 9], .branchA [(9, 36, [.active 0 0 [⟨17, 13651, false, 106, 0, 100⟩, ⟨19, 17464, false, 86, 0, 100⟩] [] (.global [])]), (7, 12, [.active 0 0 [⟨13, 10854, false, 118, 0, 100⟩, ⟨15, 14340, false, 88, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 5, 5, 5, 9, 9], .branchA [(5, 11, [.active 0 0 [⟨13, 12240, false, 113, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 18, [.active 0 0 [⟨13, 8528, false, 143, 0, 100⟩, ⟨17, 16150, false, 93, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨15, 9707, false, 169, 0, 100⟩, ⟨17, 13955, false, 147, 0, 100⟩, ⟨19, 17118, false, 126, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨13, 11844, false, 81, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨21, 13620, false, 193, 0, 100⟩, ⟨31, 28991, false, 141, 0, 100⟩, ⟨33, 31477, false, 131, 0, 100⟩, ⟨35, 33912, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨17, 12089, false, 160, 0, 100⟩, ⟨19, 15833, false, 144, 0, 100⟩, ⟨21, 18894, false, 128, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨19, 12847, false, 179, 0, 100⟩, ⟨21, 16771, false, 166, 0, 100⟩, ⟨29, 27900, false, 117, 0, 100⟩, ⟨31, 30403, false, 107, 0, 100⟩] [] (.global [[0, 5]])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 35, [.active 0 0 [⟨13, 9948, false, 1115, 0, 1000⟩, ⟨15, 13837, false, 87, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_19_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_19 6 11) 10431 1000 certsV3_19_6_11 = true := by decide +kernel

def certsV3_19_6_12 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 11, 11], .branchB333 [(11, 62, [.infeasLow 0 729 56 100, .active 729 796 [⟨17, 15300, false, 58, 0, 100⟩] [⟨15, 12907, 0, 594, 457, 1000⟩, ⟨17, 16999, 0, 49, 43, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])]), (1000, 1500, [(0, 1000, [])]), (1500, 1750, [(0, 500, [])]), (1750, 2000, [(0, 250, [])])]), .active 796 864 [⟨15, 7841, false, 946, 193, 1000⟩, ⟨17, 15300, false, 58, 0, 100⟩] [⟨15, 11486, 0, 73, 36, 100⟩, ⟨17, 16812, 0, 494, 303, 1000⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 864 1000 [⟨13, 1043, false, 792, 831, 100⟩, ⟨15, 8819, false, 94, 23, 100⟩, ⟨17, 15300, false, 58, 0, 100⟩] [⟨15, 10330, 1, 88, 0, 100⟩, ⟨17, 15550, 0, 59, 12, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 1000 0 [⟨13, 5100, false, 174, 115, 100⟩, ⟨15, 10201, false, 87, 28, 100⟩, ⟨17, 15300, false, 58, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])]), (9, 27, [.active 0 0 [⟨13, 10765, false, 74, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 11, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 9667, false, 214, 0, 100⟩, ⟨15, 12890, false, 185, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨17, 14668, false, 131, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 9], .branchA [(9, 48, [.active 0 0 [⟨15, 11294, false, 97, 0, 100⟩, ⟨17, 15687, false, 75, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 18, [.active 0 0 [⟨13, 10376, false, 1137, 0, 1000⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 9], .branchA [(7, 28, [.active 0 0 [⟨15, 11462, false, 146, 0, 100⟩, ⟨17, 14994, false, 122, 0, 100⟩, ⟨19, 18026, false, 102, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨21, 15490, false, 180, 0, 100⟩, ⟨31, 29700, false, 124, 0, 100⟩, ⟨33, 32166, false, 114, 0, 100⟩, ⟨35, 34593, false, 105, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨15, 7849, false, 160, 0, 100⟩, ⟨17, 13543, false, 141, 0, 100⟩, ⟨19, 16852, false, 123, 0, 100⟩, ⟨21, 19787, false, 107, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨19, 14480, false, 164, 0, 100⟩, ⟨21, 17832, false, 149, 0, 100⟩, ⟨29, 28645, false, 99, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_19_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_19 6 12) 10431 1000 certsV3_19_6_12 = true := by decide +kernel

def certsV3_19_6_13 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 11, 13], .branchB333 [(9, 24, [.active 0 0 [⟨13, 10657, false, 76, 0, 100⟩] [] (.k2 [(0, 1000, [(1000, 2000, [(0, 250, [])])])])]), (11, 58, [.active 0 0 [⟨15, 8576, false, 87, 0, 100⟩, ⟨17, 15413, false, 60, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])]), (13, 107, [.active 0 0 [⟨19, 14895, false, 70, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 30, [.active 0 0 [⟨17, 14633, false, 131, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 11, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 11102, false, 166, 0, 100⟩, ⟨15, 13971, false, 135, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨13, 9655, false, 128, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨21, 17858, false, 149, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨17, 13385, false, 144, 0, 100⟩, ⟨19, 16730, false, 126, 0, 100⟩, ⟨21, 19676, false, 110, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_19_6_13_ok : checkProfileSCConeV3Ultra 6 13 (scCapConeV3_19 6 13) 10431 1000 certsV3_19_6_13 = true := by decide +kernel

def certsV3_19_7_9 : ProfileV3CertsExt := [
  ([3, 5, 7, 7, 7, 7, 9], .branchA [(7, 47, [.active 0 0 [⟨19, 13622, false, 173, 0, 100⟩, ⟨21, 17241, false, 159, 0, 100⟩, ⟨29, 28211, false, 109, 0, 100⟩, ⟨31, 30713, false, 99, 0, 100⟩] [] (.global [[3, 5]])])]),
  ([3, 3, 7, 7, 7, 7, 9], .branchA [(7, 22, [.active 0 0 [⟨13, 10667, false, 99, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7, 9], .branchA [(7, 32, [.active 0 0 [⟨15, 11575, false, 131, 0, 100⟩, ⟨17, 15155, false, 110, 0, 100⟩, ⟨19, 18232, false, 92, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7, 9], .branchA [(7, 47, [.active 0 0 [⟨17, 12536, false, 155, 0, 100⟩, ⟨19, 16122, false, 138, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7, 7], .branchA [(7, 46, [.active 0 0 [⟨15, 8681, false, 147, 0, 100⟩, ⟨17, 13745, false, 130, 0, 100⟩, ⟨19, 17055, false, 113, 0, 100⟩, ⟨21, 20009, false, 98, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨19, 14611, false, 152, 0, 100⟩, ⟨21, 17968, false, 138, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_19_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_19 7 9) 10431 1000 certsV3_19_7_9 = true := by decide +kernel

/-! ### Kernel Verification of Tightened `SpecConeV3` Cells for `n = 20` (`k = 21`) -/

def certsV3_20_6_10 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 26, [.active 0 0 [⟨17, 14818, false, 127, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 7, 9], .branchA [(9, 58, [.active 0 0 [⟨15, 13360, false, 69, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨31, 28022, false, 162, 0, 100⟩, ⟨33, 30561, false, 153, 0, 100⟩, ⟨35, 33030, false, 144, 0, 100⟩] [] (.global [[1, 3]])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨19, 14238, false, 166, 0, 100⟩, ⟨21, 17658, false, 152, 0, 100⟩, ⟨29, 28512, false, 102, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 23, [.active 0 0 [⟨13, 11317, false, 86, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨21, 14977, false, 185, 0, 100⟩, ⟨29, 26942, false, 140, 0, 100⟩, ⟨31, 29471, false, 130, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 33, [.active 0 0 [⟨15, 12145, false, 121, 0, 100⟩, ⟨17, 15592, false, 100, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7], .branchA [(7, 51, [.active 0 0 [⟨17, 13118, false, 148, 0, 100⟩, ⟨19, 16531, false, 130, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_20_6_10_ok : checkProfileSCConeV3Ultra 6 10 (scCapConeV3_20 6 10) 12008 1000 certsV3_20_6_10 = true := by decide +kernel

def certsV3_20_6_11 : ProfileV3CertsExt := [
  ([3, 3, 3, 7, 9, 11], .branchB333 []),
  ([3, 5, 5, 5, 9, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 10170, false, 200, 0, 100⟩, ⟨15, 13235, false, 170, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 31, [.active 0 0 [⟨17, 12527, false, 172, 0, 100⟩, ⟨21, 19022, false, 135, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 7, 11], .branchA [(7, 17, [.active 0 0 [⟨13, 10108, false, 119, 0, 100⟩, ⟨15, 13860, false, 92, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 11], .branchA [(7, 28, [.active 0 0 [⟨15, 11216, false, 150, 0, 100⟩, ⟨17, 14821, false, 127, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 9], .branchA [(9, 42, [.active 0 0 [⟨17, 11639, false, 128, 0, 100⟩, ⟨19, 16062, false, 109, 0, 100⟩, ⟨21, 19501, false, 92, 0, 100⟩] [] (.global [[0, 1]])]), (11, 52, [.active 0 0 [⟨21, 14854, false, 127, 0, 100⟩, ⟨23, 19216, false, 111, 0, 100⟩, ⟨25, 22738, false, 97, 0, 100⟩, ⟨27, 25959, false, 844, 0, 1000⟩] [] (.global [[0, 10]])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨17, 15296, false, 115, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨31, 28382, false, 154, 0, 100⟩, ⟨33, 30898, false, 145, 0, 100⟩, ⟨35, 33352, false, 136, 0, 100⟩] [] (.global [[1, 3]])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨17, 10054, false, 174, 0, 100⟩, ⟨19, 14871, false, 159, 0, 100⟩, ⟨21, 18123, false, 144, 0, 100⟩, ⟨29, 28878, false, 94, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 23, [.active 0 0 [⟨13, 12104, false, 71, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨21, 15708, false, 178, 0, 100⟩, ⟨29, 27291, false, 132, 0, 100⟩, ⟨31, 29807, false, 121, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨13, 7980, false, 134, 0, 100⟩, ⟨15, 12770, false, 109, 0, 100⟩, ⟨17, 16119, false, 88, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7], .branchA [(7, 51, [.active 0 0 [⟨15, 8861, false, 157, 0, 100⟩, ⟨17, 13730, false, 138, 0, 100⟩, ⟨19, 16999, false, 120, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_20_6_11_ok : checkProfileSCConeV3Ultra 6 11 (scCapConeV3_20 6 11) 12008 1000 certsV3_20_6_11 = true := by decide +kernel

def certsV3_20_6_12 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 11], .branchA [(5, 10, [.active 0 0 [⟨11, 9500, false, 134, 0, 100⟩, ⟨13, 12560, false, 99, 0, 100⟩] [] (.global [[0, 1]])]), (11, 53, [.active 0 0 [⟨25, 21265, false, 117, 0, 100⟩, ⟨27, 24584, false, 104, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 3, 7, 9, 11], .branchB333 []),
  ([3, 5, 5, 5, 9, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 10170, false, 200, 0, 100⟩, ⟨15, 13235, false, 170, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 31, [.active 0 0 [⟨17, 12527, false, 172, 0, 100⟩, ⟨21, 19022, false, 135, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 7, 11], .branchA [(7, 17, [.active 0 0 [⟨13, 10108, false, 119, 0, 100⟩, ⟨15, 13860, false, 92, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 11], .branchA [(7, 28, [.active 0 0 [⟨15, 11216, false, 150, 0, 100⟩, ⟨17, 14821, false, 127, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 9], .branchA [(9, 42, [.active 0 0 [⟨17, 11639, false, 128, 0, 100⟩, ⟨19, 16062, false, 109, 0, 100⟩, ⟨21, 19501, false, 92, 0, 100⟩] [] (.global [[0, 1]])]), (11, 52, [.active 0 0 [⟨21, 14854, false, 127, 0, 100⟩, ⟨23, 19216, false, 111, 0, 100⟩, ⟨25, 22738, false, 97, 0, 100⟩, ⟨27, 25959, false, 844, 0, 1000⟩] [] (.global [[0, 10]])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨17, 15296, false, 115, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨31, 28382, false, 154, 0, 100⟩, ⟨33, 30898, false, 145, 0, 100⟩, ⟨35, 33352, false, 136, 0, 100⟩] [] (.global [[1, 3]])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨17, 10054, false, 174, 0, 100⟩, ⟨19, 14871, false, 159, 0, 100⟩, ⟨21, 18123, false, 144, 0, 100⟩, ⟨29, 28878, false, 94, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 23, [.active 0 0 [⟨13, 12104, false, 71, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨21, 15708, false, 178, 0, 100⟩, ⟨29, 27291, false, 132, 0, 100⟩, ⟨31, 29807, false, 121, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨13, 7980, false, 134, 0, 100⟩, ⟨15, 12770, false, 109, 0, 100⟩, ⟨17, 16119, false, 88, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7], .branchA [(7, 51, [.active 0 0 [⟨15, 8861, false, 157, 0, 100⟩, ⟨17, 13730, false, 138, 0, 100⟩, ⟨19, 16999, false, 120, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_20_6_12_ok : checkProfileSCConeV3Ultra 6 12 (scCapConeV3_20 6 12) 12008 1000 certsV3_20_6_12 = true := by decide +kernel

def certsV3_20_6_13 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 9158, false, 149, 0, 100⟩, ⟨13, 12256, false, 112, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 3, 3, 7, 9, 13], .branchB333 [(9, 24, [.active 0 0 [⟨13, 10840, false, 64, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 5, 7, 7, 13], .branchA [(7, 20, [.active 0 0 [⟨13, 9282, false, 134, 0, 100⟩, ⟨15, 13290, false, 106, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 7, 13], .branchA [(5, 11, [.active 0 0 [⟨13, 11823, false, 133, 0, 100⟩, ⟨15, 14635, false, 103, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([3, 3, 5, 5, 11, 11], .branchA [(5, 10, [.active 0 0 [⟨11, 10653, false, 85, 0, 100⟩] [] (.global [])]), (11, 49, [.active 0 0 [⟨19, 11213, false, 123, 0, 100⟩, ⟨21, 16998, false, 105, 0, 100⟩, ⟨25, 24224, false, 77, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 5, 9, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 11210, false, 161, 0, 100⟩, ⟨15, 14065, false, 130, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 31, [.active 0 0 [⟨17, 14391, false, 137, 0, 100⟩, ⟨21, 20339, false, 99, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 7, 11], .branchA [(7, 24, [.active 0 0 [⟨11, 8078, false, 99, 0, 100⟩, ⟨13, 12505, false, 67, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 5, 7, 9, 9], .branchA [(9, 63, [.active 0 0 [⟨15, 10456, false, 106, 0, 100⟩, ⟨17, 15130, false, 83, 0, 100⟩] [] (.global [])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨13, 9951, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨21, 15069, false, 184, 0, 100⟩, ⟨31, 29510, false, 129, 0, 100⟩, ⟨33, 31979, false, 119, 0, 100⟩, ⟨35, 34407, false, 110, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨17, 13193, false, 147, 0, 100⟩, ⟨19, 16586, false, 129, 0, 100⟩, ⟨21, 19546, false, 113, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨19, 14101, false, 168, 0, 100⟩, ⟨21, 17562, false, 154, 0, 100⟩, ⟨29, 28441, false, 104, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_20_6_13_ok : checkProfileSCConeV3Ultra 6 13 (scCapConeV3_20 6 13) 12008 1000 certsV3_20_6_13 = true := by decide +kernel

def certsV3_20_7_9 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 7, 9], .branchA [(7, 26, [.active 0 0 [⟨17, 15559, false, 101, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7, 9], .branchA [(7, 36, [.active 0 0 [⟨17, 13077, false, 148, 0, 100⟩, ⟨19, 16501, false, 131, 0, 100⟩, ⟨21, 19470, false, 114, 0, 100⟩] [] (.global [[0, 1]])])]),
  ([5, 5, 5, 5, 7, 7, 9], .branchA [(7, 52, [.infeasLow 0 400 225 100, .active 400 550 [⟨19, 13973, false, 169, 0, 100⟩, ⟨27, 25825, false, 116, 0, 100⟩, ⟨29, 28377, false, 105, 0, 100⟩] [⟨15, 11141, 0, 179, 163, 100⟩, ⟨17, 14636, 0, 155, 155, 100⟩, ⟨19, 17586, 0, 133, 147, 100⟩, ⟨27, 26999, 0, 104, 136, 100⟩, ⟨29, 28999, 0, 106, 137, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [[3, 4]]), (250, 500, [])]), (1000, 2000, [(0, 500, [])])])]), .active 550 700 [⟨15, 5078, false, 446, 498, 100⟩, ⟨17, 9547, false, 237, 119, 100⟩, ⟨19, 13973, false, 169, 0, 100⟩, ⟨27, 25825, false, 116, 0, 100⟩, ⟨29, 28377, false, 105, 0, 100⟩] [⟨15, 9266, 1, 257, 0, 100⟩, ⟨17, 12972, 0, 184, 104, 100⟩, ⟨19, 16287, 0, 164, 98, 100⟩, ⟨27, 26999, 0, 100, 80, 100⟩, ⟨29, 28999, 0, 102, 81, 100⟩] (.k2 [(0, 250, [(0, 1250, [(0, 500, [])])]), (250, 375, [(250, 1375, [(0, 500, [])])]), (375, 437, [(375, 1437, [(0, 500, [])])]), (437, 500, [(437, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [[3, 4]])])])]), .active 700 1000 [⟨15, 7943, false, 340, 263, 100⟩, ⟨17, 11120, false, 243, 124, 100⟩, ⟨19, 14298, false, 189, 47, 100⟩, ⟨27, 25825, false, 116, 0, 100⟩, ⟨29, 28377, false, 105, 0, 100⟩] [⟨15, 9266, 1, 257, 0, 100⟩, ⟨17, 12576, 1, 224, 0, 100⟩, ⟨19, 15467, 1, 195, 0, 100⟩, ⟨27, 25986, 0, 119, 24, 100⟩, ⟨29, 28510, 0, 107, 21, 100⟩] (.global []), .active 1000 0 [⟨15, 10330, false, 291, 175, 100⟩, ⟨17, 12912, false, 233, 117, 100⟩, ⟨19, 15495, false, 194, 78, 100⟩, ⟨27, 25825, false, 116, 0, 100⟩, ⟨29, 28377, false, 105, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7, 7], .branchA [(7, 51, [.active 0 0 [⟨17, 10554, false, 160, 0, 100⟩, ⟨19, 15101, false, 146, 0, 100⟩, ⟨21, 18340, false, 132, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7, 7], .branchA [(7, 42, [.active 0 0 [⟨13, 8766, false, 119, 0, 100⟩, ⟨15, 13179, false, 96, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨15, 9524, false, 143, 0, 100⟩, ⟨17, 14026, false, 125, 0, 100⟩, ⟨19, 17282, false, 108, 0, 100⟩, ⟨21, 20222, false, 93, 0, 100⟩] [] (.global [])])])
]
theorem scCapConeV3_20_7_9_ok : checkProfileSCConeV3Ultra 7 9 (scCapConeV3_20 7 9) 12008 1000 certsV3_20_7_9 = true := by decide +kernel


/-! ### Pure-Kernel `decide +kernel` Audits (`scCapConeV3_{15..20}_audit`) -/

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 15` (`k = 16`). -/
theorem scCapConeV3_15_audit : scCapConeV3_15 6 8 = 16276 ∧ scCapConeV3_15 6 9 = 24987 ∧ scCapConeV3_15 6 10 = 32838 ∧ scCapConeV3_15 6 11 = 37808 ∧ scCapConeV3_15 6 12 = 44101 ∧ scCapConeV3_15 7 9 = 231114 ∧ scCapConeV3_15 7 10 = 335071 := by decide +kernel

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 16` (`k = 17`). -/
theorem scCapConeV3_16_audit : scCapConeV3_16 6 8 = 14902 ∧ scCapConeV3_16 6 9 = 22471 ∧ scCapConeV3_16 6 10 = 29413 ∧ scCapConeV3_16 6 11 = 29522 ∧ scCapConeV3_16 6 12 = 29522 ∧ scCapConeV3_16 7 9 = 202234 ∧ scCapConeV3_16 7 10 = 295105 := by decide +kernel

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 17` (`k = 18`). -/
theorem scCapConeV3_17_audit : scCapConeV3_17 6 10 = 23241 ∧ scCapConeV3_17 6 11 = 24154 ∧ scCapConeV3_17 6 12 = 28064 ∧ scCapConeV3_17 7 9 = 179499 ∧ scCapConeV3_17 7 10 = 269420 ∧ scCapConeV3_17 7 11 = 324361 := by decide +kernel

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 18` (`k = 19`). -/
theorem scCapConeV3_18_audit : scCapConeV3_18 6 10 = 18922 ∧ scCapConeV3_18 6 11 = 22560 ∧ scCapConeV3_18 6 12 = 22560 ∧ scCapConeV3_18 6 13 = 25803 ∧ scCapConeV3_18 7 9 = 166307 ∧ scCapConeV3_18 7 10 = 264236 := by decide +kernel

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 19` (`k = 20`). -/
theorem scCapConeV3_19_audit : scCapConeV3_19 6 10 = 18216 ∧ scCapConeV3_19 6 11 = 18623 ∧ scCapConeV3_19 6 12 = 20208 ∧ scCapConeV3_19 6 13 = 23815 ∧ scCapConeV3_19 7 9 = 145738 := by decide +kernel

/-- Pure-kernel `decide +kernel` audit of all tightened `SpecConeV3` cells for `n = 20` (`k = 21`). -/
theorem scCapConeV3_20_audit : scCapConeV3_20 6 10 = 16734 ∧ scCapConeV3_20 6 11 = 17396 ∧ scCapConeV3_20 6 12 = 17396 ∧ scCapConeV3_20 6 13 = 19768 ∧ scCapConeV3_20 7 9 = 126198 := by decide +kernel


/-! ### Universal Table Dominance & Drop-In `rankR_det_le_scCapConeV3_{15..20}` Soundness Theorems -/

def checkDominatesRowV3 (n maxR : ℕ) (fNew fOld : ℕ → ℕ → ℕ) : Bool :=
  (List.range (maxR + 1 - 4)).all fun dr =>
    let r := dr + 4
    (List.range (n - r)).all fun da =>
      let a := da + (r + 1)
      decide (fNew r a ≤ fOld r a)

private lemma checkDominatesRowV3_sound {n maxR : ℕ} {fNew fOld : ℕ → ℕ → ℕ}
    (h : checkDominatesRowV3 n maxR fNew fOld = true) {r a : ℕ}
    (hrlo : 4 ≤ r) (hrhi : r ≤ maxR) (hra : r + 1 ≤ a) (han : a ≤ n) :
    fNew r a ≤ fOld r a := by
  unfold checkDominatesRowV3 at h
  have h1 := List.all_eq_true.mp h (r - 4) (List.mem_range.mpr (by omega))
  have hr_eq : r - 4 + 4 = r := by omega
  dsimp only at h1; rw [hr_eq] at h1
  have h2 := List.all_eq_true.mp h1 (a - (r + 1)) (List.mem_range.mpr (by omega))
  have ha_eq : a - (r + 1) + (r + 1) = a := by omega
  rw [ha_eq] at h2; exact of_decide_eq_true h2

private theorem dominatesV3_15_bool : checkDominatesRowV3 15 9 scCapConeV3_15 scCapCone15 = true := by decide +kernel
private theorem dominatesV3_16_bool : checkDominatesRowV3 16 9 scCapConeV3_16 scCapCone16 = true := by decide +kernel
private theorem dominatesV3_17_bool : checkDominatesRowV3 17 11 scCapConeV3_17 scCapConeV2_17 = true := by decide +kernel
private theorem dominatesV3_18_bool : checkDominatesRowV3 18 11 scCapConeV3_18 scCapConeV2_18 = true := by decide +kernel
private theorem dominatesV3_19_bool : checkDominatesRowV3 19 11 scCapConeV3_19 scCapConeV2_19 = true := by decide +kernel
private theorem dominatesV3_20_bool : checkDominatesRowV3 20 11 scCapConeV3_20 scCapConeV2_20 = true := by decide +kernel

/-- **Universal Dominance:** `scCapConeV3_{15..16} ≤ scCapCone{15..16}` and `scCapConeV3_{17..20} ≤ scCapConeV2_{17..20}`! -/
theorem scCapConeV3_dominates_prev :
    (∀ r a, 4 ≤ r → r ≤ 9 → r + 1 ≤ a → a ≤ 15 → scCapConeV3_15 r a ≤ scCapCone15 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 9 → r + 1 ≤ a → a ≤ 16 → scCapConeV3_16 r a ≤ scCapCone16 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 17 → scCapConeV3_17 r a ≤ scCapConeV2_17 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 18 → scCapConeV3_18 r a ≤ scCapConeV2_18 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 19 → scCapConeV3_19 r a ≤ scCapConeV2_19 r a) ∧
    (∀ r a, 4 ≤ r → r ≤ 11 → r + 1 ≤ a → a ≤ 20 → scCapConeV3_20 r a ≤ scCapConeV2_20 r a) :=
  ⟨fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_15_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_16_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_17_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_18_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_19_bool h1 h2 h3 h4,
   fun _ _ h1 h2 h3 h4 => checkDominatesRowV3_sound dominatesV3_20_bool h1 h2 h3 h4⟩

private def checkEqOutsideV3 (n maxR : ℕ) (skip : List (ℕ × ℕ)) (fNew fOld : ℕ → ℕ → ℕ) : Bool :=
  (List.range (maxR + 1 - 4)).all fun dr =>
    let r := dr + 4
    (List.range (n - r)).all fun da =>
      let a := da + (r + 1)
      skip.contains (r, a) || decide (fNew r a = fOld r a)

private lemma checkEqOutsideV3_sound {n maxR : ℕ} {skip : List (ℕ × ℕ)} {fNew fOld : ℕ → ℕ → ℕ}
    (h : checkEqOutsideV3 n maxR skip fNew fOld = true) {r a : ℕ}
    (hrlo : 4 ≤ r) (hrhi : r ≤ maxR) (hra : r + 1 ≤ a) (han : a ≤ n)
    (hnot : (r, a) ∉ skip) : fNew r a = fOld r a := by
  unfold checkEqOutsideV3 at h
  have h1 := List.all_eq_true.mp h (r - 4) (List.mem_range.mpr (by omega))
  have hr_eq : r - 4 + 4 = r := by omega
  dsimp only at h1; rw [hr_eq] at h1
  have h2 := List.all_eq_true.mp h1 (a - (r + 1)) (List.mem_range.mpr (by omega))
  have ha_eq : a - (r + 1) + (r + 1) = a := by omega
  rw [ha_eq] at h2
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2.resolve_left hnot

private def tightenedCellsV3_15 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10)]
private theorem scCapConeV3_15_eq_other_bool : checkEqOutsideV3 15 9 tightenedCellsV3_15 scCapConeV3_15 scCapCone15 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 15`, `k = 16`, `r = 4..9`).** -/
theorem rankR_det_le_scCapConeV3_15 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 15)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 15 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_15 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_15
  · simp only [tightenedCellsV3_15, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (5137 : ℝ) / (1000 : ℝ) ≤ rieszDelta 15 := by
      have h' := rieszDelta_fifteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_15_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_15_7_10_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_15 r a = scCapCone15 r a :=
      checkEqOutsideV3_sound scCapConeV3_15_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone15 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV3_16 : List (ℕ × ℕ) := [(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 9), (7, 10)]
private theorem scCapConeV3_16_eq_other_bool : checkEqOutsideV3 16 9 tightenedCellsV3_16 scCapConeV3_16 scCapCone16 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 16`, `k = 17`, `r = 4..9`).** -/
theorem rankR_det_le_scCapConeV3_16 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 16)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 16 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_16 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_16
  · simp only [tightenedCellsV3_16, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (6308 : ℝ) / (1000 : ℝ) ≤ rieszDelta 16 := by
      have h' := rieszDelta_sixteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_6_8_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_6_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_16_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_16_7_10_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_16 r a = scCapCone16 r a :=
      checkEqOutsideV3_sound scCapConeV3_16_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapCone16 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV3_17 : List (ℕ × ℕ) := [(6, 10), (6, 11), (6, 12), (7, 9), (7, 10), (7, 11)]
private theorem scCapConeV3_17_eq_other_bool : checkEqOutsideV3 17 11 tightenedCellsV3_17 scCapConeV3_17 scCapConeV2_17 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 17`, `k = 18`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV3_17 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_17 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_17
  · simp only [tightenedCellsV3_17, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (7581 : ℝ) / (1000 : ℝ) ≤ rieszDelta 17 := by
      have h' := rieszDelta_seventeen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_17_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_17_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_17_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_17_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_17_7_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_17_7_11_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_17 r a = scCapConeV2_17 r a :=
      checkEqOutsideV3_sound scCapConeV3_17_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapConeV2_17 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV3_18 : List (ℕ × ℕ) := [(6, 10), (6, 11), (6, 12), (6, 13), (7, 9), (7, 10)]
private theorem scCapConeV3_18_eq_other_bool : checkEqOutsideV3 18 11 tightenedCellsV3_18 scCapConeV3_18 scCapConeV2_18 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 18`, `k = 19`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV3_18 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_18 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_18
  · simp only [tightenedCellsV3_18, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (8956 : ℝ) / (1000 : ℝ) ≤ rieszDelta 18 := by
      have h' := rieszDelta_eighteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_18_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_18_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_18_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_18_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_18_7_9_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_18_7_10_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_18 r a = scCapConeV2_18 r a :=
      checkEqOutsideV3_sound scCapConeV3_18_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapConeV2_18 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV3_19 : List (ℕ × ℕ) := [(6, 10), (6, 11), (6, 12), (6, 13), (7, 9)]
private theorem scCapConeV3_19_eq_other_bool : checkEqOutsideV3 19 11 tightenedCellsV3_19 scCapConeV3_19 scCapConeV2_19 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 19`, `k = 20`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV3_19 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_19 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_19
  · simp only [tightenedCellsV3_19, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
      have h' := rieszDelta_nineteen_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_19_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_19_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_19_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_19_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_19_7_9_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_19 r a = scCapConeV2_19 r a :=
      checkEqOutsideV3_sound scCapConeV3_19_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapConeV2_19 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

private def tightenedCellsV3_20 : List (ℕ × ℕ) := [(6, 10), (6, 11), (6, 12), (6, 13), (7, 9)]
private theorem scCapConeV3_20_eq_other_bool : checkEqOutsideV3 20 11 tightenedCellsV3_20 scCapConeV3_20 scCapConeV2_20 = true := by decide +kernel

/-- **Drop-in Spectral-Cone v3 (`𝔽₂`-coset dedup + `[3,3,3]`-hybrid) Gram-Determinant Cap Theorem (`n = 20`, `k = 21`, `r = 4..11`).** -/
theorem rankR_det_le_scCapConeV3_20 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20)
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCapConeV3_20 r a : ℝ) := by
  by_cases hmem : (r, a) ∈ tightenedCellsV3_20
  · simp only [tightenedCellsV3_20, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    have hδ : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
      have h' := rieszDelta_twenty_ge; push_cast at h'; exact h'
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_20_6_10_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_20_6_11_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_20_6_12_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
        (checkProfileSCConeV3_of_ultra scCapConeV3_20_6_13_ok) hδ
        hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    obtain ⟨rfl, rfl⟩ := hmem
    exact rankR_profile_det_le_of_checkConeV3 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV3_of_ultra scCapConeV3_20_7_9_ok) hδ
      hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · have heq : scCapConeV3_20 r a = scCapConeV2_20 r a :=
      checkEqOutsideV3_sound scCapConeV3_20_eq_other_bool hrlo hrhi hra han hmem
    rw [heq]
    exact rankR_det_le_scCapConeV2_20 hrlo hrhi hra han hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full


end VerifiedTablesV3

end LonelyRunner.RelationCapsSpecConeV3
