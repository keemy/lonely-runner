module

public meta import FastSieveOrderly
public import LonelyRunner.Sieve.OrderlySieve
public import LonelyRunner.Sieve.ExtAssembly

@[expose] public section

/-!
# End-to-End Soundness for Precompiled `FastSieveOrderly` (`OrderlyCertChecker`)

Proves end-to-end soundness of `orderlyCoverSearchU64`, `orderlyCoverSearchTop`,
`orderlyCoverChainSearch`, and `orderlyTightOrbitChainSearch` from `FastSieveOrderly.lean`:

* `orderlyCoverSearchU64_sound`: full induction on `rem` threading O3 forbid propagation,
  O4 second-level tie-break cuts, capacity cuts, and exact LEAF dedupe.
* `orderlyCoverSearchTop_sound`: combines `exists_orderly_canonical_of_invariant` with the
  root (`ρ = rootRank(acc[1])`) and depth-2 (`σ = rank1 ρ (acc[2])`) DFS invariants.
* `no_extImproper_of_orderlyCoverSearch_empty` / `orderlyCoverChainSearch_sound`:
  `orderlyCoverChainSearch n p steps = true → ∀ u, ¬ isExtImproper (stepsProd steps) p u`
  (with `fix0` OFF on all steps, i.e., `validFixSteps 1 1 steps`).
* `orderlyCoverChainSearch_sound_nine`: drop-in `k = 10` (`n = 9`, `ell = 10`) wrapper.
* `dvd_speedProd_of_orderlyCoverSearch`: end-to-end Lonely Runner prime-gate theorem.

Strictly standard axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Helper lemmas for prefix-to-`List.ofFn` permutation and `buildTau1Tables` -/

theorem accRev_perm_ofFn {n : ℕ} {a : Fin n → ℕ} {accRev : List ℕ}
    (hlen : accRev.length = n)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = a ⟨i, by omega⟩) :
    accRev.Perm (List.ofFn a) := by
  have heq : accRev.reverse = List.ofFn a := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      exact hpref i (by simpa using hi1)
  rw [← heq]
  exact (List.reverse_perm accRev).symm

theorem accRev_mem_of_hpref {n : ℕ} {a : Fin n → ℕ} {accRev : List ℕ}
    (hle : accRev.length ≤ n)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = a ⟨i, by omega⟩) :
    ∀ x ∈ accRev, ∃ i : Fin n, a i = x := by
  intro x hx
  have hx' : x ∈ accRev.reverse := List.mem_reverse.mpr hx
  rw [List.mem_iff_getElem] at hx'
  obtain ⟨i, hi, rfl⟩ := hx'
  refine ⟨⟨i, by simp at hi; omega⟩, ?_⟩
  exact (hpref i (by simpa using hi)).symm

theorem buildTau1Tables_fst_snd (half : ℕ) (full : BitSet4) (masks covBits : Array BitSet4)
    (covTable : Array (List ℕ)) (rootCovs : List ℕ) (covered1 : BitSet4)
    {rho : ℕ} (hrho : rho < rootCovs.length) :
    let res := buildTau1Tables half full masks covBits covTable rootCovs covered1
    res.1.getD rho half =
        (buildTau1Entry half full masks covBits covTable rootCovs covered1 rho).1 ∧
      res.2.getD rho #[] =
        (buildTau1Entry half full masks covBits covTable rootCovs covered1 rho).2 := by
  unfold buildTau1Tables
  simp [Array.getD, hrho]

theorem buildTau1Entry_spec {n p half : ℕ} (full : BitSet4) (masks covBits : Array BitSet4)
    (rootCovs : List ℕ) (covered1 : BitSet4) (rho : ℕ) :
    let e := buildTau1Entry half full masks covBits (coverersTable n p half) rootCovs covered1 rho
    (∀ v ≤ half, e.2.getD v (half + 1) ≤ half + 1) ∧
    (e.1 < half →
      e.2 = rankTableFromList half ((coverersTable n p half)[e.1]?.getD [])) := by
  unfold buildTau1Entry
  dsimp only
  split_ifs with h1 h2
  · refine ⟨fun v hv => ?_, fun _ => rfl⟩
    rw [rankTableFromList_getD _ hv]
    exact rankInListAux_le_dflt (by
      have := coverersTable_length_le n p half
        ((pickMrvTime4Packed full covBits (covered1.or (masks[rootCovs.getD rho 0]?.getD BitSet4.zero))
          (bitSetOfList (rootCovs.take rho)) &&& 0xFFFF).toNat)
      omega)
  · refine ⟨fun v hv => ?_, fun hlt => absurd hlt (lt_irrefl _)⟩
    simp [Array.getD, show v < half + 1 by omega]
  · refine ⟨fun v hv => ?_, fun hlt => absurd hlt (lt_irrefl _)⟩
    simp [Array.getD, show v < half + 1 by omega]

private theorem exists_uncovered_of_not_isSubsetOf_ord {half : ℕ} {covered : BitSet4}
    (hhalf : half ≤ 256) (hf : (BitSet4.full half).isSubsetOf covered = false) :
    ∃ t < half, covered.test t = false := by
  by_contra h
  push Not at h
  have hall : ∀ t < half, covered.test t = true := fun t ht =>
    Bool.eq_true_of_not_eq_false (h t ht)
  have hsub : (BitSet4.full half).isSubsetOf covered = true := by
    unfold BitSet4.isSubsetOf
    rw [beq_iff_eq]
    have hword : ∀ (a b : UInt64),
        (∀ j < 64, wordTestBit a j = true → wordTestBit b j = true) →
        (a &&& ~~~b) = 0 := by
      intro a b himp
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j
      by_cases hj : j < 64
      · simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
          decide_eq_true hj, Bool.true_and]
        cases ha : a.toBitVec.getLsbD j
        · simp
        · have hta : wordTestBit a j = true := by
            rw [wordTestBit_eq_testBit a hj, uint64_toNat_testBit_eq_getLsbD]; exact ha
          have htb := himp j hj hta
          rw [wordTestBit_eq_testBit b hj, uint64_toNat_testBit_eq_getLsbD] at htb
          simp [htb]
      · simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
          decide_eq_false hj, Bool.false_and, Bool.and_false]
        simp
    have h0 : ((BitSet4.full half).w0 &&& ~~~covered.w0) = 0 := hword _ _ fun j hj ha => by
      have htest : (BitSet4.full half).test j = true := by
        unfold BitSet4.test; have hd : j / 64 = 0 := by omega
        have hm : j % 64 = j := by omega
        simp [hd, hm, ha]
      rw [BitSet4.test_full hhalf (by omega), decide_eq_true_eq] at htest
      have hc := hall j htest
      unfold BitSet4.test at hc
      have hd : j / 64 = 0 := by omega
      have hm : j % 64 = j := by omega
      simpa [hd, hm] using hc
    have h1 : ((BitSet4.full half).w1 &&& ~~~covered.w1) = 0 := hword _ _ fun j hj ha => by
      have htest : (BitSet4.full half).test (64 + j) = true := by
        unfold BitSet4.test; have hd : (64 + j) / 64 = 1 := by omega
        have hm : (64 + j) % 64 = j := by omega
        simp [hd, hm, ha]
      rw [BitSet4.test_full hhalf (by omega), decide_eq_true_eq] at htest
      have hc := hall (64 + j) htest
      unfold BitSet4.test at hc
      have hd : (64 + j) / 64 = 1 := by omega
      have hm : (64 + j) % 64 = j := by omega
      simpa [hd, hm] using hc
    have h2 : ((BitSet4.full half).w2 &&& ~~~covered.w2) = 0 := hword _ _ fun j hj ha => by
      have htest : (BitSet4.full half).test (128 + j) = true := by
        unfold BitSet4.test; have hd : (128 + j) / 64 = 2 := by omega
        have hm : (128 + j) % 64 = j := by omega
        simp [hd, hm, ha]
      rw [BitSet4.test_full hhalf (by omega), decide_eq_true_eq] at htest
      have hc := hall (128 + j) htest
      unfold BitSet4.test at hc
      have hd : (128 + j) / 64 = 2 := by omega
      have hm : (128 + j) % 64 = j := by omega
      simpa [hd, hm] using hc
    have h3 : ((BitSet4.full half).w3 &&& ~~~covered.w3) = 0 := hword _ _ fun j hj ha => by
      have htest : (BitSet4.full half).test (192 + j) = true := by
        unfold BitSet4.test; have hd : (192 + j) / 64 = 3 := by omega
        have hm : (192 + j) % 64 = j := by omega
        simp [hd, hm, ha]
      rw [BitSet4.test_full hhalf (by omega), decide_eq_true_eq] at htest
      have hc := hall (192 + j) htest
      unfold BitSet4.test at hc
      have hd : (192 + j) / 64 = 3 := by omega
      have hm : (192 + j) % 64 = j := by omega
      simpa [hd, hm] using hc
    rw [h0, h1, h2, h3]; rfl
  rw [hsub] at hf; cases hf

private theorem full_isSubsetOf_of_extImproper_ord {n ell_target p half : ℕ}
    {covered : BitSet4} {u : Fin n → ℕ}
    (htarget : 0 < ell_target) (hp : 0 < p) (hhalf_p : half < p) (hhalf_256 : half ≤ 256)
    (hu : isExtImproper ell_target p u)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ i : Fin n, isBadTime n p (t + 1) (u i % p) = true) :
    (BitSet4.full half).isSubsetOf covered = true := by
  cases hsub : (BitSet4.full half).isSubsetOf covered with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨t, ht_lt, huncov⟩ := exists_uncovered_of_not_isSubsetOf_ord hhalf_256 hsub
    have hcov_f : ¬ (t < half ∧ ∃ i : Fin n, isBadTime n p (t + 1) (u i % p) = true) := by
      intro hmem
      have ht_t := (hcov_exact t (by omega)).mpr hmem
      rw [ht_t] at huncov; cases huncov
    have hwit : hasTimeWitness 1 p (fun i => u i % p) := by
      refine ⟨t + 1, by omega, fun i => ?_⟩
      have hnotbad : isBadTime n p (t + 1) (u i % p) = false := by
        cases hb : isBadTime n p (t + 1) (u i % p)
        · rfl
        · exact absurd ⟨ht_lt, i, hb⟩ hcov_f
      have hgap : coverGapHoldsNat n (t + 1) p (u i % p) = true := by
        simp only [isBadTime, decide_eq_false_iff_not, not_lt] at hnotbad
        simp [coverGapHoldsNat, hnotbad]
      have h1 : (1 * p : ℕ) = p := one_mul p
      rw [h1]
      exact (coverGapHoldsNat_iff hp).mp hgap
    have hu1 : isImproper 1 p (fun i => u i % p) := by
      simpa [one_mul] using isImproper_of_mod Nat.one_pos hp htarget
        (by simpa [mul_one] using isImproper_of_isExtImproper hu)
    exact (isImproper_iff.mp hu1).2.2 hwit

private theorem exists_unmatched_coverer4_ord {n ell p k t half : ℕ}
    {covered : BitSet4} {u : Fin n → ℕ}
    (hell : 0 < ell) (hp : 0 < p) (ht : t < half) (hhalf : half < p)
    (hu : isImproper ell p u)
    (hcov : ∀ (i : ℕ), i < k → ∀ (hin : i < n),
      isBadTime n p (t + 1) (u ⟨i, hin⟩ % p) = true → covered.test t = true)
    (huncov : covered.test t = false) :
    ∃ i : Fin n, k ≤ i.val ∧ isBadTime n p (t + 1) (u i % p) = true := by
  have hu1 : isImproper 1 p (fun i => u i % p) := by
    simpa [one_mul] using isImproper_of_mod Nat.one_pos hp hell (by simpa [mul_one] using hu)
  have hnowit : ¬ hasTimeWitness 1 p (fun i => u i % p) := (isImproper_iff.mp hu1).2.2
  by_contra hnone
  push Not at hnone
  apply hnowit
  refine ⟨t + 1, by omega, fun i => ?_⟩
  have hnotbad : isBadTime n p (t + 1) (u i % p) = false := by
    by_cases hge : k ≤ i.val
    · cases hb : isBadTime n p (t + 1) (u i % p)
      · rfl
      · exact absurd hb (hnone i hge)
    · cases hb : isBadTime n p (t + 1) (u i % p)
      · rfl
      · have ht1 := hcov i.val (by omega) i.isLt hb
        rw [ht1] at huncov; cases huncov
  have hgap : coverGapHoldsNat n (t + 1) p (u i % p) = true := by
    simp only [isBadTime, decide_eq_false_iff_not, not_lt] at hnotbad
    simp [coverGapHoldsNat, hnotbad]
  have h1 : (1 * p : ℕ) = p := one_mul p
  rw [h1]
  exact (coverGapHoldsNat_iff hp).mp hgap

private theorem bitset4_cov_step_ord {n p half : ℕ} (hhalf_255 : half < 256)
    (u' : Fin n → ℕ) (acc : List ℕ) (cov : BitSet4) (v : ℕ)
    (hv_le : v ≤ half) (hk : acc.length < n)
    (hcov_p : ∀ t < 256, cov.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < acc.length),
        isBadTime n p (t + 1) (u' ⟨i, by omega⟩ % p) = true)
    (huk : u' ⟨acc.length, hk⟩ % p = v) :
    ∀ t < 256, (cov.or ((maskTable4 n p half)[v]?.getD BitSet4.zero)).test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < (v :: acc).length),
        isBadTime n p (t + 1) (u' ⟨i, by simp only [List.length_cons] at hi; omega⟩ % p) = true := by
  intro t ht256
  rw [BitSet4.test_or, maskTable4_getD hv_le, test_badTimeMask4 (by omega) ht256,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hc | ⟨hlt, hb⟩)
    · obtain ⟨hlt, i, hi, hb⟩ := (hcov_p t ht256).mp hc
      exact ⟨hlt, i, Nat.lt_succ_of_lt hi, hb⟩
    · refine ⟨hlt, acc.length, Nat.lt_succ_self _, ?_⟩
      rw [huk]; exact hb
  · rintro ⟨hlt, i, hi, hb⟩
    simp only [List.length_cons] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_i | rfl
    · exact Or.inl ((hcov_p t ht256).mpr ⟨hlt, i, hlt_i, hb⟩)
    · exact Or.inr ⟨hlt, by rwa [huk] at hb⟩

/-! ### Section 1: Inner DFS Soundness (`orderlyCoverSearchU64_sound`) -/

theorem orderlyCoverSearchU64_sound {n p ell_target half rho sigma r_rho : ℕ}
    [hpF : Fact p.Prime]
    {covBits : Array BitSet4} {rootRankArr : Array ℕ} {rank1Tables : Array (Array ℕ)}
    {ofTable : Array BitSet4} {rank1Rho : Array ℕ}
    {rootRank : ℕ → ℕ} {rank1 : WithTop ℕ → ℕ → ℕ}
    {leafCheck : List ℕ → Bool}
    {rem : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp2 : 2 < p) (hhalf : half = (p - 1) / 2) (hhalf_255 : half < 256)
    (htarget_pos : 0 < ell_target)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper ell_target p u)
    (hu0_p : u ⟨0, hn⟩ % p = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hrr_eq : ∀ v ≤ half, rootRankArr.getD v (half + 1) = rootRank v)
    (hrr_le : ∀ v ≤ half, rootRank v ≤ half + 1)
    (hr1_eq : ∀ v ≤ half, (rank1Tables.getD rho #[]).getD v (half + 1) = rank1 (rho : WithTop ℕ) v)
    (hr1_le : ∀ v ≤ half, rank1 (rho : WithTop ℕ) v ≤ half + 1)
    (hrho_eq : rhoK rootRank (fun i => u i % p) = (rho : WithTop ℕ))
    (hr_le : r_rho ≤ half) (hr_rank : rootRank r_rho = rho)
    (hsigma_eq : sigma > 0 → sigmaK rootRank rank1 (fun i => u i % p) = (sigma : WithTop ℕ))
    (hrank1_eq : sigma > 0 → ∀ v ≤ half, rank1Rho.getD v (half + 1) = rank1 (rho : WithTop ℕ) v)
    (hof : ∀ j i : Fin n, (ofTable.getD (u j % p) BitSet4.zero).test (u i % p) = false)
    (hmin : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u i % p))
    (hleaf : ∀ (u' : Fin n → ℕ) (l : List ℕ),
      (∃ σ : Equiv.Perm (Fin n), u' = u ∘ σ) →
      u' ⟨0, hn⟩ % p = 1 →
      ∀ (hl : l.length = n),
      (∀ i : Fin n, l[i.val]'(by omega) = u' i % p) →
      leafCheck l = true → False)
    (hcheck : orderlyCoverSearchU64 half (BitSet4.full half) (maskTable4 n p half) covBits
      (coverersTable n p half) (ratioTable p half (invTable p half)) rootRankArr rank1Tables
      ofTable (mulRTable p half r_rho) rank1Rho rho sigma leafCheck
      rem covered forb accRev = true) : False := by
  have hhalf_p : half < p := by rw [hhalf]; omega
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [orderlyCoverSearchU64, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    have hacc_n : accRev.length = n := by omega
    have hsub : (BitSet4.full half).isSubsetOf covered = true :=
      full_isSubsetOf_of_extImproper_ord htarget_pos (by omega) hhalf_p (by omega) hu fun t ht256 => by
        rw [hcov_exact t ht256]
        constructor
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by omega⟩, hb⟩
        · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by omega, hb⟩
    have hperm : accRev.Perm (List.ofFn fun i => u i % p) := accRev_perm_ofFn hacc_n hpref
    have hcan : leafIsCanonical (ratioTable p half (invTable p half)) rootRankArr rank1Tables
        (half + 1) (half + 1) rho accRev = true :=
      leafIsCanonical_eq_true hn hp2 hhalf hrange hperm hrr_eq hrr_le hr1_eq hr1_le hrho_eq hmin
    rw [hsub, hcan] at hcheck
    rcases hcheck with (hf | hf) | hl
    · cases hf
    · cases hf
    · exact hleaf u accRev.reverse ⟨Equiv.refl _, rfl⟩ hu0_p (by simp; omega)
        (fun i => hpref i.val (by omega)) hl
  | succ rem' ih =>
    cases rem' with
    | zero =>
      have hk_lt : accRev.length < n := by omega
      have hacc_succ : accRev.length + 1 = n := by omega
      simp only [orderlyCoverSearchU64] at hcheck
      set uncov := (BitSet4.full half).andNot covered
      set t := firstUncovered4Fast uncov
      by_cases ht_lt : t < half
      · simp only [decide_eq_true ht_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        obtain ⟨huncov, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4_ord htarget_pos (by omega) ht_lt hhalf_p
          (isImproper_of_isExtImproper hu)
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, hi0_ge, hi0_eq, hbody⟩ := allCandsLeaf4_sound hforb hex_mem hall
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        have hcov_next := bitset4_cov_step_ord hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq])
        have hsub : (BitSet4.full half).isSubsetOf (covered.or ((maskTable4 n p half)[v]?.getD BitSet4.zero)) = true :=
          full_isSubsetOf_of_extImproper_ord htarget_pos (by omega) hhalf_p (by omega) hu' fun t' ht' => by
            rw [hcov_next t' ht']
            constructor
            · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by simp at hi; omega⟩, hb⟩
            · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by simp; omega, hb⟩
        have hpref' : ∀ (i : ℕ) (hi : i < (v :: accRev).length),
            (v :: accRev).reverse[i]'(by simpa using hi) = u' ⟨i, by simp at hi; omega⟩ % p := by
          intro i hi
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq]
        have hperm' : (v :: accRev).Perm (List.ofFn fun i => u' i % p) :=
          accRev_perm_ofFn (by simp; omega) hpref'
        have hmin' : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u' i % p) :=
          keyMinimal_comp_perm rootRank rank1 hmin σ
        have hrho' : rhoK rootRank (fun i => u' i % p) = (rho : WithTop ℕ) :=
          (rhoK_comp_perm rootRank (fun i => u i % p) σ).trans hrho_eq
        have hcan : leafIsCanonical (ratioTable p half (invTable p half)) rootRankArr rank1Tables
            (half + 1) (half + 1) rho (v :: accRev) = true :=
          leafIsCanonical_eq_true hn hp2 hhalf (fun i => hrange (σ i)) hperm'
            hrr_eq hrr_le hr1_eq hr1_le hrho' hmin'
        rw [BitSet4.andNot_isSubsetOf] at hbody
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsub, hcan] at hbody
        rcases hbody with (hf | hf) | hl
        · cases hf
        · cases hf
        · exact hleaf u' (v :: accRev).reverse ⟨σ, rfl⟩
            (by rw [show u' ⟨0, hn⟩ = u ⟨0, hn⟩ from hsw.1]; exact hu0_p) (by simp; omega)
            (fun i => hpref' i.val (by simp; omega)) hl
      · simp only [decide_eq_false ht_lt, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, hi0_ge, hi0_eq, hbody⟩ := allCandsLeaf4_sound hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hpref' : ∀ (i : ℕ) (hi : i < (v :: accRev).length),
            (v :: accRev).reverse[i]'(by simpa using hi) = u' ⟨i, by simp at hi; omega⟩ % p := by
          intro i hi
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq]
        have hperm' : (v :: accRev).Perm (List.ofFn fun i => u' i % p) :=
          accRev_perm_ofFn (by simp; omega) hpref'
        have hmin' : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u' i % p) :=
          keyMinimal_comp_perm rootRank rank1 hmin σ
        have hrho' : rhoK rootRank (fun i => u' i % p) = (rho : WithTop ℕ) :=
          (rhoK_comp_perm rootRank (fun i => u i % p) σ).trans hrho_eq
        have hcan : leafIsCanonical (ratioTable p half (invTable p half)) rootRankArr rank1Tables
            (half + 1) (half + 1) rho (v :: accRev) = true :=
          leafIsCanonical_eq_true hn hp2 hhalf (fun i => hrange (σ i)) hperm'
            hrr_eq hrr_le hr1_eq hr1_le hrho' hmin'
        simp only [Bool.or_eq_true, Bool.not_eq_true', hcan] at hbody
        rcases hbody with hf | hl
        · cases hf
        · exact hleaf u' (v :: accRev).reverse ⟨σ, rfl⟩
            (by rw [show u' ⟨0, hn⟩ = u ⟨0, hn⟩ from hsw.1]; exact hu0_p) (by simp; omega)
            (fun i => hpref' i.val (by simp; omega)) hl
    | succ rem'' =>
      have hk_lt : accRev.length < n := by omega
      simp only [orderlyCoverSearchU64] at hcheck
      have ho4 : o4CutCheck (ratioTable p half (invTable p half)) (mulRTable p half r_rho)
          rank1Rho (half + 1) sigma accRev = false :=
        o4CutCheck_eq_false hp2 hhalf hhalf_255 hrange hrho_eq hr_le hr_rank hsigma_eq hrank1_eq
          (accRev_mem_of_hpref (by omega) hpref) hmin
      simp only [ho4, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hcap : capOK half (rem'' + 2) (BitSet4.full half) covered forb
          (maskTable4 n p half) = true := by
        let idxs := (List.range n).filter fun i => accRev.length ≤ i
        let ws := idxs.attach.map fun pv =>
          u ⟨pv.1, List.mem_range.mp (List.mem_filter.mp pv.2).1⟩ % p
        refine capOK_of_cover ws ?hcard ?hS ?hcover
        · have hidx : idxs.length = rem'' + 2 := by
            change ((List.range n).filter fun i => accRev.length ≤ i).length = rem'' + 2
            rw [length_range_filter_ge (k := accRev.length) (by omega)]
            omega
          simpa [ws, idxs, List.length_map, List.length_attach] using Nat.le_of_eq hidx
        · intro w hw
          obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hw
          have hi' := List.mem_filter.mp hi
          have hlt : i < n := List.mem_range.mp hi'.1
          have hge : accRev.length ≤ i := of_decide_eq_true hi'.2
          exact ⟨(hrange ⟨i, hlt⟩).1, (hrange ⟨i, hlt⟩).2, hforb ⟨i, hlt⟩ hge⟩
        · intro t ht huncov
          have ht256 : t < 256 := by omega
          have hfull : (BitSet4.full half).test t = true := by
            rw [BitSet4.test_full (by omega : half ≤ 256) ht256, decide_eq_true_eq]; exact ht
          have hcovf : covered.test t = false := by
            rw [BitSet4.test_andNot, hfull, Bool.true_and, Bool.not_eq_true'] at huncov
            exact huncov
          have hex := exists_unmatched_coverer4_ord htarget_pos (by omega) ht hhalf_p
            (isImproper_of_isExtImproper hu)
            (fun i hi _ hb => (hcov_exact t ht256).mpr ⟨ht, i, hi, hb⟩) hcovf
          obtain ⟨i, hi_ge, hbad⟩ := hex
          refine ⟨u i % p, ?_, ?_⟩
          · refine List.mem_map.mpr ⟨⟨i.val, ?_⟩, List.mem_attach _ _, rfl⟩
            simp [idxs, List.mem_filter, List.mem_range, hi_ge, i.isLt]
          · have hv := (hrange i).2
            rw [maskTable4_getD hv, test_badTimeMask4 (by omega : half ≤ 256) ht256]
            simp [ht, hbad]
      simp only [hcap, Bool.true_eq_false, ↓reduceIte] at hcheck
      set packed := pickMrvTime4Packed (BitSet4.full half) covBits covered forb
      by_cases hp_ne : (packed >>> 16) != 0xFFFF
      · simp only [hp_ne, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcheck
        set t := (packed &&& 0xFFFF).toNat
        obtain ⟨⟨ht_lt, huncov⟩, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4_ord htarget_pos (by omega) ht_lt hhalf_p
          (isImproper_of_isExtImproper hu)
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forbChild, hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForbO3_sound
          (fun w hw => by have := coverersTable_mem_le hw; omega)
          (fun i => by have := (hrange i).2; omega) hof hforb hex_mem hall
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu'
          (by rw [show u' ⟨0, hn⟩ = u ⟨0, hn⟩ from hsw.1]; exact hu0_p)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step_ord hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          ((rhoK_comp_perm rootRank (fun i => u i % p) σ).trans hrho_eq)
          (fun hsig => (sigmaK_comp_perm rootRank rank1 (fun i => u i % p) σ).trans (hsigma_eq hsig))
          (fun j i => hof (σ j) (σ i))
          (keyMinimal_comp_perm rootRank rank1 hmin σ)
          (fun u'' l ⟨τ, hu''⟩ hu0'' hlen' hget' hl' =>
            hleaf u'' l ⟨τ.trans σ, by rw [hu'']; rfl⟩ hu0'' hlen' hget' hl')
          hbody
      · simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forbChild, hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForbO3_sound
          (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
          (fun i => by have := (hrange i).2; omega) hof hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu'
          (by rw [show u' ⟨0, hn⟩ = u ⟨0, hn⟩ from hsw.1]; exact hu0_p)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step_ord hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          ((rhoK_comp_perm rootRank (fun i => u i % p) σ).trans hrho_eq)
          (fun hsig => (sigmaK_comp_perm rootRank rank1 (fun i => u i % p) σ).trans (hsigma_eq hsig))
          (fun j i => hof (σ j) (σ i))
          (keyMinimal_comp_perm rootRank rank1 hmin σ)
          (fun u'' l ⟨τ, hu''⟩ hu0'' hlen' hget' hl' =>
            hleaf u'' l ⟨τ.trans σ, by rw [hu'']; rfl⟩ hu0'' hlen' hget' hl')
          hbody

/-! ### Section 2: Top-Level Orderly Soundness (`orderlyCoverSearchTop_sound`) -/

/-- Generic top-level soundness for `orderlyCoverSearchTop`: works for any unit-scale,
sign-flip, and permutation invariant property `P` implying `isExtImproper ell_target p`. -/
theorem orderlyCoverSearchTop_sound {n p ell_target : ℕ} [hpF : Fact p.Prime]
    {P : (Fin n → ℕ) → Prop} {leafCheck : List ℕ → Bool}
    (hn : 2 ≤ n) (hp2 : 2 < p) (hell : 0 < ell_target) (hcop : Nat.Coprime ell_target p)
    (hP_ext : ∀ u, P u → isExtImproper ell_target p u)
    (hP_scale : ∀ a u, Nat.Coprime a (ell_target * p) → P u → P (unitScale ell_target p a u))
    (hP_flip : ∀ flip u, P u → P (signFlip ell_target p flip u))
    (hP_perm : ∀ (σ : Equiv.Perm (Fin n)) u, P u → P (u ∘ σ))
    (hleaf : ∀ (u : Fin n → ℕ) (l : List ℕ), P u → u ⟨0, by omega⟩ % p = 1 →
      ∀ (hl : l.length = n),
      (∀ i : Fin n, l[i.val]'(by omega) = u i % p) → leafCheck l = true → False)
    (hcheck : orderlyCoverSearchTop n p leafCheck = true) :
    ∀ u : Fin n → ℕ, ¬ P u := by
  intro u0 hu0
  have hn0 : 0 < n := by omega
  have hn_lt2 : ¬ (n < 2) := by omega
  have hp_le2 : ¬ (p ≤ 2) := by omega
  set half := (p - 1) / 2 with hhalf_def
  have hhalf_p : half < p := by rw [hhalf_def]; omega
  have h1_le_half : 1 ≤ half := by rw [hhalf_def]; omega
  unfold orderlyCoverSearchTop at hcheck
  simp only [decide_eq_false hn_lt2, decide_eq_false hp_le2, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at hcheck
  change (if decide (256 ≤ half) then false else _) = true at hcheck
  by_cases h256 : 256 ≤ half
  · simp [h256] at hcheck
  · have hhalf_255 : half < 256 := by omega
    simp only [decide_eq_false h256, Bool.false_eq_true, ↓reduceIte, fastCoverersTable_eq] at hcheck
    set full := BitSet4.full half
    set masks := maskTable4 n p half
    set covTable := coverersTable n p half
    set covBits := covererBitsTable4 n p half covTable
    set covered1 := masks[1]?.getD BitSet4.zero
    set packed0 := pickMrvTime4Packed full covBits covered1 BitSet4.zero
    by_cases hp0_ne : (packed0 >>> 16) != 0xFFFF
    · simp only [hp0_ne, ↓reduceIte] at hcheck
      set t0 := (packed0 &&& 0xFFFF).toNat
      split_ifs at hcheck with ht0_ok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht0_ok
        obtain ⟨ht0_lt, ht0_uncov⟩ := ht0_ok
        have ht0_not_bad1 : isBadTime n p (t0 + 1) 1 = false := by
          have h1 : covered1.test t0 = (decide (t0 < half) && isBadTime n p (t0 + 1) 1) := by
            show (masks[1]?.getD BitSet4.zero).test t0 = _
            rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) (by omega)]
          rw [ht0_uncov, decide_eq_true ht0_lt, Bool.true_and] at h1
          exact h1.symm
        set R := covTable[t0]?.getD []
        set rootRankArr := rankTableFromList half R
        set tau1Res := buildTau1Tables half full masks covBits covTable R covered1
        set tau1Times := tau1Res.1
        set rank1Tables := tau1Res.2
        let rootRank : ℕ → ℕ := fun v => rootRankArr.getD v (half + 1)
        let rank1 : WithTop ℕ → ℕ → ℕ := fun r v =>
          match r with
          | (rho : ℕ) => (rank1Tables.getD rho #[]).getD v (half + 1)
          | ⊤ => half + 1
        -- Obtain canonical copy `u_can` via `Orderly.exists_orderly_canonical_of_invariant`
        obtain ⟨u_can, hu_can, hrange_can, ⟨j0, hj0⟩, hmin_can⟩ :=
          exists_orderly_canonical_of_invariant (orderlyKey rootRank rank1 sortedTail)
            (fun u hu => (hP_ext u hu).1) hP_scale hP_flip hn0 hp2 hcop ⟨u0, hu0⟩
        -- Swap `j0` to coordinate `0` so `u 0 % p = 1`
        let σ0 := Equiv.swap (⟨0, hn0⟩ : Fin n) j0
        let u := u_can ∘ σ0
        have hu_P : P u := hP_perm σ0 u_can hu_can
        have hu_ext : isExtImproper ell_target p u := hP_ext u hu_P
        have hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half := fun i => hrange_can (σ0 i)
        have hu0_p : u ⟨0, hn0⟩ % p = 1 := by simp [u, σ0, hj0]
        have hmin : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u i % p) :=
          keyMinimal_comp_perm rootRank rank1 hmin_can σ0
        -- `covered1` matches `[1]`
        have hcov1 : ∀ t < 256, covered1.test t = true ↔
            t < half ∧ ∃ (i : ℕ) (hi : i < ([1] : List ℕ).length),
              isBadTime n p (t + 1) (u ⟨i, by simp at hi; omega⟩ % p) = true := fun t ht256 => by
          show (masks[1]?.getD BitSet4.zero).test t = true ↔ _
          rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hlt, hb⟩; exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; simp at hi; subst hi; exact ⟨hlt, by simpa [hu0_p] using hb⟩
        -- Find an unmatched coverer of `t0` in `u` at index `≥ 1`
        have hex_cov0 := exists_unmatched_coverer4_ord hell (by omega) ht0_lt hhalf_p
          (isImproper_of_isExtImproper hu_ext)
          (fun i hi _ hb => (hcov1 t0 (by omega)).mpr ⟨ht0_lt, i, hi, hb⟩) ht0_uncov
        obtain ⟨i_cov0, hi_cov0_ge, hbad_cov0⟩ := hex_cov0
        have hex_mem0 : ∃ i : Fin n, 1 ≤ i.val ∧ u i % p ∈ R :=
          ⟨i_cov0, hi_cov0_ge, mem_coverersTable ht0_lt (hrange i_cov0).1 (hrange i_cov0).2 hbad_cov0⟩
        -- Apply sibling-forbid completeness at depth 1 (root)
        obtain ⟨rho, hrho_lt, i0, forbSib, hi0_ge, hi0_eq, hmin_rho, hforbSib, hbody1⟩ :=
          allCandsIdxForb_sound (depth := 1) (a := fun i => u i % p)
            (fun w hw => by have := coverersTable_mem_le hw; omega)
            (fun i => by have := (hrange i).2; omega)
            (fun i _ => BitSet4.test_zero _) hex_mem0 hcheck
        simp only [zero_add] at hbody1
        -- DFS invariant 1: `ρ(u % p) = rho` and `rootRank (R[rho]) = rho`
        obtain ⟨hrho_eq, hrr_rho⟩ := rhoK_eq_of_root_branch hn0 ht0_not_bad1 hu0_p
          (fun i => (hrange i).2) hrho_lt i0 hi0_eq hmin_rho
        -- Swap `i0` into coordinate `1`
        have h1_lt_n : 1 < n := by omega
        have hsw1 := swap_step_state u hn0 (by simp : 0 < ([1] : List ℕ).length) h1_lt_n hi0_ge
        let σ1 := Equiv.swap (⟨1, h1_lt_n⟩ : Fin n) i0
        let u1 := u ∘ σ1
        have hu1_P : P u1 := hP_perm σ1 u hu_P
        have hu1_ext : isExtImproper ell_target p u1 := hP_ext u1 hu1_P
        have hrange1 : ∀ i : Fin n, 1 ≤ u1 i % p ∧ u1 i % p ≤ half := fun i => hrange (σ1 i)
        have hu1_0 : u1 ⟨0, hn0⟩ % p = 1 := by
          rw [show u1 ⟨0, hn0⟩ = u ⟨0, hn0⟩ from hsw1.1, hu0_p]
        have hu1_1 : u1 ⟨1, h1_lt_n⟩ % p = R[rho] := by
          rw [show u1 ⟨1, h1_lt_n⟩ = u i0 from hsw1.2.2.1, hi0_eq]
        have hmin1 : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u1 i % p) :=
          keyMinimal_comp_perm rootRank rank1 hmin σ1
        have hrho1 : rhoK rootRank (fun i => u1 i % p) = (rho : WithTop ℕ) :=
          (rhoK_comp_perm rootRank (fun i => u i % p) σ1).trans hrho_eq
        -- O3 forbid table soundness for `u1`
        set ofTable := forbPropTable p half (invTable p half) R rho
        have hof1 : ∀ j i : Fin n, (ofTable.getD (u1 j % p) BitSet4.zero).test (u1 i % p) = false :=
          fun j i => forbPropTable_sound hp2 hhalf_def hhalf_255 hrange1 hrho1 hmin1 j i
        -- Child forbid set after O3 propagation from `1` and `R[rho]`
        set forbChild :=
          (forbSib.or (ofTable.getD 1 BitSet4.zero)).or (ofTable.getD R[rho] BitSet4.zero)
        have hforbChild : ∀ i : Fin n, 2 ≤ i.val → forbChild.test (u1 i % p) = false := by
          intro i hi_ge
          rw [BitSet4.test_or, BitSet4.test_or]
          have h1 : forbSib.test (u1 i % p) = false := hforbSib (σ1 i) (hsw1.2.2.2 i hi_ge)
          have h2 : (ofTable.getD 1 BitSet4.zero).test (u1 i % p) = false := by
            rw [← hu1_0]; exact hof1 ⟨0, hn0⟩ i
          have h3 : (ofTable.getD R[rho] BitSet4.zero).test (u1 i % p) = false := by
            rw [← hu1_1]; exact hof1 ⟨1, h1_lt_n⟩ i
          rw [h1, h2, h3]; rfl
        -- Covered mask after `[R[rho], 1]`
        have hr_le : R[rho] ≤ half := by rw [← hu1_1]; exact (hrange1 ⟨1, h1_lt_n⟩).2
        have hcov1' : ∀ t' < 256, covered1.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < ([1] : List ℕ).length),
              isBadTime n p (t' + 1) (u1 ⟨i, by simp at hi; omega⟩ % p) = true := fun t' ht' => by
          rw [hcov1 t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩
            exact ⟨hlt, i, hi, by rw [show u1 ⟨i, by simp at hi; omega⟩ = u ⟨i, by simp at hi; omega⟩ from hsw1.2.1 i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩
            exact ⟨hlt, i, hi, by rw [← show u1 ⟨i, by simp at hi; omega⟩ = u ⟨i, by simp at hi; omega⟩ from hsw1.2.1 i hi]; exact hb⟩
        have hcovChild := bitset4_cov_step_ord hhalf_255 u1 [1] covered1 R[rho] hr_le h1_lt_n hcov1' hu1_1
        have hpref1 : ∀ (i : ℕ) (hi : i < ([R[rho], 1] : List ℕ).length),
            ([R[rho], 1] : List ℕ).reverse[i]'(by simpa using hi) = u1 ⟨i, by simp at hi; omega⟩ % p := by
          intro i hi
          simp only [List.length_cons, List.length_nil] at hi
          match i with
          | 0 => simp [hu1_0]
          | 1 => simp [hu1_1]
        have hrr_le : ∀ v ≤ half, rootRank v ≤ half + 1 := fun v hv => by
          show (rankTableFromList half R).getD v (half + 1) ≤ half + 1
          rw [rankTableFromList_getD R hv]
          have hRlen : R.length ≤ half := coverersTable_length_le n p half t0
          exact rankInListAux_le_dflt (by omega)
        have htau1_pair := buildTau1Tables_fst_snd half full masks covBits covTable R covered1 hrho_lt
        have htau1_spec := buildTau1Entry_spec (n := n) (p := p) (half := half) full masks covBits R covered1 rho
        have hr1_le : ∀ v ≤ half, rank1 (rho : WithTop ℕ) v ≤ half + 1 := fun v hv => by
          show (rank1Tables.getD rho #[]).getD v (half + 1) ≤ half + 1
          rw [htau1_pair.2]
          exact htau1_spec.1 v hv
        -- Now branch on whether depth-2 (`sigma`) branching is taken
        set t1 := tau1Times.getD rho half
        set rank1Rho := rank1Tables.getD rho #[]
        set covChild := covered1.or (masks[R[rho]]?.getD BitSet4.zero)
        split_ifs at hbody1 with hdepth2
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdepth2
          obtain ⟨⟨hn2_pos, ht1_lt⟩, ht1_uncov⟩ := hdepth2
          have ht1_not_bad1 : isBadTime n p (t1 + 1) 1 = false := by
            by_contra hbad
            have hbad' : isBadTime n p (t1 + 1) 1 = true := Bool.eq_true_of_not_eq_false hbad
            have ht_true := (hcovChild t1 (by omega)).mpr ⟨ht1_lt, 0, by simp, by simpa [hu1_0] using hbad'⟩
            rw [ht1_uncov] at ht_true; cases ht_true
          have ht1_not_badR : isBadTime n p (t1 + 1) (u1 ⟨1, h1_lt_n⟩ % p) = false := by
            by_contra hbad
            have hbad' : isBadTime n p (t1 + 1) (u1 ⟨1, h1_lt_n⟩ % p) = true :=
              Bool.eq_true_of_not_eq_false hbad
            have ht_true := (hcovChild t1 (by omega)).mpr ⟨ht1_lt, 1, by simp, hbad'⟩
            rw [ht1_uncov] at ht_true; cases ht_true
          have hex_cov1 := exists_unmatched_coverer4_ord hell (by omega) ht1_lt hhalf_p
            (isImproper_of_isExtImproper hu1_ext)
            (fun i hi _ hb => (hcovChild t1 (by omega)).mpr ⟨ht1_lt, i, hi, hb⟩) ht1_uncov
          obtain ⟨i_cov1, hi_cov1_ge, hbad_cov1⟩ := hex_cov1
          set S := covTable[t1]?.getD []
          have hex_mem1 : ∃ i : Fin n, 2 ≤ i.val ∧ u1 i % p ∈ S :=
            ⟨i_cov1, hi_cov1_ge, mem_coverersTable ht1_lt (hrange1 i_cov1).1 (hrange1 i_cov1).2 hbad_cov1⟩
          -- Sibling-forbid completeness at depth 2
          obtain ⟨sigma, hsigma_lt, i1, forb2, hi1_ge, hi1_eq, hmin_sigma, hforb2, hbody2⟩ :=
            allCandsIdxForb_sound (depth := 2) (a := fun i => u1 i % p)
              (fun w hw => by have := coverersTable_mem_le hw; omega)
              (fun i => by have := (hrange1 i).2; omega)
              hforbChild hex_mem1 hbody1
          simp only [zero_add] at hbody2
          have hrank1_rho_eq : ∀ v ≤ half,
              rank1 (rho : WithTop ℕ) v = (rankTableFromList half S).getD v (half + 1) := by
            intro v _
            show (rank1Tables.getD rho #[]).getD v (half + 1) = _
            have ht1_entry : (buildTau1Entry half full masks covBits covTable R covered1 rho).1 = t1 :=
              htau1_pair.1.symm
            rw [htau1_pair.2, htau1_spec.2 (by rw [ht1_entry]; exact ht1_lt), ht1_entry]
          -- DFS invariant 2: `σ(u1 % p) = sigma`
          obtain ⟨hsigma_eq, _⟩ := sigmaK_eq_of_depth2_branch hn ht1_not_bad1 ht1_not_badR hu1_0
            (fun i => (hrange1 i).2) hrho1 hrank1_rho_eq hsigma_lt i1 hi1_eq hmin_sigma
          -- Swap `i1` into coordinate `2`
          have h2_lt_n : 2 < n := by omega
          have hsw2 := swap_step_state u1 hn0 (by simp : 0 < ([R[rho], 1] : List ℕ).length) h2_lt_n hi1_ge
          let σ2 := Equiv.swap (⟨2, h2_lt_n⟩ : Fin n) i1
          let u2 := u1 ∘ σ2
          have hu2_P : P u2 := hP_perm σ2 u1 hu1_P
          have hu2_ext : isExtImproper ell_target p u2 := hP_ext u2 hu2_P
          have hrange2 : ∀ i : Fin n, 1 ≤ u2 i % p ∧ u2 i % p ≤ half := fun i => hrange1 (σ2 i)
          have hu2_0 : u2 ⟨0, hn0⟩ % p = 1 := by
            rw [show u2 ⟨0, hn0⟩ = u1 ⟨0, hn0⟩ from hsw2.1, hu1_0]
          have hu2_1 : u2 ⟨1, h1_lt_n⟩ % p = R[rho] := by
            rw [show u2 ⟨1, h1_lt_n⟩ = u1 ⟨1, h1_lt_n⟩ from hsw2.2.1 1 (by simp), hu1_1]
          have hu2_2 : u2 ⟨2, h2_lt_n⟩ % p = S[sigma] := by
            rw [show u2 ⟨2, h2_lt_n⟩ = u1 i1 from hsw2.2.2.1, hi1_eq]
          have hmin2 : KeyMinimal p (orderlyKey rootRank rank1 sortedTail) (fun i => u2 i % p) :=
            keyMinimal_comp_perm rootRank rank1 hmin1 σ2
          have hrho2 : rhoK rootRank (fun i => u2 i % p) = (rho : WithTop ℕ) :=
            (rhoK_comp_perm rootRank (fun i => u1 i % p) σ2).trans hrho1
          have hsigma2 : sigmaK rootRank rank1 (fun i => u2 i % p) = (sigma : WithTop ℕ) :=
            (sigmaK_comp_perm rootRank rank1 (fun i => u1 i % p) σ2).trans hsigma_eq
          have hof2 : ∀ j i : Fin n, (ofTable.getD (u2 j % p) BitSet4.zero).test (u2 i % p) = false :=
            fun j i => hof1 (σ2 j) (σ2 i)
          have hs_le : S[sigma] ≤ half := by rw [← hu2_2]; exact (hrange2 ⟨2, h2_lt_n⟩).2
          have hcovChild' : ∀ t' < 256, covChild.test t' = true ↔
              t' < half ∧ ∃ (i : ℕ) (hi : i < ([R[rho], 1] : List ℕ).length),
                isBadTime n p (t' + 1) (u2 ⟨i, by simp at hi; omega⟩ % p) = true := fun t' ht' => by
            rw [hcovChild t' ht']
            constructor
            · rintro ⟨hlt, i, hi, hb⟩
              exact ⟨hlt, i, hi, by rw [show u2 ⟨i, by simp at hi; omega⟩ = u1 ⟨i, by simp at hi; omega⟩ from hsw2.2.1 i hi]; exact hb⟩
            · rintro ⟨hlt, i, hi, hb⟩
              exact ⟨hlt, i, hi, by rw [← show u2 ⟨i, by simp at hi; omega⟩ = u1 ⟨i, by simp at hi; omega⟩ from hsw2.2.1 i hi]; exact hb⟩
          have hcovNext := bitset4_cov_step_ord hhalf_255 u2 [R[rho], 1] covChild S[sigma] hs_le h2_lt_n
            hcovChild' hu2_2
          have hforbNext : ∀ j : Fin n, 3 ≤ j.val →
              (forb2.or (ofTable.getD S[sigma] BitSet4.zero)).test (u2 j % p) = false := by
            intro j hj
            rw [BitSet4.test_or]
            have h1 := hforb2 (σ2 j) (hsw2.2.2.2 j hj)
            have h2 : (ofTable.getD S[sigma] BitSet4.zero).test (u2 j % p) = false := by
              rw [← hu2_2]; exact hof2 ⟨2, h2_lt_n⟩ j
            change (forb2.test (u1 (σ2 j) % p) || (ofTable.getD S[sigma] BitSet4.zero).test (u2 j % p)) = false
            rw [h1, h2]; rfl
          have hpref2 : ∀ (i : ℕ) (hi : i < ([S[sigma], R[rho], 1] : List ℕ).length),
              ([S[sigma], R[rho], 1] : List ℕ).reverse[i]'(by simpa using hi) =
                u2 ⟨i, by simp at hi; omega⟩ % p := by
            intro i hi
            simp only [List.length_cons, List.length_nil] at hi
            match i with
            | 0 => simp [hu2_0]
            | 1 => simp [hu2_1]
            | 2 => simp [hu2_2]
          exact orderlyCoverSearchU64_sound (u := u2) hn0 hp2 hhalf_def hhalf_255 hell
            (by simp) (by simp; omega) hu2_ext hu2_0 hrange2 hpref2 hcovNext
            (fun j hj => hforbNext j (by simpa using hj))
            (fun _ _ => rfl) hrr_le (fun _ _ => rfl) hr1_le hrho2 hr_le hrr_rho
            (fun _ => hsigma2) (fun _ _ _ => rfl) hof2 hmin2
            (fun u'' l ⟨τ, hu''⟩ hu0'' hlen' hget' hl' =>
              hleaf u'' l (hu'' ▸ hP_perm τ u2 hu2_P) hu0'' hlen' hget' hl')
            hbody2
        · exact orderlyCoverSearchU64_sound (u := u1) hn0 hp2 hhalf_def hhalf_255 hell
            (by simp) (by simp; omega) hu1_ext hu1_0 hrange1 hpref1 hcovChild
            (fun j hj => hforbChild j (by simpa using hj))
            (fun _ _ => rfl) hrr_le (fun _ _ => rfl) hr1_le hrho1 hr_le hrr_rho
            (fun h => by omega) (fun h => by omega) hof1 hmin1
            (fun u'' l ⟨τ, hu''⟩ hu0'' hlen' hget' hl' =>
              hleaf u'' l (hu'' ▸ hP_perm τ u1 hu1_P) hu0'' hlen' hget' hl')
            hbody1
    · simp [hp0_ne] at hcheck

/-! ### Section 3: End-to-End Emptiness, Tight-Orbit, and Lonely Runner Prime-Gate Theorems -/

/-- **Main Soundness Theorem (`no_extImproper_of_orderlyCoverSearch_empty`):**
If `orderlyCoverChainSearch n p steps = true` (with `fix0` OFF on all steps, i.e.,
`validFixSteps 1 1 steps`), then `I_ext(n, stepsProd steps, p) = ∅`. -/
theorem no_extImproper_of_orderlyCoverSearch_empty {n p : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop : Nat.Coprime (stepsProd steps) p)
    (hvalid : validFixSteps 1 1 steps)
    (hcheck : orderlyCoverChainSearch n p steps = true) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper (stepsProd steps) p u := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  have hn0 : 0 < n := by omega
  unfold orderlyCoverChainSearch at hcheck
  exact orderlyCoverSearchTop_sound (P := isExtImproper (stepsProd steps) p)
    hn hp2 hprod_pos hcop
    (fun _ hu => hu)
    (fun a u ha hu => isExtImproper_unitScale hprod_pos (by omega) ha hu)
    (fun flip u hu => isExtImproper_signFlip flip hu)
    (fun σ u hu => isExtImproper_comp_perm σ hu)
    (fun u l hu hu0_p hlen hget hlift =>
      fastLiftChainU64_sound hn0 Nat.one_pos (by omega)
        (preloadLevelTables_valid n p _) hvalid
        (by rw [one_mul]; exact hu0_p) hlen
        (fun i => by rw [coverVecOfList_get hlen i, one_mul]; exact hget i)
        (by simpa [one_mul] using hu) hlift)
    hcheck

/-- **Stage-1 Tight-Orbit Orderly Soundness (`orderlyTightOrbitChainSearch_sound`):**
If `orderlyTightOrbitChainSearch n p steps = true` (with `fix0` OFF, `validFixSteps 1 1 steps`),
then every ext-improper tuple at level `stepsProd steps` lies in `inTightOrbitOf p`. -/
theorem orderlyTightOrbitChainSearch_sound {n p : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop : Nat.Coprime (stepsProd steps) p)
    (hvalid : validFixSteps 1 1 steps)
    (hcheck : orderlyTightOrbitChainSearch n p steps = true) :
    ∀ u : Fin n → ℕ, isExtImproper (stepsProd steps) p u → inTightOrbitOf p u := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  have hn0 : 0 < n := by omega
  intro u hu
  by_contra hnot_orb
  unfold orderlyTightOrbitChainSearch at hcheck
  exact orderlyCoverSearchTop_sound
    (P := fun v => isExtImproper (stepsProd steps) p v ∧ ¬ inTightOrbitOf p v)
    hn hp2 hprod_pos hcop
    (fun _ hv => hv.1)
    (fun a v ha hv =>
      ⟨isExtImproper_unitScale hprod_pos (by omega) ha hv.1,
       fun horb => hv.2 (inTightOrbitOf_of_unitScale (by omega) ha horb)⟩)
    (fun flip v hv =>
      ⟨isExtImproper_signFlip flip hv.1,
       fun horb => hv.2 (inTightOrbitOf_of_signFlip (hp := hp.pos) (fun i => hv.1.1 i) horb)⟩)
    (fun σ v hv =>
      ⟨isExtImproper_comp_perm σ hv.1,
       fun horb => hv.2 (inTightOrbitOf_of_comp horb)⟩)
    (fun v l hv hv0_p hlen hget hlift =>
      hv.2 (fastLiftChainU64Orbit_sound hn0 Nat.one_pos (by omega)
        (preloadLevelTables_valid n p _) hvalid
        (by rw [one_mul]; exact hv0_p) hlen
        (fun i => by rw [coverVecOfList_get hlen i, one_mul]; exact hget i)
        (by simpa [one_mul] using hv.1) hlift))
    hcheck u ⟨hu, hnot_orb⟩

/-! ### Drop-in `k = 10` and `k = 11` Orderly Prime-Gate Wrappers -/

theorem stepsProd_nineOrderly : stepsProd stepsNineOrderly = 10 := by decide

theorem validFixSteps_nineOrderly : validFixSteps 1 1 stepsNineOrderly :=
  ⟨by decide, (fun h => by cases h), by decide, (fun h => by cases h), trivial⟩

/-- **Drop-in `k = 10` (`n = 9`, `ell = 10`) Orderly Emptiness Soundness:**
`orderlyCoverChainSearch 9 p stepsNineOrderly = true → ∀ u, ¬ isExtImproper 10 p u`. -/
theorem orderlyCoverChainSearch_sound_nine {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hcheck : orderlyCoverChainSearch 9 p stepsNineOrderly = true) :
    ∀ u : Fin 9 → ℕ, ¬ isExtImproper 10 p u := by
  have hcop : Nat.Coprime 10 p := by
    have h2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by omega) h; omega).symm
    have h5 : Nat.Coprime 5 p :=
      (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by omega) h; omega).symm
    exact h2.mul_left h5
  have h := no_extImproper_of_orderlyCoverSearch_empty (n := 9) (p := p)
    (steps := stepsNineOrderly) (by omega) hp (by omega)
    (by rw [stepsProd_nineOrderly]; exact hcop) validFixSteps_nineOrderly hcheck
  simpa [stepsProd_nineOrderly] using h

/-- **End-to-end Lonely Runner prime-gate theorem from an orderly emptiness search:**
`orderlyCoverChainSearch n p steps = true` certifies `p ∣ speedProd v` for every counterexample `v`. -/
theorem dvd_speedProd_of_orderlyCoverSearch {n p : ℕ} {steps : List (ℕ × Bool)}
    (hn : 3 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop : Nat.Coprime (stepsProd steps) p)
    (hvalid : validFixSteps 1 1 steps)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : orderlyCoverChainSearch n p steps = true)
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev hn (stepsProd_pos_of_valid hvalid) hp.pos hprev
    (no_extImproper_of_orderlyCoverSearch_empty (by omega) hp hp2 hcop hvalid hcheck)
    hinj hpos hce

theorem stepsProd_tenOrderly : stepsProd stepsTenOrderly = 16 := by decide

theorem validFixSteps_tenOrderly : validFixSteps 1 1 stepsTenOrderly :=
  ⟨by decide, (fun h => by cases h),
   by decide, (fun h => by cases h),
   by decide, (fun h => by cases h),
   by decide, (fun h => by cases h), trivial⟩

/-- **Drop-in `k = 11` (`n = 10`, `ell = 16`) Orderly Stage-1 Tight-Orbit Soundness:**
`orderlyTightOrbitChainSearch 10 p stepsTenOrderly = true → ∀ u, isExtImproper 16 p u → inTightOrbitOf p u`. -/
theorem orderlyTightOrbitChainSearch_sound_ten {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcheck : orderlyTightOrbitChainSearch 10 p stepsTenOrderly = true) :
    ∀ u : Fin 10 → ℕ, isExtImproper 16 p u → inTightOrbitOf p u := by
  have hcop : Nat.Coprime 16 p := by
    have h2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by omega) h; omega).symm
    exact Nat.Coprime.pow_left 4 h2
  have h := orderlyTightOrbitChainSearch_sound (n := 10) (p := p)
    (steps := stepsTenOrderly) (by omega) hp hp2
    (by rw [stepsProd_tenOrderly]; exact hcop) validFixSteps_tenOrderly hcheck
  simpa [stepsProd_tenOrderly] using h

/-- **End-to-end `k = 11` prime gate from an orderly stage-1 `[2,2,2,2]` tight-orbit search**
(`110 < p ≤ 509`). -/
theorem dvd_speedProd_eleven_of_orderlyTightOrbit {p : ℕ}
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : orderlyTightOrbitChainSearch 10 p stepsTenOrderly = true)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_eleven_of_tight_stage hp hpgt (by decide) (by decide) hprev
    (fun u hu => orderlyTightOrbitChainSearch_sound_ten hp
      (Nat.lt_trans (by omega : 2 < 110) hpgt) hcheck u hu)
    hinj hpos hce

end LonelyRunner
