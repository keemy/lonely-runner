module

public meta import FastSieve
public import LonelyRunner.Sieve.CapPrune
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.CoverChecker
public import LonelyRunner.Sieve.CertChecker
public import LonelyRunner.Sieve.Multiplicity
public import LonelyRunner.Sieve.TightOrbitAssembly
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Soundness Proofs for Precompiled `FastSieve` & `LRC1` Bytecode Replay (`FastCertChecker`)

Proves soundness of the precompiled native-code engine in `FastSieve.lean`:
1. **Unboxed 256-bit `BitSet4` (`4 × UInt64`):** covers all primes `p ≤ 509` (`half ≤ 254`,
   enough through `k = 14`) with zero GMP `Nat` heap allocation.
2. **Precomputed 128-time `LevelTableU64`:** builds `good0, good1 : Array UInt64` ONCE per
   lifting level, shared across all level-1 covers.
3. **Allocation-free innermost-3-coordinate `fastLiftChainU64`:** unrolls the last 3
   coordinates (`liftLast1U64`, `liftLast2U64`, `liftLast3U64`) with `@[specialize]` and
   checks `CompositeElim.hasFewExceptionPrime` alongside GCD and full witness fallback.
4. **Streaming `LRC1` binary bytecode verifier (`fastVerifyLrc1`):** zero-AST single-pass
   replay of `lr-solver`'s `LRC1` `ByteArray` format (opcodes `0..9`, including hybrid
   `OP_LIFT_AUTO` and `OP_COVER_AUTO`).
5. **Standalone fast extended cover-chain verifier (`fastCoverChainSearch`):** direct
   register-only De Bruijn `BitSet4` MRV + zero-alloc `rem = 1` + `fastLiftChainU64`.
6. **Tight-orbit stage-1 (`fastTightOrbitChainSearch`):** same cover engine, but a
   completed leaf may be ext-improper if residues lie in the signed unit-orbit of
   `(1,…,n)`. Soundness is `fastTightOrbitChainSearch_sound`; k=19/k=11 drop-ins are
   `dvd_speedProd_nineteen_of_tight_search` / `dvd_speedProd_eleven_of_tight_search`.

All soundness theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Bridge lemmas between zero-Mathlib `FastSieve` primitives and `CoverChecker`/`CertChecker` -/

theorem fastDistToIntNat_eq (a q : ℕ) : fastDistToIntNat a q = coverDistToIntNat a q := by
  simp only [fastDistToIntNat, coverDistToIntNat, min_def]

theorem fastGapHoldsNat_eq (n t q v : ℕ) : fastGapHoldsNat n t q v = coverGapHoldsNat n t q v := by
  simp only [fastGapHoldsNat, coverGapHoldsNat, fastDistToIntNat_eq]

theorem fastIsBadTime_eq (n p t v : ℕ) : fastIsBadTime n p t v = isBadTime n p t v := by
  simp only [fastIsBadTime, isBadTime, fastDistToIntNat_eq]

theorem fastAllRange_eq (k : ℕ) (f : ℕ → Bool) : fastAllRange k f = allRange k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fastAllRange, allRange, ih]

theorem fastGcdSkip_eq (skip idx acc : ℕ) (l : List ℕ) :
    fastGcdSkip skip idx acc l = gcdSkip skip idx acc l := by
  induction l generalizing idx acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [fastGcdSkip, gcdSkip]
    split_ifs <;> exact ih _ _

theorem fastIsGcdCoprime_eq (ell p : ℕ) (v : List ℕ) :
    fastIsGcdCoprime ell p v = isGcdCoprimeFast ell p v := by
  unfold fastIsGcdCoprime isGcdCoprimeFast
  rw [fastAllRange_eq]
  congr 1; funext i; rw [fastGcdSkip_eq]

theorem fastCheckWitnessAt_eq (n q t : ℕ) (l : List ℕ) :
    fastCheckWitnessAt n q t l = checkWitnessAt n q t l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [fastCheckWitnessAt, checkWitnessAt, fastGapHoldsNat_eq, ih]

theorem fastHasTimeWitnessLoop_eq (n q : ℕ) (v : List ℕ) (k : ℕ) :
    fastHasTimeWitnessLoop n q v k = hasTimeWitnessLoop n q v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fastHasTimeWitnessLoop, hasTimeWitnessLoop, fastCheckWitnessAt_eq, ih]

theorem fastHasTimeWitnessHalf_eq (n ell p : ℕ) (v : List ℕ) :
    fastHasTimeWitnessHalf n ell p v = hasTimeWitnessHalf n ell p v := by
  unfold fastHasTimeWitnessHalf hasTimeWitnessHalf
  exact fastHasTimeWitnessLoop_eq n (ell * p) v (ell * p / 2)

theorem fastIsImproperBase_eq (n ell p : ℕ) (v : List ℕ) :
    fastIsImproperBase n ell p v = isImproperFast n ell p v := by
  simp only [fastIsImproperBase, isImproperFast, fastIsGcdCoprime_eq, fastHasTimeWitnessHalf_eq]

theorem fastNoDivisorFrom_eq (d k fuel : ℕ) :
    fastNoDivisorFrom d k fuel = noDivisorFrom d k fuel := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [fastNoDivisorFrom, noDivisorFrom]
    split_ifs <;> try rfl
    exact ih (k + 1)

theorem fastIsPrimeBool_eq (d : ℕ) : fastIsPrimeBool d = isPrimeBool d := by
  simp only [fastIsPrimeBool, isPrimeBool, fastNoDivisorFrom_eq]

theorem fastAllExceptDvd_eq (skip d idx : ℕ) (l : List ℕ) :
    fastAllExceptDvd skip d idx l = allExceptDvd skip d idx l := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => simp only [fastAllExceptDvd, allExceptDvd, ih]

theorem fastCountNotDvd_eq (d : ℕ) (l : List ℕ) :
    fastCountNotDvd d l = countNotDvd d l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [fastCountNotDvd, countNotDvd, ih]

theorem fastCoverersList_eq (n p half t : ℕ) :
    fastCoverersList n p half t = coverersList n p half t := by
  simp only [fastCoverersList, coverersList, fastIsBadTime_eq]

theorem fastCoverersTable_eq (n p half : ℕ) :
    fastCoverersTable n p half = coverersTable n p half := by
  simp only [fastCoverersTable, coverersTable, fastCoverersList_eq]

theorem fastGoodMaskFor_eq (n q ui : ℕ) (ts : List ℕ) :
    fastGoodMaskFor n q ui ts = goodMaskFor n q ui ts := by
  simp only [fastGoodMaskFor, goodMaskFor, fastGapHoldsNat_eq]

theorem fastAllBitsMask_eq (ts : List ℕ) : fastAllBitsMask ts = allBitsMask ts := rfl

theorem fastStepsProd_eq (steps : List (ℕ × Bool)) : fastStepsProd steps = stepsProd steps := by
  induction steps with
  | nil => rfl
  | cons st rest ih => rcases st with ⟨c, b⟩; simp [fastStepsProd, stepsProd, ih]

theorem fastValidFixStepsBool_eq (ell_fix ell : ℕ) (steps : List (ℕ × Bool)) :
    fastValidFixStepsBool ell_fix ell steps = validFixStepsBool ell_fix ell steps := by
  induction steps generalizing ell with
  | nil => rfl
  | cons st rest ih => rcases st with ⟨c, b⟩; simp [fastValidFixStepsBool, validFixStepsBool, ih]

theorem fastFiberLiftsAux_eq (c q_old : ℕ) (fixCur : Bool) (v : List ℕ) :
    fastFiberLiftsAux c q_old fixCur v = fiberLiftsAux c q_old fixCur v := by
  induction v generalizing fixCur with
  | nil => rfl
  | cons vi rest ih => simp [fastFiberLiftsAux, fiberLiftsAux, ih false]

/-! ### Section 1: `BitSet4` Soundness Lemmas -/

theorem uint64_toNat_testBit_eq_getLsbD (w : UInt64) (k : ℕ) :
    w.toNat.testBit k = w.toBitVec.getLsbD k := by
  rfl

theorem wordTestBit_eq_testBit (w : UInt64) {k : ℕ} (hk : k < 64) :
    wordTestBit w k = w.toNat.testBit k := by
  unfold wordTestBit
  have hk_mod : k.toUInt64.toNat % 64 = k := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hk]
  have hsh : (w >>> k.toUInt64).toNat = w.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, hk_mod, Nat.shiftRight_eq_div_pow]
  have hand : ((w >>> k.toUInt64) &&& 1).toNat = (w.toNat / 2 ^ k) % 2 := by
    rw [UInt64.toNat_and, hsh]
    change (w.toNat / 2 ^ k) &&& 1 = (w.toNat / 2 ^ k) % 2
    rw [Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [hand] at this
    exact this
  · intro h
    apply UInt64.toNat_inj.mp
    rw [hand]
    exact h

theorem wordTestBit_zero (k : ℕ) : wordTestBit 0 k = false := by
  unfold wordTestBit
  have h : ((0 : UInt64) >>> k.toUInt64) = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    simp
  rw [h]
  decide

theorem wordTestBit_or (a b : UInt64) {k : ℕ} (hk : k < 64) :
    wordTestBit (a ||| b) k = (wordTestBit a k || wordTestBit b k) := by
  rw [wordTestBit_eq_testBit _ hk, wordTestBit_eq_testBit _ hk, wordTestBit_eq_testBit _ hk,
    UInt64.toNat_or, Nat.testBit_or]

theorem wordTestBit_and (a b : UInt64) {k : ℕ} (hk : k < 64) :
    wordTestBit (a &&& b) k = (wordTestBit a k && wordTestBit b k) := by
  rw [wordTestBit_eq_testBit _ hk, wordTestBit_eq_testBit _ hk, wordTestBit_eq_testBit _ hk,
    UInt64.toNat_and, Nat.testBit_and]

theorem wordTestBit_not (a : UInt64) {k : ℕ} (hk : k < 64) :
    wordTestBit (~~~a) k = !wordTestBit a k := by
  rw [wordTestBit_eq_testBit _ hk, wordTestBit_eq_testBit _ hk,
    uint64_toNat_testBit_eq_getLsbD, uint64_toNat_testBit_eq_getLsbD]
  simp [UInt64.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hk]

theorem wordTestBit_setBit (w : UInt64) {k j : ℕ} (hk : k < 64) (hj : j < 64) :
    wordTestBit (wordSetBit w k) j = (wordTestBit w j || decide (k = j)) := by
  unfold wordSetBit
  rw [wordTestBit_or _ _ hj]
  congr 1
  rw [wordTestBit_eq_testBit _ hj, UInt64.toNat_shiftLeft]
  have hk_mod : k.toUInt64.toNat % 64 = k := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hk]
  rw [hk_mod]
  change (1 <<< k % 2 ^ 64).testBit j = decide (k = j)
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, testBit_one_shiftLeft]

theorem word_and_not_eq_zero_imp {a b : UInt64} (h : (a &&& ~~~b) = 0)
    {k : ℕ} (hk : k < 64) (ha : wordTestBit a k = true) :
    wordTestBit b k = true := by
  rw [wordTestBit_eq_testBit _ hk] at ha ⊢
  have hbv : (a &&& ~~~b).toBitVec.getLsbD k = (0 : UInt64).toBitVec.getLsbD k :=
    congrArg (fun x : UInt64 => x.toBitVec.getLsbD k) h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    decide_eq_true hk, Bool.true_and] at hbv
  rw [uint64_toNat_testBit_eq_getLsbD] at ha ⊢
  rw [ha, Bool.true_and] at hbv
  cases hb : b.toBitVec.getLsbD k <;> simp [hb] at hbv ⊢

theorem uint64_or_eq_zero {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have hhi := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) h
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_zero, BitVec.getLsbD_or,
      BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hhi
    simp [hhi.1]
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have hhi := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) h
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_zero, BitVec.getLsbD_or,
      BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hhi
    simp [hhi.2]

namespace BitSet4

theorem andNot_isSubsetOf (a b c : BitSet4) :
    (a.andNot b).isSubsetOf c = a.isSubsetOf (b.or c) := by
  unfold andNot or isSubsetOf
  have hw : ∀ x y z : UInt64, (x &&& ~~~y) &&& ~~~z = x &&& ~~~(y ||| z) := by
    intro x y z
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
      decide_eq_true hj, Bool.true_and]
    cases x.toBitVec.getLsbD j <;> cases y.toBitVec.getLsbD j <;> cases z.toBitVec.getLsbD j <;> rfl
  rw [hw a.w0 b.w0 c.w0, hw a.w1 b.w1 c.w1, hw a.w2 b.w2 c.w2, hw a.w3 b.w3 c.w3]

theorem test_zero (i : ℕ) : zero.test i = false := by
  unfold test zero
  split <;> simp [wordTestBit_zero]

theorem test_or (a b : BitSet4) (i : ℕ) :
    (a.or b).test i = (a.test i || b.test i) := by
  unfold test or
  have hmod : i % 64 < 64 := Nat.mod_lt i (by omega)
  split <;> simp [wordTestBit_or _ _ hmod]

theorem test_andNot (a b : BitSet4) (i : ℕ) :
    (a.andNot b).test i = (a.test i && !b.test i) := by
  unfold test andNot
  have hmod : i % 64 < 64 := Nat.mod_lt i (by omega)
  split <;> simp [wordTestBit_and _ _ hmod, wordTestBit_not _ hmod]

theorem test_set (b : BitSet4) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    (b.set i).test j = (b.test j || decide (i = j)) := by
  unfold set test
  have hmi : i % 64 < 64 := Nat.mod_lt i (by omega)
  have hmj : j % 64 < 64 := Nat.mod_lt j (by omega)
  have hqi : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  have hqj : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 ∨ j / 64 = 3 := by omega
  rcases hqi with hq | hq | hq | hq <;> rcases hqj with gq | gq | gq | gq
  all_goals
    simp only [hq, gq]
    first
    | (rw [wordTestBit_setBit _ hmi hmj]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
    | (have hne : i ≠ j := (by omega); simp [hne])

theorem isSubsetOf_sound {a b : BitSet4} (h : a.isSubsetOf b = true)
    {i : ℕ} (ha : a.test i = true) : b.test i = true := by
  unfold isSubsetOf at h
  rw [beq_iff_eq] at h
  have h012 := (uint64_or_eq_zero h).1
  have h3 := (uint64_or_eq_zero h).2
  have h01 := (uint64_or_eq_zero h012).1
  have h2 := (uint64_or_eq_zero h012).2
  have h0 := (uint64_or_eq_zero h01).1
  have h1 := (uint64_or_eq_zero h01).2
  unfold test at ha ⊢
  have hm : i % 64 < 64 := Nat.mod_lt i (by omega)
  rcases hq : i / 64 with _ | _ | _ | _ | k
  · simp only [hq] at ha ⊢; exact word_and_not_eq_zero_imp h0 hm ha
  · simp only [hq] at ha ⊢; exact word_and_not_eq_zero_imp h1 hm ha
  · simp only [hq] at ha ⊢; exact word_and_not_eq_zero_imp h2 hm ha
  · simp only [hq] at ha ⊢; exact word_and_not_eq_zero_imp h3 hm ha
  · simp only [hq] at ha; cases ha

theorem test_fullAux {k : ℕ} (hk : k ≤ 256) (acc : BitSet4) {i : ℕ} (hi : i < 256) :
    (fullAux k acc).test i = (acc.test i || decide (i < k)) := by
  induction k generalizing acc with
  | zero => simp [fullAux]
  | succ k' ih =>
    simp only [fullAux]
    rw [ih (by omega) _, test_set _ (by omega) hi]
    cases acc.test i <;> by_cases hlt : i < k' <;> by_cases heq : k' = i <;>
      simp [hlt, heq] <;> omega

theorem test_full {m i : ℕ} (hm : m ≤ 256) (hi : i < 256) :
    (full m).test i = decide (i < m) := by
  unfold full
  rw [test_fullAux hm zero hi, test_zero, Bool.false_or]

end BitSet4

/-! ### Section 2: Level-1 `BitSet4` Cover Table Soundness -/

theorem test_badTimeMask4Aux {n p v k t : ℕ} (hk : k ≤ 256) (ht : t < 256) (acc : BitSet4) :
    (badTimeMask4Aux n p v k acc).test t =
      (acc.test t || (decide (t < k) && isBadTime n p (t + 1) v)) := by
  induction k generalizing acc with
  | zero => simp [badTimeMask4Aux]
  | succ k' ih =>
    simp only [badTimeMask4Aux, fastIsBadTime_eq]
    rw [ih (by omega)]
    by_cases hb : isBadTime n p (k' + 1) v = true
    · simp only [hb, ↓reduceIte]
      rw [BitSet4.test_set _ (by omega) ht]
      by_cases hlt : t < k'
      · have hlt2 : t < k' + 1 := by omega
        have hne : k' ≠ t := by omega
        simp [hlt, hlt2, hne]
      · by_cases heq : k' = t
        · subst heq; simp [hb]
        · have hlt2 : ¬ t < k' + 1 := by omega
          simp [hlt, hlt2, heq]
    · have hbf : isBadTime n p (k' + 1) v = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : t < k'
      · have hlt2 : t < k' + 1 := by omega
        simp [hlt, hlt2]
      · by_cases heq : k' = t
        · subst heq; simp [hbf]
        · have hlt2 : ¬ t < k' + 1 := by omega
          simp [hlt, hlt2]

theorem test_badTimeMask4 {n p half v t : ℕ} (hhalf : half ≤ 256) (ht : t < 256) :
    (badTimeMask4 n p half v).test t =
      (decide (t < half) && isBadTime n p (t + 1) v) := by
  unfold badTimeMask4
  rw [test_badTimeMask4Aux hhalf ht BitSet4.zero, BitSet4.test_zero, Bool.false_or]

theorem maskTable4_getD {n p half v : ℕ} (hv : v ≤ half) :
    (maskTable4 n p half)[v]?.getD BitSet4.zero = badTimeMask4 n p half v := by
  unfold maskTable4
  have hsz : (Array.ofFn fun i : Fin (half + 1) => badTimeMask4 n p half i.val).size = half + 1 :=
    Array.size_ofFn
  rw [Array.getElem?_eq_getElem (by omega)]
  simp

/-! ### Section 3: `LevelTableU64` Soundness -/

theorem mem_hotWitnessTimes_lt {ell p : ℕ} :
    (∀ t ∈ (hotWitnessTimes ell p).1, t < ell * p) ∧
    (∀ t ∈ (hotWitnessTimes ell p).2, t < ell * p) := by
  unfold hotWitnessTimes
  dsimp only
  constructor
  · intro t ht
    have hmem := List.mem_of_mem_take ht
    rw [List.mem_filter] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem.2.2
  · intro t ht
    have hmem := List.mem_of_mem_drop (List.mem_of_mem_take ht)
    rw [List.mem_filter] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem.2.2

/-- Soundness invariant for a `LevelTableU64`. -/
structure LevelTableValid (n ell p : ℕ) (tbl : LevelTableU64) : Prop where
  hell_eq : tbl.ell = ell
  hts0_lt : ∀ t ∈ tbl.ts0, t < ell * p
  hts1_lt : ∀ t ∈ tbl.ts1, t < ell * p
  hgood0_sz : tbl.good0.size = ell * p
  hgood1_sz : tbl.good1.size = ell * p
  hgood0_bit : ∀ r (hr : r < ell * p), ∀ j < 64,
    (tbl.good0[r]'(by rw [hgood0_sz]; exact hr)).toNat.testBit j = true →
    ∃ hj : j < tbl.ts0.length, coverGapHoldsNat n tbl.ts0[j] (ell * p) r = true
  hgood1_bit : ∀ r (hr : r < ell * p), ∀ j < 64,
    (tbl.good1[r]'(by rw [hgood1_sz]; exact hr)).toNat.testBit j = true →
    ∃ hj : j < tbl.ts1.length, coverGapHoldsNat n tbl.ts1[j] (ell * p) r = true
  hinit0_bit : ∀ j < 64, tbl.init0.toNat.testBit j = true → j < tbl.ts0.length
  hinit1_bit : ∀ j < 64, tbl.init1.toNat.testBit j = true → j < tbl.ts1.length
  hprimes : ∀ d ∈ tbl.ellPrimes, Nat.Prime d ∧ d ∣ ell

theorem buildLevelTableU64_valid (n ell p : ℕ) :
    LevelTableValid n ell p (buildLevelTableU64 n ell p) := by
  unfold buildLevelTableU64
  have hlt := mem_hotWitnessTimes_lt (ell := ell) (p := p)
  refine ⟨rfl, hlt.1, hlt.2, Array.size_ofFn, Array.size_ofFn, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr j hj hbit
    simp only [Array.getElem_ofFn, fastGoodMaskFor_eq] at hbit
    rw [testBit_goodMaskFor n (ell * p) r _ j hj] at hbit
    split_ifs at hbit with hlt_j
    exact ⟨hlt_j, hbit⟩
  · intro r hr j hj hbit
    simp only [Array.getElem_ofFn, fastGoodMaskFor_eq] at hbit
    rw [testBit_goodMaskFor n (ell * p) r _ j hj] at hbit
    split_ifs at hbit with hlt_j
    exact ⟨hlt_j, hbit⟩
  · intro j hj hbit
    dsimp only at hbit ⊢
    rw [fastAllBitsMask_eq, testBit_allBitsMask _ j hj] at hbit
    exact decide_eq_true_eq.mp hbit
  · intro j hj hbit
    dsimp only at hbit ⊢
    rw [fastAllBitsMask_eq, testBit_allBitsMask _ j hj] at hbit
    exact decide_eq_true_eq.mp hbit
  · intro d hd
    rw [List.mem_filter] at hd
    simp only [Bool.and_eq_true, beq_iff_eq, fastIsPrimeBool_eq] at hd
    exact ⟨isPrimeBool_sound hd.2.2, Nat.dvd_of_mod_eq_zero hd.2.1⟩

theorem preloadLevelTables_valid (n p : ℕ) (ells : List ℕ) :
    ∀ tbl ∈ preloadLevelTables n p ells, LevelTableValid n tbl.ell p tbl := by
  induction ells with
  | nil => intro tbl hmem; simp [preloadLevelTables] at hmem
  | cons ell rest ih =>
    intro tbl hmem
    simp only [preloadLevelTables, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact buildLevelTableU64_valid n ell p
    · exact ih tbl hrest

theorem getLevelTable_valid {n p ell : ℕ} {cache : List LevelTableU64}
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl) :
    LevelTableValid n ell p (getLevelTable n p ell cache) := by
  unfold getLevelTable
  cases hf : cache.find? (fun t => t.ell == ell) with
  | none => exact buildLevelTableU64_valid n ell p
  | some tbl =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq : tbl.ell = ell := beq_iff_eq.mp (List.find?_some (p := fun (t : LevelTableU64) => t.ell == ell) hf)
    simpa [heq] using hcache tbl hmem

theorem hasFewExceptionFast_sound {n ell p : ℕ} {ellPrimes : List ℕ} {v : List ℕ}
    (hprimes : ∀ d ∈ ellPrimes, Nat.Prime d ∧ d ∣ ell)
    (hlen : v.length = n)
    (h : hasFewExceptionFast n ellPrimes v = true) :
    hasFewExceptionPrime n ell p (coverVecOfList (n := n) v) := by
  unfold hasFewExceptionFast at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd_mem, hcond⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastCountNotDvd_eq] at hcond
  obtain ⟨⟨he1, hen⟩, hcnt⟩ := hcond
  have ⟨hd_prime, hd_ell⟩ := hprimes d hd_mem
  rw [countNotDvd_eq_card hlen] at he1 hen hcnt
  exact ⟨d, hd_prime, dvd_mul_of_dvd_left hd_ell p, he1, hen, hcnt⟩

theorem isExtImproperFast_of_isExtImproper {n ell p : ℕ} {ellPrimes : List ℕ} {v : List ℕ}
    (hprimes : ∀ d ∈ ellPrimes, Nat.Prime d ∧ d ∣ ell)
    (hlen : v.length = n) (hq : 0 < ell * p)
    (h : isExtImproper ell p (coverVecOfList (n := n) v)) :
    isExtImproperFast n ell p ellPrimes v = true := by
  unfold isExtImproperFast
  rw [Bool.and_eq_true, Bool.not_eq_true', fastIsImproperBase_eq]
  refine ⟨?_, isImproperFast_of_isImproper hlen hq (isImproper_of_isExtImproper h)⟩
  cases hf : hasFewExceptionFast n ellPrimes v
  · rfl
  · exact absurd (Or.inr (hasFewExceptionFast_sound hprimes hlen hf)) h.2

/-! ### Section 4: `fastLiftChainU64` Soundness -/

theorem liftLast1U64_sound {q_old v_last k : ℕ} {good0 good1 : Array UInt64}
    {m0 m1 : UInt64} {slowLeaf : ℕ → Bool}
    (h : liftLast1U64 q_old good0 good1 v_last m0 m1 slowLeaf k = true)
    {a : ℕ} (ha : a < k) :
    let ui := v_last + a * q_old
    ((m0 &&& good0.getD ui 0) ||| (m1 &&& good1.getD ui 0)) ≠ 0 ∨ slowLeaf ui = true := by
  induction k with
  | zero => omega
  | succ k' ih =>
    simp only [liftLast1U64, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

theorem liftLast2U64_sound {c q_old v1 v2 k : ℕ} {good0 good1 : Array UInt64}
    {m0 m1 : UInt64} {slowLeaf2 : ℕ → ℕ → Bool}
    (h : liftLast2U64 c q_old good0 good1 v1 v2 m0 m1 slowLeaf2 k = true)
    {a1 a2 : ℕ} (ha1 : a1 < k) (ha2 : a2 < c) :
    let u1 := v1 + a1 * q_old
    let u2 := v2 + a2 * q_old
    let m0' := m0 &&& good0.getD u1 0
    let m1' := m1 &&& good1.getD u1 0
    ((m0' &&& good0.getD u2 0) ||| (m1' &&& good1.getD u2 0)) ≠ 0 ∨ slowLeaf2 u1 u2 = true := by
  induction k with
  | zero => omega
  | succ k' ih =>
    simp only [liftLast2U64, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha1 with hlt | rfl
    · exact ih h.2 hlt
    · exact liftLast1U64_sound h.1 ha2

theorem liftLast3U64_sound {c q_old v0 v1 v2 k : ℕ} {good0 good1 : Array UInt64}
    {m0 m1 : UInt64} {slowLeaf3 : ℕ → ℕ → ℕ → Bool}
    (h : liftLast3U64 c q_old good0 good1 v0 v1 v2 m0 m1 slowLeaf3 k = true)
    {a0 a1 a2 : ℕ} (ha0 : a0 < k) (ha1 : a1 < c) (ha2 : a2 < c) :
    let u0 := v0 + a0 * q_old
    let u1 := v1 + a1 * q_old
    let u2 := v2 + a2 * q_old
    let m0' := (m0 &&& good0.getD u0 0) &&& good0.getD u1 0
    let m1' := (m1 &&& good1.getD u0 0) &&& good1.getD u1 0
    ((m0' &&& good0.getD u2 0) ||| (m1' &&& good1.getD u2 0)) ≠ 0 ∨ slowLeaf3 u0 u1 u2 = true := by
  induction k with
  | zero => omega
  | succ k' ih =>
    simp only [liftLast3U64, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha0 with hlt | rfl
    · exact ih h.2 hlt
    · exact liftLast2U64_sound h.1 ha1 ha2

/-- Helper: if `(m0 ||| m1) ≠ 0` and `m0`/`m1` track witnesses in `tbl.ts0`/`tbl.ts1`
for every coordinate `i < n`, then `u` has a grid time witness at level `ell_new = c * ell`. -/
private theorem hasTimeWitness_of_masks_ne_zero {n ell_new p : ℕ} {tbl : LevelTableU64}
    {u : Fin n → ℕ} {m0 m1 : UInt64}
    (hq_new : 0 < ell_new * p)
    (htbl : LevelTableValid n ell_new p tbl)
    (hm0 : ∀ j < 64, m0.toNat.testBit j = true →
      ∃ hj : j < tbl.ts0.length, ∀ i : Fin n,
        coverGapHoldsNat n tbl.ts0[j] (ell_new * p) (u i % (ell_new * p)) = true)
    (hm1 : ∀ j < 64, m1.toNat.testBit j = true →
      ∃ hj : j < tbl.ts1.length, ∀ i : Fin n,
        coverGapHoldsNat n tbl.ts1[j] (ell_new * p) (u i % (ell_new * p)) = true)
    (hne : (m0 ||| m1) ≠ 0) :
    hasTimeWitness ell_new p (fun i => u i % (ell_new * p)) := by
  have hne01 : m0 ≠ 0 ∨ m1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by rw [h.1, h.2]; decide)
  rcases hne01 with hm0_ne | hm1_ne
  · obtain ⟨j, hj64, hbit⟩ := exists_testBit_of_uint64_ne_zero hm0_ne
    obtain ⟨hj_len, hgap⟩ := hm0 j hj64 hbit
    refine ⟨tbl.ts0[j], htbl.hts0_lt _ (List.getElem_mem hj_len), fun i => ?_⟩
    exact (coverGapHoldsNat_iff hq_new).mp (hgap i)
  · obtain ⟨j, hj64, hbit⟩ := exists_testBit_of_uint64_ne_zero hm1_ne
    obtain ⟨hj_len, hgap⟩ := hm1 j hj64 hbit
    refine ⟨tbl.ts1[j], htbl.hts1_lt _ (List.getElem_mem hj_len), fun i => ?_⟩
    exact (coverGapHoldsNat_iff hq_new).mp (hgap i)

/-- Updating a `good0`/`good1` witness mask by one more coordinate preserves the witness invariant. -/
private theorem mask_and_good_step {n ell_new p k : ℕ} {tbl : LevelTableU64}
    {u : Fin n → ℕ} {m0 m1 : UInt64}
    (hk : k < n) (htbl : LevelTableValid n ell_new p tbl)
    (hu_lt : u ⟨k, hk⟩ % (ell_new * p) < ell_new * p)
    (hm0 : ∀ j < 64, m0.toNat.testBit j = true →
      ∃ hj : j < tbl.ts0.length, ∀ (i : ℕ) (hi : i < k),
        coverGapHoldsNat n tbl.ts0[j] (ell_new * p) (u ⟨i, by omega⟩ % (ell_new * p)) = true)
    (hm1 : ∀ j < 64, m1.toNat.testBit j = true →
      ∃ hj : j < tbl.ts1.length, ∀ (i : ℕ) (hi : i < k),
        coverGapHoldsNat n tbl.ts1[j] (ell_new * p) (u ⟨i, by omega⟩ % (ell_new * p)) = true) :
    (∀ j < 64, (m0 &&& tbl.good0.getD (u ⟨k, hk⟩ % (ell_new * p)) 0).toNat.testBit j = true →
      ∃ hj : j < tbl.ts0.length, ∀ (i : ℕ) (hi : i < k + 1),
        coverGapHoldsNat n tbl.ts0[j] (ell_new * p) (u ⟨i, by omega⟩ % (ell_new * p)) = true) ∧
    (∀ j < 64, (m1 &&& tbl.good1.getD (u ⟨k, hk⟩ % (ell_new * p)) 0).toNat.testBit j = true →
      ∃ hj : j < tbl.ts1.length, ∀ (i : ℕ) (hi : i < k + 1),
        coverGapHoldsNat n tbl.ts1[j] (ell_new * p) (u ⟨i, by omega⟩ % (ell_new * p)) = true) := by
  set r := u ⟨k, hk⟩ % (ell_new * p)
  constructor
  · intro j hj64 hbit
    rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hbit
    obtain ⟨hj_len, hprev⟩ := hm0 j hj64 hbit.1
    have hget : tbl.good0.getD r 0 = tbl.good0[r]'(by rw [htbl.hgood0_sz]; exact hu_lt) := by
      simp [Array.getD, htbl.hgood0_sz, hu_lt]
    rw [hget] at hbit
    obtain ⟨_, hcur⟩ := htbl.hgood0_bit r hu_lt j hj64 hbit.2
    refine ⟨hj_len, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hprev i hlt
    · exact hcur
  · intro j hj64 hbit
    rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hbit
    obtain ⟨hj_len, hprev⟩ := hm1 j hj64 hbit.1
    have hget : tbl.good1.getD r 0 = tbl.good1[r]'(by rw [htbl.hgood1_sz]; exact hu_lt) := by
      simp [Array.getD, htbl.hgood1_sz, hu_lt]
    rw [hget] at hbit
    obtain ⟨_, hcur⟩ := htbl.hgood1_bit r hu_lt j hj64 hbit.2
    refine ⟨hj_len, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hprev i hlt
    · exact hcur

/-- Helper closing a completed leaf tuple `u_list` in `fastLiftFiberU64`. -/
private theorem fastLiftFiber_leaf_close {n ell p c : ℕ} {tbl : LevelTableU64}
    {nextStep : List ℕ → Bool} {u : Fin n → ℕ} {u_list : List ℕ} {m0 m1 : UInt64}
    (hq_new : 0 < (c * ell) * p)
    (htbl : LevelTableValid n (c * ell) p tbl)
    (hu_ext : isExtImproper (c * ell) p (fun i => u i % ((c * ell) * p)))
    (hlen : u_list.length = n)
    (hmod : ∀ i : Fin n, coverVecOfList (n := n) u_list i = u i % ((c * ell) * p))
    (hm0 : ∀ j < 64, m0.toNat.testBit j = true →
      ∃ hj : j < tbl.ts0.length, ∀ (i : ℕ) (hi : i < n),
        coverGapHoldsNat n tbl.ts0[j] ((c * ell) * p) (u ⟨i, hi⟩ % ((c * ell) * p)) = true)
    (hm1 : ∀ j < 64, m1.toNat.testBit j = true →
      ∃ hj : j < tbl.ts1.length, ∀ (i : ℕ) (hi : i < n),
        coverGapHoldsNat n tbl.ts1[j] ((c * ell) * p) (u ⟨i, hi⟩ % ((c * ell) * p)) = true)
    (hbranch : (m0 ||| m1) ≠ 0 ∨
      (!isExtImproperFast n (c * ell) p tbl.ellPrimes u_list || nextStep u_list) = true) :
    nextStep u_list = true := by
  rcases hbranch with hne | hslow
  · exfalso
    have hw := hasTimeWitness_of_masks_ne_zero hq_new htbl
      (fun j hj hb => let ⟨hjl, hg⟩ := hm0 j hj hb; ⟨hjl, fun i => hg i.val i.isLt⟩)
      (fun j hj hb => let ⟨hjl, hg⟩ := hm1 j hj hb; ⟨hjl, fun i => hg i.val i.isLt⟩)
      hne
    exact (isImproper_iff.mp (isImproper_of_isExtImproper hu_ext)).2.2 hw
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hslow
    rcases hslow with hfast_f | hnext
    · exfalso
      have hvec : coverVecOfList (n := n) u_list = fun i => u i % ((c * ell) * p) := funext hmod
      have htrue := isExtImproperFast_of_isExtImproper htbl.hprimes hlen hq_new (hvec ▸ hu_ext)
      rw [htrue] at hfast_f
      cases hfast_f
    · exact hnext

private theorem list_eq_ofFn_of_getElem {α : Type*} {n : ℕ} {f : Fin n → α} {l : List α}
    (hl : l.length = n) (hget : ∀ i : Fin n, l[i.val]'(by omega) = f i) :
    l = List.ofFn f := by
  apply List.ext_getElem (by simp [hl])
  intro i hi1 hi2
  rw [List.getElem_ofFn]
  exact hget ⟨i, by omega⟩

/-- Soundness of `fastLiftFiberU64` across all unrolled and general branches. -/
theorem fastLiftFiberU64_sound {n ell p c : ℕ} {tbl : LevelTableU64}
    {nextStep : List ℕ → Bool} {u : Fin n → ℕ}
    {fixCur : Bool} {rows accRev : List ℕ} {m0 m1 : UInt64}
    (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    (htbl : LevelTableValid n (c * ell) p tbl)
    (hlen : accRev.length + rows.length = n)
    (hu_ext : isExtImproper (c * ell) p (fun i => u i % ((c * ell) * p)))
    (hfix : fixCur = true → accRev = [] ∧ ∀ (hpos : 0 < n), u ⟨0, hpos⟩ / (ell * p) % c = 0)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % ((c * ell) * p))
    (hrows : ∀ (j : ℕ) (hj : j < rows.length),
      rows[j] = u ⟨accRev.length + j, by omega⟩ % (ell * p))
    (hm0 : ∀ j < 64, m0.toNat.testBit j = true →
      ∃ hj : j < tbl.ts0.length, ∀ (i : ℕ) (hi : i < accRev.length),
        coverGapHoldsNat n tbl.ts0[j] ((c * ell) * p) (u ⟨i, by omega⟩ % ((c * ell) * p)) = true)
    (hm1 : ∀ j < 64, m1.toNat.testBit j = true →
      ∃ hj : j < tbl.ts1.length, ∀ (i : ℕ) (hi : i < accRev.length),
        coverGapHoldsNat n tbl.ts1[j] ((c * ell) * p) (u ⟨i, by omega⟩ % ((c * ell) * p)) = true)
    (hcheck : fastLiftFiberU64 n ell p c tbl nextStep fixCur rows accRev m0 m1 = true) :
    nextStep (List.ofFn fun i : Fin n => u i % ((c * ell) * p)) = true := by
  have hq_old : 0 < ell * p := Nat.mul_pos hell hp
  have hq_new : 0 < (c * ell) * p := Nat.mul_pos (Nat.mul_pos hc hell) hp
  have hmul : c * (ell * p) = (c * ell) * p := by ring
  -- Helper: digit identity for coordinate `k`
  have hcoord : ∀ (k : ℕ) (hk : k < n),
      u ⟨k, hk⟩ % (ell * p) + (u ⟨k, hk⟩ / (ell * p) % c) * (ell * p) =
      u ⟨k, hk⟩ % ((c * ell) * p) := fun k hk => by
    rw [← hmul]; exact fiber_coord_eq (u ⟨k, hk⟩) (ell * p) c hq_old hc
  induction rows generalizing fixCur accRev m0 m1 with
  | nil =>
    have hacc_len : accRev.length = n := by simpa using hlen
    have hrev_len : accRev.reverse.length = n := by simpa using hacc_len
    have hmod_rev : ∀ i : Fin n, coverVecOfList (n := n) accRev.reverse i = u i % ((c * ell) * p) := by
      intro i
      rw [coverVecOfList_get hrev_len i]
      exact hpref i.val (by omega)
    have hrev_eq : accRev.reverse = List.ofFn (fun i : Fin n => u i % ((c * ell) * p)) :=
      list_eq_ofFn_of_getElem hrev_len (fun i => by rw [← coverVecOfList_get hrev_len i]; exact hmod_rev i)
    simp only [fastLiftFiberU64] at hcheck
    have hbranch : (m0 ||| m1) ≠ 0 ∨
        (!isExtImproperFast n (c * ell) p tbl.ellPrimes accRev.reverse || nextStep accRev.reverse) = true := by
      split_ifs at hcheck with hne
      · exact Or.inl (bne_iff_ne.mp hne)
      · exact Or.inr hcheck
    have hnext := fastLiftFiber_leaf_close hq_new htbl hu_ext hrev_len hmod_rev
      (fun j hj hb => let ⟨hjl, hg⟩ := hm0 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
      (fun j hj hb => let ⟨hjl, hg⟩ := hm1 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
      hbranch
    rwa [hrev_eq] at hnext
  | cons vi rest ih =>
    have hstep_pref : ∀ (acc : List ℕ) (x : ℕ) (hk : acc.length < n),
        (∀ (i : ℕ) (hi : i < acc.length),
          acc.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % ((c * ell) * p)) →
        x = u ⟨acc.length, hk⟩ % ((c * ell) * p) →
        ∀ (i : ℕ) (hi : i < (x :: acc).length),
          (x :: acc).reverse[i]'(by simpa using hi) =
            u ⟨i, by simp only [List.length_cons] at hi; omega⟩ % ((c * ell) * p) := by
      intro acc x hk hp_acc hx i hi
      have hi' : i < acc.length + 1 := by simpa using hi
      simp only [List.reverse_cons]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · rw [List.getElem_append_left (by simpa using hlt)]
        exact hp_acc i hlt
      · rw [List.getElem_append_right (by simp)]
        simp [hx]
    have hk0 : accRev.length < n := by simp at hlen; omega
    have hvi_eq : vi = u ⟨accRev.length, hk0⟩ % (ell * p) := by
      have h0 := hrows 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simpa using h0
    cases fixCur with
    | true =>
      obtain ⟨hacc_nil, hdig0⟩ := hfix rfl
      subst hacc_nil
      have hpos_n : 0 < n := by omega
      have h0_eq : vi = u ⟨0, hpos_n⟩ % ((c * ell) * p) := by
        have hc0 := hcoord 0 hpos_n
        rw [hdig0 hpos_n, zero_mul, add_zero] at hc0
        simpa [hvi_eq] using hc0
      simp only [fastLiftFiberU64] at hcheck
      have hu0_lt : u ⟨0, hpos_n⟩ % ((c * ell) * p) < (c * ell) * p := Nat.mod_lt _ hq_new
      have hstep := mask_and_good_step hpos_n htbl hu0_lt hm0 hm1
      rw [← h0_eq] at hstep
      refine ih (fixCur := false) (accRev := vi :: []) (by simp at hlen ⊢; omega)
        (fun h => by cases h)
        (hstep_pref [] vi hpos_n hpref h0_eq)
        (fun j hj => by
          have hj1 := hrows (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hj1
          simpa [Nat.add_comm, Nat.add_assoc] using hj1)
        hstep.1 hstep.2 hcheck
    | false =>
      rcases rest with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, more⟩⟩⟩
      · have hk0_end : accRev.length + 1 = n := by simp at hlen; omega
        simp only [fastLiftFiberU64] at hcheck
        set a0 := u ⟨accRev.length, hk0⟩ / (ell * p) % c
        have ha0_lt : a0 < c := Nat.mod_lt _ hc
        have hu0_eq : vi + a0 * (ell * p) = u ⟨accRev.length, hk0⟩ % ((c * ell) * p) := by
          rw [hvi_eq]; exact hcoord accRev.length hk0
        have hbr := liftLast1U64_sound hcheck ha0_lt
        rw [hu0_eq] at hbr
        have hu0_lt : u ⟨accRev.length, hk0⟩ % ((c * ell) * p) < (c * ell) * p := Nat.mod_lt _ hq_new
        have hstep := mask_and_good_step hk0 htbl hu0_lt hm0 hm1
        set u_list := (u ⟨accRev.length, hk0⟩ % ((c * ell) * p) :: accRev).reverse
        have hulen : u_list.length = n := by simp [u_list]; omega
        have hupref := hstep_pref accRev (u ⟨accRev.length, hk0⟩ % ((c * ell) * p)) hk0 hpref rfl
        have humod : ∀ i : Fin n, coverVecOfList (n := n) u_list i = u i % ((c * ell) * p) := by
          intro i
          rw [coverVecOfList_get hulen i]
          exact hupref i.val (by simp; omega)
        have hueq : u_list = List.ofFn (fun i : Fin n => u i % ((c * ell) * p)) :=
          list_eq_ofFn_of_getElem hulen (fun i => by rw [← coverVecOfList_get hulen i]; exact humod i)
        have hnext := fastLiftFiber_leaf_close hq_new htbl hu_ext hulen humod
          (fun j hj hb => let ⟨hjl, hg⟩ := hstep.1 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          (fun j hj hb => let ⟨hjl, hg⟩ := hstep.2 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          hbr
        rwa [hueq] at hnext
      · have hk1 : accRev.length + 1 < n := by simp at hlen; omega
        have hk1_end : accRev.length + 2 = n := by simp at hlen; omega
        have hv2_eq : v2 = u ⟨accRev.length + 1, hk1⟩ % (ell * p) := by
          have h1 := hrows 1 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
          exact h1
        simp only [fastLiftFiberU64] at hcheck
        set a1 := u ⟨accRev.length, hk0⟩ / (ell * p) % c
        set a2 := u ⟨accRev.length + 1, hk1⟩ / (ell * p) % c
        have ha1_lt : a1 < c := Nat.mod_lt _ hc
        have ha2_lt : a2 < c := Nat.mod_lt _ hc
        have hu1_eq : vi + a1 * (ell * p) = u ⟨accRev.length, hk0⟩ % ((c * ell) * p) := by
          rw [hvi_eq]; exact hcoord accRev.length hk0
        have hu2_eq : v2 + a2 * (ell * p) = u ⟨accRev.length + 1, hk1⟩ % ((c * ell) * p) := by
          rw [hv2_eq]; exact hcoord (accRev.length + 1) hk1
        have hbr := liftLast2U64_sound hcheck ha1_lt ha2_lt
        dsimp only at hbr
        rw [hu1_eq, hu2_eq] at hbr
        have hs1 := mask_and_good_step hk0 htbl (Nat.mod_lt _ hq_new) hm0 hm1
        have hs2 := mask_and_good_step hk1 htbl (Nat.mod_lt _ hq_new) hs1.1 hs1.2
        set x1 := u ⟨accRev.length, hk0⟩ % ((c * ell) * p)
        set x2 := u ⟨accRev.length + 1, hk1⟩ % ((c * ell) * p)
        set u_list := (x2 :: x1 :: accRev).reverse
        have hulen : u_list.length = n := by simp [u_list]; omega
        have hp1 := hstep_pref accRev x1 hk0 hpref rfl
        have hp2 := hstep_pref (x1 :: accRev) x2 (by simp; omega) hp1 rfl
        have humod : ∀ i : Fin n, coverVecOfList (n := n) u_list i = u i % ((c * ell) * p) := by
          intro i
          rw [coverVecOfList_get hulen i]
          exact hp2 i.val (by simp; omega)
        have hueq : u_list = List.ofFn (fun i : Fin n => u i % ((c * ell) * p)) :=
          list_eq_ofFn_of_getElem hulen (fun i => by rw [← coverVecOfList_get hulen i]; exact humod i)
        have hnext := fastLiftFiber_leaf_close hq_new htbl hu_ext hulen humod
          (fun j hj hb => let ⟨hjl, hg⟩ := hs2.1 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          (fun j hj hb => let ⟨hjl, hg⟩ := hs2.2 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          hbr
        rwa [hueq] at hnext
      · have hk1 : accRev.length + 1 < n := by simp at hlen; omega
        have hk2 : accRev.length + 2 < n := by simp at hlen; omega
        have hk2_end : accRev.length + 3 = n := by simp at hlen; omega
        have hv2_eq : v2 = u ⟨accRev.length + 1, hk1⟩ % (ell * p) := by
          have h1 := hrows 1 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
          exact h1
        have hv3_eq : v3 = u ⟨accRev.length + 2, hk2⟩ % (ell * p) := by
          have h2 := hrows 2 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
          exact h2
        simp only [fastLiftFiberU64] at hcheck
        set a0 := u ⟨accRev.length, hk0⟩ / (ell * p) % c
        set a1 := u ⟨accRev.length + 1, hk1⟩ / (ell * p) % c
        set a2 := u ⟨accRev.length + 2, hk2⟩ / (ell * p) % c
        have ha0_lt : a0 < c := Nat.mod_lt _ hc
        have ha1_lt : a1 < c := Nat.mod_lt _ hc
        have ha2_lt : a2 < c := Nat.mod_lt _ hc
        have hu0_eq : vi + a0 * (ell * p) = u ⟨accRev.length, hk0⟩ % ((c * ell) * p) := by
          rw [hvi_eq]; exact hcoord accRev.length hk0
        have hu1_eq : v2 + a1 * (ell * p) = u ⟨accRev.length + 1, hk1⟩ % ((c * ell) * p) := by
          rw [hv2_eq]; exact hcoord (accRev.length + 1) hk1
        have hu2_eq : v3 + a2 * (ell * p) = u ⟨accRev.length + 2, hk2⟩ % ((c * ell) * p) := by
          rw [hv3_eq]; exact hcoord (accRev.length + 2) hk2
        have hbr := liftLast3U64_sound hcheck ha0_lt ha1_lt ha2_lt
        dsimp only at hbr
        rw [hu0_eq, hu1_eq, hu2_eq] at hbr
        have hs0 := mask_and_good_step hk0 htbl (Nat.mod_lt _ hq_new) hm0 hm1
        have hs1 := mask_and_good_step hk1 htbl (Nat.mod_lt _ hq_new) hs0.1 hs0.2
        have hs2 := mask_and_good_step hk2 htbl (Nat.mod_lt _ hq_new) hs1.1 hs1.2
        set x0 := u ⟨accRev.length, hk0⟩ % ((c * ell) * p)
        set x1 := u ⟨accRev.length + 1, hk1⟩ % ((c * ell) * p)
        set x2 := u ⟨accRev.length + 2, hk2⟩ % ((c * ell) * p)
        set u_list := (x2 :: x1 :: x0 :: accRev).reverse
        have hulen : u_list.length = n := by simp [u_list]; omega
        have hp0 := hstep_pref accRev x0 hk0 hpref rfl
        have hp1 := hstep_pref (x0 :: accRev) x1 (by simp; omega) hp0 rfl
        have hp2 := hstep_pref (x1 :: x0 :: accRev) x2 (by simp; omega) hp1 rfl
        have humod : ∀ i : Fin n, coverVecOfList (n := n) u_list i = u i % ((c * ell) * p) := by
          intro i
          rw [coverVecOfList_get hulen i]
          exact hp2 i.val (by simp; omega)
        have hueq : u_list = List.ofFn (fun i : Fin n => u i % ((c * ell) * p)) :=
          list_eq_ofFn_of_getElem hulen (fun i => by rw [← coverVecOfList_get hulen i]; exact humod i)
        have hnext := fastLiftFiber_leaf_close hq_new htbl hu_ext hulen humod
          (fun j hj hb => let ⟨hjl, hg⟩ := hs2.1 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          (fun j hj hb => let ⟨hjl, hg⟩ := hs2.2 j hj hb; ⟨hjl, fun i hi => hg i (by omega)⟩)
          hbr
        rwa [hueq] at hnext
      · simp only [fastLiftFiberU64, fastAllRange_eq] at hcheck
        set a0 := u ⟨accRev.length, hk0⟩ / (ell * p) % c
        have ha0_lt : a0 < c := Nat.mod_lt _ hc
        have hbody := (allRange_eq_true.mp hcheck) a0 ha0_lt
        have hu0_eq : vi + a0 * (ell * p) = u ⟨accRev.length, hk0⟩ % ((c * ell) * p) := by
          rw [hvi_eq]; exact hcoord accRev.length hk0
        rw [hu0_eq] at hbody
        have hs0 := mask_and_good_step hk0 htbl (Nat.mod_lt _ hq_new) hm0 hm1
        refine ih (fixCur := false)
          (accRev := u ⟨accRev.length, hk0⟩ % ((c * ell) * p) :: accRev)
          (by simp at hlen ⊢; omega)
          (fun h => by cases h)
          (hstep_pref accRev (u ⟨accRev.length, hk0⟩ % ((c * ell) * p)) hk0 hpref rfl)
          (fun j hj => by
            have h := hrows (j + 1) (by simp at hj ⊢; omega)
            simp only [List.getElem_cons_succ] at h
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
          hs0.1 hs0.2 hbody

/-- Soundness of `fastLiftChainU64`: if `fastLiftChainU64` returns `true` on `u % (ell * p)`,
then `u` cannot be `(n, ell * stepsProd steps, p)`-extended-improper. -/
theorem fastLiftChainU64_sound {n p ell ell_fix : ℕ}
    {cache : List LevelTableU64} {steps : List (ℕ × Bool)} {v : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hell : 0 < ell) (hp1 : 1 < p)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix ell steps)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hu : isExtImproper (ell * stepsProd steps) p u)
    (hcheck : fastLiftChainU64 n p cache ell steps v = true) : False := by
  induction steps generalizing ell v with
  | nil => simp [fastLiftChainU64] at hcheck
  | cons st rest ih =>
    rcases st with ⟨c, fix0⟩
    obtain ⟨hc, hfix_dvd, hvalid_rest⟩ := hvalid
    simp only [fastLiftChainU64] at hcheck
    set tbl := getLevelTable n p (c * ell) cache
    have htbl : LevelTableValid n (c * ell) p tbl := getLevelTable_valid hcache
    have hrest_pos : 0 < stepsProd rest := stepsProd_pos_of_valid hvalid_rest
    have htarget_pos : 0 < ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; exact Nat.mul_pos hell (Nat.mul_pos hc hrest_pos)
    have hdvd_lvl : c * ell ∣ ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; exact ⟨stepsProd rest, by ring⟩
    have hu_mid : isExtImproper (c * ell) p (fun i => u i % ((c * ell) * p)) :=
      isExtImproper_of_dvd_level (Nat.mul_pos hc hell) htarget_pos (by omega) hdvd_lvl hu
    have hnext := fastLiftFiberU64_sound (u := u) (fixCur := fix0) (rows := v) (accRev := [])
      hell (by omega) hc htbl (by simp [hv_len]) hu_mid
      (fun hf => ⟨rfl, fun hpos => fiber_digit_zero_of_mod_eq_one hell hp1 hc (hfix_dvd hf) hu0⟩)
      (fun i hi => by simp at hi)
      (fun j hj => by
        have hget := coverVecOfList_get hv_len ⟨j, by omega⟩
        simpa [hget] using hv_mod ⟨j, by omega⟩)
      (fun j hj hb => ⟨htbl.hinit0_bit j hj hb, fun i hi => by simp at hi⟩)
      (fun j hj hb => ⟨htbl.hinit1_bit j hj hb, fun i hi => by simp at hi⟩)
      hcheck
    have hlvl_eq : (c * ell) * stepsProd rest = ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; ring
    exact ih (Nat.mul_pos hc hell) hvalid_rest (by simp)
      (fun i => by rw [coverVecOfList_get (by simp), List.getElem_ofFn])
      (hlvl_eq ▸ hu) hnext

/-! ### Section 5: Fast `BitSet4` MRV Level-1 Cover Search Soundness -/

theorem allCandsForb4_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {body : ℕ → BitSet4 → Bool}
    (hcands_lt : ∀ v ∈ cands, v < 256)
    (hu_lt : ∀ i : Fin n, u i % p < 256)
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.test (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : allCandsForb4 body cands forb = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : BitSet4),
      k ≤ i0.val ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → forb'.test (u j % p) = false) ∧
      body v forb' = true := by
  induction cands generalizing forb with
  | nil => obtain ⟨_, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    have hv_lt : v < 256 := hcands_lt v List.mem_cons_self
    have hvs_lt : ∀ w ∈ vs, w < 256 := fun w hw => hcands_lt w (List.mem_cons_of_mem v hw)
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandsForb4, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      exact ⟨v, i0, forb, hi0_ge, hi0_eq, hforb, ht.1⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → u j % p ≠ v := fun j hj heq => hhit ⟨j, hj, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge)) (fun hr => ⟨i, hi_ge, hr⟩)
      simp only [allCandsForb4] at ht
      cases hf : forb.test v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
        have hforb_next : ∀ j : Fin n, k ≤ j.val → (forb.set v).test (u j % p) = false := by
          intro j hj
          rw [BitSet4.test_set _ hv_lt (hu_lt j), hforb j hj]
          have hne : v ≠ u j % p := (hne_all j hj).symm
          simp [hne]
        exact ih hvs_lt hforb_next hex' ht.2
      · simp only [hf, ↓reduceIte] at ht
        exact ih hvs_lt hforb hex' ht

theorem allCandsLeaf4_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {body : ℕ → Bool}
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.test (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : allCandsLeaf4 body forb cands = true) :
    ∃ (v : ℕ) (i0 : Fin n), k ≤ i0.val ∧ u i0 % p = v ∧ body v = true := by
  induction cands with
  | nil => obtain ⟨_, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandsLeaf4, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      exact ⟨v, i0, hi0_ge, hi0_eq, ht.1⟩
    · have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd ⟨i, hi_ge, heq⟩ hhit) (fun hr => ⟨i, hi_ge, hr⟩)
      simp only [allCandsLeaf4] at ht
      split_ifs at ht with hf
      · exact ih hex' ht
      · rw [Bool.and_eq_true] at ht; exact ih hex' ht.2

/-- Helper: every element of `covTable[t]` lies in `[1, half]`. -/
private theorem mem_coverersTable_lt {n p half t v : ℕ}
    (hv : v ∈ (coverersTable n p half)[t]?.getD []) : v ≤ half := by
  unfold coverersTable at hv
  by_cases ht : t < half
  · rw [Array.getElem?_eq_getElem (by simp [ht])] at hv
    simp only [Option.getD_some, Array.getElem_ofFn, coverersList, List.mem_filter,
      List.mem_range'] at hv
    omega
  · rw [Array.getElem?_eq_none (by simp; omega)] at hv
    simp at hv

/-- Helper: if `full.isSubsetOf covered = false`, some `t < half` is uncovered in `covered`. -/
private theorem exists_uncovered_of_not_isSubsetOf {half : ℕ} {covered : BitSet4}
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
    rw [h0, h1, h2, h3]
    decide
  rw [hsub] at hf
  cases hf

/-- Helper: if `covered` tracks exact bad-time coverage for `accRev` of length `n`,
then `full.isSubsetOf covered = false` contradicts `isExtImproper ell_target p u`. -/
private theorem full_isSubsetOf_of_extImproper {n ell_target p half : ℕ}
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
    obtain ⟨t, ht_lt, huncov⟩ := exists_uncovered_of_not_isSubsetOf hhalf_256 hsub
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

/-- `BitSet4` version of `CoverChecker.exists_unmatched_coverer4`. -/
private theorem exists_unmatched_coverer4 {n ell p k t half : ℕ}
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

/-- Exact coverage update helper when appending a residue `v` to `acc`. -/
private theorem bitset4_cov_step {n p half : ℕ} (hhalf_255 : half < 256)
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

/-- Soundness of `fastCoverSearchU64`. -/
theorem fastCoverSearchU64_sound {n p ell_fix half : ℕ}
    {covBits : Array BitSet4} {cache : List LevelTableU64} {steps : List (ℕ × Bool)}
    {rem : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hhalf_p : half < p) (hhalf_255 : half < 256)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix 1 steps)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper (stepsProd steps) p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hcheck : fastCoverSearchU64 n p half (BitSet4.full half) (maskTable4 n p half) covBits
      (coverersTable n p half) cache steps rem covered forb accRev = true) : False := by
  have htarget_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [fastCoverSearchU64, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    have hacc_n : accRev.length = n := by omega
    have hsub : (BitSet4.full half).isSubsetOf covered = true :=
      full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu fun t ht256 => by
        rw [hcov_exact t ht256]
        constructor
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by omega⟩, hb⟩
        · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by omega, hb⟩
    rw [hsub] at hcheck
    rcases hcheck with hf | hlift
    · cases hf
    · have hrev_len : accRev.reverse.length = n := by simp; omega
      exact fastLiftChainU64_sound hn Nat.one_pos hp1 hcache hvalid hu0 hrev_len
        (fun i => by rw [coverVecOfList_get hrev_len i, one_mul]; exact hpref i.val (by omega))
        (by simpa [one_mul] using hu) hlift
  | succ rem' ih =>
    cases rem' with
    | zero =>
      have hk_lt : accRev.length < n := by omega
      have hacc_succ : accRev.length + 1 = n := by omega
      simp only [fastCoverSearchU64] at hcheck
      set uncov := (BitSet4.full half).andNot covered
      set t := firstUncovered4Fast uncov
      by_cases ht_lt : t < half
      · simp only [decide_eq_true ht_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        obtain ⟨huncov, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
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
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        have hcov_next := bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq])
        have hsub : (BitSet4.full half).isSubsetOf (covered.or ((maskTable4 n p half)[v]?.getD BitSet4.zero)) = true :=
          full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu' fun t' ht' => by
            rw [hcov_next t' ht']
            constructor
            · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by simp at hi; omega⟩, hb⟩
            · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by simp; omega, hb⟩
        rw [BitSet4.andNot_isSubsetOf] at hbody
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsub] at hbody
        rcases hbody with hf | hlift
        · cases hf
        · have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
          exact fastLiftChainU64_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
            (by rw [hu'_0]; exact hu0) hrev_len
            (fun i => by
              rw [coverVecOfList_get hrev_len i, one_mul]
              simp only [List.reverse_cons]
              rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
              · rw [List.getElem_append_left (by simpa using hlt)]
                rw [hpref i.val hlt, ← hu'_pref i.val hlt]
              · rw [List.getElem_append_right (by simp; omega)]
                have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
                subst hi_fin; simp [hu'_k, hi0_eq])
            (by simpa [one_mul] using hu') hlift
      · simp only [decide_eq_false ht_lt, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, hi0_ge, hi0_eq, hlift⟩ := allCandsLeaf4_sound hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
        exact fastLiftChainU64_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
          (by rw [hu'_0]; exact hu0) hrev_len
          (fun i => by
            rw [coverVecOfList_get hrev_len i, one_mul]
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i.val hlt, ← hu'_pref i.val hlt]
            · rw [List.getElem_append_right (by simp; omega)]
              have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
              subst hi_fin; simp [hu'_k, hi0_eq])
          (by simpa [one_mul] using hu') hlift
    | succ rem'' =>
      have hk_lt : accRev.length < n := by omega
      simp only [fastCoverSearchU64] at hcheck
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
          have hex := exists_unmatched_coverer4 htarget_pos (by omega) ht hhalf_p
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
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
          (isImproper_of_isExtImproper hu)
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForb4_sound
          (fun w hw => by have := mem_coverersTable_lt hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb hex_mem hall
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          hbody
      · simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForb4_sound
          (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          hbody

/-- **Main Soundness Theorem for `fastCoverChainSearch`:**
Proves `I_ext(n, q ^ k * ell_rem, p) = ∅` from a single `native_decide` call. -/
theorem fastCoverChainSearch_sound {n p q k ell_rem : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hcheck : fastCoverChainSearch n p steps = true) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper (q ^ k * ell_rem) p u := by
  intro u0 hu0
  obtain ⟨u, hu, hu0_mod, hrange⟩ :=
    exists_canonical_extImproper_primePow hn hq hrem hp hp2 hcop_qp hcop_rem ⟨u0, hu0⟩
  have hn0 : 0 < n := by omega
  have hu0_p : u ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu0_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hhalf_p : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [fastCoverChainSearch, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases h256 : 256 ≤ (p - 1) / 2
  · simp [h256] at hcheck
  · simp only [decide_eq_false h256, Bool.false_eq_true, ↓reduceIte, fastCoverersTable_eq] at hcheck
    exact fastCoverSearchU64_sound hn0 (by omega) hhalf_p (by omega)
      (preloadLevelTables_valid n p _) hvalid (by simp) (by simp; omega)
      (hprod.symm ▸ hu) hu0_mod hrange
      (fun i hi => by simp at hi; subst hi; simp [hu0_p])
      (fun t ht256 => by
        rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hlt, hb⟩
          exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
        · rintro ⟨hlt, i, hi, hb⟩
          simp at hi; subst hi
          exact ⟨hlt, by simpa [hu0_p] using hb⟩)
      (fun i _ => BitSet4.test_zero _)
      hcheck

theorem stepsProd_nine : stepsProd stepsNine = 10 := by decide

theorem validFixSteps_nine : validFixSteps (5 ^ 1) 1 stepsNine := by
  exact ⟨by decide, fun _ => by decide, by decide, (fun h => by cases h), trivial⟩

/-- **Drop-in `k = 10` (`n = 9`, `ell = 10`) Soundness Wrapper:**
`fastCoverChainSearch 9 p stepsNine = true → ∀ u, ¬ isExtImproper 10 p u` (for any prime `p > 5`). -/
theorem fastCoverChainSearch_sound_nine {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hcheck : fastCoverChainSearch 9 p stepsNine = true) :
    ∀ u : Fin 9 → ℕ, ¬ isExtImproper 10 p u := by
  have hcop_5p : Nat.Coprime (5 ^ 1) p := by
    refine Nat.Coprime.pow_left 1 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm
  have hcop_2 : Nat.Coprime 2 (5 ^ 1 * p) := by
    refine Nat.Coprime.mul_right (by decide) ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm
  have h := fastCoverChainSearch_sound (n := 9) (p := p) (q := 5) (k := 1) (ell_rem := 2)
    (by omega) (isPrimeBool_sound (by decide)) (by omega) hp (by omega)
    hcop_5p hcop_2 (by decide) validFixSteps_nine hcheck
  simpa using h

/-- Uniform `[3, 3]` (`ell = 9`) chain used by `k = 9` FastSieve shards.
Kept as a list literal so it does not clash with `Assembly.stepsEight`. -/
theorem fastCoverChainSearch_sound_eight {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hcheck : fastCoverChainSearch 8 p [(3, true), (3, true)] = true) :
    ∀ u : Fin 8 → ℕ, ¬ isExtImproper 9 p u := by
  have hcop_9p : Nat.Coprime (3 ^ 2) p := by
    refine Nat.Coprime.pow_left 2 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by omega) h; omega).symm
  have hvalid : validFixSteps (3 ^ 2) 1 [(3, true), (3, true)] := by
    refine ⟨by decide, fun _ => by decide, ?_⟩
    refine ⟨by decide, fun _ => by decide, trivial⟩
  have h := fastCoverChainSearch_sound (n := 8) (p := p) (q := 3) (k := 2) (ell_rem := 1)
    (by omega) Nat.prime_three (by omega) hp (by omega)
    hcop_9p (Nat.coprime_one_left _) (by decide) hvalid hcheck
  simpa using h

/-! ### Section 5b: Multiplicity two-branch cover search soundness (`J3`) -/

theorem isBadTime_iff_foldedBad {n p t v : ℕ} :
    isBadTime n p t v = true ↔ foldedBad n p t v := by
  unfold isBadTime foldedBad
  simp only [coverDistToIntNat, distToIntNat]
  exact decide_eq_true_iff

theorem not_injective_of_half_lt {n p : ℕ} {u : Fin n → ℕ}
    (hhalf : (p - 1) / 2 < n)
    (hdom : ∀ i : Fin n, u i % p ∈ foldedDomain p) :
    ¬ Function.Injective (fun i : Fin n => u i % p) := by
  intro hinj
  have hcard := Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hinj
  have himg_le : (Finset.univ.image fun i : Fin n => u i % p).card ≤ (foldedDomain p).card :=
    Finset.card_le_card (fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hdom i)
  have hdom_card : (foldedDomain p).card = (p - 1) / 2 := by
    unfold foldedDomain; rw [Nat.card_Icc]; omega
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem allCandsInj4_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {body : ℕ → BitSet4 → Bool}
    (hcands_lt : ∀ v ∈ cands, v < 256)
    (hu_lt : ∀ i : Fin n, u i % p < 256)
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.test (u i % p) = false)
    (hinj : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → u i % p = u j % p → i = j)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : allCandsInj4 body cands forb = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : BitSet4),
      k ≤ i0.val ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → j ≠ i0 → forb'.test (u j % p) = false) ∧
      body v forb' = true := by
  induction cands generalizing forb with
  | nil => obtain ⟨_, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    have hv_lt : v < 256 := hcands_lt v List.mem_cons_self
    have hvs_lt : ∀ w ∈ vs, w < 256 := fun w hw => hcands_lt w (List.mem_cons_of_mem v hw)
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandsInj4, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      refine ⟨v, i0, forb.set v, hi0_ge, hi0_eq, ?_, ht.1⟩
      intro j hj hne
      rw [BitSet4.test_set _ hv_lt (hu_lt j), hforb j hj]
      have hneq : v ≠ u j % p := fun h =>
        hne (hinj j i0 hj hi0_ge (h.symm.trans hi0_eq.symm))
      simp [hneq]
    · have hne_all : ∀ j : Fin n, k ≤ j.val → u j % p ≠ v := fun j hj heq => hhit ⟨j, hj, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge)) (fun hr => ⟨i, hi_ge, hr⟩)
      simp only [allCandsInj4] at ht
      cases hf : forb.test v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
        have hforb_next : ∀ j : Fin n, k ≤ j.val → (forb.set v).test (u j % p) = false := by
          intro j hj
          rw [BitSet4.test_set _ hv_lt (hu_lt j), hforb j hj]
          have hne : v ≠ u j % p := (hne_all j hj).symm
          simp [hne]
        exact ih hvs_lt hforb_next hex' ht.2
      · simp only [hf, ↓reduceIte] at ht
        exact ih hvs_lt hforb hex' ht

/-- `allCandsForb4` restricted to prefix indices `< n - 1` (Branch 2). -/
theorem allCandsForb4_sound_pref {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {body : ℕ → BitSet4 → Bool}
    (hcands_lt : ∀ v ∈ cands, v < 256)
    (hu_lt : ∀ i : Fin n, u i % p < 256)
    (hforb : ∀ i : Fin n, k ≤ i.val → i.val < n - 1 → forb.test (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ i.val < n - 1 ∧ u i % p ∈ cands)
    (ht : allCandsForb4 body cands forb = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : BitSet4),
      k ≤ i0.val ∧ i0.val < n - 1 ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → j.val < n - 1 → forb'.test (u j % p) = false) ∧
      body v forb' = true := by
  induction cands generalizing forb with
  | nil => obtain ⟨_, _, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    have hv_lt : v < 256 := hcands_lt v List.mem_cons_self
    have hvs_lt : ∀ w ∈ vs, w < 256 := fun w hw => hcands_lt w (List.mem_cons_of_mem v hw)
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ i0.val < n - 1 ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_lt, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge hi0_lt
      simp only [allCandsForb4, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      exact ⟨v, i0, forb, hi0_ge, hi0_lt, hi0_eq, hforb, ht.1⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → j.val < n - 1 → u j % p ≠ v :=
        fun j hj hlt heq => hhit ⟨j, hj, hlt, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ i.val < n - 1 ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hi_lt, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge hi_lt))
          (fun hr => ⟨i, hi_ge, hi_lt, hr⟩)
      simp only [allCandsForb4] at ht
      cases hf : forb.test v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
        have hforb_next : ∀ j : Fin n, k ≤ j.val → j.val < n - 1 →
            (forb.set v).test (u j % p) = false := by
          intro j hj hlt
          rw [BitSet4.test_set _ hv_lt (hu_lt j), hforb j hj hlt]
          have hne : v ≠ u j % p := (hne_all j hj hlt).symm
          simp [hne]
        exact ih hvs_lt hforb_next hex' ht.2
      · simp only [hf, ↓reduceIte] at ht
        exact ih hvs_lt hforb hex' ht

theorem exists_unmatched_pref {n p k t half : ℕ} {covered : BitSet4} {u : Fin n → ℕ}
    (_hn : 2 ≤ n) (_hk : k < n - 1) (hhalf : half = (p - 1) / 2) (ht : t < half)
    (hcov_all : coversAll n p
      ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u i % p))
    (hplaced : ∀ (i : ℕ), i < k → ∀ (hin : i < n),
      isBadTime n p (t + 1) (u ⟨i, hin⟩ % p) = true → covered.test t = true)
    (huncov : covered.test t = false) :
    ∃ i : Fin n, k ≤ i.val ∧ i.val < n - 1 ∧
      isBadTime n p (t + 1) (u i % p) = true := by
  have ht_mem : t + 1 ∈ foldedDomain p := by
    unfold foldedDomain
    rw [Finset.mem_Icc]
    have : t + 1 ≤ (p - 1) / 2 := by rw [← hhalf]; omega
    omega
  obtain ⟨v, hvS, hbad⟩ := hcov_all (t + 1) ht_mem
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvS
  have hi_lt : i.val < n - 1 := (Finset.mem_filter.mp hi).2
  have hb : isBadTime n p (t + 1) (u i % p) = true :=
    (isBadTime_iff_foldedBad).mpr hbad
  refine ⟨i, ?_, hi_lt, hb⟩
  by_contra hnk
  have : i.val < k := by omega
  have := hplaced i.val this i.isLt hb
  rw [this] at huncov
  cases huncov

theorem allCandsLeaf4_sound_pref {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {body : ℕ → Bool}
    (hforb : ∀ i : Fin n, k ≤ i.val → i.val < n - 1 → forb.test (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ i.val < n - 1 ∧ u i % p ∈ cands)
    (ht : allCandsLeaf4 body forb cands = true) :
    ∃ (v : ℕ) (i0 : Fin n),
      k ≤ i0.val ∧ i0.val < n - 1 ∧ u i0 % p = v ∧ body v = true := by
  induction cands with
  | nil => obtain ⟨_, _, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ i0.val < n - 1 ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_lt, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge hi0_lt
      simp only [allCandsLeaf4, hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      exact ⟨v, i0, hi0_ge, hi0_lt, hi0_eq, ht.1⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → j.val < n - 1 → u j % p ≠ v :=
        fun j hj hlt heq => hhit ⟨j, hj, hlt, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ i.val < n - 1 ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hi_lt, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge hi_lt))
          (fun hr => ⟨i, hi_ge, hi_lt, hr⟩)
      simp only [allCandsLeaf4] at ht
      cases hf : forb.test v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
        exact ih hex' ht.2
      · simp only [hf, ↓reduceIte] at ht
        exact ih hex' ht

theorem coprime_stepsProd_p {q k ell_rem p : ℕ}
    (hcop_qp : Nat.Coprime (q ^ k) p) (hcop_rem : Nat.Coprime ell_rem (q ^ k * p)) :
    Nat.Coprime (q ^ k * ell_rem) p :=
  hcop_qp.mul_left (hcop_rem.coprime_dvd_right (dvd_mul_left p (q ^ k)))

theorem mem_foldedDomain_of_hrange {p : ℕ} {x : ℕ}
    (h : 1 ≤ x ∧ x ≤ (p - 1) / 2) : x ∈ foldedDomain p := by
  unfold foldedDomain; rw [Finset.mem_Icc]; exact h

private theorem full_isSubsetOf_of_prefix_covers {n p half : ℕ}
    {covered : BitSet4} {u : Fin n → ℕ}
    (hn : 2 ≤ n) (hhalf : half = (p - 1) / 2) (hhalf_256 : half ≤ 256)
    (hcov_all : coversAll n p
      ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u i % p))
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < n - 1),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true) :
    (BitSet4.full half).isSubsetOf covered = true := by
  cases hsub : (BitSet4.full half).isSubsetOf covered with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨t, ht_lt, huncov⟩ := exists_uncovered_of_not_isSubsetOf hhalf_256 hsub
    have ht_mem : t + 1 ∈ foldedDomain p := by
      unfold foldedDomain
      rw [Finset.mem_Icc]
      have : t + 1 ≤ (p - 1) / 2 := by rw [← hhalf]; omega
      omega
    obtain ⟨v, hvS, hbad⟩ := hcov_all (t + 1) ht_mem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvS
    have hi_lt : i.val < n - 1 := (Finset.mem_filter.mp hi).2
    have hb : isBadTime n p (t + 1) (u i % p) = true := (isBadTime_iff_foldedBad).mpr hbad
    have ht_t := (hcov_exact t (by omega)).mpr ⟨ht_lt, i.val, hi_lt, by simpa using hb⟩
    rw [ht_t] at huncov
    cases huncov

/-- Soundness of Branch-1 injective `fastCoverSearchInjU64`. -/
theorem fastCoverSearchInjU64_sound {n p ell_fix half : ℕ}
    {covBits : Array BitSet4} {cache : List LevelTableU64} {steps : List (ℕ × Bool)}
    {rem : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hhalf_p : half < p) (hhalf_255 : half < 256)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix 1 steps)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper (stepsProd steps) p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hinj : Function.Injective (fun i : Fin n => u i % p))
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hcheck : fastCoverSearchInjU64 n p half (BitSet4.full half) (maskTable4 n p half) covBits
      (coverersTable n p half) cache steps rem covered forb accRev = true) : False := by
  have htarget_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [fastCoverSearchInjU64, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    have hacc_n : accRev.length = n := by omega
    have hsub : (BitSet4.full half).isSubsetOf covered = true :=
      full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu fun t ht256 => by
        rw [hcov_exact t ht256]
        constructor
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by omega⟩, hb⟩
        · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by omega, hb⟩
    rw [hsub] at hcheck
    rcases hcheck with hf | hlift
    · cases hf
    · have hrev_len : accRev.reverse.length = n := by simp; omega
      exact fastLiftChainU64_sound hn Nat.one_pos hp1 hcache hvalid hu0 hrev_len
        (fun i => by rw [coverVecOfList_get hrev_len i, one_mul]; exact hpref i.val (by omega))
        (by simpa [one_mul] using hu) hlift
  | succ rem' ih =>
    cases rem' with
    | zero =>
      have hk_lt : accRev.length < n := by omega
      simp only [fastCoverSearchInjU64] at hcheck
      set uncov := (BitSet4.full half).andNot covered
      set t := firstUncovered4Fast uncov
      by_cases ht_lt : t < half
      · simp only [decide_eq_true ht_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        obtain ⟨huncov, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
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
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        have hcov_next := bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p
          (by rw [hu'_k, hi0_eq])
        have hsub : (BitSet4.full half).isSubsetOf
            (covered.or ((maskTable4 n p half)[v]?.getD BitSet4.zero)) = true :=
          full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu' fun t' ht' => by
            rw [hcov_next t' ht']
            constructor
            · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by simp at hi; omega⟩, hb⟩
            · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by simp; omega, hb⟩
        rw [BitSet4.andNot_isSubsetOf] at hbody
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsub] at hbody
        rcases hbody with hf | hlift
        · cases hf
        · have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
          exact fastLiftChainU64_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
            (by rw [hu'_0]; exact hu0) hrev_len
            (fun i => by
              rw [coverVecOfList_get hrev_len i, one_mul]
              simp only [List.reverse_cons]
              rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
              · rw [List.getElem_append_left (by simpa using hlt)]
                rw [hpref i.val hlt, ← hu'_pref i.val hlt]
              · rw [List.getElem_append_right (by simp; omega)]
                have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
                subst hi_fin; simp [hu'_k, hi0_eq])
            (by simpa [one_mul] using hu') hlift
      · simp only [decide_eq_false ht_lt, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, hi0_ge, hi0_eq, hlift⟩ := allCandsLeaf4_sound hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
        exact fastLiftChainU64_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
          (by rw [hu'_0]; exact hu0) hrev_len
          (fun i => by
            rw [coverVecOfList_get hrev_len i, one_mul]
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i.val hlt, ← hu'_pref i.val hlt]
            · rw [List.getElem_append_right (by simp; omega)]
              have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
              subst hi_fin; simp [hu'_k, hi0_eq])
          (by simpa [one_mul] using hu') hlift
    | succ rem'' =>
      have hk_lt : accRev.length < n := by omega
      simp only [fastCoverSearchInjU64] at hcheck
      set packed := pickMrvTime4Packed (BitSet4.full half) covBits covered forb
      by_cases hp_ne : (packed >>> 16) != 0xFFFF
      · simp only [hp_ne, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcheck
        set t := (packed &&& 0xFFFF).toNat
        obtain ⟨⟨ht_lt, huncov⟩, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
          (isImproper_of_isExtImproper hu)
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsInj4_sound
          (fun w hw => by have := mem_coverersTable_lt hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb
          (fun i j _ _ h => hinj h) hex_mem hall
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) (fun i j h => σ.injective (hinj (by simpa [u'] using h)))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by
            simp only [List.length_cons] at hj
            have hne : σ j ≠ i0 := by
              intro heq
              have hjval : j.val = accRev.length := by
                have := congrArg Fin.val
                  ((Equiv.injective σ) (heq.trans (Equiv.swap_apply_left _ _).symm))
                simpa using this
              omega
            exact hforb' (σ j) (hsw.2.2.2 j hj) hne)
          hbody
      · simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsInj4_sound
          (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb
          (fun i j _ _ h => hinj h) hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) (fun i j h => σ.injective (hinj (by simpa [u'] using h)))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by
            simp only [List.length_cons] at hj
            have hne : σ j ≠ i0 := by
              intro heq
              have hjval : j.val = accRev.length := by
                have := congrArg Fin.val
                  ((Equiv.injective σ) (heq.trans (Equiv.swap_apply_left _ _).symm))
                simpa using this
              omega
            exact hforb' (σ j) (hsw.2.2.2 j hj) hne)
          hbody

private theorem coversAll_prefix_comp_swap {n p k : ℕ} {u : Fin n → ℕ}
    {i0 : Fin n} (_hn : 2 ≤ n) (hk : k < n) (hk_pref : k < n - 1)
    (hi0_lt : i0.val < n - 1)
    (hcov : coversAll n p
      ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u i % p)) :
    coversAll n p
      ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image
        fun i => (u ∘ Equiv.swap (⟨k, hk⟩ : Fin n) i0) i % p) := by
  intro t' ht'
  obtain ⟨v', hvS, hbad⟩ := hcov t' ht'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvS
  have hi_lt : i.val < n - 1 := (Finset.mem_filter.mp hi).2
  let σ := Equiv.swap (⟨k, hk⟩ : Fin n) i0
  have hpre : (σ.symm i).val < n - 1 := by
    rw [Equiv.symm_swap]
    by_cases hieq : i = ⟨k, hk⟩
    · subst hieq; rw [Equiv.swap_apply_left]; exact hi0_lt
    · by_cases hik : i = i0
      · subst hik; rw [Equiv.swap_apply_right]; exact hk_pref
      · rw [Equiv.swap_apply_of_ne_of_ne hieq hik]; exact hi_lt
  exact ⟨u i % p,
    Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩,
      by simp [σ]⟩,
    hbad⟩

/-- Soundness of Branch-2 prefix `fastCoverSearchPrefU64`.
Invariant: `accRev` is the first `n - 1 - rem` coordinates; `rem = 0` fills the last speed. -/
theorem fastCoverSearchPrefU64_sound {n p ell_fix half : ℕ}
    {covBits : Array BitSet4} {cache : List LevelTableU64} {steps : List (ℕ × Bool)}
    {rem : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 2 ≤ n) (hp1 : 1 < p) (hhalf : half = (p - 1) / 2)
    (_hhalf_p : half < p) (hhalf_255 : half < 256)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix 1 steps)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n - 1)
    (hu : isExtImproper (stepsProd steps) p u)
    (hu0 : u ⟨0, by omega⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hcov_all : coversAll n p
      ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u i % p))
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → i.val < n - 1 →
      forb.test (u i % p) = false)
    (hcheck : fastCoverSearchPrefU64 n p half (BitSet4.full half) (maskTable4 n p half) covBits
      (coverersTable n p half) cache steps rem covered forb accRev = true) : False := by
  have hn0 : 0 < n := by omega
  have htarget_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [fastCoverSearchPrefU64, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    have hacc : accRev.length = n - 1 := by omega
    have hsub : (BitSet4.full half).isSubsetOf covered = true :=
      full_isSubsetOf_of_prefix_covers hn hhalf (by omega) hcov_all fun t ht256 => by
        rw [hcov_exact t ht256]
        constructor
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, by omega, hb⟩
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, by omega, hb⟩
    rw [hsub] at hcheck
    rcases hcheck with hf | hlift
    · cases hf
    · have hk_lt : accRev.length < n := by omega
      have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
        refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
        have hr := hrange ⟨accRev.length, hk_lt⟩
        rw [List.mem_range']
        exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
      obtain ⟨v, i0, hi0_ge, hi0_eq, hleaf⟩ :=
        allCandsLeaf4_sound (fun i _ => BitSet4.test_zero _) hex_mem hlift
      have hsw := swap_step_state u hn0 hacc_pos hk_lt hi0_ge
      let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
      let u' := u ∘ σ
      have hu'_0 : u' ⟨0, hn0⟩ = u ⟨0, hn0⟩ := hsw.1
      have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
      have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
      have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
      have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
      exact fastLiftChainU64_sound (u := u') hn0 Nat.one_pos hp1 hcache hvalid
        (by rw [hu'_0]; exact hu0) hrev_len
        (fun i => by
          rw [coverVecOfList_get hrev_len i, one_mul]
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i.val hlt, ← hu'_pref i.val hlt]
          · rw [List.getElem_append_right (by simp; omega)]
            have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
            subst hi_fin; simp [hu'_k, hi0_eq])
        (by simpa [one_mul] using hu') hleaf
  | succ rem' ih =>
    cases rem' with
    | zero =>
      have hk_lt : accRev.length < n := by omega
      have hk_pref : accRev.length < n - 1 := by omega
      simp only [fastCoverSearchPrefU64] at hcheck
      set uncov := (BitSet4.full half).andNot covered
      set t := firstUncovered4Fast uncov
      by_cases ht_lt : t < half
      · simp only [decide_eq_true ht_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        obtain ⟨huncov, hall⟩ := hcheck
        have hex_cov := exists_unmatched_pref hn hk_pref hhalf ht_lt hcov_all
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hi_cov_lt, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ i.val < n - 1 ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, hi_cov_lt,
            mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, hi0_ge, hi0_lt, hi0_eq, hbody⟩ :=
          allCandsLeaf4_sound_pref hforb hex_mem hall
        have hsw := swap_step_state u hn0 hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn0⟩ = u ⟨0, hn0⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hσ_pref : ∀ i : Fin n, i.val < n - 1 → (σ i).val < n - 1 := by
          intro i hi
          by_cases hieq : i = i0
          · subst hieq; rw [Equiv.swap_apply_right]; omega
          · by_cases hik : i = ⟨accRev.length, hk_lt⟩
            · subst hik; rw [Equiv.swap_apply_left]; exact hi0_lt
            · rw [Equiv.swap_apply_of_ne_of_ne hik hieq]; exact hi
        have hcov_u' : coversAll n p
            ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) :=
          coversAll_prefix_comp_swap hn hk_lt hk_pref hi0_lt hcov_all
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) hcov_u'
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj hlt => by
            simp only [List.length_cons] at hj
            exact hforb (σ j) (hsw.2.2.2 j hj) (hσ_pref j (by omega)))
          hbody
      · simp only [decide_eq_false ht_lt, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ i.val < n - 1 ∧
            u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, by omega⟩, le_refl _, hk_pref, ?_⟩
          have hr := hrange ⟨accRev.length, by omega⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, by omega⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, hi0_ge, hi0_lt, hi0_eq, hbody⟩ :=
          allCandsLeaf4_sound_pref hforb hex_mem hcheck
        have hsw := swap_step_state u hn0 hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn0⟩ = u ⟨0, hn0⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hσ_pref : ∀ i : Fin n, i.val < n - 1 → (σ i).val < n - 1 := by
          intro i hi
          by_cases hieq : i = i0
          · subst hieq; rw [Equiv.swap_apply_right]; omega
          · by_cases hik : i = ⟨accRev.length, hk_lt⟩
            · subst hik; rw [Equiv.swap_apply_left]; exact hi0_lt
            · rw [Equiv.swap_apply_of_ne_of_ne hik hieq]; exact hi
        have hcov_u' : coversAll n p
            ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) :=
          coversAll_prefix_comp_swap hn hk_lt hk_pref hi0_lt hcov_all
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) hcov_u'
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj hlt => by
            simp only [List.length_cons] at hj
            exact hforb (σ j) (hsw.2.2.2 j hj) (hσ_pref j (by omega)))
          hbody
    | succ rem'' =>
      have hk_lt : accRev.length < n := by omega
      have hk_pref : accRev.length < n - 1 := by omega
      simp only [fastCoverSearchPrefU64] at hcheck
      set packed := pickMrvTime4Packed (BitSet4.full half) covBits covered forb
      by_cases hp_ne : (packed >>> 16) != 0xFFFF
      · simp only [hp_ne, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcheck
        set t := (packed &&& 0xFFFF).toNat
        obtain ⟨⟨ht_lt, huncov⟩, hall⟩ := hcheck
        have hex_cov := exists_unmatched_pref hn hk_pref hhalf ht_lt hcov_all
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hi_cov_lt, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ i.val < n - 1 ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, hi_cov_lt,
            mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_lt, hi0_eq, hforb', hbody⟩ :=
          allCandsForb4_sound_pref
            (fun w hw => by have := mem_coverersTable_lt hw; omega)
            (fun i => by have := (hrange i).2; omega) hforb hex_mem hall
        have hsw := swap_step_state u hn0 hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn0⟩ = u ⟨0, hn0⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hσ_pref : ∀ i : Fin n, i.val < n - 1 → (σ i).val < n - 1 := by
          intro i hi
          by_cases hieq : i = i0
          · subst hieq; rw [Equiv.swap_apply_right]; omega
          · by_cases hik : i = ⟨accRev.length, hk_lt⟩
            · subst hik; rw [Equiv.swap_apply_left]; exact hi0_lt
            · rw [Equiv.swap_apply_of_ne_of_ne hik hieq]; exact hi
        have hcov_u' : coversAll n p
            ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) :=
          coversAll_prefix_comp_swap hn hk_lt hk_pref hi0_lt hcov_all
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) hcov_u'
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj hlt => by
            simp only [List.length_cons] at hj
            exact hforb' (σ j) (hsw.2.2.2 j hj) (hσ_pref j (by omega)))
          hbody
      · simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ i.val < n - 1 ∧
            u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, by omega⟩, le_refl _, hk_pref, ?_⟩
          have hr := hrange ⟨accRev.length, by omega⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, by omega⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_lt, hi0_eq, hforb', hbody⟩ :=
          allCandsForb4_sound_pref
            (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
            (fun i => by have := (hrange i).2; omega) hforb hex_mem hcheck
        have hsw := swap_step_state u hn0 hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn0⟩ = u ⟨0, hn0⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hσ_pref : ∀ i : Fin n, i.val < n - 1 → (σ i).val < n - 1 := by
          intro i hi
          by_cases hieq : i = i0
          · subst hieq; rw [Equiv.swap_apply_right]; omega
          · by_cases hik : i = ⟨accRev.length, hk_lt⟩
            · subst hik; rw [Equiv.swap_apply_left]; exact hi0_lt
            · rw [Equiv.swap_apply_of_ne_of_ne hik hieq]; exact hi
        have hcov_u' : coversAll n p
            ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) :=
          coversAll_prefix_comp_swap hn hk_lt hk_pref hi0_lt hcov_all
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i)) hcov_u'
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj hlt => by
            simp only [List.length_cons] at hj
            exact hforb' (σ j) (hsw.2.2.2 j hj) (hσ_pref j (by omega)))
          hbody

/-- If the last folded residue already appears in the prefix, the prefix image equals
the full image. -/
theorem prefix_image_eq_univ_of_last_hit {n p : ℕ} {u : Fin n → ℕ}
    (hn : 2 ≤ n)
    (hhit : ∃ k : Fin n, k.val < n - 1 ∧ u k % p = u ⟨n - 1, by omega⟩ % p) :
    ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u i % p) =
      Finset.univ.image (fun i : Fin n => u i % p) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases hlt : i.val < n - 1
    · exact ⟨i, hlt, rfl⟩
    · have hival : i.val = n - 1 :=
        le_antisymm (Nat.le_sub_one_of_lt i.isLt) (Nat.le_of_not_lt hlt)
      obtain ⟨k, hk, heq⟩ := hhit
      refine ⟨k, hk, ?_⟩
      have hi_last : i = ⟨n - 1, by have := i.isLt; omega⟩ := Fin.ext hival
      rw [heq, hi_last]

/-- Non-injective folded residues: permute `{1, …, n-1}` so the prefix of `n-1`
covers, without moving index `0` (so a `fix0` representative stays `fix0`). -/
theorem exists_fix0_prefix_cover {n ell p : ℕ} {u : Fin n → ℕ}
    (hn : 2 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hu : isExtImproper ell p u)
    (hnotinj : ¬ Function.Injective (fun i : Fin n => u i % p)) :
    ∃ (u' : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      isExtImproper ell p u' ∧
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      u' = u ∘ σ ∧
      coversAll n p
        ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) := by
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i0, j0, hf, hne⟩ := hnotinj
  let z : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hfull := coversAll_of_isImproper hell hp hp2 (isImproper_of_isExtImproper hu)
  have hz_ne_last : z ≠ last := by
    intro h
    have hval := congrArg Fin.val h
    simp [z, last] at hval
    omega
  have hval_lt : ∀ x : Fin n, x ≠ last → x.val < n - 1 := by
    intro x hx
    have hxne : x.val ≠ n - 1 := by
      intro he
      exact hx (Fin.ext (by simp [last]; exact he))
    have := x.isLt
    omega
  by_cases hhit : ∃ k : Fin n, k.val < n - 1 ∧ u k % p = u last % p
  · refine ⟨u, Equiv.refl _, hu, rfl, rfl, ?_⟩
    rw [prefix_image_eq_univ_of_last_hit hn hhit]
    exact hfull
  · have hne_last_of : ∀ x y : Fin n, u x % p = u y % p → x ≠ y → x ≠ last := by
      intro x y heq hxy hxl
      have hy_ne : y ≠ last := fun h => hxy (hxl.trans h.symm)
      exact hhit ⟨y, hval_lt y hy_ne, by rw [← hxl, heq]⟩
    have hi0_ne_last : i0 ≠ last := hne_last_of i0 j0 hf hne
    have hj0_ne_last : j0 ≠ last := hne_last_of j0 i0 hf.symm hne.symm
    let j : Fin n := if j0 = z then i0 else j0
    let other : Fin n := if j0 = z then j0 else i0
    have hres : u j % p = u other % p := by
      by_cases hz : j0 = z
      · simp [j, other, hz, hf]
      · simp [j, other, hz, hf]
    have hj_ne_z : j ≠ z := by
      dsimp [j]
      split_ifs with hz
      · intro h; exact hne (h.trans hz.symm)
      · exact hz
    have hj_ne_last : j ≠ last := by
      dsimp [j]
      split_ifs with hz
      · exact hi0_ne_last
      · exact hj0_ne_last
    have hother_ne_j : other ≠ j := by
      dsimp [other, j]
      split_ifs with hz
      · exact hne.symm
      · exact hne
    have hother_ne_last : other ≠ last := by
      dsimp [other]
      split_ifs with hz
      · exact hj0_ne_last
      · exact hi0_ne_last
    have hother_pref : other.val < n - 1 := hval_lt other hother_ne_last
    have hj_pref : j.val < n - 1 := hval_lt j hj_ne_last
    let σ := Equiv.swap last j
    have hσz : σ z = z := Equiv.swap_apply_of_ne_of_ne hz_ne_last hj_ne_z.symm
    refine ⟨u ∘ σ, σ, isExtImproper_comp_perm σ hu, hσz, rfl, ?_⟩
    have heq : ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image
        fun i => (u ∘ σ) i % p) = Finset.univ.image (fun i : Fin n => u i % p) := by
      ext x
      simp only [Function.comp_apply, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact ⟨σ i, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k = last
        · refine ⟨j, hj_pref, ?_⟩
          subst hk
          rw [Equiv.swap_apply_right]
        · by_cases hkj : k = j
          · refine ⟨other, hother_pref, ?_⟩
            rw [Equiv.swap_apply_of_ne_of_ne hother_ne_last hother_ne_j, hkj, hres]
          · refine ⟨k, hval_lt k hk, ?_⟩
            rw [Equiv.swap_apply_of_ne_of_ne hk hkj]
    rw [heq]
    exact hfull

/-- **Main soundness theorem for `fastCoverChainSearchMult`:**
`fastCoverChainSearchMult n p steps = true` implies `I_ext(n, q^k * ell_rem, p) = ∅`. -/
theorem fastCoverChainSearchMult_sound {n p q k ell_rem : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hcheck : fastCoverChainSearchMult n p steps = true) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper (q ^ k * ell_rem) p u := by
  intro u0 hu0
  have hell_pos : 0 < q ^ k * ell_rem := Nat.mul_pos (pow_pos hq.pos k) hrem
  obtain ⟨u, hu, hu0_mod, hrange⟩ :=
    exists_canonical_extImproper_primePow hn hq hrem hp hp2 hcop_qp hcop_rem ⟨u0, hu0⟩
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hhalf_p : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
  have hdom : ∀ i : Fin n, u i % p ∈ foldedDomain p :=
    fun i => mem_foldedDomain_of_hrange (hrange i)
  simp only [fastCoverChainSearchMult, decide_eq_false (show ¬ n ≤ 1 by omega),
    Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases h256 : 256 ≤ (p - 1) / 2
  · simp [h256] at hcheck
  · simp only [decide_eq_false h256, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hhalf_255 : (p - 1) / 2 < 256 := by omega
    have hcache := preloadLevelTables_valid n p (stepLevels 1 steps)
    by_cases hinj : Function.Injective (fun i : Fin n => u i % p)
    · by_cases hhalf_n : (p - 1) / 2 < n
      · exact (not_injective_of_half_lt hhalf_n hdom hinj).elim
      · simp only [decide_eq_false hhalf_n, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, fastCoverersTable_eq] at hcheck
        obtain ⟨hinj_check, _hpref_check⟩ := hcheck
        have hu0_p : u ⟨0, hn0⟩ % p = 1 := by
          rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu0_mod,
            Nat.mod_eq_of_lt (by omega)]
        have hforb1 : ∀ i : Fin n, 1 ≤ i.val →
            (BitSet4.zero.set 1).test (u i % p) = false := by
          intro i hi
          have hult : u i % p < 256 := by have := (hrange i).2; omega
          rw [BitSet4.test_set _ (by omega) hult, BitSet4.test_zero]
          have hne : (1 : ℕ) ≠ u i % p := by
            intro heq
            have hi0 : i = ⟨0, hn0⟩ := hinj (heq.symm.trans hu0_p.symm)
            have hival : i.val = 0 := by
              have := congrArg Fin.val hi0
              simpa using this
            omega
          simp [hne]
        exact fastCoverSearchInjU64_sound (accRev := [1]) (rem := n - 1) (u := u)
          (covered := (maskTable4 n p ((p - 1) / 2))[1]?.getD BitSet4.zero)
          (forb := BitSet4.zero.set 1) hn0 (by omega) hhalf_p hhalf_255 hcache hvalid
          (by simp) (by simp; omega) (hprod.symm ▸ hu) hu0_mod hrange hinj
          (fun i hi => by simp at hi; subst hi; simp [hu0_p])
          (fun t ht256 => by
            rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
              Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hlt, hb⟩
              exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
            · rintro ⟨hlt, i, hi, hb⟩
              simp at hi; subst hi
              exact ⟨hlt, by simpa [hu0_p] using hb⟩)
          (fun i hi => hforb1 i (by simp at hi; omega)) hinj_check
    · have hpref_true : fastCoverSearchPrefU64 n p ((p - 1) / 2) (BitSet4.full ((p - 1) / 2))
          (maskTable4 n p ((p - 1) / 2))
          (covererBitsTable4 n p ((p - 1) / 2) (coverersTable n p ((p - 1) / 2)))
          (coverersTable n p ((p - 1) / 2)) (preloadLevelTables n p (stepLevels 1 steps))
          steps (n - 2)
          ((maskTable4 n p ((p - 1) / 2))[1]?.getD BitSet4.zero)
          BitSet4.zero [1] = true := by
        by_cases hlt : (p - 1) / 2 < n
        · simp only [decide_eq_true hlt, ↓reduceIte, Bool.true_and, fastCoverersTable_eq] at hcheck
          exact hcheck
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            fastCoverersTable_eq] at hcheck
          exact hcheck.2
      obtain ⟨u', σ, hu', hσ0, hu'eq, hcov'⟩ :=
        exists_fix0_prefix_cover hn hell_pos hp hp2 hu hinj
      have hu0_p : u' ⟨0, hn0⟩ % p = 1 := by
        have hu0u : u ⟨0, hn0⟩ % p = 1 := by
          rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu0_mod,
            Nat.mod_eq_of_lt (by omega)]
        rw [hu'eq, Function.comp_apply, hσ0, hu0u]
      have hfix' : u' ⟨0, hn0⟩ % (q ^ k * p) = 1 := by
        rw [hu'eq, Function.comp_apply, hσ0, hu0_mod]
      have hrange' : ∀ i : Fin n, 1 ≤ u' i % p ∧ u' i % p ≤ (p - 1) / 2 := by
        intro i
        rw [hu'eq, Function.comp_apply]
        exact hrange (σ i)
      exact fastCoverSearchPrefU64_sound hn (by omega) rfl hhalf_p hhalf_255 hcache hvalid
        (by simp) (by simp; omega) (hprod.symm ▸ hu') hfix' hrange'
        hcov'
        (fun i hi => by simp at hi; subst hi; simp [hu0_p])
        (fun t ht256 => by
          rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hlt, hb⟩
            exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
          · rintro ⟨hlt, i, hi, hb⟩
            simp at hi; subst hi
            exact ⟨hlt, by simpa [hu0_p] using hb⟩)
        (fun i _ _ => BitSet4.test_zero _) hpref_true

theorem fastCoverChainSearchMult_six_41 :
    fastCoverChainSearchMult 6 41 [(2, true), (2, true), (2, true), (7, false)] = true := by
  native_decide

/-- Smoke: `n = 6`, `p = 41`, `ell = 56` (`[2, 2, 2, 7]`) is empty for the two-branch search. -/
theorem fastCoverChainSearchMult_sound_six_41 :
    ∀ u : Fin 6 → ℕ, ¬ isExtImproper 56 41 u := by
  have hp : Nat.Prime 41 := isPrimeBool_sound (by decide)
  have hcop_qp : Nat.Coprime (2 ^ 3) 41 := by
    refine Nat.Coprime.pow_left 3 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm
  have hcop_rem : Nat.Coprime 7 (2 ^ 3 * 41) := by
    refine Nat.Coprime.mul_right (by decide) ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm
  have hcheck : fastCoverChainSearchMult 6 41 stepsSix = true := by
    simpa [stepsSix] using fastCoverChainSearchMult_six_41
  simpa using
    fastCoverChainSearchMult_sound (n := 6) (p := 41) (q := 2) (k := 3) (ell_rem := 7)
      (by omega) Nat.prime_two (by omega) hp (by omega)
      hcop_qp hcop_rem (by decide) validFixSteps_six hcheck

/-! ### Section 6: Streaming `LRC1` Binary Bytecode Replay Soundness -/

theorem replayList_sound {α : Type} {body : α → ℕ → Option ℕ} {xs : List α} {pos posEnd : ℕ}
    (h : replayList body xs pos = some posEnd) {x : α} (hx : x ∈ xs) :
    ∃ pos1 pos2, body x pos1 = some pos2 := by
  induction xs generalizing pos with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [replayList] at h
    cases hb : body y pos with
    | none => rw [hb] at h; cases h
    | some pos' =>
      rw [hb] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨pos, pos', hb⟩
      · exact ih h hmem

theorem replayCands4_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : BitSet4} {pos posEnd : ℕ}
    {body : ℕ → BitSet4 → ℕ → Option ℕ}
    (hcands_lt : ∀ v ∈ cands, v < 256)
    (hu_lt : ∀ i : Fin n, u i % p < 256)
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.test (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : replayCands4 body cands forb pos = some posEnd) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : BitSet4) (pos1 pos2 : ℕ),
      k ≤ i0.val ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → forb'.test (u j % p) = false) ∧
      body v forb' pos1 = some pos2 := by
  induction cands generalizing forb pos with
  | nil => obtain ⟨_, _, hm⟩ := hex; simp at hm
  | cons v vs ih =>
    have hv_lt : v < 256 := hcands_lt v List.mem_cons_self
    have hvs_lt : ∀ w ∈ vs, w < 256 := fun w hw => hcands_lt w (List.mem_cons_of_mem v hw)
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnf : forb.test v = false := by rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [replayCands4, hnf, Bool.false_eq_true, ↓reduceIte] at ht
      cases hb : body v forb pos with
      | none => rw [hb] at ht; cases ht
      | some pos' => exact ⟨v, i0, forb, pos, pos', hi0_ge, hi0_eq, hforb, hb⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → u j % p ≠ v := fun j hj heq => hhit ⟨j, hj, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge)) (fun hr => ⟨i, hi_ge, hr⟩)
      simp only [replayCands4] at ht
      cases hf : forb.test v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at ht
        cases hb : body v forb pos with
        | none => rw [hb] at ht; cases ht
        | some pos' =>
          rw [hb] at ht
          have hforb_next : ∀ j : Fin n, k ≤ j.val → (forb.set v).test (u j % p) = false := by
            intro j hj
            rw [BitSet4.test_set _ hv_lt (hu_lt j), hforb j hj]
            have hne : v ≠ u j % p := (hne_all j hj).symm
            simp [hne]
          exact ih hvs_lt hforb_next hex' ht
      · simp only [hf, ↓reduceIte] at ht
        exact ih hvs_lt hforb hex' ht

theorem replayLiftBytecode_sound {n p ell_target ell_fix fuel ell pos posEnd : ℕ}
    {cache : List LevelTableU64} {data : ByteArray} {v : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hell : 0 < ell) (htarget : 0 < ell_target)
    (hdvd_ell : ell ∣ ell_target)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hu : isExtImproper ell_target p u)
    (hcheck : replayLiftBytecode n p ell_target ell_fix cache data fuel ell v pos = some posEnd) : False := by
  induction fuel generalizing ell v pos posEnd with
  | zero => simp [replayLiftBytecode] at hcheck
  | succ fuel' ih =>
    unfold replayLiftBytecode at hcheck
    simp only [fastCheckWitnessAt_eq, fastAllExceptDvd_eq, fastIsPrimeBool_eq,
      fastCountNotDvd_eq, fastFiberLiftsAux_eq, fastStepsProd_eq, fastValidFixStepsBool_eq] at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩
      simp only [hrb] at hcheck
      by_cases h4 : op == 4
      · simp only [h4, ↓reduceIte] at hcheck
        cases ht : readVarU32 data pos1 with
        | none => simp only [ht] at hcheck; cases hcheck
        | some tp =>
          rcases tp with ⟨t, pos2⟩
          simp only [ht] at hcheck
          split_ifs at hcheck with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hq : 0 < ell * p := Nat.mul_pos hell (by omega)
            have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
            have hwit : hasTimeWitness ell p (fun i => u i % (ell * p)) := by
              refine ⟨t, hcond.1, fun i => ?_⟩
              have hmem : u i % (ell * p) ∈ v := by
                rw [← hv_mod i, coverVecOfList_get hv_len i]; exact List.getElem_mem _
              exact (coverGapHoldsNat_iff hq).mp ((checkWitnessAt_eq_true.mp hcond.2) _ hmem)
            exact (isImproper_iff.mp (isImproper_of_isExtImproper hu_ell)).2.2 hwit
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases h5 : op == 5
        · simp only [h5, ↓reduceIte] at hcheck
          cases hs : readVarU32 data pos1 with
          | none => simp only [hs] at hcheck; cases hcheck
          | some sp =>
            rcases sp with ⟨skip, pos2⟩; simp only [hs] at hcheck
            cases hd : readVarU32 data pos2 with
            | none => simp only [hd] at hcheck; cases hcheck
            | some dp =>
              rcases dp with ⟨d, pos3⟩; simp only [hd] at hcheck
              split_ifs at hcheck with hcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨hd1, hq_mod⟩, hskip_lt⟩, hall⟩ := hcond
                have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
                have hd_q : d ∣ ell * p := Nat.dvd_of_mod_eq_zero hq_mod
                have hskip_n : skip < n := by omega
                have hd_ge : d ∣ gcdExcept (fun i => u i % (ell * p)) ⟨skip, hskip_n⟩ := by
                  refine Finset.dvd_gcd fun j hj => ?_
                  rw [Finset.mem_erase] at hj
                  have hne : 0 + j.val ≠ skip := by have := Fin.val_ne_of_ne hj.1; dsimp at this; omega
                  have hdiv := allExceptDvd_sound hall j.val (by omega) hne
                  have hjv : v[j.val]'(by omega) = u j % (ell * p) := by
                    rw [← coverVecOfList_get hv_len j, hv_mod j]
                  rwa [hjv] at hdiv
                have hd_gcd := Nat.dvd_gcd hd_ge hd_q
                rw [(isImproper_iff.mp (isImproper_of_isExtImproper hu_ell)).2.1 ⟨skip, hskip_n⟩] at hd_gcd
                have := Nat.le_of_dvd Nat.one_pos hd_gcd; omega
        · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases h6 : op == 6
          · simp only [h6, ↓reduceIte] at hcheck
            cases hd : readVarU32 data pos1 with
            | none => simp only [hd] at hcheck; cases hcheck
            | some dp =>
              rcases dp with ⟨d, pos2⟩; simp only [hd] at hcheck
              split_ifs at hcheck with hcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨⟨hpr, hqm⟩, he1⟩, hen⟩, hcnt⟩ := hcond
                have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
                have hvec_eq : coverVecOfList (n := n) v = fun i => u i % (ell * p) := funext hv_mod
                have he_eq : countNotDvd d v =
                    (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i % (ell * p)).card := by
                  rw [countNotDvd_eq_card hv_len, hvec_eq]
                rw [he_eq] at he1 hen hcnt
                exact hu_ell.2 (Or.inr ⟨d, isPrimeBool_sound hpr, Nat.dvd_of_mod_eq_zero hqm, he1, hen, hcnt⟩)
          · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hcheck
            by_cases h7 : op == 7
            · simp only [h7, ↓reduceIte] at hcheck
              cases hc_r : readVarU32 data pos1 with
              | none => simp only [hc_r] at hcheck; cases hcheck
              | some cp =>
                rcases cp with ⟨c, pos2⟩; simp only [hc_r] at hcheck
                cases hf_r : readByte data pos2 with
                | none => simp only [hf_r] at hcheck; cases hcheck
                | some fp =>
                  rcases fp with ⟨fb, pos3⟩; simp only [hf_r] at hcheck
                  cases hl_r : readVarU32 data pos3 with
                  | none => simp only [hl_r] at hcheck; cases hcheck
                  | some lp =>
                    rcases lp with ⟨_childCnt, pos4⟩; simp only [hl_r] at hcheck
                    split_ifs at hcheck with hcond
                    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                        decide_eq_true_eq] at hcond
                      obtain ⟨⟨hc_pos, hdvd_m⟩, hfix_c⟩ := hcond
                      have hdvd_new : c * ell ∣ ell_target := Nat.dvd_of_mod_eq_zero hdvd_m
                      have hq_old : 0 < ell * p := Nat.mul_pos hell (by omega)
                      have hmem_fib : List.ofFn (fun i : Fin n => u i % (c * (ell * p))) ∈
                          fiberLiftsAux c (ell * p) (fb != 0) v := by
                        refine mem_fiberLiftsAux hq_old hc_pos hv_len (fun i => ?_) (fun hfix _ => ?_)
                        · rw [← coverVecOfList_get hv_len i, hv_mod i]
                        · rcases hfix_c with hf | hmf
                          · rw [hfix] at hf; cases hf
                          · exact fiber_digit_zero_of_mod_eq_one hell hp1 hc_pos
                              (Nat.dvd_of_mod_eq_zero hmf) hu0
                      obtain ⟨p1, p2, hsub⟩ := replayList_sound hcheck hmem_fib
                      exact ih (Nat.mul_pos hc_pos hell) hdvd_new (by simp)
                        (fun i => by
                          rw [coverVecOfList_get (by simp), List.getElem_ofFn]
                          have hassoc : c * (ell * p) = (c * ell) * p := by ring
                          rw [hassoc]) hsub
            · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hcheck
              by_cases h8 : op == 8
              · simp only [h8, ↓reduceIte] at hcheck
                cases hns : readVarU32 data pos1 with
                | none => simp only [hns] at hcheck; cases hcheck
                | some nsp =>
                  rcases nsp with ⟨nSteps, pos2⟩; simp only [hns] at hcheck
                  cases hst : readStepsAux data nSteps pos2 with
                  | none => simp only [hst] at hcheck; cases hcheck
                  | some stp =>
                    rcases stp with ⟨steps, pos3⟩; simp only [hst] at hcheck
                    split_ifs at hcheck with hcond
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      obtain ⟨⟨heq_lvl, hvalB⟩, hfast⟩ := hcond
                      exact fastLiftChainU64_sound hn hell hp1 hcache
                        (validFixStepsBool_sound hvalB) hu0 hv_len hv_mod
                        (heq_lvl.symm ▸ hu) hfast
              · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hcheck
                cases hcheck

theorem replayCoverBytecode_sound {n p ell_target ell_fix half : ℕ}
    {covBits : Array BitSet4} {cache : List LevelTableU64} {data : ByteArray}
    {rem pos posEnd : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (htarget : 0 < ell_target) (hhalf_p : half < p) (hhalf_255 : half < 256)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper ell_target p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hcheck : replayCoverBytecode n p ell_target ell_fix half (BitSet4.full half)
      (maskTable4 n p half) covBits (coverersTable n p half) cache data
      rem covered forb accRev pos = some posEnd) : False := by
  induction rem generalizing covered forb accRev pos posEnd u with
  | zero =>
    unfold replayCoverBytecode at hcheck
    simp only [fastStepsProd_eq, fastValidFixStepsBool_eq] at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩; simp only [hrb] at hcheck
      by_cases h9 : op == 9
      · simp only [h9, ↓reduceIte] at hcheck
        cases hns : readVarU32 data pos1 with
        | none => simp only [hns] at hcheck; cases hcheck
        | some nsp =>
          rcases nsp with ⟨nSteps, pos2⟩; simp only [hns] at hcheck
          cases hst : readStepsAux data nSteps pos2 with
          | none => simp only [hst] at hcheck; cases hcheck
          | some stp =>
            rcases stp with ⟨steps, pos3⟩; simp only [hst] at hcheck
            split_ifs at hcheck with hcond
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨⟨hprod, hvalB⟩, hfast⟩ := hcond
              exact fastCoverSearchU64_sound hn hp1 hhalf_p hhalf_255 hcache
                (validFixStepsBool_sound hvalB) hacc_pos hlen (hprod.symm ▸ hu) hu0
                hrange hpref hcov_exact hforb hfast
      · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases h0 : op == 0
        · simp only [h0, ↓reduceIte] at hcheck
          cases ht : readVarU32 data pos1 with
          | none => simp only [ht] at hcheck; cases hcheck
          | some tp =>
            rcases tp with ⟨t, pos2⟩; simp only [ht] at hcheck
            split_ifs at hcheck with hcond
            · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
              obtain ⟨ht_lt, huncov⟩ := hcond
              have hex := exists_unmatched_coverer4 htarget (by omega) ht_lt hhalf_p
                (isImproper_of_isExtImproper hu)
                (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
              obtain ⟨i, hi_ge, _⟩ := hex; omega
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases h1 : op == 1
          · simp only [h1, ↓reduceIte] at hcheck
            have hrev_len : accRev.reverse.length = n := by simp; omega
            exact replayLiftBytecode_sound hn hp1 Nat.one_pos htarget (one_dvd _) hcache
              hu0 hrev_len
              (fun i => by rw [coverVecOfList_get hrev_len i, one_mul]; exact hpref i.val (by omega))
              hu hcheck
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcheck
            cases hcheck
  | succ rem' ih =>
    unfold replayCoverBytecode at hcheck
    simp only [fastStepsProd_eq, fastValidFixStepsBool_eq] at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩; simp only [hrb] at hcheck
      by_cases h9 : op == 9
      · simp only [h9, ↓reduceIte] at hcheck
        cases hns : readVarU32 data pos1 with
        | none => simp only [hns] at hcheck; cases hcheck
        | some nsp =>
          rcases nsp with ⟨nSteps, pos2⟩; simp only [hns] at hcheck
          cases hst : readStepsAux data nSteps pos2 with
          | none => simp only [hst] at hcheck; cases hcheck
          | some stp =>
            rcases stp with ⟨steps, pos3⟩; simp only [hst] at hcheck
            split_ifs at hcheck with hcond
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨⟨hprod, hvalB⟩, hfast⟩ := hcond
              exact fastCoverSearchU64_sound hn hp1 hhalf_p hhalf_255 hcache
                (validFixStepsBool_sound hvalB) hacc_pos hlen (hprod.symm ▸ hu) hu0
                hrange hpref hcov_exact hforb hfast
      · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hk_lt : accRev.length < n := by omega
        by_cases h2 : op == 2
        · simp only [h2, ↓reduceIte] at hcheck
          cases ht : readVarU32 data pos1 with
          | none => simp only [ht] at hcheck; cases hcheck
          | some tp =>
            rcases tp with ⟨t, pos2⟩; simp only [ht] at hcheck
            cases hl : readVarU32 data pos2 with
            | none => simp only [hl] at hcheck; cases hcheck
            | some lp =>
              rcases lp with ⟨_cnt, pos3⟩; simp only [hl] at hcheck
              split_ifs at hcheck with hcond
              · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                obtain ⟨ht_lt, huncov⟩ := hcond
                have hex_cov := exists_unmatched_coverer4 htarget (by omega) ht_lt hhalf_p
                  (isImproper_of_isExtImproper hu)
                  (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
                obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
                have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
                    u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
                  ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
                obtain ⟨v, i0, forb', p1, p2, hi0_ge, hi0_eq, hforb', hbody⟩ :=
                  replayCands4_sound (fun w hw => by have := mem_coverersTable_lt hw; omega)
                    (fun i => by have := (hrange i).2; omega) hforb hex_mem hcheck
                have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
                let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
                let u' := u ∘ σ
                have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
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
                exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
                  (fun i => hrange (σ i))
                  (fun i hi => by
                    simp only [List.length_cons] at hi
                    simp only [List.reverse_cons]
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                    · rw [List.getElem_append_left (by simpa using hlt)]
                      rw [hpref i hlt, ← hu'_pref i hlt]
                    · rw [List.getElem_append_right (by simp)]
                      simp [hu'_k, hi0_eq])
                  (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
                  (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
                  hbody
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases h3 : op == 3
          · simp only [h3, ↓reduceIte] at hcheck
            cases hl : readVarU32 data pos1 with
            | none => simp only [hl] at hcheck; cases hcheck
            | some lp =>
              rcases lp with ⟨_cnt, pos2⟩; simp only [hl] at hcheck
              have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
                refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
                have hr := hrange ⟨accRev.length, hk_lt⟩
                rw [List.mem_range']
                exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
              obtain ⟨v, i0, forb', p1, p2, hi0_ge, hi0_eq, hforb', hbody⟩ :=
                replayCands4_sound
                  (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
                  (fun i => by have := (hrange i).2; omega) hforb hex_mem hcheck
              have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
              let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
              let u' := u ∘ σ
              have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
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
              exact ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
                (fun i => hrange (σ i))
                (fun i hi => by
                  simp only [List.length_cons] at hi
                  simp only [List.reverse_cons]
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · rw [List.getElem_append_left (by simpa using hlt)]
                    rw [hpref i hlt, ← hu'_pref i hlt]
                  · rw [List.getElem_append_right (by simp)]
                    simp [hu'_k, hi0_eq])
                (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
                (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
                hbody
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcheck
            cases hcheck

/-- **Main Soundness Theorem for `LRC1` Bytecode Replay (`fastVerifyLrc1_sound`):**
If `fastVerifyLrc1 n p (q^k * ell_rem) (q^k) preloadLevels data = true`, then
`I_ext(n, q^k * ell_rem, p) = ∅` (regardless of how `data` was constructed or decoded!). -/
theorem fastVerifyLrc1_sound {n p q k ell_rem : ℕ}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (preloadLevels : List ℕ) (data : ByteArray)
    (hcheck : fastVerifyLrc1 n p (q ^ k * ell_rem) (q ^ k) preloadLevels data = true) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper (q ^ k * ell_rem) p u := by
  intro u0 hu0
  obtain ⟨u, hu, hu0_mod, hrange⟩ :=
    exists_canonical_extImproper_primePow hn hq hrem hp hp2 hcop_qp hcop_rem ⟨u0, hu0⟩
  have hn0 : 0 < n := by omega
  have htarget : 0 < q ^ k * ell_rem := Nat.mul_pos (pow_pos hq.pos k) hrem
  have hu0_p : u ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu0_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hhalf_p : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [fastVerifyLrc1, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases h256 : 256 ≤ (p - 1) / 2
  · simp [h256] at hcheck
  · simp only [decide_eq_false h256, Bool.false_eq_true, ↓reduceIte, fastCoverersTable_eq] at hcheck
    cases hhdr : parseLrc1Header n p (q ^ k * ell_rem) (q ^ k) data with
    | none => simp only [hhdr] at hcheck; cases hcheck
    | some pos0 =>
      simp only [hhdr] at hcheck
      cases hrep : replayCoverBytecode n p (q ^ k * ell_rem) (q ^ k) ((p - 1) / 2)
          (BitSet4.full ((p - 1) / 2)) (maskTable4 n p ((p - 1) / 2))
          (covererBitsTable4 n p ((p - 1) / 2) (coverersTable n p ((p - 1) / 2)))
          (coverersTable n p ((p - 1) / 2)) (preloadLevelTables n p preloadLevels)
          data (n - 1) ((maskTable4 n p ((p - 1) / 2))[1]?.getD BitSet4.zero) BitSet4.zero [1] pos0 with
      | none => simp only [hrep] at hcheck; cases hcheck
      | some posEnd =>
        exact replayCoverBytecode_sound hn0 (by omega) htarget hhalf_p (by omega)
          (preloadLevelTables_valid n p preloadLevels) (by simp) (by simp; omega)
          hu hu0_mod hrange
          (fun i hi => by simp at hi; subst hi; simp [hu0_p])
          (fun t ht256 => by
            rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
              Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hlt, hb⟩
              exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
            · rintro ⟨hlt, i, hi, hb⟩
              simp at hi; subst hi
              exact ⟨hlt, by simpa [hu0_p] using hb⟩)
          (fun i _ => BitSet4.test_zero _)
          hrep

/-! ### Section 7: Tight-orbit stage-1 (`fastTightOrbitChainSearch`) -/

theorem fastInvModAux_spec (a p : ℕ) :
    ∀ n : ℕ, fastInvModAux a p n = 0 ∨ a * fastInvModAux a p n % p = 1 := by
  intro n
  induction n with
  | zero => simp [fastInvModAux]
  | succ n ih =>
    unfold fastInvModAux
    split_ifs with h
    · exact Or.inr (beq_iff_eq.mp h)
    · exact ih

theorem tightSignedRes_of_beq {p c k r : ℕ} (_hp : 0 < p)
    (h : (r == c * k % p || r == (p - c * k % p) % p) = true) :
    ∃ ε : Bool, r = tightSignedRes p c k ε := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hpos | hneg
  · exact ⟨false, by simp [tightSignedRes, hpos]⟩
  · exact ⟨true, by simp [tightSignedRes, hneg]⟩

theorem fastTightAssign_spec {p c : ℕ} (hp : 0 < p) :
    ∀ ks rs : List ℕ, fastTightAssign p c ks rs = true →
      ∃ (ks' : List ℕ) (εs : List Bool),
        ks'.length = rs.length ∧
        εs.length = rs.length ∧
        ks'.Nodup ∧
        (∀ k ∈ ks', k ∈ ks) ∧
        ∀ (i : ℕ) (_hks : i < ks'.length) (_hrs : i < rs.length) (_hε : i < εs.length),
          rs[i] = tightSignedRes p c ks'[i] εs[i] := by
  intro ks rs
  induction rs generalizing ks with
  | nil =>
    intro _h
    refine ⟨[], [], rfl, rfl, List.nodup_nil, ?_, ?_⟩
    · intro k hk; cases hk
    · intro i hks _hrs _hε; cases hks
  | cons r rest ih =>
    intro h
    unfold fastTightAssign at h
    obtain ⟨k, hk, hbody⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨hsign, hrest⟩ := hbody
    obtain ⟨ks', εs, hlen, hεlen, hnd, hsub, hget⟩ := ih _ hrest
    have hk_ne : k ∉ ks' := by
      intro hin
      have : k ∈ ks.filter (fun x => x != k) := hsub k hin
      simp only [List.mem_filter, bne_iff_ne] at this
      exact this.2 rfl
    have hε : ∃ ε : Bool, r = tightSignedRes p c k ε :=
      tightSignedRes_of_beq hp hsign
    obtain ⟨ε, hr⟩ := hε
    refine ⟨k :: ks', ε :: εs, by simp [hlen], by simp [hεlen],
      List.nodup_cons.mpr ⟨hk_ne, hnd⟩, ?_, ?_⟩
    · intro k' hk'
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hmem
      · exact hk
      · have : k' ∈ ks.filter (fun x => x != k) := hsub k' hmem
        exact (List.mem_filter.mp this).1
    · intro i hks hrs hεi
      cases i with
      | zero => simp [hr]
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hget i (by simp at hks; omega) (by simp at hrs; omega) (by simp at hεi; omega)



theorem fastInvMod_spec (a p : ℕ) :
    fastInvMod a p = 0 ∨ a * fastInvMod a p % p = 1 :=
  fastInvModAux_spec a p p

theorem mem_succ_range {n k : ℕ}
    (hk : k ∈ (List.range n).map (fun i => i + 1)) :
    0 < k ∧ k ≤ n := by
  simp only [List.mem_map, List.mem_range] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  omega

/-- Distinct assigned labels `ks'` of length `n` in `{1,…,n}` give a permutation
sending canonical index `i` to the slot whose label is `i+1`. -/
theorem perm_of_assigned_ks {n : ℕ} {ks' : List ℕ}
    (hlen : ks'.length = n) (hnd : ks'.Nodup)
    (hsub : ∀ k ∈ ks', k ∈ (List.range n).map (fun i => i + 1)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, ks'[(σ i).val]'(by omega) = i.val + 1 := by
  have hpos : ∀ j : Fin n, 0 < ks'[j.val]'(by omega) ∧ ks'[j.val] ≤ n := by
    intro j
    exact mem_succ_range (hsub _ (List.getElem_mem (by omega)))
  let f : Fin n → Fin n := fun j =>
    ⟨ks'[j.val]'(by omega) - 1, by have := hpos j; omega⟩
  have hinj : Function.Injective f := by
    intro i j hf
    have hval : ks'[i.val]'(by omega) - 1 = ks'[j.val]'(by omega) - 1 :=
      Fin.ext_iff.mp hf
    have heq : ks'[i.val]'(by omega) = ks'[j.val]'(by omega) := by
      have := (hpos i).1; have := (hpos j).1; omega
    have hij : i.val = j.val := (List.Nodup.getElem_inj_iff hnd).1 heq
    exact Fin.ext hij
  have hbi : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, rfl⟩
  let e := Equiv.ofBijective f hbi
  refine ⟨e.symm, fun i => ?_⟩
  have hi := e.apply_symm_apply i
  have hval : ks'[(e.symm i).val]'(by omega) - 1 = i.val := Fin.ext_iff.mp hi
  have := (hpos (e.symm i)).1
  omega

theorem inTightOrbitOf_of_assign {n p c : ℕ} {v : List ℕ}
    (hlen : v.length = n) (hp : 1 < p)
    (hcop : Nat.Coprime c p)
    (hassign : fastTightAssign p c ((List.range n).map (fun i => i + 1))
        (v.map (fun x => x % p)) = true) :
    inTightOrbitOf p (coverVecOfList (n := n) v) := by
  obtain ⟨ks', εs, hlen', hεlen, hnd, hsub, hget⟩ :=
    fastTightAssign_spec (Nat.zero_lt_of_lt hp) _ _ hassign
  have hrs : (v.map (fun x => x % p)).length = n := by simp [hlen]
  have hksn : ks'.length = n := hlen'.trans hrs
  have hεn : εs.length = n := hεlen.trans hrs
  obtain ⟨σ, hσ⟩ := perm_of_assigned_ks hksn hnd (fun k hk => by
    have := hsub k hk
    simpa [hlen] using this)
  refine ⟨c, σ, fun i => εs[(σ i).val]'(by omega), hcop, fun i => ?_⟩
  have hi : (σ i).val < n := (σ i).isLt
  have hres := hget (σ i).val (by omega) (by omega) (by omega)
  have hlab := hσ i
  have hv : coverVecOfList (n := n) v (σ i) % p =
      (v.map (fun x => x % p))[(σ i).val]'(by simp [hlen]) := by
    simp [coverVecOfList_get hlen, List.getElem_map]
  rw [hv, hres, hlab]

theorem fastInTightOrbit_sound {n p : ℕ} {v : List ℕ}
    (hlen : v.length = n) (hp : 1 < p) (hn : 0 < n)
    (h : fastInTightOrbit p v = true) :
    inTightOrbitOf p (coverVecOfList (n := n) v) := by
  have hlen_ne : (v.length == 0) = false := beq_false_of_ne (by omega)
  have hp_ge : decide (p < 2) = false := decide_eq_false (by omega)
  simp only [fastInTightOrbit, hlen_ne, hp_ge, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨_, hmatch⟩ := h
  generalize hrs : v.map (fun x => x % p) = rs
  rw [hrs] at hmatch
  have hrs_len : rs.length = n := by rw [← hrs, List.length_map, hlen]
  have hne : rs ≠ [] := by
    have : 0 < rs.length := hrs_len.symm ▸ hn
    exact List.ne_nil_of_length_pos this
  obtain ⟨r0, rest, hr0⟩ := List.exists_cons_of_ne_nil hne
  simp only [hr0] at hmatch
  obtain ⟨k, hk, hb⟩ := List.any_eq_true.mp hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hb
  obtain ⟨_, hcs⟩ := hb
  let ks := (List.range n).map (fun i => i + 1)
  have hks_eq : (List.range v.length).map (fun i => i + 1) = ks := by
    simp [ks, hlen]
  rw [hks_eq] at hcs
  have hex : ∃ c, Nat.Coprime c p ∧ fastTightAssign p c ks rs = true := by
    rcases hcs with h1 | h2
    · simp only [bne_iff_ne, beq_iff_eq] at h1
      refine ⟨_, h1.1.2, ?_⟩
      rw [hr0]; exact h1.2
    · simp only [bne_iff_ne, beq_iff_eq] at h2
      refine ⟨_, h2.1.2, ?_⟩
      rw [hr0]; exact h2.2
  obtain ⟨c, hcop, hassign⟩ := hex
  have hassign' : fastTightAssign p c ((List.range n).map (fun i => i + 1))
      (v.map (fun x => x % p)) = true := by
    simpa [ks, hrs] using hassign
  exact inTightOrbitOf_of_assign hlen hp hcop hassign'

theorem fastLiftChainU64Orbit_sound {n p ell ell_fix : ℕ}
    {cache : List LevelTableU64} {steps : List (ℕ × Bool)} {v : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hell : 0 < ell) (hp1 : 1 < p)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix ell steps)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hu : isExtImproper (ell * stepsProd steps) p u)
    (hcheck : fastLiftChainU64Orbit n p cache ell steps v = true) :
    inTightOrbitOf p u := by
  induction steps generalizing ell v with
  | nil =>
    simp only [fastLiftChainU64Orbit] at hcheck
    have horb := fastInTightOrbit_sound hv_len hp1 hn hcheck
    refine inTightOrbitOf_congr_mod_p (fun i => ?_) horb
    have hmod := hv_mod i
    have : coverVecOfList (n := n) v i % p = (u i % (ell * p)) % p := by
      rw [hmod]
    rw [this, Nat.mod_mod_of_dvd _ (dvd_mul_left p ell)]
  | cons st rest ih =>
    rcases st with ⟨c, fix0⟩
    obtain ⟨hc, hfix_dvd, hvalid_rest⟩ := hvalid
    simp only [fastLiftChainU64Orbit] at hcheck
    set tbl := getLevelTable n p (c * ell) cache
    have htbl : LevelTableValid n (c * ell) p tbl := getLevelTable_valid hcache
    have hrest_pos : 0 < stepsProd rest := stepsProd_pos_of_valid hvalid_rest
    have htarget_pos : 0 < ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; exact Nat.mul_pos hell (Nat.mul_pos hc hrest_pos)
    have hdvd_lvl : c * ell ∣ ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; exact ⟨stepsProd rest, by ring⟩
    have hu_mid : isExtImproper (c * ell) p (fun i => u i % ((c * ell) * p)) :=
      isExtImproper_of_dvd_level (Nat.mul_pos hc hell) htarget_pos (by omega) hdvd_lvl hu
    have hnext := fastLiftFiberU64_sound (u := u) (fixCur := fix0) (rows := v) (accRev := [])
      hell (by omega) hc htbl (by simp [hv_len]) hu_mid
      (fun hf => ⟨rfl, fun hpos => fiber_digit_zero_of_mod_eq_one hell hp1 hc (hfix_dvd hf) hu0⟩)
      (fun i hi => by simp at hi)
      (fun j hj => by
        have hget := coverVecOfList_get hv_len ⟨j, by omega⟩
        simpa [hget] using hv_mod ⟨j, by omega⟩)
      (fun j hj hb => ⟨htbl.hinit0_bit j hj hb, fun i hi => by simp at hi⟩)
      (fun j hj hb => ⟨htbl.hinit1_bit j hj hb, fun i hi => by simp at hi⟩)
      hcheck
    have hlvl_eq : (c * ell) * stepsProd rest = ell * stepsProd ((c, fix0) :: rest) := by
      simp only [stepsProd]; ring
    exact ih (Nat.mul_pos hc hell) hvalid_rest (by simp)
      (fun i => by rw [coverVecOfList_get (by simp), List.getElem_ofFn])
      (hlvl_eq ▸ hu) hnext


theorem fastCoverSearchU64Orbit_sound {n p ell_fix half : ℕ}
    {covBits : Array BitSet4} {cache : List LevelTableU64} {steps : List (ℕ × Bool)}
    {rem : ℕ} {covered forb : BitSet4} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hhalf_p : half < p) (hhalf_255 : half < 256)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hvalid : validFixSteps ell_fix 1 steps)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper (stepsProd steps) p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 256, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hcheck : fastCoverSearchU64Orbit n p half (BitSet4.full half) (maskTable4 n p half) covBits
      (coverersTable n p half) cache steps rem covered forb accRev = true) :
    inTightOrbitOf p u := by
  have htarget_pos : 0 < stepsProd steps := stepsProd_pos_of_valid hvalid
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [fastCoverSearchU64Orbit, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    have hacc_n : accRev.length = n := by omega
    have hsub : (BitSet4.full half).isSubsetOf covered = true :=
      full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu fun t ht256 => by
        rw [hcov_exact t ht256]
        constructor
        · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by omega⟩, hb⟩
        · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by omega, hb⟩
    rw [hsub] at hcheck
    rcases hcheck with hf | hlift
    · cases hf
    · have hrev_len : accRev.reverse.length = n := by simp; omega
      exact fastLiftChainU64Orbit_sound hn Nat.one_pos hp1 hcache hvalid hu0 hrev_len
        (fun i => by rw [coverVecOfList_get hrev_len i, one_mul]; exact hpref i.val (by omega))
        (by simpa [one_mul] using hu) hlift
  | succ rem' ih =>
    cases rem' with
    | zero =>
      have hk_lt : accRev.length < n := by omega
      have hacc_succ : accRev.length + 1 = n := by omega
      simp only [fastCoverSearchU64Orbit] at hcheck
      set uncov := (BitSet4.full half).andNot covered
      set t := firstUncovered4Fast uncov
      by_cases ht_lt : t < half
      · simp only [decide_eq_true ht_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        obtain ⟨huncov, hall⟩ := hcheck
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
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
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        have hcov_next := bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq])
        have hsub : (BitSet4.full half).isSubsetOf (covered.or ((maskTable4 n p half)[v]?.getD BitSet4.zero)) = true :=
          full_isSubsetOf_of_extImproper htarget_pos (by omega) hhalf_p (by omega) hu' fun t' ht' => by
            rw [hcov_next t' ht']
            constructor
            · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, ⟨i, by simp at hi; omega⟩, hb⟩
            · rintro ⟨hlt, ⟨i, hi⟩, hb⟩; exact ⟨hlt, i, by simp; omega, hb⟩
        rw [BitSet4.andNot_isSubsetOf] at hbody
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsub] at hbody
        rcases hbody with hf | hlift
        · cases hf
        · have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
          exact inTightOrbitOf_of_comp (fastLiftChainU64Orbit_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
            (by rw [hu'_0]; exact hu0) hrev_len
            (fun i => by
              rw [coverVecOfList_get hrev_len i, one_mul]
              simp only [List.reverse_cons]
              rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
              · rw [List.getElem_append_left (by simpa using hlt)]
                rw [hpref i.val hlt, ← hu'_pref i.val hlt]
              · rw [List.getElem_append_right (by simp; omega)]
                have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
                subst hi_fin; simp [hu'_k, hi0_eq])
            (by simpa [one_mul] using hu') hlift)
      · simp only [decide_eq_false ht_lt, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, hi0_ge, hi0_eq, hlift⟩ := allCandsLeaf4_sound hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hrev_len : (v :: accRev).reverse.length = n := by simp; omega
        exact inTightOrbitOf_of_comp (fastLiftChainU64Orbit_sound (u := u') hn Nat.one_pos hp1 hcache hvalid
          (by rw [hu'_0]; exact hu0) hrev_len
          (fun i => by
            rw [coverVecOfList_get hrev_len i, one_mul]
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < accRev.length + 1) with hlt | heq
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i.val hlt, ← hu'_pref i.val hlt]
            · rw [List.getElem_append_right (by simp; omega)]
              have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
              subst hi_fin; simp [hu'_k, hi0_eq])
          (by simpa [one_mul] using hu') hlift)
    | succ rem'' =>
      have hk_lt : accRev.length < n := by omega
      simp only [fastCoverSearchU64Orbit] at hcheck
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
          have hex := exists_unmatched_coverer4 htarget_pos (by omega) ht hhalf_p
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
        have hex_cov := exists_unmatched_coverer4 htarget_pos (by omega) ht_lt hhalf_p
          (isImproper_of_isExtImproper hu)
          (fun i hi _ hb => (hcov_exact t (by omega)).mpr ⟨ht_lt, i, hi, hb⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForb4_sound
          (fun w hw => by have := mem_coverersTable_lt hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb hex_mem hall
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact inTightOrbitOf_of_comp (ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          hbody)
      · simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ := allCandsForb4_sound
          (fun w hw => by rw [List.mem_range'] at hw; obtain ⟨k, hk, rfl⟩ := hw; omega)
          (fun i => by have := (hrange i).2; omega) hforb hex_mem hcheck
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isExtImproper (stepsProd steps) p u' := isExtImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        have hcov_p : ∀ t' < 256, covered.test t' = true ↔
            t' < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
              isBadTime n p (t' + 1) (u' ⟨i, by omega⟩ % p) = true := fun t' ht' => by
          rw [hcov_exact t' ht']
          constructor
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [hu'_pref i hi]; exact hb⟩
          · rintro ⟨hlt, i, hi, hb⟩; exact ⟨hlt, i, hi, by rw [← hu'_pref i hi]; exact hb⟩
        exact inTightOrbitOf_of_comp (ih (u := u') (by simp) (by simp; omega) hu' (by rw [hu'_0]; exact hu0)
          (fun i => hrange (σ i))
          (fun i hi => by
            simp only [List.length_cons] at hi
            simp only [List.reverse_cons]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (by simpa using hlt)]
              rw [hpref i hlt, ← hu'_pref i hlt]
            · rw [List.getElem_append_right (by simp)]
              simp [hu'_k, hi0_eq])
          (bitset4_cov_step hhalf_255 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hi0_eq]))
          (fun j hj => by simp only [List.length_cons] at hj; exact hforb' (σ j) (hsw.2.2.2 j hj))
          hbody)

/-- Stage-1 certificate: every ext-improper survivor at `q^k * ell_rem` lies in the
signed unit-orbit of `(1,…,n)` modulo `p`. -/
theorem fastTightOrbitChainSearch_sound {n p q k ell_rem : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hcheck : fastTightOrbitChainSearch n p steps = true) :
    ∀ u : Fin n → ℕ, isExtImproper (q ^ k * ell_rem) p u → inTightOrbitOf p u := by
  intro u0 hu0
  have hn0 : 0 < n := by omega
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have hell_pos : 0 < q ^ k * ell_rem := Nat.mul_pos hqk_pos hrem
  have hhalf_eq : 2 * ((p - 1) / 2) = p - 1 :=
    Nat.two_mul_div_two_of_even (hp.even_sub_one (by omega))
  have hex_cop : ∃ i0 : Fin n, Nat.Coprime (u0 i0) (q ^ k) := by
    cases k with
    | zero => exact ⟨⟨0, hn0⟩, by simp⟩
    | succ k' =>
      by_contra hall
      have hdvd_all : ∀ j : Fin n, q ∣ u0 j := by
        intro j; by_contra hndvd
        exact hall ⟨j, (hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (k' + 1)⟩
      have hdvd_ge : q ∣ gcdExcept u0 ⟨0, hn0⟩ :=
        Finset.dvd_gcd fun j _ => hdvd_all j
      have hdvd_lvl : q ∣ (q ^ (k' + 1) * ell_rem) * p :=
        ((dvd_pow_self q (Nat.succ_ne_zero k')).mul_right ell_rem).mul_right p
      have hdvd_gcd := Nat.dvd_gcd hdvd_ge hdvd_lvl
      have hgcd1 := (isImproper_iff.mp (isImproper_of_isExtImproper hu0)).2.1 ⟨0, hn0⟩
      rw [hgcd1] at hdvd_gcd
      exact hq.not_dvd_one hdvd_gcd
  obtain ⟨i0, hi0_cop⟩ := hex_cop
  let u_sw := u0 ∘ Equiv.swap ⟨0, hn0⟩ i0
  have hu_sw : isExtImproper (q ^ k * ell_rem) p u_sw :=
    isExtImproper_comp_perm (Equiv.swap ⟨0, hn0⟩ i0) hu0
  have hu_sw0_eq : u_sw ⟨0, hn0⟩ = u0 i0 := by simp [u_sw]
  have hcop_u0 : Nat.Coprime (u_sw ⟨0, hn0⟩) (q ^ k * p) :=
    (hu_sw0_eq ▸ hi0_cop).mul_right (hp.coprime_iff_not_dvd.mpr (hu_sw.1 ⟨0, hn0⟩).2).symm
  have hqkp_gt1 : 1 < q ^ k * p := by
    calc 1 < p := by omega
      _ = 1 * p := (one_mul p).symm
      _ ≤ q ^ k * p := Nat.mul_le_mul_right p hqk_pos
  obtain ⟨a, ha_cop', ha_one⟩ := exists_unit_mul_mod_eq_one hqkp_gt1 hcop_rem hcop_u0
  have hmul_eq : (q ^ k * ell_rem) * p = ell_rem * (q ^ k * p) := by ring
  have ha_cop : Nat.Coprime a ((q ^ k * ell_rem) * p) := by rw [hmul_eq]; exact ha_cop'
  let u1 := unitScale (q ^ k * ell_rem) p a u_sw
  have hu1 : isExtImproper (q ^ k * ell_rem) p u1 :=
    isExtImproper_unitScale hell_pos hp.pos ha_cop hu_sw
  have hu1_qkp : u1 ⟨0, hn0⟩ % (q ^ k * p) = 1 := by
    change ((a * u_sw ⟨0, hn0⟩) % ((q ^ k * ell_rem) * p)) % (q ^ k * p) = 1
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (q ^ k * p) ell_rem)]
    exact ha_one
  have hu1_zero : u1 ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u1 ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu1_qkp,
        Nat.mod_eq_of_lt (by omega)]
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip (q ^ k * ell_rem) p flip u1
  have hu2 : isExtImproper (q ^ k * ell_rem) p u2 := isExtImproper_signFlip flip hu1
  have hu2_mod : u2 ⟨0, hn0⟩ % (q ^ k * p) = 1 := by
    have hflip0 : flip ⟨0, hn0⟩ = false := by
      simp only [flip, hu1_zero, decide_eq_false_iff_not]; omega
    change (if flip ⟨0, hn0⟩ then (q ^ k * ell_rem) * p - u1 ⟨0, hn0⟩
      else u1 ⟨0, hn0⟩) % (q ^ k * p) = 1
    simp [hflip0, hu1_qkp]
  have hrange : ∀ i : Fin n, 1 ≤ u2 i % p ∧ u2 i % p ≤ (p - 1) / 2 := by
    intro i
    have hBi := hu1.1 i
    have hrpos : 0 < u1 i % p := by
      by_contra h0
      exact hBi.2 (Nat.dvd_of_mod_eq_zero (by omega))
    change 1 ≤ (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ∧
      (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u1 i % p
    · have hfi : flip i = true := by simp [flip, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]
      have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
      have hge : (p - 1) / 2 + 1 ≤ u1 i % p := Nat.succ_le_of_lt hgt
      have h1 : 1 ≤ p - u1 i % p := by omega
      have h2 : p - u1 i % p ≤ (p - 1) / 2 := by
        have hmul := hhalf_eq
        omega
      exact ⟨h1, h2⟩
    · have hfi : flip i = false := by simp [flip, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]
      have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
      exact ⟨hrpos, Nat.not_lt.mp hgt⟩
  have hu0_p : u2 ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u2 ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu2_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hhalf_p : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [fastTightOrbitChainSearch, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases h256 : 256 ≤ (p - 1) / 2
  · simp [h256] at hcheck
  · simp only [decide_eq_false h256, Bool.false_eq_true, ↓reduceIte, fastCoverersTable_eq] at hcheck
    have horb2 := fastCoverSearchU64Orbit_sound (u := u2) hn0 (by omega) hhalf_p (by omega)
      (preloadLevelTables_valid n p _) hvalid (by simp) (by simp; omega)
      (hprod.symm ▸ hu2) hu2_mod hrange
      (fun i hi => by simp at hi; subst hi; simp [hu0_p])
      (fun t ht256 => by
        rw [maskTable4_getD h1_le_half, test_badTimeMask4 (by omega) ht256,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hlt, hb⟩
          exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
        · rintro ⟨hlt, i, hi, hb⟩
          simp at hi; subst hi
          exact ⟨hlt, by simpa [hu0_p] using hb⟩)
      (fun i _ => BitSet4.test_zero _)
      hcheck
    have horb1 := inTightOrbitOf_of_signFlip (hp := hp.pos) (fun i => hu1.1 i) horb2
    have horb_sw := inTightOrbitOf_of_unitScale (by omega) ha_cop horb1
    exact inTightOrbitOf_of_comp horb_sw

theorem fastTightOrbitChainSearch_sound_one {n p : ℕ}
    (hn : 2 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcheck : fastTightOrbitChainSearch n p [] = true) :
    ∀ u : Fin n → ℕ, isExtImproper 1 p u → inTightOrbitOf p u := by
  have h := fastTightOrbitChainSearch_sound (n := n) (p := p) (q := 2) (k := 0)
      (ell_rem := 1) (steps := []) hn Nat.prime_two (by omega) hp hp2
      (by simp) (Nat.coprime_one_left _) (by simp [stepsProd])
      (by simp [validFixSteps]) hcheck
  simpa using h

/-- k=19 prime gate from an `ell = 1` stage-1 orbit certificate (`p ≤ 509`). -/
theorem dvd_speedProd_nineteen_of_tight_search {p : ℕ}
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 18 p [] = true)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_nineteen_of_tight_stage hp hKp hge (Nat.one_pos) (by decide) hprev
    (fun u hu => fastTightOrbitChainSearch_sound_one (by omega) hp (by omega) hcheck u hu)
    hinj hpos hce

/-- k=11 prime gate from an `ell = 1` stage-1 orbit certificate (`110 < p ≤ 509`). -/
theorem dvd_speedProd_eleven_of_tight_search {p : ℕ}
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 10 p [] = true)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_eleven_of_tight_stage hp hpgt (Nat.one_pos) (by decide) hprev
    (fun u hu => fastTightOrbitChainSearch_sound_one (by omega) hp
      (Nat.lt_trans (by omega : 2 < 110) hpgt) hcheck u hu)
    hinj hpos hce

/-- General prime-`K` gate from a stage-1 BitSet4 orbit certificate with arbitrary `steps`
whose product `ell = q^k * ell_rem` is not divisible by `K` (`p ≤ 509`). -/
theorem dvd_speedProd_of_tight_search_steps {K p q k ell_rem : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    {steps : List (ℕ × Bool)}
    (hK : 4 ≤ K)
    (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hKp : K < p)
    (hlin : linPatterns p K = true)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hndvd : ¬ (K ∣ q ^ k * ell_rem))
    (hprev : ∀ m < K - 1, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch (K - 1) p steps = true)
    {v : Fin (K - 1) → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage hK hp hKp (Nat.mul_pos (pow_pos hq.pos k) hrem)
    ((Fact.out : K.Prime).coprime_iff_not_dvd.mpr hndvd).symm hlin hprev
    (fastTightOrbitChainSearch_sound (by omega) hq hrem hp (by omega) hcop_qp hcop_rem hprod hvalid hcheck)
    hinj hpos hce

/-- General `k = 19` prime gate from a stage-1 orbit certificate with arbitrary `steps`
whose product `ell = q^k * ell_rem` is not divisible by `19` (`331 ≤ p ≤ 509`). -/
theorem dvd_speedProd_nineteen_of_tight_search_steps {p q k ell_rem : ℕ}
    {steps : List (ℕ × Bool)}
    (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hndvd : ¬ (19 ∣ q ^ k * ell_rem))
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 18 p steps = true)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_nineteen_of_tight_stage hp hKp hge (Nat.mul_pos (pow_pos hq.pos k) hrem)
    ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hndvd).symm hprev
    (fastTightOrbitChainSearch_sound (by omega) hq hrem hp (by omega) hcop_qp hcop_rem hprod hvalid hcheck)
    hinj hpos hce

/-- `k = 19` prime gate for pure power-of-2 stage-1 chains (e.g. `steps = [(2, true), (2, true)]`,
`ell = 2^k`, automatically coprime to `19` and `p > 2`). -/
theorem dvd_speedProd_nineteen_of_tight_search_pow2 {p k : ℕ}
    {steps : List (ℕ × Bool)}
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hprod : stepsProd steps = 2 ^ k)
    (hvalid : validFixSteps (2 ^ k) 1 steps)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 18 p steps = true)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hcop2p : Nat.Coprime (2 ^ k) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hdvd => by
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd; omega)).pow_left k
  have hndvd19 : ¬ (19 ∣ 2 ^ k * 1) := by
    rw [mul_one]
    intro hdvd
    have h19 : 19 ∣ 2 := (by decide : Nat.Prime 19).dvd_of_dvd_pow hdvd
    omega
  exact dvd_speedProd_nineteen_of_tight_search_steps (q := 2) (k := k) (ell_rem := 1)
    Nat.prime_two Nat.one_pos hp hKp hge hcop2p (Nat.coprime_one_left _)
    (by rw [mul_one]; exact hprod) hvalid hndvd19 hprev hcheck hinj hpos hce

/-- General `k = 11` prime gate from a stage-1 orbit certificate with arbitrary `steps`
whose product `ell = q^k * ell_rem` is not divisible by `11` (`110 < p ≤ 509`). -/
theorem dvd_speedProd_eleven_of_tight_search_steps {p q k ell_rem : ℕ}
    {steps : List (ℕ × Bool)}
    (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hpgt : 10 * 11 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hprod : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hndvd : ¬ (11 ∣ q ^ k * ell_rem))
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : fastTightOrbitChainSearch 10 p steps = true)
    {v : Fin 10 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_eleven_of_tight_stage hp hpgt (Nat.mul_pos (pow_pos hq.pos k) hrem)
    ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hndvd).symm hprev
    (fastTightOrbitChainSearch_sound (by omega) hq hrem hp
      (Nat.lt_trans (by omega : 2 < 110) hpgt) hcop_qp hcop_rem hprod hvalid hcheck)
    hinj hpos hce

theorem fastTightOrbitChainSearch_three_eleven :
    fastTightOrbitChainSearch 3 11 [] = true := by native_decide

end LonelyRunner
