module

public import FastSieve
public import LonelyRunner.Sieve.FastCertChecker

@[expose] public section

/-!
# Streaming `LRC1` Tight-Orbit Bytecode Verifier for `p ≤ 1025` (`TightOrbitLrc1`)

Extends `LRC1` binary bytecode replay to:
1. **`BitSet8` (512-bit unboxed bitset, `8 × UInt64`):** covers all `half < 512`, i.e. **all primes
   `p ≤ 1025`**, lifting the `BitSet4` (`p ≤ 509`) cap and covering all 43 primes `521..787` of
   `primesEighteenTierB` (and replacements up to `1021`).
2. **Tight-orbit leaf opcode `OP_TIGHT_ORBIT = 10`:** at a lift leaf `v`, verifies
   `fastInTightOrbit n p v = true` (zero payload bytes), proving `inTightOrbitOf p u`.
   Also supports `OP_LIFT_AUTO = 8` via `fastLiftChainU64Orbit`.

Does NOT edit `FastSieve.lean`. All soundness theorems depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner

/-! ### 1. 512-bit Unboxed Bitset (`BitSet8`) for `p ≤ 1025` -/

/-- Unboxed 512-bit bitset (`8 × UInt64`), supporting `half < 512` (`p ≤ 1025`). -/
structure BitSet8 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving Repr, DecidableEq, BEq, Inhabited

namespace BitSet8

@[inline] def zero : BitSet8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def or (a b : BitSet8) : BitSet8 :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3,
   a.w4 ||| b.w4, a.w5 ||| b.w5, a.w6 ||| b.w6, a.w7 ||| b.w7⟩

@[inline] def test (a : BitSet8) (k : Nat) : Bool :=
  let idx := k / 64
  let sh := (k % 64).toUInt64
  let w :=
    if idx == 0 then a.w0
    else if idx == 1 then a.w1
    else if idx == 2 then a.w2
    else if idx == 3 then a.w3
    else if idx == 4 then a.w4
    else if idx == 5 then a.w5
    else if idx == 6 then a.w6
    else if idx == 7 then a.w7
    else 0
  ((w >>> sh) &&& 1) == 1

@[inline] def set (a : BitSet8) (k : Nat) : BitSet8 :=
  let idx := k / 64
  let bit := (1 : UInt64) <<< UInt64.ofNat (k % 64)
  if idx == 0 then { a with w0 := a.w0 ||| bit }
  else if idx == 1 then { a with w1 := a.w1 ||| bit }
  else if idx == 2 then { a with w2 := a.w2 ||| bit }
  else if idx == 3 then { a with w3 := a.w3 ||| bit }
  else if idx == 4 then { a with w4 := a.w4 ||| bit }
  else if idx == 5 then { a with w5 := a.w5 ||| bit }
  else if idx == 6 then { a with w6 := a.w6 ||| bit }
  else if idx == 7 then { a with w7 := a.w7 ||| bit }
  else a

private def wordOf (a : BitSet8) (idx : Nat) : UInt64 :=
  if idx == 0 then a.w0
  else if idx == 1 then a.w1
  else if idx == 2 then a.w2
  else if idx == 3 then a.w3
  else if idx == 4 then a.w4
  else if idx == 5 then a.w5
  else if idx == 6 then a.w6
  else if idx == 7 then a.w7
  else 0

private theorem test_eq_wordTestBit (a : BitSet8) (k : Nat) :
    a.test k = wordTestBit (wordOf a (k / 64)) (k % 64) := by
  simp only [BitSet8.test, BitSet8.wordOf, wordTestBit]

theorem test_zero (k : Nat) : BitSet8.zero.test k = false := by
  rw [test_eq_wordTestBit]
  have h : wordOf BitSet8.zero (k / 64) = 0 := by
    unfold wordOf BitSet8.zero; split_ifs <;> rfl
  rw [h]; exact wordTestBit_zero _

theorem test_or (a b : BitSet8) {k : Nat} (hk : k < 512) :
    (a.or b).test k = (a.test k || b.test k) := by
  rw [test_eq_wordTestBit, test_eq_wordTestBit, test_eq_wordTestBit]
  have hlt : k / 64 < 8 := by omega
  have hmod : k % 64 < 64 := Nat.mod_lt _ (by omega)
  have hw : wordOf (a.or b) (k / 64) = wordOf a (k / 64) ||| wordOf b (k / 64) := by
    unfold wordOf BitSet8.or
    interval_cases (k / 64) <;> rfl
  rw [hw]; exact wordTestBit_or _ _ hmod

private theorem wordTestBit_set_self (w : UInt64) {r : Nat} (hr : r < 64) :
    wordTestBit (w ||| ((1 : UInt64) <<< UInt64.ofNat r)) r = true := by
  rw [wordTestBit_or _ _ hr, wordTestBit_eq_testBit _ hr, wordTestBit_eq_testBit _ hr]
  have h1 : (((1 : UInt64) <<< UInt64.ofNat r).toNat.testBit r) = true := by
    have hsh : ((1 : UInt64) <<< UInt64.ofNat r).toNat = (1 * 2 ^ r) % 2 ^ 64 := by
      simp [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hr, Nat.shiftLeft_eq]
    rw [hsh, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hr)]
    simp
  rw [h1, Bool.or_true]

private theorem wordTestBit_set_ne (w : UInt64) {r1 r2 : Nat} (hr1 : r1 < 64) (hr2 : r2 < 64)
    (hne : r1 ≠ r2) :
    wordTestBit (w ||| ((1 : UInt64) <<< UInt64.ofNat r1)) r2 = wordTestBit w r2 := by
  rw [wordTestBit_or _ _ hr2, wordTestBit_eq_testBit _ hr2, wordTestBit_eq_testBit _ hr2]
  have h0 : (((1 : UInt64) <<< UInt64.ofNat r1).toNat.testBit r2) = false := by
    have hsh : ((1 : UInt64) <<< UInt64.ofNat r1).toNat = (1 * 2 ^ r1) % 2 ^ 64 := by
      simp [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hr1, Nat.shiftLeft_eq]
    rw [hsh, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hr1)]
    simp [hne]
  rw [h0, Bool.or_false]

theorem test_set (a : BitSet8) {k j : Nat} (hk : k < 512) (hj : j < 512) :
    (a.set k).test j = (decide (k = j) || a.test j) := by
  rw [test_eq_wordTestBit, test_eq_wordTestBit]
  have hk8 : k / 64 < 8 := by omega
  have hj8 : j / 64 < 8 := by omega
  have hkm : k % 64 < 64 := Nat.mod_lt _ (by omega)
  have hjm : j % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases hdiv : k / 64 = j / 64
  · have hw : wordOf (a.set k) (j / 64) = wordOf a (j / 64) ||| ((1 : UInt64) <<< UInt64.ofNat (k % 64)) := by
      rw [← hdiv]; unfold wordOf BitSet8.set
      interval_cases (k / 64) <;> rfl
    rw [hw]
    by_cases hmod : k % 64 = j % 64
    · have hkj : k = j := by omega
      subst hkj; simp [wordTestBit_set_self _ hkm]
    · have hkj : k ≠ j := by omega
      simp [hkj, wordTestBit_set_ne _ hkm hjm hmod]
  · have hkj : k ≠ j := by omega
    have hw : wordOf (a.set k) (j / 64) = wordOf a (j / 64) := by
      unfold wordOf BitSet8.set
      interval_cases (k / 64) <;> interval_cases (j / 64) <;> simp_all
    rw [hw]; simp [hkj]

end BitSet8

/-- Build a 512-bit bad-time mask for speed residue `v` (`half < 512`). -/
def badTimeMask8 (n p half v : Nat) : BitSet8 :=
  let rec loop (t : Nat) (acc : BitSet8) : BitSet8 :=
    if h : t < half then
      let acc' := if fastIsBadTime n p (t + 1) v then acc.set t else acc
      loop (t + 1) acc'
    else acc
  termination_by half - t
  loop 0 BitSet8.zero

/-- Precompute bad-time `BitSet8` masks for all `v ∈ {0..half}`. -/
def maskTable8 (n p half : Nat) : Array BitSet8 :=
  Array.ofFn (n := half + 1) fun v => badTimeMask8 n p half v.1

private theorem test_badTimeMask8_loop (n p half v : Nat) (hhalf : half ≤ 512) :
    ∀ (t : Nat) (acc : BitSet8) (j : Nat), j < 512 →
      (badTimeMask8.loop n p half v t acc).test j =
        (acc.test j || (decide (t ≤ j) && decide (j < half) && isBadTime n p (j + 1) v)) := by
  intro t
  induction hrem : half - t generalizing t with
  | zero =>
    intro acc j _
    unfold badTimeMask8.loop
    have hge : ¬ (t < half) := by omega
    simp only [hge, ↓reduceDIte]
    have hnot : ¬ (t ≤ j ∧ j < half) := by omega
    by_cases h1 : t ≤ j <;> by_cases h2 : j < half <;> simp_all
  | succ r ih =>
    intro acc j hj
    unfold badTimeMask8.loop
    have hlt : t < half := by omega
    simp only [hlt, ↓reduceDIte]
    rw [ih (t + 1) (by omega) _ j hj, fastIsBadTime_eq]
    by_cases hbad : isBadTime n p (t + 1) v = true
    · simp only [hbad, ↓reduceIte, BitSet8.test_set _ (by omega : t < 512) hj]
      by_cases htj : t = j
      · subst htj; simp [hlt, hbad]
      · have hle_iff : (t ≤ j) ↔ (t + 1 ≤ j) := by omega
        by_cases hle : t + 1 ≤ j
        · have hle' : t ≤ j := hle_iff.mpr hle
          simp [htj, hle, hle']
        · have hle' : ¬ (t ≤ j) := mt hle_iff.mp hle
          simp [htj, hle, hle']
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      by_cases htj : t = j
      · subst htj; simp [hlt, hbad]
      · have hle_iff : (t ≤ j) ↔ (t + 1 ≤ j) := by omega
        by_cases hle : t + 1 ≤ j
        · have hle' : t ≤ j := hle_iff.mpr hle
          simp [hle, hle']
        · have hle' : ¬ (t ≤ j) := mt hle_iff.mp hle
          simp [hle, hle']

theorem test_badTimeMask8 {n p half v j : Nat} (hhalf : half ≤ 512) (hj : j < 512) :
    (badTimeMask8 n p half v).test j = (decide (j < half) && isBadTime n p (j + 1) v) := by
  unfold badTimeMask8
  rw [test_badTimeMask8_loop n p half v hhalf 0 BitSet8.zero j hj, BitSet8.test_zero]
  simp

theorem maskTable8_getD {n p half v : Nat} (hv : v ≤ half) :
    (maskTable8 n p half)[v]?.getD BitSet8.zero = badTimeMask8 n p half v := by
  unfold maskTable8
  have hlt : v < (Array.ofFn (n := half + 1) fun w => badTimeMask8 n p half w.1).size := by
    simp; omega
  rw [Array.getElem?_eq_getElem hlt]
  simp

/-! ### 2. Streaming `LRC1` Tight-Orbit Bytecode Verifier (`p ≤ 1025`, `OP_TIGHT_ORBIT = 10`) -/

@[specialize] def replayCands8 (body : Nat → BitSet8 → Nat → Option Nat) :
    List Nat → BitSet8 → Nat → Option Nat
  | [], _, pos => some pos
  | v :: vs, forb, pos =>
    if forb.test v then
      replayCands8 body vs forb pos
    else
      match body v forb pos with
      | none => none
      | some pos' => replayCands8 body vs (forb.set v) pos'

/-- Streaming `LRC1` tight-orbit lift-node verifier (opcodes `4..8` + `10 = OP_TIGHT_ORBIT`). -/
def replayLiftTightLrc1 (n p ell_target ell_fix : Nat) (cache : List LevelTableU64)
    (data : ByteArray) : Nat → Nat → List Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel' + 1, ell, v, pos =>
    match readByte data pos with
    | none => none
    | some (op, pos1) =>
      if op == 4 then
        match readVarU32 data pos1 with
        | none => none
        | some (t, pos2) =>
          let q := ell * p
          if decide (t < q) && fastCheckWitnessAt n q t v then some pos2 else none
      else if op == 5 then
        match readVarU32 data pos1 with
        | none => none
        | some (skip, pos2) =>
          match readVarU32 data pos2 with
          | none => none
          | some (d, pos3) =>
            let q := ell * p
            if decide (1 < d) && decide (q % d = 0) && decide (skip < v.length) &&
                fastAllExceptDvd skip d 0 v then some pos3 else none
      else if op == 6 then
        match readVarU32 data pos1 with
        | none => none
        | some (d, pos2) =>
          let q := ell * p
          let e := fastCountNotDvd d v
          if fastIsPrimeBool d && decide (q % d = 0) && decide (1 ≤ e) && decide (e < n) &&
              decide (e * ((2 * d - 1) / (n + 1) + 1) < d) then some pos2 else none
      else if op == 7 then
        match readVarU32 data pos1 with
        | none => none
        | some (c, pos2) =>
          match readByte data pos2 with
          | none => none
          | some (fb, pos3) =>
            match readVarU32 data pos3 with
            | none => none
            | some (_childCount, pos4) =>
              let fix0 := fb != 0
              if decide (0 < c) && decide (ell_target % (c * ell) = 0) &&
                  (!fix0 || decide (ell_fix % (c * ell) = 0)) then
                replayList
                  (fun w pcur => replayLiftTightLrc1 n p ell_target ell_fix cache data fuel' (c * ell) w pcur)
                  (fastFiberLiftsAux c (ell * p) fix0 v) pos4
              else none
      else if op == 8 then
        match readVarU32 data pos1 with
        | none => none
        | some (nSteps, pos2) =>
          match readStepsAux data nSteps pos2 with
          | none => none
          | some (steps, pos3) =>
            if decide (ell * fastStepsProd steps = ell_target) &&
                fastValidFixStepsBool ell_fix ell steps &&
                fastLiftChainU64Orbit n p cache ell steps v then some pos3 else none
      else if op == 10 then
        if fastInTightOrbit p v then some pos1 else none
      else
        none

/-- Streaming `LRC1` tight-orbit cover-node verifier (opcodes `0..3`, using `BitSet8` for `p ≤ 1025`). -/
def replayCoverTightLrc1 (n p ell_target ell_fix half : Nat)
    (masks : Array BitSet8) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (data : ByteArray) :
    Nat → BitSet8 → BitSet8 → List Nat → Nat → Option Nat
  | rem, covered, forb, accRev, pos =>
    match readByte data pos with
    | none => none
    | some (op, pos1) =>
      match rem with
      | 0 =>
        if op == 0 then
          match readVarU32 data pos1 with
          | none => none
          | some (t, pos2) =>
            if decide (t < half) && !covered.test t then some pos2 else none
        else if op == 1 then
          replayLiftTightLrc1 n p ell_target ell_fix cache data (ell_target + 1) 1 accRev.reverse pos1
        else
          none
      | rem' + 1 =>
        if op == 2 then
          match readVarU32 data pos1 with
          | none => none
          | some (t, pos2) =>
            match readVarU32 data pos2 with
            | none => none
            | some (_childCount, pos3) =>
              if decide (t < half) && !covered.test t then
                replayCands8
                  (fun v f' pcur =>
                    replayCoverTightLrc1 n p ell_target ell_fix half masks covTable
                      cache data rem' (covered.or (masks[v]?.getD BitSet8.zero)) f' (v :: accRev) pcur)
                  ((covTable[t]?).getD []) forb pos3
              else none
        else if op == 3 then
          match readVarU32 data pos1 with
          | none => none
          | some (_childCount, pos2) =>
            replayCands8
              (fun v f' pcur =>
                replayCoverTightLrc1 n p ell_target ell_fix half masks covTable
                  cache data rem' (covered.or (masks[v]?.getD BitSet8.zero)) f' (v :: accRev) pcur)
              (List.range' 1 half) forb pos2
        else
          none

/-- Top-level streaming `LRC1` tight-orbit bytecode verifier for all primes `p ≤ 1025`. -/
def verifyTightLrc1 (n p ell_target ell_fix : Nat) (preloadLevels : List Nat) (data : ByteArray) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    if decide (512 ≤ half) then
      false
    else
      match parseLrc1Header n p ell_target ell_fix data with
      | none => false
      | some pos0 =>
        let masks := maskTable8 n p half
        let covTable := fastCoverersTable n p half
        let cache := preloadLevelTables n p preloadLevels
        match replayCoverTightLrc1 n p ell_target ell_fix half masks covTable
            cache data (n - 1) (masks[1]?.getD BitSet8.zero) BitSet8.zero [1] pos0 with
        | some posEnd => posEnd == data.size
        | none => false

/-! ### 3. Soundness Proofs -/

private theorem replayCands8_sound {n p k : ℕ} {u : Fin n → ℕ}
    {body : ℕ → BitSet8 → ℕ → Option ℕ} {cands : List ℕ} {forb : BitSet8} {pos posEnd : ℕ}
    (hcands_lt : ∀ v ∈ cands, v < 512)
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.test (u i % p) = false)
    (hrec : replayCands8 body cands forb pos = some posEnd)
    (hex : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p ∈ cands) :
    ∃ (v : ℕ) (f' : BitSet8) (p1 p2 : ℕ),
      v ∈ cands ∧
      (∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v) ∧
      (∀ i : Fin n, k ≤ i.val → f'.test (u i % p) = false) ∧
      body v f' p1 = some p2 := by
  induction cands generalizing forb pos with
  | nil => obtain ⟨_, _, hm⟩ := hex; cases hm
  | cons v vs ih =>
    unfold replayCands8 at hrec
    have hv512 : v < 512 := hcands_lt v (List.mem_cons_self ..)
    have hvs512 : ∀ w ∈ vs, w < 512 := fun w hw => hcands_lt w (List.mem_cons_of_mem _ hw)
    by_cases htv : forb.test v = true
    · simp only [htv, ↓reduceIte] at hrec
      have hex' : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p ∈ vs := by
        obtain ⟨i0, hi0, hm⟩ := hex
        rcases List.mem_cons.mp hm with heq | hmem
        · rw [← heq] at htv; have := hforb i0 hi0; rw [this] at htv; cases htv
        · exact ⟨i0, hi0, hmem⟩
      obtain ⟨w, f', p1, p2, hw, hi, hf, hb⟩ := ih hvs512 hforb hrec hex'
      exact ⟨w, f', p1, p2, List.mem_cons_of_mem _ hw, hi, hf, hb⟩
    · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hrec
      cases hbv : body v forb pos with
      | none => simp only [hbv] at hrec; cases hrec
      | some pos' =>
        simp only [hbv] at hrec
        by_cases hmatch : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
        · exact ⟨v, forb, pos, pos', List.mem_cons_self .., hmatch, hforb, hbv⟩
        · have hforb' : ∀ i : Fin n, k ≤ i.val → (forb.set v).test (u i % p) = false := by
            intro i hi
            by_cases h512 : u i % p < 512
            · rw [BitSet8.test_set _ hv512 h512]
              have hne : v ≠ u i % p := fun h => hmatch ⟨i, hi, h.symm⟩
              simp [hne, hforb i hi]
            · -- Out-of-range indices always test false in `BitSet8`
              rw [BitSet8.test_eq_wordTestBit]
              have hge8 : 8 ≤ (u i % p) / 64 := by omega
              have hw0 : BitSet8.wordOf (forb.set v) ((u i % p) / 64) = 0 := by
                unfold BitSet8.wordOf
                have h0 : ((u i % p) / 64 == 0) = false := beq_false_of_ne (by omega)
                have h1 : ((u i % p) / 64 == 1) = false := beq_false_of_ne (by omega)
                have h2 : ((u i % p) / 64 == 2) = false := beq_false_of_ne (by omega)
                have h3 : ((u i % p) / 64 == 3) = false := beq_false_of_ne (by omega)
                have h4 : ((u i % p) / 64 == 4) = false := beq_false_of_ne (by omega)
                have h5 : ((u i % p) / 64 == 5) = false := beq_false_of_ne (by omega)
                have h6 : ((u i % p) / 64 == 6) = false := beq_false_of_ne (by omega)
                have h7 : ((u i % p) / 64 == 7) = false := beq_false_of_ne (by omega)
                simp [h0, h1, h2, h3, h4, h5, h6, h7]
              rw [hw0]; exact wordTestBit_zero _
          have hex' : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p ∈ vs := by
            obtain ⟨i0, hi0, hm⟩ := hex
            rcases List.mem_cons.mp hm with heq | hmem
            · exact absurd ⟨i0, hi0, heq⟩ hmatch
            · exact ⟨i0, hi0, hmem⟩
          obtain ⟨w, f', p1, p2, hw, hi, hf, hb⟩ := ih hvs512 hforb' hrec hex'
          exact ⟨w, f', p1, p2, List.mem_cons_of_mem _ hw, hi, hf, hb⟩

theorem replayLiftTightLrc1_sound {n p ell_target ell_fix fuel ell : ℕ}
    {cache : List LevelTableU64} {data : ByteArray} {v : List ℕ} {pos posEnd : ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (htarget : 0 < ell_target) (hell : 0 < ell)
    (hdvd : ell ∣ ell_target)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hu : isExtImproper ell_target p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hcheck : replayLiftTightLrc1 n p ell_target ell_fix cache data fuel ell v pos = some posEnd) :
    inTightOrbitOf p u := by
  induction fuel generalizing ell v pos posEnd with
  | zero => simp [replayLiftTightLrc1] at hcheck
  | succ fuel' ih =>
    unfold replayLiftTightLrc1 at hcheck
    simp only [fastCheckWitnessAt_eq, fastAllExceptDvd_eq, fastCountNotDvd_eq,
      fastIsPrimeBool_eq, fastFiberLiftsAux_eq, fastStepsProd_eq, fastValidFixStepsBool_eq] at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩; simp only [hrb] at hcheck
      have hu_ell : isExtImproper ell p (fun i => u i % (ell * p)) :=
        isExtImproper_of_dvd_level hell htarget (by omega) hdvd hu
      by_cases h4 : op == 4
      · simp only [h4, ↓reduceIte] at hcheck
        cases ht : readVarU32 data pos1 with
        | none => simp only [ht] at hcheck; cases hcheck
        | some tp =>
          rcases tp with ⟨t, pos2⟩; simp only [ht] at hcheck
          split_ifs at hcheck with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exfalso
            have hq : 0 < ell * p := Nat.mul_pos hell (by omega)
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
                exfalso
                obtain ⟨⟨⟨hd1, hqd⟩, hskip⟩, hall⟩ := hcond
                have hdvd_ge : d ∣ gcdExcept (fun i => u i % (ell * p)) ⟨skip, by omega⟩ :=
                  Finset.dvd_gcd fun j hj => by
                    rw [Finset.mem_erase] at hj
                    have hne : 0 + j.val ≠ skip := by have := Fin.val_ne_of_ne hj.1; dsimp at this; omega
                    have hdv := allExceptDvd_sound hall j.val (by omega) hne
                    have hjv : v[j.val]'(by omega) = u j % (ell * p) := by
                      rw [← coverVecOfList_get hv_len j, hv_mod j]
                    rwa [hjv] at hdv
                have hgcd := Nat.dvd_gcd hdvd_ge (Nat.dvd_of_mod_eq_zero hqd)
                rw [(isImproper_iff.mp (isImproper_of_isExtImproper hu_ell)).2.1 ⟨skip, by omega⟩] at hgcd
                exact absurd (Nat.le_of_dvd Nat.one_pos hgcd) (by omega)
        · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases h6 : op == 6
          · simp only [h6, ↓reduceIte] at hcheck
            cases hd : readVarU32 data pos1 with
            | none => simp only [hd] at hcheck; cases hcheck
            | some dp =>
              rcases dp with ⟨d, pos2⟩; simp only [hd] at hcheck
              split_ifs at hcheck with hcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                exfalso
                obtain ⟨⟨⟨⟨hpr, hqd⟩, he1⟩, hen⟩, hfe⟩ := hcond
                have hvec_eq : coverVecOfList (n := n) v = fun i => u i % (ell * p) := funext hv_mod
                have he_eq : countNotDvd d v =
                    (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i % (ell * p)).card := by
                  rw [countNotDvd_eq_card hv_len, hvec_eq]
                rw [he_eq] at he1 hen hfe
                exact hu_ell.2 (Or.inr ⟨d, isPrimeBool_sound hpr, Nat.dvd_of_mod_eq_zero hqd, he1, hen, hfe⟩)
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
                      exact fastLiftChainU64Orbit_sound hn hell hp1 hcache
                        (validFixStepsBool_sound hvalB) hu0 hv_len hv_mod
                        (heq_lvl.symm ▸ hu) hfast
              · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hcheck
                by_cases h10 : op == 10
                · simp only [h10, ↓reduceIte] at hcheck
                  cases horb_b : fastInTightOrbit p v with
                  | false => simp only [horb_b, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | true =>
                    have horb := fastInTightOrbit_sound hv_len hp1 hn horb_b
                    refine inTightOrbitOf_congr_mod_p (fun i => ?_) horb
                    rw [hv_mod i, Nat.mod_mod_of_dvd _ (dvd_mul_left p ell)]
                · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hcheck
                  cases hcheck

private theorem bitset8_cov_step {n p half : ℕ} (hhalf_512 : half < 512)
    (u' : Fin n → ℕ) (accRev : List ℕ) (covered : BitSet8) (v : ℕ)
    (hv_le : v ≤ half) (hk_lt : accRev.length < n)
    (hcov_exact : ∀ t < 512, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u' ⟨i, by omega⟩ % p) = true)
    (hv_eq : u' ⟨accRev.length, hk_lt⟩ % p = v) :
    ∀ t < 512, (covered.or ((maskTable8 n p half)[v]?.getD BitSet8.zero)).test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < (v :: accRev).length),
        isBadTime n p (t + 1) (u' ⟨i, by simp only [List.length_cons] at hi; omega⟩ % p) = true := by
  intro t ht512
  rw [BitSet8.test_or _ _ ht512, maskTable8_getD hv_le,
    test_badTimeMask8 (by omega) ht512, Bool.or_eq_true, hcov_exact t ht512,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨hlt, i, hi, hb⟩ | ⟨hlt, hb⟩)
    · exact ⟨hlt, i, by simp; omega, hb⟩
    · exact ⟨hlt, accRev.length, by simp, by simpa [hv_eq] using hb⟩
  · rintro ⟨hlt, i, hi, hb⟩
    simp only [List.length_cons] at hi
    by_cases hlt' : i < accRev.length
    · exact Or.inl ⟨hlt, i, hlt', hb⟩
    · have hieq : i = accRev.length := by omega
      subst hieq
      exact Or.inr ⟨hlt, by simpa [hv_eq] using hb⟩

theorem replayCoverTightLrc1_sound {n p ell_target ell_fix half : ℕ}
    {cache : List LevelTableU64} {data : ByteArray}
    {rem pos posEnd : ℕ} {covered forb : BitSet8} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (htarget : 0 < ell_target) (hhalf_p : half < p) (hhalf_512 : half < 512)
    (hcache : ∀ tbl ∈ cache, LevelTableValid n tbl.ell p tbl)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper ell_target p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t < 512, covered.test t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.test (u i % p) = false)
    (hcheck : replayCoverTightLrc1 n p ell_target ell_fix half
      (maskTable8 n p half) (coverersTable n p half) cache data
      rem covered forb accRev pos = some posEnd) :
    inTightOrbitOf p u := by
  induction rem generalizing covered forb accRev pos posEnd u with
  | zero =>
    unfold replayCoverTightLrc1 at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩; simp only [hrb] at hcheck
      by_cases h0 : op == 0
      · simp only [h0, ↓reduceIte] at hcheck
        cases ht : readVarU32 data pos1 with
        | none => simp only [ht] at hcheck; cases hcheck
        | some tp =>
          rcases tp with ⟨t, pos2⟩; simp only [ht] at hcheck
          split_ifs at hcheck with hcond
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
            exfalso
            have ht512 : t < 512 := by omega
            have hnotcov : ¬ ∃ (i : ℕ) (hi : i < accRev.length),
                isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true := by
              intro hex
              have htrue := (hcov_exact t ht512).mpr ⟨hcond.1, hex⟩
              rw [hcond.2] at htrue; cases htrue
            have h1 := isExtImproper_of_dvd_level Nat.one_pos htarget (by omega) (one_dvd _) hu
            have hwit : hasTimeWitness 1 p (fun i => u i % (1 * p)) :=
              ⟨t + 1, by omega, fun i => by
                have hnb : isBadTime n p (t + 1) (u i % p) = false := by
                  cases hb : isBadTime n p (t + 1) (u i % p)
                  · rfl
                  · exact absurd ⟨i.val, by omega, hb⟩ hnotcov
                have hgap : coverGapHoldsNat n (t + 1) p (u i % p) = true := by
                  unfold isBadTime at hnb; unfold coverGapHoldsNat
                  simp only [decide_eq_false_iff_not, not_lt] at hnb; exact decide_eq_true hnb
                simpa [one_mul] using (coverGapHoldsNat_iff (by omega : 0 < p)).mp hgap⟩
            exact (isImproper_iff.mp (isImproper_of_isExtImproper h1)).2.2 hwit
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases h1 : op == 1
        · simp only [h1, ↓reduceIte] at hcheck
          exact replayLiftTightLrc1_sound hn hp1 htarget Nat.one_pos (one_dvd _) hcache hu hu0
            (by simp; omega)
            (fun i => by
              rw [coverVecOfList_get (by simp; omega), hpref i.val (by omega)]
              simp [one_mul])
            hcheck
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hcheck
  | succ rem' ih =>
    unfold replayCoverTightLrc1 at hcheck
    cases hrb : readByte data pos with
    | none => simp only [hrb] at hcheck; cases hcheck
    | some bp =>
      rcases bp with ⟨op, pos1⟩; simp only [hrb] at hcheck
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
            rcases lp with ⟨_childCnt, pos3⟩; simp only [hl] at hcheck
            split_ifs at hcheck with hcond
            · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
              have ht_half : t < half := hcond.1
              have hnotcov : ¬ ∃ (i : ℕ) (hi : i < accRev.length),
                  isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true := by
                intro hex
                have htrue := (hcov_exact t (by omega)).mpr ⟨ht_half, hex⟩
                rw [hcond.2] at htrue; cases htrue
              have hex_bad : ∃ i0 : Fin n, accRev.length ≤ i0.val ∧
                  isBadTime n p (t + 1) (u i0 % p) = true := by
                by_contra hnone; push Not at hnone
                have h1 := isExtImproper_of_dvd_level Nat.one_pos htarget (by omega) (one_dvd _) hu
                have hwit : hasTimeWitness 1 p (fun i => u i % (1 * p)) :=
                  ⟨t + 1, by omega, fun i => by
                    have hnb : isBadTime n p (t + 1) (u i % p) = false := by
                      by_cases hi : i.val < accRev.length
                      · cases hb : isBadTime n p (t + 1) (u i % p)
                        · rfl
                        · exact absurd ⟨i.val, hi, hb⟩ hnotcov
                      · cases hb : isBadTime n p (t + 1) (u i % p)
                        · rfl
                        · exact absurd hb (hnone i (by omega))
                    have hgap : coverGapHoldsNat n (t + 1) p (u i % p) = true := by
                      unfold isBadTime at hnb; unfold coverGapHoldsNat
                      simp only [decide_eq_false_iff_not, not_lt] at hnb; exact decide_eq_true hnb
                    simpa [one_mul] using (coverGapHoldsNat_iff (by omega : 0 < p)).mp hgap⟩
                exact (isImproper_iff.mp (isImproper_of_isExtImproper h1)).2.2 hwit
              obtain ⟨i0, hi0_ge, hi0_bad⟩ := hex_bad
              have hmem_cov : u i0 % p ∈ (coverersTable n p half)[t]?.getD [] :=
                mem_coverersTable ht_half (hrange i0).1 (hrange i0).2 hi0_bad
              have hcands_lt : ∀ v ∈ (coverersTable n p half)[t]?.getD [], v < 512 := by
                intro v hv
                unfold coverersTable at hv
                have hlt_sz : t < (Array.ofFn (n := half) fun s => coverersList n p half s.1).size := by
                  simp; exact ht_half
                rw [Array.getElem?_eq_getElem hlt_sz] at hv
                simp only [Option.getD_some, Array.getElem_ofFn, coverersList, List.mem_filter, List.mem_range'] at hv
                omega
              obtain ⟨v, f', p1, p2, hv_mem, ⟨j0, hj0_ge, hj0_eq⟩, hforb', hbody⟩ :=
                replayCands8_sound hcands_lt hforb hcheck ⟨i0, hi0_ge, hmem_cov⟩
              have hv_le : v ≤ half := by rw [← hj0_eq]; exact (hrange j0).2
              let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) j0
              let u' := u ∘ σ
              have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
              have hu'_0 : u' ⟨0, hn⟩ % (ell_fix * p) = 1 := by
                have hne1 : (⟨0, hn⟩ : Fin n) ≠ ⟨accRev.length, hk_lt⟩ := by intro h; simp [Fin.ext_iff] at h; omega
                have hne2 : (⟨0, hn⟩ : Fin n) ≠ j0 := by intro h; simp [Fin.ext_iff] at h; omega
                simpa [u', σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using hu0
              have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := by
                intro i hi
                have hne1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨accRev.length, hk_lt⟩ := by intro h; simp [Fin.ext_iff] at h; omega
                have hne2 : (⟨i, by omega⟩ : Fin n) ≠ j0 := by intro h; simp [Fin.ext_iff] at h; omega
                simp [u', σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u j0 := by simp [u', σ]
              have hcov_p : ∀ t < 512, covered.test t = true ↔
                  t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
                    isBadTime n p (t + 1) (u' ⟨i, by omega⟩ % p) = true := by
                intro s hs; rw [hcov_exact s hs]
                refine and_congr_right fun _ => exists_congr fun i => exists_congr fun hi => ?_
                rw [hu'_pref i hi]
              have horb' : inTightOrbitOf p u' :=
                ih (by simp) (by simp; omega) hu' hu'_0 (fun i => hrange (σ i))
                  (fun i hi => by
                    simp only [List.length_cons] at hi
                    by_cases hlt' : i < accRev.length
                    · simp only [List.reverse_cons]
                      rw [List.getElem_append_left (by simpa using hlt')]
                      rw [hu'_pref i hlt']; exact hpref i hlt'
                    · have hieq : i = accRev.length := by omega
                      subst hieq
                      simp [List.reverse_cons, hu'_k, hj0_eq])
                  (bitset8_cov_step hhalf_512 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hj0_eq]))
                  (fun j hj => by
                    simp only [List.length_cons] at hj
                    have hge : accRev.length ≤ (σ j).val := by
                      by_cases hj1 : j = ⟨accRev.length, hk_lt⟩
                      · subst hj1; simp at hj
                      · by_cases hj2 : j = j0
                        · subst hj2; simp [σ]
                        · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]; omega
                    exact hforb' (σ j) hge)
                  hbody
              exact inTightOrbitOf_of_comp horb'
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases h3 : op == 3
        · simp only [h3, ↓reduceIte] at hcheck
          cases hl : readVarU32 data pos1 with
          | none => simp only [hl] at hcheck; cases hcheck
          | some lp =>
            rcases lp with ⟨_childCnt, pos2⟩; simp only [hl] at hcheck
            have hcands_lt : ∀ v ∈ List.range' 1 half, v < 512 := by
              intro v hv; rw [List.mem_range'] at hv; omega
            have hmem_r : u ⟨accRev.length, hk_lt⟩ % p ∈ List.range' 1 half := by
              rw [List.mem_range']; have hr := hrange ⟨accRev.length, hk_lt⟩
              exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
            obtain ⟨v, f', p1, p2, hv_mem, ⟨j0, hj0_ge, hj0_eq⟩, hforb', hbody⟩ :=
              replayCands8_sound hcands_lt hforb hcheck ⟨⟨accRev.length, hk_lt⟩, le_rfl, hmem_r⟩
            have hv_le : v ≤ half := by rw [← hj0_eq]; exact (hrange j0).2
            let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) j0
            let u' := u ∘ σ
            have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
            have hu'_0 : u' ⟨0, hn⟩ % (ell_fix * p) = 1 := by
              have hne1 : (⟨0, hn⟩ : Fin n) ≠ ⟨accRev.length, hk_lt⟩ := by intro h; simp [Fin.ext_iff] at h; omega
              have hne2 : (⟨0, hn⟩ : Fin n) ≠ j0 := by intro h; simp [Fin.ext_iff] at h; omega
              simpa [u', σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using hu0
            have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := by
              intro i hi
              have hne1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨accRev.length, hk_lt⟩ := by intro h; simp [Fin.ext_iff] at h; omega
              have hne2 : (⟨i, by omega⟩ : Fin n) ≠ j0 := by intro h; simp [Fin.ext_iff] at h; omega
              simp [u', σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u j0 := by simp [u', σ]
            have hcov_p : ∀ t < 512, covered.test t = true ↔
                t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
                  isBadTime n p (t + 1) (u' ⟨i, by omega⟩ % p) = true := by
              intro s hs; rw [hcov_exact s hs]
              refine and_congr_right fun _ => exists_congr fun i => exists_congr fun hi => ?_
              rw [hu'_pref i hi]
            have horb' : inTightOrbitOf p u' :=
              ih (by simp) (by simp; omega) hu' hu'_0 (fun i => hrange (σ i))
                (fun i hi => by
                  simp only [List.length_cons] at hi
                  by_cases hlt' : i < accRev.length
                  · simp only [List.reverse_cons]
                    rw [List.getElem_append_left (by simpa using hlt')]
                    rw [hu'_pref i hlt']; exact hpref i hlt'
                  · have hieq : i = accRev.length := by omega
                    subst hieq
                    simp [List.reverse_cons, hu'_k, hj0_eq])
                (bitset8_cov_step hhalf_512 u' accRev covered v hv_le hk_lt hcov_p (by rw [hu'_k, hj0_eq]))
                (fun j hj => by
                  simp only [List.length_cons] at hj
                  have hge : accRev.length ≤ (σ j).val := by
                    by_cases hj1 : j = ⟨accRev.length, hk_lt⟩
                    · subst hj1; simp at hj
                    · by_cases hj2 : j = j0
                      · subst hj2; simp [σ]
                      · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]; omega
                  exact hforb' (σ j) hge)
                hbody
            exact inTightOrbitOf_of_comp horb'
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hcheck

/-- **Main Soundness Theorem for `LRC1` Tight-Orbit Bytecode Replay (`p ≤ 1025`):**
If `verifyTightLrc1 n p (q^k * ell_rem) (q^k) preloadLevels data = true`, then every
ext-improper survivor at level `(q^k * ell_rem) * p` lies in `inTightOrbitOf p`. -/
theorem verifyTightLrc1_sound {n p q k ell_rem : ℕ}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (preloadLevels : List ℕ) (data : ByteArray)
    (hcheck : verifyTightLrc1 n p (q ^ k * ell_rem) (q ^ k) preloadLevels data = true) :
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
      have hdvd_ge : q ∣ gcdExcept u0 ⟨0, hn0⟩ := Finset.dvd_gcd fun j _ => hdvd_all j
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
      by_contra h0; exact hBi.2 (Nat.dvd_of_mod_eq_zero (by omega))
    change 1 ≤ (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ∧
      (if flip i then (q ^ k * ell_rem) * p - u1 i else u1 i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u1 i % p
    · have hfi : flip i = true := by simp [flip, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]
      have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
      have hge : (p - 1) / 2 + 1 ≤ u1 i % p := Nat.succ_le_of_lt hgt
      exact ⟨by omega, by omega⟩
    · have hfi : flip i = false := by simp [flip, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hrpos, Nat.not_lt.mp hgt⟩
  have hu0_p : u2 ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u2 ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu2_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hhalf_p : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [verifyTightLrc1, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases h512 : 512 ≤ (p - 1) / 2
  · simp [h512] at hcheck
  · simp only [decide_eq_false h512, Bool.false_eq_true, ↓reduceIte, fastCoverersTable_eq] at hcheck
    cases hhdr : parseLrc1Header n p (q ^ k * ell_rem) (q ^ k) data with
    | none => simp only [hhdr] at hcheck; cases hcheck
    | some pos0 =>
      simp only [hhdr] at hcheck
      cases hrep : replayCoverTightLrc1 n p (q ^ k * ell_rem) (q ^ k) ((p - 1) / 2)
          (maskTable8 n p ((p - 1) / 2)) (coverersTable n p ((p - 1) / 2))
          (preloadLevelTables n p preloadLevels) data (n - 1)
          ((maskTable8 n p ((p - 1) / 2))[1]?.getD BitSet8.zero) BitSet8.zero [1] pos0 with
      | none => simp only [hrep] at hcheck; cases hcheck
      | some posEnd =>
        have horb2 := replayCoverTightLrc1_sound hn0 (by omega) hell_pos hhalf_p (by omega)
          (preloadLevelTables_valid n p preloadLevels) (by simp) (by simp; omega)
          hu2 hu2_mod hrange
          (fun i hi => by simp at hi; subst hi; simp [hu0_p])
          (fun t ht512 => by
            rw [maskTable8_getD h1_le_half, test_badTimeMask8 (by omega) ht512,
              Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hlt, hb⟩
              exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
            · rintro ⟨hlt, i, hi, hb⟩
              simp at hi; subst hi
              exact ⟨hlt, by simpa [hu0_p] using hb⟩)
          (fun i _ => BitSet8.test_zero _)
          hrep
        have horb1 := inTightOrbitOf_of_signFlip (hp := hp.pos) (fun i => hu1.1 i) horb2
        have horb_sw := inTightOrbitOf_of_unitScale (by omega) ha_cop horb1
        exact inTightOrbitOf_of_comp horb_sw

/-- `k = 19` prime gate from an `LRC1` tight-orbit certificate for ANY prime `331 ≤ p ≤ 1025`
(covers all 43 primes `521..787` of `primesEighteenTierB` and replacements up to `1021`). -/
theorem dvd_speedProd_nineteen_of_tight_lrc1 {p q k ell_rem : ℕ}
    (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hndvd : ¬ (19 ∣ q ^ k * ell_rem))
    (preloadLevels : List ℕ) (data : ByteArray)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : verifyTightLrc1 18 p (q ^ k * ell_rem) (q ^ k) preloadLevels data = true)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_nineteen_of_tight_stage hp hKp hge (Nat.mul_pos (pow_pos hq.pos k) hrem)
    ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hndvd).symm hprev
    (verifyTightLrc1_sound (by omega) hq hrem hp (by omega) hcop_qp hcop_rem preloadLevels data hcheck)
    hinj hpos hce

/-- `k = 19` prime gate from a power-of-2 `LRC1` tight-orbit certificate (`ell = 2^k`, `331 ≤ p ≤ 1025`). -/
theorem dvd_speedProd_nineteen_of_tight_lrc1_pow2 {p k : ℕ}
    (hp : Nat.Prime p) (hKp : 19 < p) (hge : 331 ≤ p)
    (preloadLevels : List ℕ) (data : ByteArray)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : verifyTightLrc1 18 p (2 ^ k) (2 ^ k) preloadLevels data = true)
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hcop2p : Nat.Coprime (2 ^ k) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hdvd => by
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd; omega)).pow_left k
  have hndvd19 : ¬ (19 ∣ 2 ^ k * 1) := by
    rw [mul_one]; intro hdvd
    have h19 : 19 ∣ 2 := (by decide : Nat.Prime 19).dvd_of_dvd_pow hdvd; omega
  exact dvd_speedProd_nineteen_of_tight_lrc1 (q := 2) (k := k) (ell_rem := 1)
    Nat.prime_two Nat.one_pos hp hKp hge hcop2p (Nat.coprime_one_left _) hndvd19
    preloadLevels data hprev (by simpa using hcheck) hinj hpos hce

/-- General prime-`K` gate from an `LRC1` tight-orbit certificate for ANY prime `2 < p ≤ 1025`. -/
theorem dvd_speedProd_of_tight_lrc1 {K p q k ell_rem : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hK : 4 ≤ K)
    (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hKp : K < p)
    (hlin : linPatterns p K = true)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hndvd : ¬ (K ∣ q ^ k * ell_rem))
    (preloadLevels : List ℕ) (data : ByteArray)
    (hprev : ∀ m < K - 1, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcheck : verifyTightLrc1 (K - 1) p (q ^ k * ell_rem) (q ^ k) preloadLevels data = true)
    {v : Fin (K - 1) → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage hK hp hKp (Nat.mul_pos (pow_pos hq.pos k) hrem)
    ((Fact.out : K.Prime).coprime_iff_not_dvd.mpr hndvd).symm hlin hprev
    (verifyTightLrc1_sound (by omega) hq hrem hp (by omega) hcop_qp hcop_rem preloadLevels data hcheck)
    hinj hpos hce

/-- End-to-end Rust-generated 23-byte `LRC1` tight-orbit certificate for `(n = 3, p = 11, ell = 1)`
using `OP_TIGHT_ORBIT = 10`. -/
def tightLrc1_three_eleven_bytes : ByteArray :=
  ByteArray.mk #[76, 82, 67, 49, 3, 11, 1, 1, 2, 2, 2, 2, 4, 2, 1, 10, 1, 10, 2, 3, 1, 1, 10]

theorem verifyTightLrc1_three_eleven :
    verifyTightLrc1 3 11 1 1 [] tightLrc1_three_eleven_bytes = true := by native_decide

theorem tight_orbit_three_eleven_of_lrc1 :
    ∀ u : Fin 3 → ℕ, isExtImproper 1 11 u → inTightOrbitOf 11 u := by
  have h := verifyTightLrc1_sound (n := 3) (p := 11) (q := 2) (k := 0) (ell_rem := 1)
    (by omega) Nat.prime_two Nat.one_pos (by decide) (by omega)
    (by simp) (Nat.coprime_one_left _) [] tightLrc1_three_eleven_bytes
    (by simpa using verifyTightLrc1_three_eleven)
  simpa using h

end LonelyRunner
