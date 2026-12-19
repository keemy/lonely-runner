import LonelyRunner.Sieve.QuarticN3DeepHkz3LiftKernel
import LonelyRunner.Sieve.QuarticCertCodecN3Deep

/-! # Compact Wave N3-W4 Wire-Format Certificate Codec (`QuarticCertCodecN3DeepHkz3Lift`, `QCert3DeepHkz3`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `partial`, zero
`native_decide`, zero `unsafe`) streaming decoder and soundness lemmas for `QCert3DeepHkz3`
compact Wave N3-W4 certificate blobs embedded via `include_str`, bridging directly into
`LonelyRunner.QuarticN3DeepHkz3LiftKernel`.

## Exact `QCert3DeepHkz3` Wire-Format Specification (7-bit printable ASCII, valid UTF-8)

100% backward-compatible superset of `QCert3Deep` (`QuarticCertCodecN3Deep.lean`): EVERY valid
`QCert3Deep` (and `QCert3`) blob is ALSO a valid `QCert3DeepHkz3` blob byte-for-byte!

### 1. Primitive Tokens & Shared Tables (identical to `QCert1` / `QCert3` / `QCert3Deep`)
- **`Nat`, `Rat`, `Bool`, `Option`, `List`, `Array`, `QuarticPoolMode`:** identical to `QuarticCertCodec`.
- **`ShardTablesN3` (6 arrays), `QuarticStage2WitnessFused` (tags `0..8`), `BranchAClosure` (tags `0..2`),
  `RppN3WfCell` (tags `0..6`), `QuarticCellChainN3Cert`, `QuarticLadderRoundN3`, `QuarticStageStepN3`,
  `QuarticLevelAdvanceN3`:** identical to `QuarticCertCodecN3`.
- **`RppN3Rank2CellDeep`, `RppN3Rank2EntryDeep`, `RppN3Rank3CellDeep`, `RppN3Rank3EntryDeep`,
  `RppN3Sjm3WfCell`, `RppN3Sjm3WfPair`:** identical to `QuarticCertCodecN3Deep`.

### 2. Top-Level Blob & Hierarchy
- **Blob:** `count : Nat`, followed by `count` `N3DeepHkz3Shard` records (exact EOF: `pos == bs.size`).
- **`N3DeepHkz3Shard`:** `tbl : ShardTablesN3`, `regions : List WRegionN3DeepHkz3`.
- **`WRegionN3DeepHkz3`:** `lo : ℚ`, `hi : ℚ`, `layers : List WTailLayerN3DeepHkz3`.
- **`WTailLayerN3DeepHkz3`:** `s_cut : ℕ`, `w_cut : ℚ`, `closeTailLe : Bool`,
  `chains : List WIntervalChainN3DeepHkz3`.
- **`WIntervalChainN3DeepHkz3`:** `lo : ℚ`, `hi : ℚ`, `hwTable : List QuarticHWEntryIgnition`,
  `rppTable : List QuarticRppN3DeepHkz3Entry`, `cells : List QuarticCellChainN3Cert`,
  `overflowCell : QuarticCellChainN3Cert`.

### 3. Exact Extended Tag Table (`QCert3Deep` tags `0..3` preserved verbatim + tag `4`)

| Type | Tag | Constructor & Exact Field Order |
|------|-----|----------------------------------|
| `QuarticRppN3DeepHkz3Entry` | `0` | `.deep (.n3 (.ign e))` (identical to `QCert3Deep` tag `0`) |
| `QuarticRppN3DeepHkz3Entry` | `1` | `.deep (.n3 (.n2 e))` (identical to `QCert3Deep` tag `1`) |
| `QuarticRppN3DeepHkz3Entry` | `2` | `.deep (.n3 (.anisoN3 ...))` (identical to `QCert3Deep` tag `2`) |
| `QuarticRppN3DeepHkz3Entry` | `3` | `.deep (.anisoN3Deep ...)` (identical to `QCert3Deep` tag `3`; unlocks zero-loss `.vor2D` when purely isotropic!) |
| `QuarticRppN3DeepHkz3Entry` | `4` | `.anisoN3DeepHkz3 j sMax rRad rT3wSq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row` (identical payload to tag `3`; upgraded 3-step HKZ-3 lifts + zero-loss `.vor2D` when purely isotropic!) |
-/

namespace LonelyRunner.QuarticCertCodecN3DeepHkz3Lift

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.Hkz3VoronoiN3 LonelyRunner.Rank3FlatShiftN3
open LonelyRunner.QuarticBoostN2Fusion LonelyRunner.QuarticN3Kernel
open LonelyRunner.Rank3DeepShiftN3 LonelyRunner.QuarticN3DeepKernel
open LonelyRunner.QuarticN3DeepHkz3LiftKernel
open LonelyRunner.QuarticCertCodec LonelyRunner.QuarticCertCodecN3
open LonelyRunner.QuarticCertCodecN3Deep

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Wave N3-W4 Decoders (`QCert3DeepHkz3`) -/

section N3DeepHkz3Decoders

/-- Decode `QuarticRppN3DeepHkz3Entry`: tags `0..3` delegate verbatim to `readRppN3DeepEntry`
(100% byte-for-byte backward compatibility with `QCert3Deep`); tag `4` decodes `.anisoN3DeepHkz3`
with identical field layout to tag `3`! -/
def readRppN3DeepHkz3Entry (bs : ByteArray) (pos : Nat) : Option (QuarticRppN3DeepHkz3Entry × Nat) := do
  let (tag, pos1) ← readNat bs pos
  if tag < 4 then
    let (e, pos') ← readRppN3DeepEntry bs pos
    pure (.deep e, pos')
  else if tag == 4 then
    let (j, pos) ← readNat bs pos1
    let (sMax, pos) ← readNat bs pos
    let (rRad, pos) ← readRat bs pos
    let (rT3wSq, pos) ← readRat bs pos
    let (s0Skip2, pos) ← readNat bs pos
    let (s0Rank2, pos) ← readList readRppN3Rank2EntryDeep bs pos
    let (s0Skip3, pos) ← readNat bs pos
    let (s0Rank3, pos) ← readList readRppN3Rank3EntryDeep bs pos
    let (s0Rank3First, pos) ← readBool bs pos
    let (coloopRows, pos) ← readList (fun bs p => do
      let (cr, p) ← readColoopRow bs p
      let (sk2, p) ← readNat bs p
      let (r2, p) ← readList readRppN3Rank2EntryDeep bs p
      let (sk3, p) ← readNat bs p
      let (r3, p) ← readList readRppN3Rank3EntryDeep bs p
      let (r3f, p) ← readBool bs p
      pure (⟨cr.1, cr.2, sk2, r2, sk3, r3, r3f⟩, p)) bs pos
    let (sjm3Row, pos) ← readOption (fun bs p => do
      let (wp, p) ← readRppN3Sjm3WfPair bs p
      let (sk2, p) ← readNat bs p
      let (r2, p) ← readList readRppN3Rank2EntryDeep bs p
      let (sk3, p) ← readNat bs p
      let (r3, p) ← readList readRppN3Rank3EntryDeep bs p
      let (r3f, p) ← readBool bs p
      pure (⟨wp.1, wp.2, sk2, r2, sk3, r3, r3f⟩, p)) bs pos
    let (sjm2Row, pos) ← readOption (fun bs p => do
      let (wp, p) ← readRppN3WfPair bs p
      let (sk2, p) ← readNat bs p
      let (r2, p) ← readList readRppN3Rank2EntryDeep bs p
      pure (⟨wp.1, wp.2, sk2, r2⟩, p)) bs pos
    let (sjm1Row, pos) ← readOption readRppN3WfPair bs pos
    pure (.anisoN3DeepHkz3 j sMax rRad rT3wSq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First
      coloopRows sjm3Row sjm2Row sjm1Row, pos)
  else
    none

def readIntervalChainN3DeepHkz3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WIntervalChainN3DeepHkz3 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (hwTable, pos) ← readList (readHWEntry tbl.toBase) bs pos
  let (rppTable, pos) ← readList readRppN3DeepHkz3Entry bs pos
  let (cells, pos) ← readList (readCellChainN3 tbl) bs pos
  let (overflowCell, pos) ← readCellChainN3 tbl bs pos
  pure (⟨lo, hi, hwTable, rppTable, cells, overflowCell⟩, pos)

def readTailLayerN3DeepHkz3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WTailLayerN3DeepHkz3 × Nat) := do
  let (s_cut, pos) ← readNat bs pos
  let (w_cut, pos) ← readRat bs pos
  let (closeTailLe, pos) ← readBool bs pos
  let (chains, pos) ← readList (readIntervalChainN3DeepHkz3 tbl) bs pos
  pure (⟨s_cut, w_cut, closeTailLe, chains⟩, pos)

def readRegionN3DeepHkz3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WRegionN3DeepHkz3 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (layers, pos) ← readList (readTailLayerN3DeepHkz3 tbl) bs pos
  pure (⟨lo, hi, layers⟩, pos)

def decodeN3DeepHkz3ShardAt (bs : ByteArray) (pos : Nat) : Option (N3DeepHkz3Shard × Nat) := do
  let (tbl, pos) ← readShardTablesN3 bs pos
  let (regions, pos) ← readList (readRegionN3DeepHkz3 tbl) bs pos
  pure (⟨regions⟩, pos)

end N3DeepHkz3Decoders

/-! ## §2  Streaming Wave N3-W4 Checker & Pure-Kernel Soundness Theorems -/

section StreamingSoundnessN3DeepHkz3

def checkDecodedN3DeepHkz3ShardsLoop (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bs : ByteArray) : ℕ → Nat → List (ℚ × ℚ) → Bool
  | 0, pos, remBounds => decide (pos = bs.size) && remBounds.isEmpty
  | count + 1, pos, remBounds =>
    match decodeN3DeepHkz3ShardAt bs pos with
    | none => false
    | some (sh, pos') =>
      let regBounds := sh.regions.map (fun reg => (reg.lo, reg.hi))
      let m := regBounds.length
      decide (remBounds.take m = regBounds) &&
      sh.check n r_hi cap bPrior B_scen B_round pddCtx &&
      checkDecodedN3DeepHkz3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos'
        (remBounds.drop m)

def checkDecodedN3DeepHkz3Shards (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (expectedBounds : List (ℚ × ℚ)) (blob : String) : Bool :=
  let bs := blob.toUTF8
  match readNat bs 0 with
  | none => false
  | some (count, pos0) =>
    checkDecodedN3DeepHkz3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos0 expectedBounds

private theorem checkDecodedN3DeepHkz3ShardsLoop_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {bs : ByteArray} :
    ∀ {count : ℕ} {pos : Nat} {remBounds : List (ℚ × ℚ)},
      checkDecodedN3DeepHkz3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos remBounds = true →
      ∃ shards : List N3DeepHkz3Shard,
        (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = remBounds ∧
        ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true
  | 0, pos, remBounds, h => by
    unfold checkDecodedN3DeepHkz3ShardsLoop at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨[], ?_, fun _ hmem => by cases hmem⟩
    simp [h.2]
  | count + 1, pos, remBounds, h => by
    unfold checkDecodedN3DeepHkz3ShardsLoop at h
    cases hd : decodeN3DeepHkz3ShardAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨sh, pos'⟩
      rw [hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨htake, hchk⟩, hrest⟩
      rcases checkDecodedN3DeepHkz3ShardsLoop_sound hrest with ⟨rest, hrestB, hrestOk⟩
      refine ⟨sh :: rest, ?_, fun s hs => ?_⟩
      · simp only [List.flatMap_cons, List.map_append, hrestB]
        have htd := List.take_append_drop (sh.regions.map fun reg => (reg.lo, reg.hi)).length remBounds
        rw [htake] at htd
        exact htd
      · rcases List.mem_cons.mp hs with rfl | hmem
        · exact hchk
        · exact hrestOk s hmem

/-- **Pure-Kernel Soundness of `QCert3DeepHkz3` Streaming Verification (`checkDecodedN3DeepHkz3Shards_sound`):** -/
theorem checkDecodedN3DeepHkz3Shards_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {expectedBounds : List (ℚ × ℚ)} {blob : String}
    (h : checkDecodedN3DeepHkz3Shards n r_hi cap bPrior B_scen B_round pddCtx expectedBounds blob = true) :
    ∃ shards : List N3DeepHkz3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = expectedBounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true := by
  unfold checkDecodedN3DeepHkz3Shards at h
  dsimp only at h
  cases hr : readNat blob.toUTF8 0 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨count, pos0⟩
    rw [hr] at h
    exact checkDecodedN3DeepHkz3ShardsLoop_sound h

theorem exists_n3DeepHkz3Shards_append {P : N3DeepHkz3Shard → Prop} {b1 b2 : List (ℚ × ℚ)}
    (h1 : ∃ s1 : List N3DeepHkz3Shard,
      (s1.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ∧ ∀ sh ∈ s1, P sh)
    (h2 : ∃ s2 : List N3DeepHkz3Shard,
      (s2.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b2 ∧ ∀ sh ∈ s2, P sh) :
    ∃ s : List N3DeepHkz3Shard,
      (s.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ++ b2 ∧ ∀ sh ∈ s, P sh := by
  rcases h1 with ⟨s1, hb1, hp1⟩
  rcases h2 with ⟨s2, hb2, hp2⟩
  refine ⟨s1 ++ s2, ?_, fun sh hsh => (List.mem_append.mp hsh).elim (hp1 sh) (hp2 sh)⟩
  simp [List.flatMap_append, List.map_append, hb1, hb2]

theorem exists_n3DeepHkz3ShardedRound_of_shards
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {bPrior : Option ℚ} {B_scen B_round : ℚ} {bounds : List (ℚ × ℚ)}
    (hr1 : 1 ≤ r_hi) (hr2 : r_hi ≤ n - 2) (hB : B_scen ≤ B_round)
    (hcov : checkWCoverQuartic n bounds = true)
    (hsh : ∃ shards : List N3DeepHkz3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true) :
    ∃ rd : N3DeepHkz3ShardedRound, rd.B_round = B_round ∧
      N3DeepHkz3ShardedRoundValid n cap pddCtx bPrior rd := by
  rcases hsh with ⟨shards, hb, hok⟩
  refine ⟨⟨r_hi, B_scen, B_round, shards⟩, rfl, hr1, hr2, hB, ?_, hok⟩
  simpa [N3DeepHkz3ShardedRound.allRegions, hb] using hcov

end StreamingSoundnessN3DeepHkz3

/-! ## §3  Fast `decide +kernel` Round-Trip, Tag-4 Improvement, & Pure-Iso `Vor2D` Unit Tests -/

section SmokeTestsCodecN3DeepHkz3

/-- Unit test 1: Exact round-trip decode + `check` + `checkFjBound` for tag `4` (`.anisoN3DeepHkz3`),
AND strict improvement over identical wire payload tagged `3` (`QCert3Deep`) at `j = 4`,
`Fj = 6 / 25000`, `prevFs = [1 / 5000, 1 / 4000, 1 / 3500]`! -/
theorem smoke_qcert3DeepHkz3_tag4_roundtrip_and_strict_win :
    let payload :=
      "4 3 1/1T 1/2L@ D 0 D 0 0 2 1 1/2 2 0 1 1/4 2 0 D 0 D 0 0 1 1/2 2 0 1 1/4 2 0 D 0 D 0 0 0 0 1 1 1 1/4 2 1 1/: 1/38 1/b 1 1 1/4 2 1 1/: 1/38 1/b "
    let bsTag3 := ("3 " ++ payload).toUTF8
    let bsTag4 := ("4 " ++ payload).toUTF8
    let prevFs : List ℚ := [1 / 5000, 1 / 4000, 1 / 3500]
    let Fj : ℚ := 6 / 25000
    let isoRow : RppN3DeepColoopRow :=
      ⟨[⟨1 / 2, 2, 0⟩], [⟨1 / 4, 2, 0⟩], 20, [], 20, [], false⟩
    let c1 : RppN2CellQ := ⟨1 / 4, 2, 1, 1 / 10, 1 / 200, 1 / 50⟩
    let expectedTag4 : QuarticRppN3DeepHkz3Entry :=
      .anisoN3DeepHkz3 4 3 (1 / 100) (1 / 10000) 20 [] 20 [] false
        [isoRow, isoRow] none none (some ([.aniso1 c1], [.aniso1 c1]))
    (match readRppN3DeepHkz3Entry bsTag4 0 with
      | none => false
      | some (e, pos) =>
        decide (pos = bsTag4.size ∧ e = expectedTag4) &&
        e.check 19 (7 / 4) 2 [] &&
        e.checkFjBound Fj prevFs) = true ∧
    (match readRppN3DeepHkz3Entry bsTag3 0 with
      | none => false
      | some (e, pos) =>
        decide (pos = bsTag3.size) &&
        e.check 19 (7 / 4) 2 [] &&
        !(e.checkFjBound Fj prevFs)) = true := by
  decide +kernel

/-- Unit test 2: Exact wire decode of a purely-isotropic tag `4` (`.anisoN3DeepHkz3`) entry,
confirming `isPureIso 19 = true`, `.hkz3` returns `false` while `.vor2D` (`vor2dCert16N3`)
returns `true` on `checkQuarticStageStepN3DeepHkz3` AND `checkQuarticLevelAdvanceN3DeepHkz3`,
plus streaming empty-shard verification! -/
theorem smoke_qcert3DeepHkz3_pure_iso_vor2d_decode_and_win :
    let bsIso := "4 2 0 1/38 0 D 0 D 0 0 0 0 0 0 ".toUTF8
    let rowCurr : CellRowHkz3 :=
      ⟨16, 2, 1, 1 / 1000000000000, [1 / 20000, 1 / 10000], [5000, 10000], [5000, 24000000], 1, ⟨1, 1, 0⟩⟩
    let rowNext : CellRowHkz3 :=
      ⟨16, 2, 1, 1 / 1000000000000, [1 / 20000, 1 / 10000], [5000, 10000], [5000, 24800000], 1, ⟨1, 1, 0⟩⟩
    let step : QuarticStageStepN3 := ⟨⟨1, rowNext⟩, []⟩
    let adv : QuarticLevelAdvanceN3 := ⟨1, 0, []⟩
    (match readRppN3DeepHkz3Entry bsIso 0 with
      | none => false
      | some (e, pos) =>
        decide (pos = bsIso.size) &&
        e.isPureIso 19 &&
        e.check 19 (3 / 2) 2 [] &&
        !(checkQuarticStageStepN3DeepHkz3 .hkz3 19 16 2 1 0 (1 / 1000000000000) (3 / 2) 2 1 1 none [] none
          [e] ⟨1, rowCurr⟩ step) &&
        checkQuarticStageStepN3DeepHkz3 .vor2D 19 16 2 1 0 (1 / 1000000000000) (3 / 2) 2 1 1 none [] none
          [e] ⟨1, rowCurr⟩ step &&
        checkQuarticLevelAdvanceN3DeepHkz3 .vor2D 19 16 2 1 0 5000 (3 / 2) 2 (1 / 10000) 1 1
          [1 / 20000, 1 / 10000] none [] none [e] adv) = true ∧
    checkDecodedN3DeepHkz3Shards 19 6 (fun _ _ => 0) none 700 700 none [] "0 " = true := by
  decide +kernel

end SmokeTestsCodecN3DeepHkz3

end LonelyRunner.QuarticCertCodecN3DeepHkz3Lift
