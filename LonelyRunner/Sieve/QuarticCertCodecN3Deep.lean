import LonelyRunner.Sieve.QuarticN3DeepKernel
import LonelyRunner.Sieve.QuarticCertCodecN3
import LonelyRunner.Sieve.QuarticCertCodec

/-! # Compact Wave N3-W2 Wire-Format Certificate Codec (`QuarticCertCodecN3Deep`, `QCert3Deep`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `partial`, zero
`native_decide`) streaming decoder and soundness lemmas for `QCert3Deep` compact Wave N3-W2
certificate blobs embedded via `include_str`, bridging directly into `LonelyRunner.QuarticN3DeepKernel`.

## Exact `QCert3Deep` Wire-Format Specification (7-bit printable ASCII, valid UTF-8)

100% backward-compatible superset of `QCert3` (`QuarticCertCodecN3.lean`): EVERY valid `QCert3`
blob is ALSO a valid `QCert3Deep` blob byte-for-byte!

### 1. Primitive Tokens & Shared Tables (identical to `QCert1` / `QCert3`)
- **`Nat`, `Rat`, `Bool`, `Option`, `List`, `Array`, `QuarticPoolMode`:** identical to `QuarticCertCodec`.
- **`ShardTablesN3` (6 arrays), `QuarticStage2WitnessFused` (tags `0..8`), `BranchAClosure` (tags `0..2`),
  `RppN3WfCell` (tags `0..6`), `QuarticCellChainN3Cert`, `QuarticLadderRoundN3`, `QuarticStageStepN3`,
  `QuarticLevelAdvanceN3`:** identical to `QuarticCertCodecN3`.

### 2. Top-Level Blob & Hierarchy
- **Blob:** `count : Nat`, followed by `count` `N3DeepShard` records (exact EOF: `pos == bs.size`).
- **`N3DeepShard`:** `tbl : ShardTablesN3`, `regions : List WRegionN3Deep`.
- **`WRegionN3Deep`:** `lo : ℚ`, `hi : ℚ`, `layers : List WTailLayerN3Deep`.
- **`WTailLayerN3Deep`:** `s_cut : ℕ`, `w_cut : ℚ`, `closeTailLe : Bool`, `chains : List WIntervalChainN3Deep`.
- **`WIntervalChainN3Deep`:** `lo : ℚ`, `hi : ℚ`, `hwTable : List QuarticHWEntryIgnition`,
  `rppTable : List QuarticRppN3DeepEntry`, `cells : List QuarticCellChainN3Cert`,
  `overflowCell : QuarticCellChainN3Cert`.

### 3. Exact Extended Tag Table (all `QCert3` tags `0..2` preserved verbatim)

| Type | Tag | Constructor & Exact Field Order |
|------|-----|----------------------------------|
| `QuarticRppN3DeepEntry` | `0` | `.n3 (.ign e)` (`QuarticRppEntryIgnition`, identical to `QCert3` tag `0`) |
| `QuarticRppN3DeepEntry` | `1` | `.n3 (.n2 e)` (`QuarticRppN2Entry`, identical to `QCert3` tag `1`) |
| `QuarticRppN3DeepEntry` | `2` | `.n3 (.anisoN3 ...)` (identical to `QCert3` tag `2`) |
| `QuarticRppN3DeepEntry` | `3` | `.anisoN3Deep j sMax rRad rT3wSq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row` |
| `RppN3Rank2CellDeep` | `0` | `.base c` (`RppN2CellQ = wLo wHi lam alphaSq r1 r2`) |
| `RppN3Rank2CellDeep` | `1` | `.sharp c m1Drop useMaxCard` (`RppN2CellQ`, `ℚ`, `Bool`) |
| `RppN3Rank3CellDeep` | `0` | `.base c` (`RppN2CellQ`) |
| `RppN3Rank3CellDeep` | `1` | `.sharp c m1Drop useMaxCard` (`RppN2CellQ`, `ℚ`, `Bool`) |
| `RppN3Sjm3WfCell` | `0` | `.iso wLo wHi lam` (`ℚ ℚ ℚ`) |
| `RppN3Sjm3WfCell` | `1` | `.aniso3Sjm3 c` (`RppN2CellQ`) |

Additional record field orders for `QuarticRppN3DeepEntry.anisoN3Deep` (tag `3`):
- `RppN3Rank2EntryDeep`: `kG cellsA cellsB` (`ℕ`, `List RppN3Rank2CellDeep`, `List RppN3Rank2CellDeep`)
- `RppN3Rank3EntryDeep`: `kH cellsA cellsB` (`ℕ`, `List RppN3Rank3CellDeep`, `List RppN3Rank3CellDeep`)
- `coloopRows` item: `coloopRow` (`List ColoopWfCell × List ColoopWfCell`), `s2Skip : ℕ`,
  `s2Rank2 : List RppN3Rank2EntryDeep`, `s3Skip : ℕ`, `s3Rank3 : List RppN3Rank3EntryDeep`, `rank3First : Bool`
- `sjm3Row` (`Option`): `cellsA : List RppN3Sjm3WfCell`, `cellsB : List RppN3Sjm3WfCell`,
  `s2Skip : ℕ`, `s2Rank2 : List RppN3Rank2EntryDeep`, `s3Skip : ℕ`, `s3Rank3 : List RppN3Rank3EntryDeep`,
  `rank3First : Bool`
- `sjm2Row` (`Option`): `wfPair : List RppN3WfCell × List RppN3WfCell`, `s2Skip : ℕ`,
  `s2Rank2 : List RppN3Rank2EntryDeep`
- `sjm1Row` (`Option`): `wfPair : List RppN3WfCell × List RppN3WfCell`
-/

namespace LonelyRunner.QuarticCertCodecN3Deep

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
open LonelyRunner.QuarticCertCodec LonelyRunner.QuarticCertCodecN3

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Wave N3-W2 Decoders (`QCert3Deep`) -/

section N3DeepDecoders

def readRppN3Rank2CellDeep (bs : ByteArray) (pos : Nat) : Option (RppN3Rank2CellDeep × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.base c, pos)
  | 1 =>
    let (c, pos) ← readRppN2CellQ bs pos
    let (m1Drop, pos) ← readRat bs pos
    let (useMaxCard, pos) ← readBool bs pos
    pure (.sharp c m1Drop useMaxCard, pos)
  | _ => none

def readRppN3Rank2EntryDeep (bs : ByteArray) (pos : Nat) : Option (RppN3Rank2EntryDeep × Nat) := do
  let (kG, pos) ← readNat bs pos
  let (cellsA, pos) ← readList readRppN3Rank2CellDeep bs pos
  let (cellsB, pos) ← readList readRppN3Rank2CellDeep bs pos
  pure (⟨kG, cellsA, cellsB⟩, pos)

def readRppN3Rank3CellDeep (bs : ByteArray) (pos : Nat) : Option (RppN3Rank3CellDeep × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.base c, pos)
  | 1 =>
    let (c, pos) ← readRppN2CellQ bs pos
    let (m1Drop, pos) ← readRat bs pos
    let (useMaxCard, pos) ← readBool bs pos
    pure (.sharp c m1Drop useMaxCard, pos)
  | _ => none

def readRppN3Rank3EntryDeep (bs : ByteArray) (pos : Nat) : Option (RppN3Rank3EntryDeep × Nat) := do
  let (kH, pos) ← readNat bs pos
  let (cellsA, pos) ← readList readRppN3Rank3CellDeep bs pos
  let (cellsB, pos) ← readList readRppN3Rank3CellDeep bs pos
  pure (⟨kH, cellsA, cellsB⟩, pos)

def readRppN3Sjm3WfCell (bs : ByteArray) (pos : Nat) : Option (RppN3Sjm3WfCell × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (wLo, pos) ← readRat bs pos
    let (wHi, pos) ← readRat bs pos
    let (lam, pos) ← readRat bs pos
    pure (.iso wLo wHi lam, pos)
  | 1 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.aniso3Sjm3 c, pos)
  | _ => none

def readRppN3Sjm3WfPair (bs : ByteArray) (pos : Nat) :
    Option ((List RppN3Sjm3WfCell × List RppN3Sjm3WfCell) × Nat) :=
  readPair (readList readRppN3Sjm3WfCell) (readList readRppN3Sjm3WfCell) bs pos

def readRppN3DeepEntry (bs : ByteArray) (pos : Nat) : Option (QuarticRppN3DeepEntry × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (e, pos) ← readRppEntryIgnition bs pos
    pure (.n3 (.ign e), pos)
  | 1 =>
    let (e, pos) ← readRppN2Entry bs pos
    pure (.n3 (.n2 e), pos)
  | 2 =>
    let (j, pos) ← readNat bs pos
    let (sMax, pos) ← readNat bs pos
    let (rRad, pos) ← readRat bs pos
    let (rT3wSq, pos) ← readRat bs pos
    let (s0Skip, pos) ← readNat bs pos
    let (s0Rank2, pos) ← readList readRppN2Rank2Entry bs pos
    let (coloopRows, pos) ← readList (fun bs p => do
      let (cr, p) ← readColoopRow bs p
      let (sk, p) ← readNat bs p
      let (r2, p) ← readList readRppN2Rank2Entry bs p
      pure ((cr, sk, r2), p)) bs pos
    let (sjm2Row, pos) ← readOption (fun bs p => do
      let (wp, p) ← readRppN3WfPair bs p
      let (sk, p) ← readNat bs p
      let (r2, p) ← readList readRppN2Rank2Entry bs p
      pure ((wp, sk, r2), p)) bs pos
    let (sjm1Row, pos) ← readOption readRppN3WfPair bs pos
    pure (.n3 (.anisoN3 j sMax rRad rT3wSq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row), pos)
  | 3 =>
    let (j, pos) ← readNat bs pos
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
    pure (.anisoN3Deep j sMax rRad rT3wSq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First
      coloopRows sjm3Row sjm2Row sjm1Row, pos)
  | _ => none

def readIntervalChainN3Deep (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WIntervalChainN3Deep × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (hwTable, pos) ← readList (readHWEntry tbl.toBase) bs pos
  let (rppTable, pos) ← readList readRppN3DeepEntry bs pos
  let (cells, pos) ← readList (readCellChainN3 tbl) bs pos
  let (overflowCell, pos) ← readCellChainN3 tbl bs pos
  pure (⟨lo, hi, hwTable, rppTable, cells, overflowCell⟩, pos)

def readTailLayerN3Deep (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WTailLayerN3Deep × Nat) := do
  let (s_cut, pos) ← readNat bs pos
  let (w_cut, pos) ← readRat bs pos
  let (closeTailLe, pos) ← readBool bs pos
  let (chains, pos) ← readList (readIntervalChainN3Deep tbl) bs pos
  pure (⟨s_cut, w_cut, closeTailLe, chains⟩, pos)

def readRegionN3Deep (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WRegionN3Deep × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (layers, pos) ← readList (readTailLayerN3Deep tbl) bs pos
  pure (⟨lo, hi, layers⟩, pos)

def decodeN3DeepShardAt (bs : ByteArray) (pos : Nat) : Option (N3DeepShard × Nat) := do
  let (tbl, pos) ← readShardTablesN3 bs pos
  let (regions, pos) ← readList (readRegionN3Deep tbl) bs pos
  pure (⟨regions⟩, pos)

end N3DeepDecoders

/-! ## §2  Streaming Wave N3-W2 Checker & Pure-Kernel Soundness Theorems -/

section StreamingSoundnessN3Deep

def checkDecodedN3DeepShardsLoop (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bs : ByteArray) : ℕ → Nat → List (ℚ × ℚ) → Bool
  | 0, pos, remBounds => decide (pos = bs.size) && remBounds.isEmpty
  | count + 1, pos, remBounds =>
    match decodeN3DeepShardAt bs pos with
    | none => false
    | some (sh, pos') =>
      let regBounds := sh.regions.map (fun reg => (reg.lo, reg.hi))
      let m := regBounds.length
      decide (remBounds.take m = regBounds) &&
      sh.check n r_hi cap bPrior B_scen B_round pddCtx &&
      checkDecodedN3DeepShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos'
        (remBounds.drop m)

def checkDecodedN3DeepShards (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (expectedBounds : List (ℚ × ℚ)) (blob : String) : Bool :=
  let bs := blob.toUTF8
  match readNat bs 0 with
  | none => false
  | some (count, pos0) =>
    checkDecodedN3DeepShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos0 expectedBounds

private theorem checkDecodedN3DeepShardsLoop_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {bs : ByteArray} :
    ∀ {count : ℕ} {pos : Nat} {remBounds : List (ℚ × ℚ)},
      checkDecodedN3DeepShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos remBounds = true →
      ∃ shards : List N3DeepShard,
        (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = remBounds ∧
        ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true
  | 0, pos, remBounds, h => by
    unfold checkDecodedN3DeepShardsLoop at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨[], ?_, fun _ hmem => by cases hmem⟩
    simp [h.2]
  | count + 1, pos, remBounds, h => by
    unfold checkDecodedN3DeepShardsLoop at h
    cases hd : decodeN3DeepShardAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨sh, pos'⟩
      rw [hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨htake, hchk⟩, hrest⟩
      rcases checkDecodedN3DeepShardsLoop_sound hrest with ⟨rest, hrestB, hrestOk⟩
      refine ⟨sh :: rest, ?_, fun s hs => ?_⟩
      · simp only [List.flatMap_cons, List.map_append, hrestB]
        have htd := List.take_append_drop (sh.regions.map fun reg => (reg.lo, reg.hi)).length remBounds
        rw [htake] at htd
        exact htd
      · rcases List.mem_cons.mp hs with rfl | hmem
        · exact hchk
        · exact hrestOk s hmem

/-- **Pure-Kernel Soundness of `QCert3Deep` Streaming Verification (`checkDecodedN3DeepShards_sound`):** -/
theorem checkDecodedN3DeepShards_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {expectedBounds : List (ℚ × ℚ)} {blob : String}
    (h : checkDecodedN3DeepShards n r_hi cap bPrior B_scen B_round pddCtx expectedBounds blob = true) :
    ∃ shards : List N3DeepShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = expectedBounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true := by
  unfold checkDecodedN3DeepShards at h
  dsimp only at h
  cases hr : readNat blob.toUTF8 0 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨count, pos0⟩
    rw [hr] at h
    exact checkDecodedN3DeepShardsLoop_sound h

theorem exists_n3DeepShards_append {P : N3DeepShard → Prop} {b1 b2 : List (ℚ × ℚ)}
    (h1 : ∃ s1 : List N3DeepShard,
      (s1.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ∧ ∀ sh ∈ s1, P sh)
    (h2 : ∃ s2 : List N3DeepShard,
      (s2.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b2 ∧ ∀ sh ∈ s2, P sh) :
    ∃ s : List N3DeepShard,
      (s.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ++ b2 ∧ ∀ sh ∈ s, P sh := by
  rcases h1 with ⟨s1, hb1, hp1⟩
  rcases h2 with ⟨s2, hb2, hp2⟩
  refine ⟨s1 ++ s2, ?_, fun sh hsh => (List.mem_append.mp hsh).elim (hp1 sh) (hp2 sh)⟩
  simp [List.flatMap_append, List.map_append, hb1, hb2]

theorem exists_n3DeepShardedRound_of_shards
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {bPrior : Option ℚ} {B_scen B_round : ℚ} {bounds : List (ℚ × ℚ)}
    (hr1 : 1 ≤ r_hi) (hr2 : r_hi ≤ n - 2) (hB : B_scen ≤ B_round)
    (hcov : checkWCoverQuartic n bounds = true)
    (hsh : ∃ shards : List N3DeepShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true) :
    ∃ rd : N3DeepShardedRound, rd.B_round = B_round ∧
      N3DeepShardedRoundValid n cap pddCtx bPrior rd := by
  rcases hsh with ⟨shards, hb, hok⟩
  refine ⟨⟨r_hi, B_scen, B_round, shards⟩, rfl, hr1, hr2, hB, ?_, hok⟩
  simpa [N3DeepShardedRound.allRegions, hb] using hcov

end StreamingSoundnessN3Deep

/-! ## §3  Fast `decide +kernel` Round-Trip & Checker Unit Tests -/

section SmokeTestsCodecN3Deep

/-- Unit test 1: Decode ALL new `QCert3Deep` tags (`RppN3Rank2CellDeep`, `RppN3Rank3CellDeep`,
`RppN3Sjm3WfCell`) and verify exact round-trip values (`10 = ':'`, `50 = 'b'`, `100 = "1T"`). -/
theorem smoke_qcert3Deep_decode_new_tags :
    let bsR2Base := "0 1/2 2 0 1/4 1/1T 1/b ".toUTF8
    let bsR2Sharp := "1 1/2 2 1 1/4 1/1T 1/b 1/2 1 ".toUTF8
    let bsR3Base := "0 1/2 3 0 1/4 1/1T 1/b ".toUTF8
    let bsR3Sharp := "1 1/2 3 1 1/4 1/1T 1/b 3/4 1 ".toUTF8
    let bsSjm3Iso := "0 1/2 4 1/2 ".toUTF8
    let bsSjm3Aniso := "1 1/2 4 1 1/4 1/1T 1/b ".toUTF8
    (readRppN3Rank2CellDeep bsR2Base 0).map Prod.fst =
      some (.base ⟨1 / 2, 2, 0, 1 / 4, 1 / 100, 1 / 50⟩) ∧
    (readRppN3Rank2CellDeep bsR2Sharp 0).map Prod.fst =
      some (.sharp ⟨1 / 2, 2, 1, 1 / 4, 1 / 100, 1 / 50⟩ (1 / 2) true) ∧
    (readRppN3Rank3CellDeep bsR3Base 0).map Prod.fst =
      some (.base ⟨1 / 2, 3, 0, 1 / 4, 1 / 100, 1 / 50⟩) ∧
    (readRppN3Rank3CellDeep bsR3Sharp 0).map Prod.fst =
      some (.sharp ⟨1 / 2, 3, 1, 1 / 4, 1 / 100, 1 / 50⟩ (3 / 4) true) ∧
    (readRppN3Sjm3WfCell bsSjm3Iso 0).map Prod.fst = some (.iso (1 / 2) 4 (1 / 2)) ∧
    (readRppN3Sjm3WfCell bsSjm3Aniso 0).map Prod.fst =
      some (.aniso3Sjm3 ⟨1 / 2, 4, 1, 1 / 4, 1 / 100, 1 / 50⟩) := by
  decide +kernel

/-- Unit test 2: End-to-end decode + `check` + `checkFjBound` for a concrete `QuarticRppN3DeepEntry`
tag `3` (`.anisoN3Deep`) exercising `sjm3Row` (`.aniso3Sjm3`), plus empty-shard streaming check!
Base-64 digits: `10 = ':'`, `15 = '?'`, `20 = 'D'`, `50 = 'b'`, `100 = "1T"`, `200 = "38"`. -/
theorem smoke_qcert3Deep_decode_and_check_entry :
    let bsEntry :=
      "3 4 1 1/38 1/1T D 0 D 0 0 0 1 1 1 1/2 2 1 1/4 1/38 1/1T 1 1 1/2 2 1 1/4 1/38 1/1T D 0 D 0 0 0 0 ".toUTF8
    (match readRppN3DeepEntry bsEntry 0 with
      | none => false
      | some (e, pos) =>
        decide (pos = bsEntry.size) &&
        e.check 19 (3 / 2) 2 [] &&
        e.checkFjBound (1 / 10000) [1 / 100000, 2 / 100000, 3 / 100000]) = true ∧
    checkDecodedN3DeepShards 19 6 (fun _ _ => 0) none 700 700 none [] "0 " = true := by
  decide +kernel

end SmokeTestsCodecN3Deep

end LonelyRunner.QuarticCertCodecN3Deep
