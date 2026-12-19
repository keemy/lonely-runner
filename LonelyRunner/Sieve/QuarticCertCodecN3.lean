import LonelyRunner.Sieve.QuarticN3Kernel
import LonelyRunner.Sieve.QuarticCertCodec

/-! # Compact Wave N3 Wire-Format Certificate Codec (`QuarticCertCodecN3`, `QCert3`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `partial`, zero
`native_decide`) streaming decoder and soundness lemmas for `QCert3` compact Wave N3 certificate
blobs embedded via `include_str`, bridging directly into `LonelyRunner.QuarticN3Kernel`.

## Exact `QCert3` Wire-Format Specification (7-bit printable ASCII, valid UTF-8)

### 1. Primitive Tokens (identical to `QCert1` in `QuarticCertCodec.lean`)
- **`Nat`:** MSB-first base-64 digits `0..63` encoded as ASCII bytes `48..111` (`'0'..'o'`,
  value `b - 48`), terminated by `' '` (ASCII `32`). Zero is `"0 "`.
- **`Rat` (`ℚ`):** optional `'-'` (ASCII `45`), base-64 `numNat`, optional `'/'` (ASCII `47`)
  followed by base-64 `denNat` (`> 0`, omitted when `den = 1`), terminated by `' '` (ASCII `32`).
- **`Bool`:** `Nat` `0` = `false`, `1` = `true`.
- **`Option α`:** `Nat` `0` = `none`, `1` followed by `α` = `some x`.
- **`List α` / `Array α`:** `Nat` length `L`, followed by `L` encoded `α` items.
- **`QuarticPoolMode`:** `Nat` `0` = `.vor2D`, `1` = `.hkz3`.

### 2. Top-Level Blob & Per-Shard Deduplication Tables
- **Blob:** `count : Nat`, followed by `count` `N3Shard` records (exact EOF: `pos == bs.size`).
- **`N3Shard`:** `tbl : ShardTablesN3`, `regions : List WRegionN3`.
- **`ShardTablesN3` (6 arrays, in order):**
  1. `calcPos  : Array QuarticCalcPosCert` (`lamLo lamHi kLam isMonoDec tL tR kB`)
  2. `calcNeg  : Array QuarticCalcNegCert` (`muLo muHi kMu tbL tbR kB tiL tiR kI`)
  3. `lmin     : Array LagrangeMinCert` (`mu tL tR kExp bound`)
  4. `lmout    : Array LagrangeMoutCert` (`mu tL tR kExp bound`)
  5. `splits   : Array Stage2LagrangeSplitCert` (`iMinC iMoutC endC iMinE iMoutE endE`)
  6. `coupled  : Array Stage2LagrangeCoupledCert` (`iMinC iMoutC iMinE iMoutE endCert`)
  where `ExpEndpointCert = kLo kHi bound` (`Nat Nat Rat`) and `RatLogCert = m t r` (`Nat Nat Rat`).

### 3. Region / Layer / Interval / Cell Hierarchy
- **`WRegionN3`:** `lo : ℚ`, `hi : ℚ`, `layers : List WTailLayerN3`.
- **`WTailLayerN3`:** `s_cut : ℕ`, `w_cut : ℚ`, `closeTailLe : Bool`, `chains : List WIntervalChainN3`.
- **`WIntervalChainN3`:** `lo : ℚ`, `hi : ℚ`, `hwTable : List QuarticHWEntryIgnition`,
  `rppTable : List QuarticRppN3Entry`, `cells : List QuarticCellChainN3Cert`,
  `overflowCell : QuarticCellChainN3Cert`.
- **`QuarticCellChainN3Cert`:** `mode r a dCell sMax hwIdx initStage rounds steps`.
- **`QuarticLadderRoundN3`:** `bMid : ℚ`, `steps : List QuarticStageStepN3`.
- **`QuarticStageStepN3`:** `next : QuarticStageRow`, `advances : List QuarticLevelAdvanceN3`.
- **`QuarticLevelAdvanceN3`:** `jIdx : ℕ`, `rppIdx : ℕ`,
  `s2Certs : List (ℕ × QuarticStage2WitnessFused)`.

### 4. Exact Tag Tables

| Type | Tag | Constructor & Exact Field Order |
|------|-----|----------------------------------|
| `QuarticRppN3Entry` | `0` | `.ign (e : QuarticRppEntryIgnition)` |
| `QuarticRppN3Entry` | `1` | `.n2 (e : QuarticRppN2Entry)` (`QCert1` tags `0=ign, 1=aniso, 2=anisoFull`) |
| `QuarticRppN3Entry` | `2` | `.anisoN3 j sMax rRad rT3wSq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row` |
| `RppN3WfCell` | `0` | `.iso wLo wHi lam` (`ℚ ℚ ℚ`) |
| `RppN3WfCell` | `1` | `.aniso1 c` (`RppN2CellQ = wLo wHi lam alphaSq r1 r2`) |
| `RppN3WfCell` | `2` | `.aniso2 c` (`RppN2CellQ`) |
| `RppN3WfCell` | `3` | `.aniso3 c` (`RppN2CellQ`) |
| `RppN3WfCell` | `4` | `.aniso1Coupled c cells` (`RppN2CellQ`, `List CoupledD1CellQ`) |
| `RppN3WfCell` | `5` | `.aniso1CoupledJ2 c A1 B1 cells` (`RppN2CellQ`, `ℚ`, `ℚ`, `List CoupledJ2CellQ`) |
| `RppN3WfCell` | `6` | `.aniso2CoupledJ3 c cells` (`RppN2CellQ`, `List CoupledJ3D2CellQ`) |
| `QuarticStage2WitnessFused` | `0` | `.n2 w` (`QCert1` `QuarticStage2WitnessN2` tags `0..4`) |
| `QuarticStage2WitnessFused` | `1` | `.t3wBoostUncond cuts` (`List ℚ`) |
| `QuarticStage2WitnessFused` | `2` | `.t3wBoostSharp cutsA cutsB` (`List ℚ`, `List ℚ`) |
| `QuarticStage2WitnessFused` | `3` | `.rhoT3wBoostSharpDmax mTh cutsA cutsB` (`ℕ`, `List ℚ`, `List ℚ`) |
| `QuarticStage2WitnessFused` | `4` | `.rhoT3wBoostSharpPdd mTh cutsA cutsB row` (`ℕ`, `List ℚ`, `List ℚ`, `Stage2RhoT3wPddRow`) |
| `QuarticStage2WitnessFused` | `5` | `.branchCoupledDmax mTh row` (`ℕ`, `Stage2BranchCoupledRow`) |
| `QuarticStage2WitnessFused` | `6` | `.branchCoupledPdd mTh row` (`ℕ`, `Stage2BranchCoupledPddRow`) |
| `QuarticStage2WitnessFused` | `7` | `.tailLeLagrangeCoupledDmax mTh row` (`ℕ`, `Stage2LagrangeTailLeDmaxRow`) |
| `QuarticStage2WitnessFused` | `8` | `.tailLeLagrangeCoupledPdd mTh row` (`ℕ`, `Stage2LagrangeTailLePddRow`) |
| `BranchAClosure` | `0` | `.rhoLtHalf` |
| `BranchAClosure` | `1` | `.boostSharp cutsA` (`List ℚ`) |
| `BranchAClosure` | `2` | `.lagMemC lagBound coupledIdx lamHi uCert` (`ℚ`, `ℕ`, `ℚ`, `RatLogCert`) |

Additional record field orders:
- `CoupledD1CellQ`: `qLo qHi sPrevLb` (`ℚ ℚ ℚ`)
- `CoupledJ2CellQ`: `pLo pHi mHi uHi` (`ℚ ℚ ℚ ℚ`)
- `CoupledJ3D2CellQ`: `pLo pHi t0Lb` (`ℚ ℚ ℚ`)
- `Stage2BranchCoupledRow`: `branchA xCut cutsB lagNotC`
  where `lagNotC : Option (ℚ × ℕ × ℚ × RatLogCert)` (`lagBound`, `coupledIdx`, `lamHi`, `uCert`).
- `Stage2BranchCoupledPddRow`: `Gp m_c k_c c_c d_c core` (`ℕ ℕ ℕ ℕ ℕ Stage2BranchCoupledRow`).
-/

namespace LonelyRunner.QuarticCertCodecN3

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.Hkz3VoronoiN3 LonelyRunner.Rank3FlatShiftN3
open LonelyRunner.QuarticBoostN2Fusion LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticCertCodec

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Wave N3 Per-Shard Lookup Tables & Leaf Decoders -/

section N3Decoders

structure ShardTablesN3 where
  calcPos : Array QuarticCalcPosCert
  calcNeg : Array QuarticCalcNegCert
  lmin : Array LagrangeMinCert
  lmout : Array LagrangeMoutCert
  splits : Array Stage2LagrangeSplitCert
  coupled : Array Stage2LagrangeCoupledCert

@[inline] def ShardTablesN3.toBase (tbl : ShardTablesN3) : ShardTables :=
  ⟨tbl.calcPos, tbl.calcNeg, tbl.lmin, tbl.lmout, tbl.splits⟩

def readLagrangeCoupledEntry (lmin : Array LagrangeMinCert) (lmout : Array LagrangeMoutCert)
    (bs : ByteArray) (pos : Nat) : Option (Stage2LagrangeCoupledCert × Nat) := do
  let (iMinC, pos) ← readNat bs pos
  let (iMoutC, pos) ← readNat bs pos
  let (iMinE, pos) ← readNat bs pos
  let (iMoutE, pos) ← readNat bs pos
  let (endCert, pos) ← readExpEndpoint bs pos
  let minC ← lmin[iMinC]?
  let moutC ← lmout[iMoutC]?
  let minE ← lmin[iMinE]?
  let moutE ← lmout[iMoutE]?
  pure (⟨minC, moutC, minE, moutE, endCert⟩, pos)

def readShardTablesN3 (bs : ByteArray) (pos : Nat) : Option (ShardTablesN3 × Nat) := do
  let (calcPos, pos) ← readArray readCalcPos bs pos
  let (calcNeg, pos) ← readArray readCalcNeg bs pos
  let (lmin, pos) ← readArray readLagrangeMin bs pos
  let (lmout, pos) ← readArray readLagrangeMout bs pos
  let (splits, pos) ← readArray (readSplitEntry lmin lmout) bs pos
  let (coupled, pos) ← readArray (readLagrangeCoupledEntry lmin lmout) bs pos
  pure (⟨calcPos, calcNeg, lmin, lmout, splits, coupled⟩, pos)

def readCoupledD1CellQ (bs : ByteArray) (pos : Nat) : Option (CoupledD1CellQ × Nat) := do
  let (qLo, pos) ← readRat bs pos
  let (qHi, pos) ← readRat bs pos
  let (sPrevLb, pos) ← readRat bs pos
  pure (⟨qLo, qHi, sPrevLb⟩, pos)

def readCoupledJ2CellQ (bs : ByteArray) (pos : Nat) : Option (CoupledJ2CellQ × Nat) := do
  let (pLo, pos) ← readRat bs pos
  let (pHi, pos) ← readRat bs pos
  let (mHi, pos) ← readRat bs pos
  let (uHi, pos) ← readRat bs pos
  pure (⟨pLo, pHi, mHi, uHi⟩, pos)

def readCoupledJ3D2CellQ (bs : ByteArray) (pos : Nat) : Option (CoupledJ3D2CellQ × Nat) := do
  let (pLo, pos) ← readRat bs pos
  let (pHi, pos) ← readRat bs pos
  let (t0Lb, pos) ← readRat bs pos
  pure (⟨pLo, pHi, t0Lb⟩, pos)

def readRppN3WfCell (bs : ByteArray) (pos : Nat) : Option (RppN3WfCell × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (wLo, pos) ← readRat bs pos
    let (wHi, pos) ← readRat bs pos
    let (lam, pos) ← readRat bs pos
    pure (.iso wLo wHi lam, pos)
  | 1 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.aniso1 c, pos)
  | 2 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.aniso2 c, pos)
  | 3 =>
    let (c, pos) ← readRppN2CellQ bs pos
    pure (.aniso3 c, pos)
  | 4 =>
    let (c, pos) ← readRppN2CellQ bs pos
    let (cells, pos) ← readList readCoupledD1CellQ bs pos
    pure (.aniso1Coupled c cells, pos)
  | 5 =>
    let (c, pos) ← readRppN2CellQ bs pos
    let (A1, pos) ← readRat bs pos
    let (B1, pos) ← readRat bs pos
    let (cells, pos) ← readList readCoupledJ2CellQ bs pos
    pure (.aniso1CoupledJ2 c A1 B1 cells, pos)
  | 6 =>
    let (c, pos) ← readRppN2CellQ bs pos
    let (cells, pos) ← readList readCoupledJ3D2CellQ bs pos
    pure (.aniso2CoupledJ3 c cells, pos)
  | _ => none

def readRppN3WfPair (bs : ByteArray) (pos : Nat) :
    Option ((List RppN3WfCell × List RppN3WfCell) × Nat) :=
  readPair (readList readRppN3WfCell) (readList readRppN3WfCell) bs pos

def readRppN3Entry (bs : ByteArray) (pos : Nat) : Option (QuarticRppN3Entry × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (e, pos) ← readRppEntryIgnition bs pos
    pure (.ign e, pos)
  | 1 =>
    let (e, pos) ← readRppN2Entry bs pos
    pure (.n2 e, pos)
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
    pure (.anisoN3 j sMax rRad rT3wSq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row, pos)
  | _ => none

def readBranchAClosure (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (BranchAClosure × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 => pure (.rhoLtHalf, pos)
  | 1 =>
    let (cutsA, pos) ← readList readRat bs pos
    pure (.boostSharp cutsA, pos)
  | 2 =>
    let (lagBound, pos) ← readRat bs pos
    let (cIdx, pos) ← readNat bs pos
    let (lamHi, pos) ← readRat bs pos
    let (uCert, pos) ← readRatLogCert bs pos
    let cert ← tbl.coupled[cIdx]?
    pure (.lagMemC lagBound cert lamHi uCert, pos)
  | _ => none

def readLagNotCQuad (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option ((ℚ × Stage2LagrangeCoupledCert × ℚ × RatLogCert) × Nat) := do
  let (lagBound, pos) ← readRat bs pos
  let (cIdx, pos) ← readNat bs pos
  let (lamHi, pos) ← readRat bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  let cert ← tbl.coupled[cIdx]?
  pure ((lagBound, cert, lamHi, uCert), pos)

def readBranchCoupledRow (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (Stage2BranchCoupledRow × Nat) := do
  let (branchA, pos) ← readBranchAClosure tbl bs pos
  let (xCut, pos) ← readRat bs pos
  let (cutsB, pos) ← readList readRat bs pos
  let (lagNotC, pos) ← readOption (readLagNotCQuad tbl) bs pos
  pure (⟨branchA, xCut, cutsB, lagNotC⟩, pos)

def readBranchCoupledPddRow (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (Stage2BranchCoupledPddRow × Nat) := do
  let (Gp, pos) ← readNat bs pos
  let (m_c, pos) ← readNat bs pos
  let (k_c, pos) ← readNat bs pos
  let (c_c, pos) ← readNat bs pos
  let (d_c, pos) ← readNat bs pos
  let (core, pos) ← readBranchCoupledRow tbl bs pos
  pure (⟨Gp, m_c, k_c, c_c, d_c, core⟩, pos)

def readWitnessFused (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStage2WitnessFused × Nat) := do
  let (tag, pos) ← readNat bs pos
  let base := tbl.toBase
  match tag with
  | 0 =>
    let (w, pos) ← readWitnessN2 base bs pos
    pure (.n2 w, pos)
  | 1 =>
    let (cuts, pos) ← readList readRat bs pos
    pure (.t3wBoostUncond cuts, pos)
  | 2 =>
    let (cutsA, pos) ← readList readRat bs pos
    let (cutsB, pos) ← readList readRat bs pos
    pure (.t3wBoostSharp cutsA cutsB, pos)
  | 3 =>
    let (mTh, pos) ← readNat bs pos
    let (cutsA, pos) ← readList readRat bs pos
    let (cutsB, pos) ← readList readRat bs pos
    pure (.rhoT3wBoostSharpDmax mTh cutsA cutsB, pos)
  | 4 =>
    let (mTh, pos) ← readNat bs pos
    let (cutsA, pos) ← readList readRat bs pos
    let (cutsB, pos) ← readList readRat bs pos
    let (row, pos) ← readRhoT3wPddRow bs pos
    pure (.rhoT3wBoostSharpPdd mTh cutsA cutsB row, pos)
  | 5 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readBranchCoupledRow tbl bs pos
    pure (.branchCoupledDmax mTh row, pos)
  | 6 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readBranchCoupledPddRow tbl bs pos
    pure (.branchCoupledPdd mTh row, pos)
  | 7 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readTailLeDmaxRow base bs pos
    pure (.tailLeLagrangeCoupledDmax mTh row, pos)
  | 8 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readTailLePddRow base bs pos
    pure (.tailLeLagrangeCoupledPdd mTh row, pos)
  | _ => none

def readAdvanceN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLevelAdvanceN3 × Nat) := do
  let (jIdx, pos) ← readNat bs pos
  let (rppIdx, pos) ← readNat bs pos
  let (s2Certs, pos) ← readList (readPair readNat (readWitnessFused tbl)) bs pos
  pure (⟨jIdx, rppIdx, s2Certs⟩, pos)

def readStepN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStageStepN3 × Nat) := do
  let (next, pos) ← readQuarticStageRow bs pos
  let (advances, pos) ← readList (readAdvanceN3 tbl) bs pos
  pure (⟨next, advances⟩, pos)

def readLadderRoundN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLadderRoundN3 × Nat) := do
  let (bMid, pos) ← readRat bs pos
  let (steps, pos) ← readList (readStepN3 tbl) bs pos
  pure (⟨bMid, steps⟩, pos)

def readCellChainN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (QuarticCellChainN3Cert × Nat) := do
  let (mode, pos) ← readPoolMode bs pos
  let (r, pos) ← readNat bs pos
  let (a, pos) ← readNat bs pos
  let (dCell, pos) ← readNat bs pos
  let (sMax, pos) ← readNat bs pos
  let (hwIdx, pos) ← readNat bs pos
  let (initStage, pos) ← readQuarticStageRow bs pos
  let (rounds, pos) ← readList (readLadderRoundN3 tbl) bs pos
  let (steps, pos) ← readList (readStepN3 tbl) bs pos
  pure (⟨mode, r, a, dCell, sMax, hwIdx, initStage, rounds, steps⟩, pos)

def readIntervalChainN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WIntervalChainN3 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (hwTable, pos) ← readList (readHWEntry tbl.toBase) bs pos
  let (rppTable, pos) ← readList readRppN3Entry bs pos
  let (cells, pos) ← readList (readCellChainN3 tbl) bs pos
  let (overflowCell, pos) ← readCellChainN3 tbl bs pos
  pure (⟨lo, hi, hwTable, rppTable, cells, overflowCell⟩, pos)

def readTailLayerN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WTailLayerN3 × Nat) := do
  let (s_cut, pos) ← readNat bs pos
  let (w_cut, pos) ← readRat bs pos
  let (closeTailLe, pos) ← readBool bs pos
  let (chains, pos) ← readList (readIntervalChainN3 tbl) bs pos
  pure (⟨s_cut, w_cut, closeTailLe, chains⟩, pos)

def readRegionN3 (tbl : ShardTablesN3) (bs : ByteArray) (pos : Nat) :
    Option (WRegionN3 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (layers, pos) ← readList (readTailLayerN3 tbl) bs pos
  pure (⟨lo, hi, layers⟩, pos)

def decodeN3ShardAt (bs : ByteArray) (pos : Nat) : Option (N3Shard × Nat) := do
  let (tbl, pos) ← readShardTablesN3 bs pos
  let (regions, pos) ← readList (readRegionN3 tbl) bs pos
  pure (⟨regions⟩, pos)

end N3Decoders

/-! ## §2  Streaming Wave N3 Checker & Pure-Kernel Soundness Theorems -/

section StreamingSoundnessN3

def checkDecodedN3ShardsLoop (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bs : ByteArray) : ℕ → Nat → List (ℚ × ℚ) → Bool
  | 0, pos, remBounds => decide (pos = bs.size) && remBounds.isEmpty
  | count + 1, pos, remBounds =>
    match decodeN3ShardAt bs pos with
    | none => false
    | some (sh, pos') =>
      let regBounds := sh.regions.map (fun reg => (reg.lo, reg.hi))
      let m := regBounds.length
      decide (remBounds.take m = regBounds) &&
      sh.check n r_hi cap bPrior B_scen B_round pddCtx &&
      checkDecodedN3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos'
        (remBounds.drop m)

def checkDecodedN3Shards (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (expectedBounds : List (ℚ × ℚ)) (blob : String) : Bool :=
  let bs := blob.toUTF8
  match readNat bs 0 with
  | none => false
  | some (count, pos0) =>
    checkDecodedN3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos0 expectedBounds

private theorem checkDecodedN3ShardsLoop_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {bs : ByteArray} :
    ∀ {count : ℕ} {pos : Nat} {remBounds : List (ℚ × ℚ)},
      checkDecodedN3ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos remBounds = true →
      ∃ shards : List N3Shard,
        (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = remBounds ∧
        ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true
  | 0, pos, remBounds, h => by
    unfold checkDecodedN3ShardsLoop at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨[], ?_, fun _ hmem => by cases hmem⟩
    simp [h.2]
  | count + 1, pos, remBounds, h => by
    unfold checkDecodedN3ShardsLoop at h
    cases hd : decodeN3ShardAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨sh, pos'⟩
      rw [hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨htake, hchk⟩, hrest⟩
      rcases checkDecodedN3ShardsLoop_sound hrest with ⟨rest, hrestB, hrestOk⟩
      refine ⟨sh :: rest, ?_, fun s hs => ?_⟩
      · simp only [List.flatMap_cons, List.map_append, hrestB]
        have htd := List.take_append_drop (sh.regions.map fun reg => (reg.lo, reg.hi)).length remBounds
        rw [htake] at htd
        exact htd
      · rcases List.mem_cons.mp hs with rfl | hmem
        · exact hchk
        · exact hrestOk s hmem

/-- **Pure-Kernel Soundness of `QCert3` Streaming Verification (`checkDecodedN3Shards_sound`):** -/
theorem checkDecodedN3Shards_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {expectedBounds : List (ℚ × ℚ)} {blob : String}
    (h : checkDecodedN3Shards n r_hi cap bPrior B_scen B_round pddCtx expectedBounds blob = true) :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = expectedBounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true := by
  unfold checkDecodedN3Shards at h
  dsimp only at h
  cases hr : readNat blob.toUTF8 0 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨count, pos0⟩
    rw [hr] at h
    exact checkDecodedN3ShardsLoop_sound h

theorem exists_n3Shards_append {P : N3Shard → Prop} {b1 b2 : List (ℚ × ℚ)}
    (h1 : ∃ s1 : List N3Shard,
      (s1.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ∧ ∀ sh ∈ s1, P sh)
    (h2 : ∃ s2 : List N3Shard,
      (s2.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b2 ∧ ∀ sh ∈ s2, P sh) :
    ∃ s : List N3Shard,
      (s.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ++ b2 ∧ ∀ sh ∈ s, P sh := by
  rcases h1 with ⟨s1, hb1, hp1⟩
  rcases h2 with ⟨s2, hb2, hp2⟩
  refine ⟨s1 ++ s2, ?_, fun sh hsh => (List.mem_append.mp hsh).elim (hp1 sh) (hp2 sh)⟩
  simp [List.flatMap_append, List.map_append, hb1, hb2]

theorem exists_n3ShardedRound_of_shards
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {bPrior : Option ℚ} {B_scen B_round : ℚ} {bounds : List (ℚ × ℚ)}
    (hr1 : 1 ≤ r_hi) (hr2 : r_hi ≤ n - 2) (hB : B_scen ≤ B_round)
    (hcov : checkWCoverQuartic n bounds = true)
    (hsh : ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true) :
    ∃ rd : N3ShardedRound, rd.B_round = B_round ∧
      N3ShardedRoundValid n cap pddCtx bPrior rd := by
  rcases hsh with ⟨shards, hb, hok⟩
  refine ⟨⟨r_hi, B_scen, B_round, shards⟩, rfl, hr1, hr2, hB, ?_, hok⟩
  simpa [N3ShardedRound.allRegions, hb] using hcov

end StreamingSoundnessN3

/-! ## §3  Fast `decide +kernel` Round-Trip / Smoke Tests -/

section SmokeTestsCodecN3

/-- Smoke test 1: Decode an `RppN3WfCell.aniso3` cell and an `RppN3WfCell.aniso1Coupled` cell
(base-64 digits: `10 = ':'`, `50 = 'b'`, `100 = "1T"`). -/
theorem smoke_qcert3_decode_rpp_cells :
    let bs1 := "3 0 4 0 1/4 1/1T 1/b ".toUTF8
    let bs2 := "4 0 4 1 1/4 1/1T 1/b 1 0 1/2 1/: ".toUTF8
    (readRppN3WfCell bs1 0).map Prod.fst = some (.aniso3 ⟨0, 4, 0, 1 / 4, 1 / 100, 1 / 50⟩) ∧
    (readRppN3WfCell bs2 0).map Prod.fst =
      some (.aniso1Coupled ⟨0, 4, 1, 1 / 4, 1 / 100, 1 / 50⟩ [⟨0, 1 / 2, 1 / 10⟩]) := by
  decide +kernel

/-- Smoke test 2: Decode a `QuarticStage2WitnessFused.t3wBoostSharp` and a
`QuarticStage2WitnessFused.branchCoupledDmax` (with `.rhoLtHalf` and `lagNotC = none`,
base-64 `16 = '@'`) plus an empty-region 0-shard `QCert3` blob! -/
theorem smoke_qcert3_decode_witnesses_and_empty_blob :
    let tbl : ShardTablesN3 := ⟨#[], #[], #[], #[], #[], #[]⟩
    let bsSharp := "2 1 1/2 2 1/4 1 ".toUTF8
    let bsBr := "5 @ 0 0 1 1 0 ".toUTF8
    (readWitnessFused tbl bsSharp 0).map Prod.fst = some (.t3wBoostSharp [1 / 2] [1 / 4, 1]) ∧
    (readWitnessFused tbl bsBr 0).map Prod.fst =
      some (.branchCoupledDmax 16 ⟨.rhoLtHalf, 0, [1], none⟩) ∧
    checkDecodedN3Shards 19 5 (fun _ _ => 0) none 700 700 none [] "0 " = true := by
  decide +kernel

end SmokeTestsCodecN3

end LonelyRunner.QuarticCertCodecN3
