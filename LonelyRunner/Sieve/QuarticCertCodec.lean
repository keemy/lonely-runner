import LonelyRunner.Sieve.QuarticStage0Boost

/-! # Compact Wire-Format Certificate Codec (`QuarticCertCodec`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `partial`, zero
`native_decide`) decoder and streaming soundness lemmas for `QCert1` compact certificate blobs
embedded via `include_str`.

Wire format (`QCert1`, 7-bit printable ASCII, valid UTF-8):
- Base-64 digits `0..63`: ASCII bytes `48..111` (`'0'..'o'`, value `b - 48`).
- Delimiters (all `< 48`):
  - `' '` (`32`): token terminator
  - `'-'` (`45`): optional negative numerator prefix in `ℚ`
  - `'/'` (`47`): optional denominator prefix in `ℚ` (omitted when denominator = `1`)
- Per-shard deduplication tables (`calcPos`, `calcNeg`, `lmin`, `lmout`, `splitCert`) are decoded
  once into `Array`s at the start of each shard and referenced by index.
-/

namespace LonelyRunner.QuarticCertCodec

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Fast 100%-Total ByteArray Primitives -/

section Primitives

/-- Fast 2-tier base-64 digit scanner: packs up to 10 digits (60 bits) into `UInt64` before folding
into `Nat` via bitshifts, avoiding per-digit GMP allocations. Terminates by `bs.size - pos`. -/
def readNatDigitsAux (bs : ByteArray) (pos : Nat) (acc : Nat) (chunk : UInt64) (cnt : Nat)
    (hasAny : Bool) : Option (Nat × Nat) :=
  if h : pos < bs.size then
    let b := bs[pos]
    if 48 ≤ b && b ≤ 111 then
      let d : UInt64 := (b - 48).toUInt64
      let chunk' : UInt64 := (chunk <<< 6) ||| d
      let cnt' := cnt + 1
      if cnt' == 10 then
        let acc' := if acc == 0 then chunk'.toNat else (acc <<< 60) + chunk'.toNat
        readNatDigitsAux bs (pos + 1) acc' 0 0 true
      else
        readNatDigitsAux bs (pos + 1) acc chunk' cnt' true
    else if hasAny then
      let res :=
        if cnt == 0 then acc
        else if acc == 0 then chunk.toNat
        else (acc <<< (cnt * 6)) + chunk.toNat
      some (res, pos)
    else
      none
  else if hasAny then
    let res :=
      if cnt == 0 then acc
      else if acc == 0 then chunk.toNat
      else (acc <<< (cnt * 6)) + chunk.toNat
    some (res, pos)
  else
    none
termination_by bs.size - pos

@[inline] def readNat (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  match readNatDigitsAux bs pos 0 0 0 false with
  | none => none
  | some (v, p') =>
    if h : p' < bs.size then
      if bs[p'] == 32 then some (v, p' + 1) else none
    else
      none

@[inline] def readRat (bs : ByteArray) (pos : Nat) : Option (ℚ × Nat) :=
  if h : pos < bs.size then
    let (neg, p0) := if bs[pos] == 45 then (true, pos + 1) else (false, pos)
    match readNatDigitsAux bs p0 0 0 0 false with
    | none => none
    | some (numNat, p1) =>
      let numInt : Int := if neg then -(Int.ofNat numNat) else Int.ofNat numNat
      if h1 : p1 < bs.size then
        let sep := bs[p1]
        if sep == 32 then
          some (Rat.ofInt numInt, p1 + 1)
        else if sep == 47 then
          match readNatDigitsAux bs (p1 + 1) 0 0 0 false with
          | none => none
          | some (denNat, p2) =>
            if denNat == 0 then none
            else if h2 : p2 < bs.size then
              if bs[p2] == 32 then
                some (if denNat == 1 then Rat.ofInt numInt else mkRat numInt denNat, p2 + 1)
              else none
            else none
        else none
      else none
  else none

@[inline] def readBool (bs : ByteArray) (pos : Nat) : Option (Bool × Nat) :=
  match readNat bs pos with
  | some (0, p') => some (false, p')
  | some (1, p') => some (true, p')
  | _ => none

@[inline] def readOption {α : Type} (f : ByteArray → Nat → Option (α × Nat))
    (bs : ByteArray) (pos : Nat) : Option (Option α × Nat) :=
  match readNat bs pos with
  | some (0, p') => some (none, p')
  | some (1, p') =>
    match f bs p' with
    | some (x, p'') => some (some x, p'')
    | none => none
  | _ => none

def readListAux {α : Type} (f : ByteArray → Nat → Option (α × Nat))
    (bs : ByteArray) : Nat → Nat → List α → Option (List α × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | n + 1, pos, acc =>
    match f bs pos with
    | none => none
    | some (x, p') => readListAux f bs n p' (x :: acc)

@[inline] def readList {α : Type} (f : ByteArray → Nat → Option (α × Nat))
    (bs : ByteArray) (pos : Nat) : Option (List α × Nat) :=
  match readNat bs pos with
  | none => none
  | some (len, p') => readListAux f bs len p' []

def readArrayAux {α : Type} (f : ByteArray → Nat → Option (α × Nat))
    (bs : ByteArray) : Nat → Nat → Array α → Option (Array α × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match f bs pos with
    | none => none
    | some (x, p') => readArrayAux f bs n p' (acc.push x)

@[inline] def readArray {α : Type} (f : ByteArray → Nat → Option (α × Nat))
    (bs : ByteArray) (pos : Nat) : Option (Array α × Nat) :=
  match readNat bs pos with
  | none => none
  | some (len, p') => readArrayAux f bs len p' (Array.mkEmpty len)

@[inline] def readPair {α β : Type} (f : ByteArray → Nat → Option (α × Nat))
    (g : ByteArray → Nat → Option (β × Nat))
    (bs : ByteArray) (pos : Nat) : Option ((α × β) × Nat) := do
  let (a, p1) ← f bs pos
  let (b, p2) ← g bs p1
  pure ((a, b), p2)

@[inline] def readNat4 (bs : ByteArray) (pos : Nat) : Option ((ℕ × ℕ × ℕ × ℕ) × Nat) := do
  let (a, p1) ← readNat bs pos
  let (b, p2) ← readNat bs p1
  let (c, p3) ← readNat bs p2
  let (d, p4) ← readNat bs p3
  pure ((a, b, c, d), p4)

end Primitives

/-! ## §2  Shared Per-Shard Lookup Tables & Leaf Decoders -/

section LeafDecoders

structure ShardTables where
  calcPos : Array QuarticCalcPosCert
  calcNeg : Array QuarticCalcNegCert
  lmin : Array LagrangeMinCert
  lmout : Array LagrangeMoutCert
  splits : Array Stage2LagrangeSplitCert

def readCalcPos (bs : ByteArray) (pos : Nat) : Option (QuarticCalcPosCert × Nat) := do
  let (lamLo, pos) ← readRat bs pos
  let (lamHi, pos) ← readRat bs pos
  let (kLam, pos) ← readNat bs pos
  let (isMonoDec, pos) ← readBool bs pos
  let (tL, pos) ← readRat bs pos
  let (tR, pos) ← readRat bs pos
  let (kB, pos) ← readNat bs pos
  pure (⟨lamLo, lamHi, kLam, isMonoDec, tL, tR, kB⟩, pos)

def readCalcNeg (bs : ByteArray) (pos : Nat) : Option (QuarticCalcNegCert × Nat) := do
  let (muLo, pos) ← readRat bs pos
  let (muHi, pos) ← readRat bs pos
  let (kMu, pos) ← readNat bs pos
  let (tbL, pos) ← readRat bs pos
  let (tbR, pos) ← readRat bs pos
  let (kB, pos) ← readNat bs pos
  let (tiL, pos) ← readRat bs pos
  let (tiR, pos) ← readRat bs pos
  let (kI, pos) ← readNat bs pos
  pure (⟨muLo, muHi, kMu, tbL, tbR, kB, tiL, tiR, kI⟩, pos)

def readLagrangeMin (bs : ByteArray) (pos : Nat) : Option (LagrangeMinCert × Nat) := do
  let (mu, pos) ← readRat bs pos
  let (tL, pos) ← readRat bs pos
  let (tR, pos) ← readRat bs pos
  let (kExp, pos) ← readNat bs pos
  let (bound, pos) ← readRat bs pos
  pure (⟨mu, tL, tR, kExp, bound⟩, pos)

def readLagrangeMout (bs : ByteArray) (pos : Nat) : Option (LagrangeMoutCert × Nat) := do
  let (mu, pos) ← readRat bs pos
  let (tL, pos) ← readRat bs pos
  let (tR, pos) ← readRat bs pos
  let (kExp, pos) ← readNat bs pos
  let (bound, pos) ← readRat bs pos
  pure (⟨mu, tL, tR, kExp, bound⟩, pos)

def readExpEndpoint (bs : ByteArray) (pos : Nat) : Option (ExpEndpointCert × Nat) := do
  let (kLo, pos) ← readNat bs pos
  let (kHi, pos) ← readNat bs pos
  let (bound, pos) ← readRat bs pos
  pure (⟨kLo, kHi, bound⟩, pos)

def readRatLogCert (bs : ByteArray) (pos : Nat) : Option (RatLogCert × Nat) := do
  let (m, pos) ← readNat bs pos
  let (t, pos) ← readNat bs pos
  let (r, pos) ← readRat bs pos
  pure (⟨m, t, r⟩, pos)

def readSplitEntry (lmin : Array LagrangeMinCert) (lmout : Array LagrangeMoutCert)
    (bs : ByteArray) (pos : Nat) : Option (Stage2LagrangeSplitCert × Nat) := do
  let (iMinC, pos) ← readNat bs pos
  let (iMoutC, pos) ← readNat bs pos
  let (endC, pos) ← readExpEndpoint bs pos
  let (iMinE, pos) ← readNat bs pos
  let (iMoutE, pos) ← readNat bs pos
  let (endE, pos) ← readExpEndpoint bs pos
  let minC ← lmin[iMinC]?
  let moutC ← lmout[iMoutC]?
  let minE ← lmin[iMinE]?
  let moutE ← lmout[iMoutE]?
  pure (⟨minC, moutC, endC, minE, moutE, endE⟩, pos)

def readShardTables (bs : ByteArray) (pos : Nat) : Option (ShardTables × Nat) := do
  let (calcPos, pos) ← readArray readCalcPos bs pos
  let (calcNeg, pos) ← readArray readCalcNeg bs pos
  let (lmin, pos) ← readArray readLagrangeMin bs pos
  let (lmout, pos) ← readArray readLagrangeMout bs pos
  let (splits, pos) ← readArray (readSplitEntry lmin lmout) bs pos
  pure (⟨calcPos, calcNeg, lmin, lmout, splits⟩, pos)

def readPoolMode (bs : ByteArray) (pos : Nat) : Option (QuarticPoolMode × Nat) :=
  match readNat bs pos with
  | some (0, p') => some (.vor2D, p')
  | some (1, p') => some (.hkz3, p')
  | _ => none

def readQuarticHWCert (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticHWCert × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (a1, pos) ← readNat bs pos
    let (a2, pos) ← readNat bs pos
    let (a3, pos) ← readNat bs pos
    let (a4, pos) ← readNat bs pos
    let (a5, pos) ← readNat bs pos
    let (a6, pos) ← readNat bs pos
    let (a7, pos) ← readNat bs pos
    let (a8, pos) ← readNat bs pos
    let (cIdx, pos) ← readNat bs pos
    let c ← tbl.calcPos[cIdx]?
    pure (.directPos a1 a2 a3 a4 a5 a6 a7 a8 c, pos)
  | 1 =>
    let (a1, pos) ← readNat bs pos
    let (a2, pos) ← readNat bs pos
    let (a3, pos) ← readNat bs pos
    let (a4, pos) ← readNat bs pos
    let (a5, pos) ← readNat bs pos
    let (a6, pos) ← readNat bs pos
    let (a7, pos) ← readNat bs pos
    let (a8, pos) ← readNat bs pos
    let (cIdx, pos) ← readNat bs pos
    let c ← tbl.calcNeg[cIdx]?
    pure (.directNeg a1 a2 a3 a4 a5 a6 a7 a8 c, pos)
  | 2 =>
    let (a1, pos) ← readNat bs pos
    let (a2, pos) ← readNat bs pos
    let (a3, pos) ← readNat bs pos
    let (a4, pos) ← readNat bs pos
    let (a5, pos) ← readNat bs pos
    let (a6, pos) ← readNat bs pos
    let (a7, pos) ← readNat bs pos
    let (a8, pos) ← readNat bs pos
    let (a9, pos) ← readNat bs pos
    let (a10, pos) ← readNat bs pos
    let (a11, pos) ← readNat bs pos
    let (a12, pos) ← readNat bs pos
    let (cIdx, pos) ← readNat bs pos
    let c ← tbl.calcPos[cIdx]?
    pure (.schurPos a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 c, pos)
  | 3 =>
    let (a1, pos) ← readNat bs pos
    let (a2, pos) ← readNat bs pos
    let (a3, pos) ← readNat bs pos
    let (a4, pos) ← readNat bs pos
    let (a5, pos) ← readNat bs pos
    let (a6, pos) ← readNat bs pos
    let (a7, pos) ← readNat bs pos
    let (a8, pos) ← readNat bs pos
    let (a9, pos) ← readNat bs pos
    let (a10, pos) ← readNat bs pos
    let (a11, pos) ← readNat bs pos
    let (a12, pos) ← readNat bs pos
    let (cIdx, pos) ← readNat bs pos
    let c ← tbl.calcNeg[cIdx]?
    pure (.schurNeg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 c, pos)
  | _ => none

def readQuarticHWCertIgnition (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticHWCertIgnition × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (c, pos) ← readQuarticHWCert tbl bs pos
    pure (.std c, pos)
  | 1 =>
    let (s, pos) ← readNat bs pos
    let (k1, pos) ← readNat bs pos
    let (k2, pos) ← readNat bs pos
    let (wCut, pos) ← readRat bs pos
    let (mu1, pos) ← readRat bs pos
    let (mu2, pos) ← readRat bs pos
    let (e1, pos) ← readRat bs pos
    let (e2, pos) ← readRat bs pos
    let (i1, pos) ← readNat bs pos
    let (o1, pos) ← readNat bs pos
    let (i2, pos) ← readNat bs pos
    let (o2, pos) ← readNat bs pos
    let ci1 ← tbl.lmin[i1]?
    let co1 ← tbl.lmout[o1]?
    let ci2 ← tbl.lmin[i2]?
    let co2 ← tbl.lmout[o2]?
    pure (.tailCutDirectW2 s k1 k2 wCut mu1 mu2 e1 e2 ci1 co1 ci2 co2, pos)
  | _ => none

def readHWEntry (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticHWEntryIgnition × Nat) := do
  let (r, pos) ← readNat bs pos
  let (hVal, pos) ← readRat bs pos
  let (hwCert, pos) ← readQuarticHWCertIgnition tbl bs pos
  pure (⟨r, hVal, hwCert⟩, pos)

def readColoopWfCell (bs : ByteArray) (pos : Nat) : Option (ColoopWfCell × Nat) := do
  let (wfLo, pos) ← readRat bs pos
  let (wfHi, pos) ← readRat bs pos
  let (lam, pos) ← readRat bs pos
  pure (⟨wfLo, wfHi, lam⟩, pos)

def readColoopRow (bs : ByteArray) (pos : Nat) :
    Option ((List ColoopWfCell × List ColoopWfCell) × Nat) :=
  readPair (readList readColoopWfCell) (readList readColoopWfCell) bs pos

def readColoopLevelCert (bs : ByteArray) (pos : Nat) : Option (ColoopQuarticLevelCert × Nat) := do
  let (rows, pos) ← readList readColoopRow bs pos
  pure (⟨rows⟩, pos)

def readRppKind (bs : ByteArray) (pos : Nat) : Option (QuarticRppKindIgnition × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 => pure (.tang, pos)
  | 1 =>
    let (mH, pos) ← readNat bs pos
    let (mQ, pos) ← readNat bs pos
    pure (.grid mH mQ, pos)
  | _ => none

def readRppEntryIgnition (bs : ByteArray) (pos : Nat) :
    Option (QuarticRppEntryIgnition × Nat) := do
  let (kind, pos) ← readRppKind bs pos
  let (j, pos) ← readNat bs pos
  let (sMax, pos) ← readNat bs pos
  let (rRad, pos) ← readRat bs pos
  let (cert, pos) ← readColoopLevelCert bs pos
  pure (⟨kind, j, sMax, rRad, cert⟩, pos)

def readRppN2CellQ (bs : ByteArray) (pos : Nat) : Option (RppN2CellQ × Nat) := do
  let (wLo, pos) ← readRat bs pos
  let (wHi, pos) ← readRat bs pos
  let (lam, pos) ← readRat bs pos
  let (alphaSq, pos) ← readRat bs pos
  let (r1, pos) ← readRat bs pos
  let (r2, pos) ← readRat bs pos
  pure (⟨wLo, wHi, lam, alphaSq, r1, r2⟩, pos)

def readRppN2Rank2Entry (bs : ByteArray) (pos : Nat) : Option (RppN2Rank2Entry × Nat) := do
  let (kG, pos) ← readNat bs pos
  let (cellsA, pos) ← readList readRppN2CellQ bs pos
  let (cellsB, pos) ← readList readRppN2CellQ bs pos
  pure (⟨kG, cellsA, cellsB⟩, pos)

def readRppN2WfCell (bs : ByteArray) (pos : Nat) : Option (RppN2WfCell × Nat) := do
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
  | _ => none

def readRppN2WfPair (bs : ByteArray) (pos : Nat) :
    Option ((List RppN2WfCell × List RppN2WfCell) × Nat) :=
  readPair (readList readRppN2WfCell) (readList readRppN2WfCell) bs pos

def readRppN2Entry (bs : ByteArray) (pos : Nat) : Option (QuarticRppN2Entry × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (e, pos) ← readRppEntryIgnition bs pos
    pure (.ign e, pos)
  | 1 =>
    let (j, pos) ← readNat bs pos
    let (sMax, pos) ← readNat bs pos
    let (rRad, pos) ← readRat bs pos
    let (coloopRows, pos) ← readList readColoopRow bs pos
    let (sjm2Cells, pos) ← readOption (readPair (readList readRppN2CellQ) (readList readRppN2CellQ)) bs pos
    let (sjm1Cell, pos) ← readOption readRppN2CellQ bs pos
    pure (.aniso j sMax rRad coloopRows sjm2Cells sjm1Cell, pos)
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
      let (wp, p) ← readRppN2WfPair bs p
      let (sk, p) ← readNat bs p
      let (r2, p) ← readList readRppN2Rank2Entry bs p
      pure ((wp, sk, r2), p)) bs pos
    let (sjm1Row, pos) ← readOption readRppN2WfPair bs pos
    pure (.anisoFull j sMax rRad rT3wSq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row, pos)
  | _ => none

def readCellRowHkz3 (bs : ByteArray) (pos : Nat) : Option (CellRowHkz3 × Nat) := do
  let (r, pos) ← readNat bs pos
  let (m, pos) ← readNat bs pos
  let (dCell, pos) ← readNat bs pos
  let (X, pos) ← readRat bs pos
  let (Fs, pos) ← readList readRat bs pos
  let (FsNat, pos) ← readList readNat bs pos
  let (PsNat, pos) ← readList readNat bs pos
  let (B', pos) ← readRat bs pos
  let (cert, pos) ← readRatLogCert bs pos
  pure (⟨r, m, dCell, X, Fs, FsNat, PsNat, B', cert⟩, pos)

def readQuarticStageRow (bs : ByteArray) (pos : Nat) : Option (QuarticStageRow × Nat) := do
  let (bStage, pos) ← readRat bs pos
  let (row, pos) ← readCellRowHkz3 bs pos
  pure (⟨bStage, row⟩, pos)

def readSplitRef (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangeSplitCert × Nat) := do
  let (idx, pos) ← readNat bs pos
  let sp ← tbl.splits[idx]?
  pure (sp, pos)

def readRhoT3wPddRow (bs : ByteArray) (pos : Nat) : Option (Stage2RhoT3wPddRow × Nat) := do
  let (Gp, pos) ← readNat bs pos
  let (m_c, pos) ← readNat bs pos
  let (k_c, pos) ← readNat bs pos
  let (c_c, pos) ← readNat bs pos
  let (d_c, pos) ← readNat bs pos
  pure (⟨Gp, m_c, k_c, c_c, d_c⟩, pos)

def readLagrangeDmaxRow (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangeDmaxRow × Nat) := do
  let (lagBound, pos) ← readRat bs pos
  let (isSharp, pos) ← readBool bs pos
  let (splitCerts, pos) ← readList (readSplitRef tbl) bs pos
  let (lamHi, pos) ← readRat bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  pure (⟨lagBound, isSharp, splitCerts, lamHi, uCert⟩, pos)

def readLagrangePddRow (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangePddRow × Nat) := do
  let (Gp, pos) ← readNat bs pos
  let (m_c, pos) ← readNat bs pos
  let (k_c, pos) ← readNat bs pos
  let (c_c, pos) ← readNat bs pos
  let (d_c, pos) ← readNat bs pos
  let (lagBound, pos) ← readRat bs pos
  let (isSharp, pos) ← readBool bs pos
  let (splitCerts, pos) ← readList (readSplitRef tbl) bs pos
  let (lamHi, pos) ← readRat bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  pure (⟨Gp, m_c, k_c, c_c, d_c, lagBound, isSharp, splitCerts, lamHi, uCert⟩, pos)

def readLagrangePddBucket (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangePddBucket × Nat) := do
  let (dLo, pos) ← readNat bs pos
  let (dHi, pos) ← readNat bs pos
  let (bLower, pos) ← readRat bs pos
  let (m_c, pos) ← readNat bs pos
  let (k_c, pos) ← readNat bs pos
  let (c_c, pos) ← readNat bs pos
  let (d_c, pos) ← readNat bs pos
  let (lagBound, pos) ← readRat bs pos
  let (isSharp, pos) ← readBool bs pos
  let (splitCerts, pos) ← readList (readSplitRef tbl) bs pos
  let (lamHi, pos) ← readRat bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  pure (⟨dLo, dHi, bLower, m_c, k_c, c_c, d_c, lagBound, isSharp, splitCerts, lamHi, uCert⟩, pos)

def readLagrangePddLadderRow (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangePddLadderRow × Nat) := do
  let (gTop, pos) ← readNat bs pos
  let (topPdd, pos) ← readOption readNat4 bs pos
  let (buckets, pos) ← readList (readLagrangePddBucket tbl) bs pos
  pure (⟨gTop, topPdd, buckets⟩, pos)

def readTailLeCert (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangeTailLeCert × Nat) := do
  let (s_t, pos) ← readNat bs pos
  let (W_cut, pos) ← readRat bs pos
  let (iMinC, pos) ← readNat bs pos
  let (iMoutC, pos) ← readNat bs pos
  let (iMinT, pos) ← readNat bs pos
  let (iMoutT, pos) ← readNat bs pos
  let (iMinE, pos) ← readNat bs pos
  let (iMoutE, pos) ← readNat bs pos
  let (endCert, pos) ← readExpEndpoint bs pos
  let (isSharp, pos) ← readBool bs pos
  let minC ← tbl.lmin[iMinC]?
  let moutC ← tbl.lmout[iMoutC]?
  let minT ← tbl.lmin[iMinT]?
  let moutT ← tbl.lmout[iMoutT]?
  let minE ← tbl.lmin[iMinE]?
  let moutE ← tbl.lmout[iMoutE]?
  pure (⟨s_t, W_cut, minC, moutC, minT, moutT, minE, moutE, endCert, isSharp⟩, pos)

def readTailLeDmaxRow (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangeTailLeDmaxRow × Nat) := do
  let (lamHi, pos) ← readRat bs pos
  let (lagBound, pos) ← readRat bs pos
  let (cert, pos) ← readTailLeCert tbl bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  pure (⟨lamHi, lagBound, cert, uCert⟩, pos)

def readTailLePddRow (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (Stage2LagrangeTailLePddRow × Nat) := do
  let (Gp, pos) ← readNat bs pos
  let (m_c, pos) ← readNat bs pos
  let (k_c, pos) ← readNat bs pos
  let (c_c, pos) ← readNat bs pos
  let (d_c, pos) ← readNat bs pos
  let (lamHi, pos) ← readRat bs pos
  let (lagBound, pos) ← readRat bs pos
  let (cert, pos) ← readTailLeCert tbl bs pos
  let (uCert, pos) ← readRatLogCert bs pos
  pure (⟨Gp, m_c, k_c, c_c, d_c, lamHi, lagBound, cert, uCert⟩, pos)

def readWitnessIgnition (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStage2WitnessIgnition × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readLagrangeDmaxRow tbl bs pos
    pure (.dmax mTh row, pos)
  | 1 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readLagrangePddRow tbl bs pos
    pure (.pdd mTh row, pos)
  | 2 =>
    let (mTh, pos) ← readNat bs pos
    pure (.rhoT3wDmax mTh, pos)
  | 3 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readRhoT3wPddRow bs pos
    pure (.rhoT3wPdd mTh row, pos)
  | 4 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readLagrangePddLadderRow tbl bs pos
    pure (.pddLadder mTh row, pos)
  | 5 =>
    let (mTh, pos) ← readNat bs pos
    pure (.wComplDmax mTh, pos)
  | 6 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readRhoT3wPddRow bs pos
    pure (.wComplPdd mTh row, pos)
  | 7 => pure (.coloopComplement, pos)
  | _ => none

end LeafDecoders

/-! ## §3  BoostedShard & N2Shard Decoders -/

section ShardDecoders

def readWitnessBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStage2WitnessBoost × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (w, pos) ← readWitnessIgnition tbl bs pos
    pure (.ign w, pos)
  | 1 =>
    let (cuts, pos) ← readList readRat bs pos
    pure (.t3wBoost cuts, pos)
  | 2 =>
    let (mTh, pos) ← readNat bs pos
    let (cuts, pos) ← readList readRat bs pos
    pure (.rhoT3wBoostDmax mTh cuts, pos)
  | 3 =>
    let (mTh, pos) ← readNat bs pos
    let (cuts, pos) ← readList readRat bs pos
    let (row, pos) ← readRhoT3wPddRow bs pos
    pure (.rhoT3wBoostPdd mTh cuts row, pos)
  | _ => none

def readAdvanceBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLevelAdvanceBoost × Nat) := do
  let (jIdx, pos) ← readNat bs pos
  let (rppIdx, pos) ← readNat bs pos
  let (s2Certs, pos) ← readList (readPair readNat (readWitnessBoost tbl)) bs pos
  pure (⟨jIdx, rppIdx, s2Certs⟩, pos)

def readStepBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStageStepBoost × Nat) := do
  let (next, pos) ← readQuarticStageRow bs pos
  let (advances, pos) ← readList (readAdvanceBoost tbl) bs pos
  pure (⟨next, advances⟩, pos)

def readLadderRoundBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLadderRoundBoost × Nat) := do
  let (bMid, pos) ← readRat bs pos
  let (steps, pos) ← readList (readStepBoost tbl) bs pos
  pure (⟨bMid, steps⟩, pos)

def readCellChainBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticCellChainBoostCert × Nat) := do
  let (mode, pos) ← readPoolMode bs pos
  let (r, pos) ← readNat bs pos
  let (a, pos) ← readNat bs pos
  let (dCell, pos) ← readNat bs pos
  let (sMax, pos) ← readNat bs pos
  let (hwIdx, pos) ← readNat bs pos
  let (initStage, pos) ← readQuarticStageRow bs pos
  let (rounds, pos) ← readList (readLadderRoundBoost tbl) bs pos
  let (steps, pos) ← readList (readStepBoost tbl) bs pos
  pure (⟨mode, r, a, dCell, sMax, hwIdx, initStage, rounds, steps⟩, pos)

def readIntervalChainBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (WIntervalChainBoost × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (hwTable, pos) ← readList (readHWEntry tbl) bs pos
  let (rppTable, pos) ← readList readRppEntryIgnition bs pos
  let (cells, pos) ← readList (readCellChainBoost tbl) bs pos
  let (overflowCell, pos) ← readCellChainBoost tbl bs pos
  pure (⟨lo, hi, hwTable, rppTable, cells, overflowCell⟩, pos)

def readRegionBoost (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (WRegionBoost × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (chains, pos) ← readList (readIntervalChainBoost tbl) bs pos
  pure (⟨lo, hi, chains⟩, pos)

def decodeBoostedShardAt (bs : ByteArray) (pos : Nat) : Option (BoostedShard × Nat) := do
  let (tbl, pos) ← readShardTables bs pos
  let (regions, pos) ← readList (readRegionBoost tbl) bs pos
  pure (⟨regions⟩, pos)

def readWitnessN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStage2WitnessN2 × Nat) := do
  let (tag, pos) ← readNat bs pos
  match tag with
  | 0 =>
    let (w, pos) ← readWitnessIgnition tbl bs pos
    pure (.ign w, pos)
  | 1 =>
    let (mTh, pos) ← readNat bs pos
    let (s_t, pos) ← readNat bs pos
    let (wCut, pos) ← readRat bs pos
    pure (.tailGeDmax mTh s_t wCut, pos)
  | 2 =>
    let (mTh, pos) ← readNat bs pos
    let (s_t, pos) ← readNat bs pos
    let (wCut, pos) ← readRat bs pos
    let (row, pos) ← readRhoT3wPddRow bs pos
    pure (.tailGePdd mTh s_t wCut row, pos)
  | 3 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readTailLeDmaxRow tbl bs pos
    pure (.tailLeLagrangeDmax mTh row, pos)
  | 4 =>
    let (mTh, pos) ← readNat bs pos
    let (row, pos) ← readTailLePddRow tbl bs pos
    pure (.tailLeLagrangePdd mTh row, pos)
  | _ => none

def readAdvanceN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLevelAdvanceN2 × Nat) := do
  let (jIdx, pos) ← readNat bs pos
  let (rppIdx, pos) ← readNat bs pos
  let (s2Certs, pos) ← readList (readPair readNat (readWitnessN2 tbl)) bs pos
  pure (⟨jIdx, rppIdx, s2Certs⟩, pos)

def readStepN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticStageStepN2 × Nat) := do
  let (next, pos) ← readQuarticStageRow bs pos
  let (advances, pos) ← readList (readAdvanceN2 tbl) bs pos
  pure (⟨next, advances⟩, pos)

def readLadderRoundN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticLadderRoundN2 × Nat) := do
  let (bMid, pos) ← readRat bs pos
  let (steps, pos) ← readList (readStepN2 tbl) bs pos
  pure (⟨bMid, steps⟩, pos)

def readCellChainN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (QuarticCellChainN2Cert × Nat) := do
  let (mode, pos) ← readPoolMode bs pos
  let (r, pos) ← readNat bs pos
  let (a, pos) ← readNat bs pos
  let (dCell, pos) ← readNat bs pos
  let (sMax, pos) ← readNat bs pos
  let (hwIdx, pos) ← readNat bs pos
  let (initStage, pos) ← readQuarticStageRow bs pos
  let (rounds, pos) ← readList (readLadderRoundN2 tbl) bs pos
  let (steps, pos) ← readList (readStepN2 tbl) bs pos
  pure (⟨mode, r, a, dCell, sMax, hwIdx, initStage, rounds, steps⟩, pos)

def readIntervalChainN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (WIntervalChainN2 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (hwTable, pos) ← readList (readHWEntry tbl) bs pos
  let (rppTable, pos) ← readList readRppN2Entry bs pos
  let (cells, pos) ← readList (readCellChainN2 tbl) bs pos
  let (overflowCell, pos) ← readCellChainN2 tbl bs pos
  pure (⟨lo, hi, hwTable, rppTable, cells, overflowCell⟩, pos)

def readTailLayerN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (WTailLayerN2 × Nat) := do
  let (s_cut, pos) ← readNat bs pos
  let (w_cut, pos) ← readRat bs pos
  let (closeTailLe, pos) ← readBool bs pos
  let (chains, pos) ← readList (readIntervalChainN2 tbl) bs pos
  pure (⟨s_cut, w_cut, closeTailLe, chains⟩, pos)

def readRegionN2 (tbl : ShardTables) (bs : ByteArray) (pos : Nat) :
    Option (WRegionN2 × Nat) := do
  let (lo, pos) ← readRat bs pos
  let (hi, pos) ← readRat bs pos
  let (layers, pos) ← readList (readTailLayerN2 tbl) bs pos
  pure (⟨lo, hi, layers⟩, pos)

def decodeN2ShardAt (bs : ByteArray) (pos : Nat) : Option (N2Shard × Nat) := do
  let (tbl, pos) ← readShardTables bs pos
  let (regions, pos) ← readList (readRegionN2 tbl) bs pos
  pure (⟨regions⟩, pos)

end ShardDecoders

/-! ## §4  Streaming Checkers & Pure-Kernel Soundness Theorems -/

section StreamingSoundness

def checkDecodedBoostedShardsLoop (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bs : ByteArray) : ℕ → Nat → List (ℚ × ℚ) → Bool
  | 0, pos, remBounds => decide (pos = bs.size) && remBounds.isEmpty
  | count + 1, pos, remBounds =>
    match decodeBoostedShardAt bs pos with
    | none => false
    | some (sh, pos') =>
      let regBounds := sh.regions.map (fun reg => (reg.lo, reg.hi))
      let m := regBounds.length
      decide (remBounds.take m = regBounds) &&
      sh.check n r_hi cap bPrior B_scen B_round pddCtx &&
      checkDecodedBoostedShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos'
        (remBounds.drop m)

def checkDecodedBoostedShards (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (expectedBounds : List (ℚ × ℚ)) (blob : String) : Bool :=
  let bs := blob.toUTF8
  match readNat bs 0 with
  | none => false
  | some (count, pos0) =>
    checkDecodedBoostedShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos0 expectedBounds

private theorem checkDecodedBoostedShardsLoop_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {bs : ByteArray} :
    ∀ {count : ℕ} {pos : Nat} {remBounds : List (ℚ × ℚ)},
      checkDecodedBoostedShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos remBounds = true →
      ∃ shards : List BoostedShard,
        (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = remBounds ∧
        ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true
  | 0, pos, remBounds, h => by
    unfold checkDecodedBoostedShardsLoop at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨[], ?_, fun _ hmem => by cases hmem⟩
    simp [h.2]
  | count + 1, pos, remBounds, h => by
    unfold checkDecodedBoostedShardsLoop at h
    cases hd : decodeBoostedShardAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨sh, pos'⟩
      rw [hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨htake, hchk⟩, hrest⟩
      rcases checkDecodedBoostedShardsLoop_sound hrest with ⟨rest, hrestB, hrestOk⟩
      refine ⟨sh :: rest, ?_, fun s hs => ?_⟩
      · simp only [List.flatMap_cons, List.map_append, hrestB]
        have htd := List.take_append_drop (sh.regions.map fun reg => (reg.lo, reg.hi)).length remBounds
        rw [htake] at htd
        exact htd
      · rcases List.mem_cons.mp hs with rfl | hmem
        · exact hchk
        · exact hrestOk s hmem

theorem checkDecodedBoostedShards_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {expectedBounds : List (ℚ × ℚ)} {blob : String}
    (h : checkDecodedBoostedShards n r_hi cap bPrior B_scen B_round pddCtx expectedBounds blob = true) :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = expectedBounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true := by
  unfold checkDecodedBoostedShards at h
  dsimp only at h
  cases hr : readNat blob.toUTF8 0 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨count, pos0⟩
    rw [hr] at h
    exact checkDecodedBoostedShardsLoop_sound h

def checkDecodedN2ShardsLoop (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bs : ByteArray) : ℕ → Nat → List (ℚ × ℚ) → Bool
  | 0, pos, remBounds => decide (pos = bs.size) && remBounds.isEmpty
  | count + 1, pos, remBounds =>
    match decodeN2ShardAt bs pos with
    | none => false
    | some (sh, pos') =>
      let regBounds := sh.regions.map (fun reg => (reg.lo, reg.hi))
      let m := regBounds.length
      decide (remBounds.take m = regBounds) &&
      sh.check n r_hi cap bPrior B_scen B_round pddCtx &&
      checkDecodedN2ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos'
        (remBounds.drop m)

def checkDecodedN2Shards (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (expectedBounds : List (ℚ × ℚ)) (blob : String) : Bool :=
  let bs := blob.toUTF8
  match readNat bs 0 with
  | none => false
  | some (count, pos0) =>
    checkDecodedN2ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos0 expectedBounds

private theorem checkDecodedN2ShardsLoop_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {bs : ByteArray} :
    ∀ {count : ℕ} {pos : Nat} {remBounds : List (ℚ × ℚ)},
      checkDecodedN2ShardsLoop n r_hi cap bPrior B_scen B_round pddCtx bs count pos remBounds = true →
      ∃ shards : List N2Shard,
        (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = remBounds ∧
        ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true
  | 0, pos, remBounds, h => by
    unfold checkDecodedN2ShardsLoop at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨[], ?_, fun _ hmem => by cases hmem⟩
    simp [h.2]
  | count + 1, pos, remBounds, h => by
    unfold checkDecodedN2ShardsLoop at h
    cases hd : decodeN2ShardAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨sh, pos'⟩
      rw [hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨htake, hchk⟩, hrest⟩
      rcases checkDecodedN2ShardsLoop_sound hrest with ⟨rest, hrestB, hrestOk⟩
      refine ⟨sh :: rest, ?_, fun s hs => ?_⟩
      · simp only [List.flatMap_cons, List.map_append, hrestB]
        have htd := List.take_append_drop (sh.regions.map fun reg => (reg.lo, reg.hi)).length remBounds
        rw [htake] at htd
        exact htd
      · rcases List.mem_cons.mp hs with rfl | hmem
        · exact hchk
        · exact hrestOk s hmem

theorem checkDecodedN2Shards_sound
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_round : ℚ}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {expectedBounds : List (ℚ × ℚ)} {blob : String}
    (h : checkDecodedN2Shards n r_hi cap bPrior B_scen B_round pddCtx expectedBounds blob = true) :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = expectedBounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true := by
  unfold checkDecodedN2Shards at h
  dsimp only at h
  cases hr : readNat blob.toUTF8 0 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨count, pos0⟩
    rw [hr] at h
    exact checkDecodedN2ShardsLoop_sound h

theorem exists_boostedShards_append {P : BoostedShard → Prop} {b1 b2 : List (ℚ × ℚ)}
    (h1 : ∃ s1 : List BoostedShard,
      (s1.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ∧ ∀ sh ∈ s1, P sh)
    (h2 : ∃ s2 : List BoostedShard,
      (s2.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b2 ∧ ∀ sh ∈ s2, P sh) :
    ∃ s : List BoostedShard,
      (s.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ++ b2 ∧ ∀ sh ∈ s, P sh := by
  rcases h1 with ⟨s1, hb1, hp1⟩
  rcases h2 with ⟨s2, hb2, hp2⟩
  refine ⟨s1 ++ s2, ?_, fun sh hsh => (List.mem_append.mp hsh).elim (hp1 sh) (hp2 sh)⟩
  simp [List.flatMap_append, List.map_append, hb1, hb2]

theorem exists_n2Shards_append {P : N2Shard → Prop} {b1 b2 : List (ℚ × ℚ)}
    (h1 : ∃ s1 : List N2Shard,
      (s1.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ∧ ∀ sh ∈ s1, P sh)
    (h2 : ∃ s2 : List N2Shard,
      (s2.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b2 ∧ ∀ sh ∈ s2, P sh) :
    ∃ s : List N2Shard,
      (s.flatMap (·.regions)).map (fun r => (r.lo, r.hi)) = b1 ++ b2 ∧ ∀ sh ∈ s, P sh := by
  rcases h1 with ⟨s1, hb1, hp1⟩
  rcases h2 with ⟨s2, hb2, hp2⟩
  refine ⟨s1 ++ s2, ?_, fun sh hsh => (List.mem_append.mp hsh).elim (hp1 sh) (hp2 sh)⟩
  simp [List.flatMap_append, List.map_append, hb1, hb2]

theorem exists_boostedShardedRound_of_shards
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {bPrior : Option ℚ} {B_scen B_round : ℚ} {bounds : List (ℚ × ℚ)}
    (hr1 : 1 ≤ r_hi) (hr2 : r_hi ≤ n - 2) (hB : B_scen ≤ B_round)
    (hcov : checkWCoverQuartic n bounds = true)
    (hsh : ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true) :
    ∃ rd : BoostedShardedRound, rd.B_round = B_round ∧
      BoostedShardedRoundValid n cap pddCtx bPrior rd := by
  rcases hsh with ⟨shards, hb, hok⟩
  refine ⟨⟨r_hi, B_scen, B_round, shards⟩, rfl, hr1, hr2, hB, ?_, hok⟩
  simpa [BoostedShardedRound.allRegions, hb] using hcov

theorem exists_n2ShardedRound_of_shards
    {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {bPrior : Option ℚ} {B_scen B_round : ℚ} {bounds : List (ℚ × ℚ)}
    (hr1 : 1 ≤ r_hi) (hr2 : r_hi ≤ n - 2) (hB : B_scen ≤ B_round)
    (hcov : checkWCoverQuartic n bounds = true)
    (hsh : ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds ∧
      ∀ sh ∈ shards, sh.check n r_hi cap bPrior B_scen B_round pddCtx = true) :
    ∃ rd : N2ShardedRound, rd.B_round = B_round ∧
      N2ShardedRoundValid n cap pddCtx bPrior rd := by
  rcases hsh with ⟨shards, hb, hok⟩
  refine ⟨⟨r_hi, B_scen, B_round, shards⟩, rfl, hr1, hr2, hB, ?_, hok⟩
  simpa [N2ShardedRound.allRegions, hb] using hcov

end StreamingSoundness

end LonelyRunner.QuarticCertCodec
