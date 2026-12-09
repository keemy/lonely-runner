module

@[expose] public section

/-!
# Precompiled Native Exact-Integer Relation-Lattice Enumerator & SOS Verifier (`FastGenum`)

Zero-Mathlib pure-`Init` computational core for verifying `LonelyRunner.GenumCaps.HasRelationCellCaps`
inside Lean 4 (`precompileModules = true` in `lakefile.toml`), using 100% exact integer / `Int64` /
`UInt32` arithmetic (zero `Float`), exact Bareiss integer Gram-Schmidt, exact `𝔽₂`-coset Riesz
pruning, `G-RowSym` + block-symmetry canonicalization, explicit algebraic leaf witness checks
(`inv * H_piv = dAbs * I_r`, lower-triangular `H = M * B_sat`, `H * ker_perm^T = 0`), and exact
rational Ternary-SOS Riesz-Positivstellensatz orbit refutation verification.

Every definition in this file is total (zero `partial def`, zero `while` / `Lean.Loop.forIn`),
and every nontrivial algebraic heuristic (`findPivotInverse`, `computeSaturationWitness`,
`findOrbitMatchWitness`) is strictly separated from its explicit checker so soundness proofs in
`LonelyRunner/Sieve/FastGenumSound.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.

MIT Attribution: The relation-lattice branch-and-bound algorithm (`G-RowSym`, canonical coordinate
form, Fischer prefix pruning, and `𝔽₂`-coset Riesz bounds) adapts constructions from David H. Silver's
`lonely-runner` repository (`github.com/silverdavi/lonely-runner`, Zenodo `10.5281/zenodo.24822932`).
-/

namespace LonelyRunner.FastGenum

/-! ## §1. Exact Bitwise Primitives (`UInt32`, `a ≤ 20`) -/

/-- Exact 32-bit SWAR popcount. -/
@[inline] def popcount32 (x : UInt32) : UInt32 :=
  let x1 : UInt32 := x - ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32))
  let x2 : UInt32 := (x1 &&& (0x33333333 : UInt32)) +
                     ((x1 >>> (2 : UInt32)) &&& (0x33333333 : UInt32))
  let x3 : UInt32 := (x2 + (x2 >>> (4 : UInt32))) &&& (0x0F0F0F0F : UInt32)
  (x3 * (0x01010101 : UInt32)) >>> (24 : UInt32)

/-- Index of the least significant set bit of nonzero `x : UInt32` (returns `32` if `x = 0`). -/
@[inline] def lsbIdx32 (x : UInt32) : Nat :=
  if x == 0 then 32
  else
    let n := 0
    let (x, n) := if (x &&& (0x0000FFFF : UInt32)) == 0 then (x >>> (16 : UInt32), n + 16) else (x, n)
    let (x, n) := if (x &&& (0x000000FF : UInt32)) == 0 then (x >>> (8 : UInt32), n + 8) else (x, n)
    let (x, n) := if (x &&& (0x0000000F : UInt32)) == 0 then (x >>> (4 : UInt32), n + 4) else (x, n)
    let (x, n) := if (x &&& (0x00000003 : UInt32)) == 0 then (x >>> (2 : UInt32), n + 2) else (x, n)
    if (x &&& (0x00000001 : UInt32)) == 0 then n + 1 else n

/-- Index of the most significant set bit of nonzero `x : UInt32` (returns `0` if `x = 0`). -/
@[inline] def msbIdx32 (x : UInt32) : Nat :=
  if x == 0 then 0
  else
    let n := 0
    let (x, n) := if (x &&& (0xFFFF0000 : UInt32)) != 0 then (x >>> (16 : UInt32), n + 16) else (x, n)
    let (x, n) := if (x &&& (0x0000FF00 : UInt32)) != 0 then (x >>> (8 : UInt32), n + 8) else (x, n)
    let (x, n) := if (x &&& (0x000000F0 : UInt32)) != 0 then (x >>> (4 : UInt32), n + 4) else (x, n)
    let (x, n) := if (x &&& (0x0000000C : UInt32)) != 0 then (x >>> (2 : UInt32), n + 2) else (x, n)
    if (x &&& (0x00000002 : UInt32)) != 0 then n + 1 else n

/-- Ternary row vector represented as disjoint `pos` (`+1`) and `neg` (`-1`) bitmasks (`a ≤ 20`). -/
structure BitRow where
  pos : UInt32
  neg : UInt32
  wt  : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

@[inline] def BitRow.supp (br : BitRow) : UInt32 :=
  br.pos ||| br.neg

@[inline] def BitRow.entry (br : BitRow) (c : Nat) : Int64 :=
  let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat c
  if (br.pos &&& bit) != 0 then 1
  else if (br.neg &&& bit) != 0 then -1
  else 0

/-- Strict descending lexicographic order (`r1 >_lex r2`) in 4 bitwise operations. -/
@[inline] def BitRow.gt (r1 r2 : BitRow) : Bool :=
  let diff := (r1.pos ^^^ r2.pos) ||| (r1.neg ^^^ r2.neg)
  if diff == 0 then false
  else
    let lsb := diff &&& ((0 : UInt32) - diff)
    ((r1.pos &&& lsb) != 0) || ((r2.neg &&& lsb) != 0)

/-- Checks whether entries of `br` on coordinates in `mask` are nonincreasing (`+1 ≥ 0 ≥ -1`). -/
@[inline] def BitRow.sortedDescOnMask (br : BitRow) (mask : UInt32) : Bool :=
  let p := br.pos &&& mask
  let zn := mask &&& (~~~p)
  if p != 0 && zn != 0 && msbIdx32 p > lsbIdx32 zn then false
  else
    let n := br.neg &&& mask
    let z := zn &&& (~~~n)
    if z != 0 && n != 0 && msbIdx32 z > lsbIdx32 n then false
    else true

/-- Sparse dot product of a ternary `BitRow` against slice `u[base .. base + a - 1]`. -/
@[inline] def BitRow.dotInt64 (br : BitRow) (u : Array Int64) (base : Nat) : Int64 :=
  let rec loopPos (p : UInt32) (acc : Int64) (fuel : Nat) : Int64 :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if p == 0 then acc
      else
        let idx := lsbIdx32 p
        loopPos (p &&& (p - 1)) (acc + u[base + idx]!) fuel'
  let rec loopNeg (n : UInt32) (acc : Int64) (fuel : Nat) : Int64 :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if n == 0 then acc
      else
        let idx := lsbIdx32 n
        loopNeg (n &&& (n - 1)) (acc - u[base + idx]!) fuel'
  let s1 := loopPos br.pos 0 24
  loopNeg br.neg s1 24

/-- Pairwise check between two odd-weight basis rows:
1. Rejects identical support (`(r1 ± r2)/2` produces an odd ternary vector of weight `< w`).
2. Rejects ternary `r1 ± r2` of weight `≤ 2`. -/
@[inline] def BitRow.pairOk (r1 r2 : BitRow) : Bool :=
  if (r1.pos ||| r1.neg) == (r2.pos ||| r2.neg) then false
  else
    let opp := (r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)
    let ok1 :=
      if opp == 0 then
        let same := popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
        r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * same
      else true
    if !ok1 then false
    else
      let same := (r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)
      if same == 0 then
        let oppCnt := popcount32 ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos))
        r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * oppCnt
      else true

/-- If `r1 + (if negOther then -1 else 1) * r2` is ternary, returns its `BitRow`. -/
@[inline] def BitRow.ternarySumSigned (r1 r2 : BitRow) (negOther : Bool) : Option BitRow :=
  let op := if negOther then r2.neg else r2.pos
  let on := if negOther then r2.pos else r2.neg
  if ((r1.pos &&& op) ||| (r1.neg &&& on)) != 0 then none
  else
    let pos := (r1.pos &&& (~~~on)) ||| (op &&& (~~~r1.neg))
    let neg := (r1.neg &&& (~~~op)) ||| (on &&& (~~~r1.pos))
    let wt := popcount32 (pos ||| neg)
    some { pos, neg, wt }

/-- Checks candidate `r1` (odd weight `wMin`) against nonzero ternary `r2 ∈ span_ℚ(h_0..h_{ℓ-1})`:
rejects identical support, ternary `r1 ± r2` of weight `≤ 2`, or odd weight `< wMin`. -/
@[inline] def BitRow.pairOkOddMin (r1 r2 : BitRow) (wMin : UInt32) : Bool :=
  if (r1.pos ||| r1.neg) == (r2.pos ||| r2.neg) then false
  else
    let okAdd :=
      if ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) == 0 then
        let cancel := popcount32 ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos))
        let wt := r1.wt + r2.wt - (2 : UInt32) * cancel
        wt > 2 && ((wt &&& 1) == 0 || wt >= wMin)
      else true
    if !okAdd then false
    else
      if ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) == 0 then
        let cancel := popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
        let wt := r1.wt + r2.wt - (2 : UInt32) * cancel
        wt > 2 && ((wt &&& 1) == 0 || wt >= wMin)
      else true

/-! ## §2. Combinatorial `𝔽₂`-Subspace Odd-Weight Cap (Matches `RelationCapsCore.hyperplaneOddWtCap`) -/

def chooseNat (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k := min k (n - k)
    let rec go (i acc : Nat) : Nat :=
      if i >= k then acc
      else go (i + 1) (acc * (n - i) / (i + 1))
    termination_by k - i
    go 0 1

def codim1Sum (a w k : Nat) : Nat := Id.run do
  let lim := min k w / 2
  let mut s := 0
  for i in [0 : lim + 1] do
    s := s + chooseNat k (2 * i) * chooseNat (a - k) (w - 2 * i)
  return s

def maxWtCodim1 (a w : Nat) : Nat := Id.run do
  if a <= 1 || w > a then return 0
  let mut best := 0
  for i in [0 : a - 1] do
    let s := codim1Sum a w (i + 1)
    if s > best then best := s
  return best

/-- Hyperplane-counting upper bound on the number of weight-`w` supports in an `𝔽₂`-subspace
of `𝔽₂^a` of codimension `≥ codim` containing an odd-weight vector.
Matches `RelationCapsCore.hyperplaneOddWtCap` identically. -/
def hyperplaneOddWtCap (a codim w : Nat) : Nat :=
  if w > a || w % 2 == 0 then 0
  else
    let b0 := chooseNat a w
    let b1 := min (maxWtCodim1 a w) b0
    if codim == 0 then b0
    else
      let c := min codim 20
      let p2c := 1 <<< c
      let p2cm1 := 1 <<< (c - 1)
      min b1 (((p2c - 1) * b1 - (p2cm1 - 1) * b0) / p2cm1)

/-- Parity of the low 4 bits of `x : Nat` (`true` iff odd popcount on bits `0..3`). -/
@[inline] def pop4Parity (x : Nat) : Bool :=
  (((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) &&& 1) == 1

/-- Checks that the nonempty buckets in `mask ⊆ {0..2^d - 1}` (`d ≤ 3`) have full affine
rank `d + 1` over `𝔽₂` (no nonzero `(α, δ) ∈ 𝔽₂^{d+1}` vanishes on all `(p, 1)`). -/
def affRankFull (d mask : Nat) : Bool :=
  let m := 1 <<< d
  let nC := (1 <<< (d + 1)) - 1
  let rec checkC (c : Nat) : Bool :=
    match c with
    | 0 => true
    | c' + 1 =>
      let rec hasHit (p : Nat) : Bool :=
        match p with
        | 0 => false
        | p' + 1 =>
          if ((mask >>> p') &&& 1) == 1 && pop4Parity (((p' <<< 1) ||| 1) &&& c) then true
          else hasHit p'
      if hasHit m then checkC c' else false
  checkC nC

/-- Pull-form single entry `(x, u)` of one XOR-weight DP step for a bucket of size `cp` and label `p`. -/
def xorDpStepEntry (w p cp : Nat) (dp : Array Nat) (x u : Nat) : Nat :=
  let wp1 := w + 1
  let lim := min cp u
  let rec go (t acc : Nat) : Nat :=
    if t > lim then acc
    else
      let srcX := if t % 2 == 0 then x else x ^^^ p
      go (t + 1) (acc + chooseNat cp t * dp[srcX * wp1 + (u - t)]!)
  termination_by lim + 1 - t
  go 0 0

/-- Exact XOR-weight DP transition adding a coordinate bucket of size `cp` with label `p < m`. -/
def xorDpStep (m w p cp : Nat) (dp : Array Nat) : Array Nat :=
  if cp == 0 then dp
  else
    let wp1 := w + 1
    Array.ofFn fun (idx : Fin (m * wp1)) =>
      xorDpStepEntry w p cp dp (idx.1 / wp1) (idx.1 % wp1)

/-- Maximum weight-`w` vector count over all `m = 2^d` bucket-size partitions of `rem`
whose support mask has full affine rank `d + 1` over `𝔽₂`. -/
def maxWtCodimRec (d m w : Nat) : Nat → Nat → Nat → Array Nat → Nat
  | 0, _, _, _ => 0
  | 1, rem, mask, dp =>
    let p := m - 1
    let mask' := if rem > 0 then mask ||| (1 <<< p) else mask
    if affRankFull d mask' then xorDpStepEntry w p rem dp 0 w else 0
  | k + 2, rem, mask, dp =>
    let p := m - (k + 2)
    Nat.fold (rem + 1) (fun cp _ best =>
      let mask' := if cp > 0 then mask ||| (1 <<< p) else mask
      let dp' := xorDpStep m w p cp dp
      max best (maxWtCodimRec d m w (k + 1) (rem - cp) mask' dp')) 0

/-- Exact upper bound on weight-`w` vectors in an `𝔽₂`-subspace of `𝔽₂^a` of codimension `≥ d`
containing an odd-weight vector (`d ∈ {2, 3}`). -/
def maxWtCodimD (d a w : Nat) : Nat :=
  if a <= d || w > a then 0
  else
    let m := 1 <<< d
    let dp0 := (Array.replicate (m * (w + 1)) 0).set! 0 1
    maxWtCodimRec d m w m a 0 dp0

/-- Combined `𝔽₂`-subspace odd-weight cap: hyperplane counting (`codim ≥ 1`),
exact codimension-2 DP (`codim ≥ 2, a ≤ 20`), and exact codimension-3 DP (`codim ≥ 3, a ≤ 10`). -/
def subspaceOddWtCap (a codim w : Nat) : Nat :=
  let h := hyperplaneOddWtCap a codim w
  if w > a || w % 2 == 0 then 0
  else if codim >= 3 && a <= 10 && a >= 4 then
    min h (min (maxWtCodimD 2 a w) (maxWtCodimD 3 a w))
  else if codim >= 2 && a <= 20 && a >= 3 then
    min h (maxWtCodimD 2 a w)
  else h

/-! ## §3. Canonical Row Generation & Block Refinement -/

/-- Generate all canonical rows of weight `w` introducing `kNew` coordinates in `{u..u+kNew-1}`
(all `+1`) and `kOld = w - kNew` nonzeros in `{0..u-1}`, sorted strictly descending-lex. -/
def generateRows (ell u w kNew : Nat) : Array BitRow := Id.run do
  let kOld := w - kNew
  if kOld > u then return #[]
  let newMask : UInt32 :=
    if kNew == 0 then 0
    else (((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u
  let wtU : UInt32 := UInt32.ofNat w
  if kOld == 0 then
    return #[{ pos := newMask, neg := 0, wt := wtU }]
  if ell == 1 then
    let mut out : Array BitRow := #[]
    for m in [0 : kOld / 2 + 1] do
      let p := kOld - m
      let posOld : UInt32 := if p == 0 then 0 else ((1 : UInt32) <<< UInt32.ofNat p) - 1
      let negOld : UInt32 :=
        if m == 0 then 0 else (((1 : UInt32) <<< UInt32.ofNat m) - 1) <<< UInt32.ofNat p
      out := out.push { pos := posOld ||| newMask, neg := negOld, wt := wtU }
    return out
  -- General ell >= 2: emit strictly descending-lex directly (first nonzero in 0..u-1 is +1).
  let rec go (posIdx rem : Nat) (firstNz : Bool) (pMask nMask : UInt32)
      (acc : Array BitRow) : Array BitRow :=
    if rem == 0 then
      acc.push { pos := pMask ||| newMask, neg := nMask, wt := wtU }
    else if posIdx >= u then acc
    else if u - posIdx < rem then acc
    else
      let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat posIdx
      let acc1 := go (posIdx + 1) (rem - 1) true (pMask ||| bit) nMask acc
      let acc2 := if u - posIdx > rem then go (posIdx + 1) rem firstNz pMask nMask acc1 else acc1
      if firstNz then go (posIdx + 1) (rem - 1) true pMask (nMask ||| bit) acc2 else acc2
  termination_by u - posIdx
  return go 0 kOld false 0 0 #[]

/-- Precomputed descending-lex candidate buckets indexed by `(ell, u, kNew)`. -/
structure CandTable where
  ap1     : Nat
  buckets : Array (Array BitRow)
  deriving Inhabited

def CandTable.build (profile : Array Nat) (a : Nat) : CandTable := Id.run do
  let r := profile.size
  let ap1 := a + 1
  let mut buckets : Array (Array BitRow) := Array.replicate (r * ap1 * ap1) #[]
  for ell in [1 : r] do
    let w := profile[ell]!
    let minU := profile[0]!
    let mut sumPre := 0
    for i in [0 : ell] do sumPre := sumPre + profile[i]!
    let maxU := min sumPre a
    let mut remSum := 0
    for i in [ell + 1 : r] do remSum := remSum + profile[i]!
    for u in [minU : maxU + 1] do
      let minKNew := (a - u) - min (a - u) remSum
      let maxKNew := min w (a - u)
      for kNew in [minKNew : maxKNew + 1] do
        let idx := (ell * ap1 + u) * ap1 + kNew
        buckets := buckets.set! idx (generateRows ell u w kNew)
  return { ap1, buckets }

@[inline] def CandTable.get (ct : CandTable) (ell u kNew : Nat) : Array BitRow :=
  ct.buckets[(ell * ct.ap1 + u) * ct.ap1 + kNew]!

/-- Binary search for the first index `i` in descending-sorted `cands` with `prev >_lex cands[i]`. -/
@[inline] def findLexStart (cands : Array BitRow) (prev : BitRow) : Nat :=
  let rec go (lo hi : Nat) : Nat :=
    if lo >= hi then lo
    else
      let mid := (lo + hi) >>> 1
      if prev.gt cands[mid]! then go lo mid
      else go (mid + 1) hi
  termination_by hi - lo
  go 0 cands.size

/-- Refine column-equivalence blocks upon adding `br` introducing `kNew` new columns at `u`. -/
def refineBlocks (oldBlocks : Array UInt32) (br : BitRow) (u kNew : Nat) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.mkEmpty (oldBlocks.size + 3)
  let supp := br.pos ||| br.neg
  for m in oldBlocks do
    let bp := m &&& br.pos
    if popcount32 bp >= 2 then out := out.push bp
    let bn := m &&& br.neg
    if popcount32 bn >= 2 then out := out.push bn
    let bz := m &&& (~~~supp)
    if popcount32 bz >= 2 then out := out.push bz
  if kNew >= 2 then
    out := out.push ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u)
  return out

@[inline] def blocksOk (blocks : Array UInt32) (br : BitRow) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i >= blocks.size then true
    else if !br.sortedDescOnMask blocks[i]! then false
    else go (i + 1)
  termination_by blocks.size - i
  go 0

/-! ## §4. Exact Integer Bareiss Gram-Schmidt (`Int64`, Range-Guarded) -/

def GRAM_LIM : Int64 := 50000000
def GRAM_LIM_NAT : Nat := 50000000

/-- Compute exact `r_ℓ(br) = D_ℓ * ‖br_⊥^{(ℓ)}‖^2 = det(G(h_0..h_{ℓ-1}, br))`. -/
@[inline] def computeR (br : BitRow) (ell a : Nat) (dPrev uRows : Array Int64) : Int64 :=
  let rec go (i : Nat) (rv : Int64) : Int64 :=
    if i >= ell then rv
    else
      let proj := br.dotInt64 uRows (i * a)
      let di := dPrev[i]!
      let di1 := dPrev[i + 1]!
      let rv' := (di1 * rv - proj * proj) / di
      if rv' <= 0 then 0 else go (i + 1) rv'
  termination_by ell - i
  go 0 (Int64.ofNat br.wt.toNat)

/-- Exact Bareiss Gram-Schmidt push: computes `u_ℓ = D_ℓ * (h_ℓ)_⊥^{(ℓ)} ∈ ℤ^a` and
`D_{ℓ+1} = h_ℓ · u_ℓ`. Returns `none` if dependent or exceeds `GRAM_LIM`. -/
def pushOrthRow (br : BitRow) (ell a : Nat) (dPrev uRows : Array Int64) :
    Option (Int64 × Array Int64) := Id.run do
  let mut v : Array Int64 := Array.ofFn fun (c : Fin a) => br.entry c.1
  for i in [0 : ell] do
    let dot := br.dotInt64 uRows (i * a)
    let di := dPrev[i]!
    let di1 := dPrev[i + 1]!
    let base := i * a
    for c in [0 : a] do
      let num := di1 * v[c]! - dot * uRows[base + c]!
      v := v.set! c (num / di)
  let dNew := br.dotInt64 v 0
  if dNew <= 0 || dNew > GRAM_LIM then return none
  for c in [0 : a] do
    let x := v[c]!
    if x < -GRAM_LIM || x > GRAM_LIM then return none
  return some (dNew, v)

/-! ## §5. Exact 2-Row / 3-Row Ternary Sums -/

def buildPairs23 (brows : Array BitRow) (ell : Nat) : Array BitRow := Id.run do
  let mut out : Array BitRow := Array.mkEmpty 64
  if ell >= 2 then
    for i in [0 : ell] do
      let bi := brows[i]!
      for j in [i + 1 : ell] do
        let bj := brows[j]!
        match bi.ternarySumSigned bj false with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
        match bi.ternarySumSigned bj true with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
  if ell >= 3 then
    for i in [0 : ell] do
      let bi := brows[i]!
      for j in [i + 1 : ell] do
        let bj := brows[j]!
        for neg1 in #[false, true] do
          match bi.ternarySumSigned bj neg1 with
          | some s01 =>
            for k in [j + 1 : ell] do
              let bk := brows[k]!
              match s01.ternarySumSigned bk false with
              | some s3 => if s3.wt > 0 then out := out.push s3
              | none => pure ()
              match s01.ternarySumSigned bk true with
              | some s3 => if s3.wt > 0 then out := out.push s3
              | none => pure ()
          | none => pure ()
  return out

def buildNewPairs23 (brows : Array BitRow) (ell : Nat) (br : BitRow) (include3 : Bool) :
    Array BitRow := Id.run do
  let mut out : Array BitRow := Array.mkEmpty 64
  for j in [0 : ell] do
    let bj := brows[j]!
    match br.ternarySumSigned bj false with
    | some s => if s.wt > 0 then out := out.push s
    | none => pure ()
    match br.ternarySumSigned bj true with
    | some s => if s.wt > 0 then out := out.push s
    | none => pure ()
  if include3 && ell >= 2 then
    for j in [0 : ell] do
      let bj := brows[j]!
      for k in [j + 1 : ell] do
        let bk := brows[k]!
        for neg1 in #[false, true] do
          match bj.ternarySumSigned bk neg1 with
          | some sjk =>
            match br.ternarySumSigned sjk false with
            | some s3 => if s3.wt > 0 then out := out.push s3
            | none => pure ()
            match br.ternarySumSigned sjk true with
            | some s3 => if s3.wt > 0 then out := out.push s3
            | none => pure ()
          | none => pure ()
  return out

@[inline] def allPairOk (brows : Array BitRow) (ell : Nat) (br : BitRow) : Bool :=
  let rec go (j : Nat) : Bool :=
    if j >= ell then true
    else if !br.pairOk brows[j]! then false
    else go (j + 1)
  termination_by ell - j
  go 0

@[inline] def allPairOkOddMin (pairs : Array BitRow) (br : BitRow) (wMin : UInt32) : Bool :=
  let rec go (j : Nat) : Bool :=
    if j >= pairs.size then true
    else if !br.pairOkOddMin pairs[j]! wMin then false
    else go (j + 1)
  termination_by pairs.size - j
  go 0

/-! ## §6. Exact `𝔽₂`-Coset Riesz Pruning -/

def MAX_F2_RANK : Nat := 7

structure F2State where
  exact    : Bool
  ech      : Array UInt32
  piv      : Array UInt32
  odd      : Array UInt32
  even     : Array UInt32
  usedWt   : Array Nat
  curRiesz : Int64
  deriving Inhabited

@[inline] def f2Reduce (m : UInt32) (ech piv : Array UInt32) (rank : Nat) : UInt32 :=
  let rec go (i : Nat) (cur : UInt32) : UInt32 :=
    if i >= rank then cur
    else
      let cur' := if (cur &&& piv[i]!) != 0 then cur ^^^ ech[i]! else cur
      go (i + 1) cur'
  termination_by rank - i
  go 0 m

/-- Greedy upper bound on remaining Riesz mass from levels `startEll .. r - 1` (zero `while`). -/
def maxRemRiesz (startEll r a : Nat) (profile usedWt binomA : Array Nat) (fInt : Array Int64) :
    Int64 := Id.run do
  if startEll >= r then return 0
  let mut avail : Array Nat := Array.replicate (a + 1) 0
  for idx in [0 : (a + 1) / 2] do
    let u := 2 * idx + 3
    if u <= a then
      let used := usedWt[u]!
      let cap := binomA[u]!
      avail := avail.set! u (cap - min cap used)
  let mut capSum : Int64 := 0
  for m in [startEll : r] do
    let mut rem := 1 <<< (m - 1)
    let wStart := profile[m]!
    let nSteps := (a + 2 - min (a + 2) wStart) / 2
    for step in [0 : nSteps] do
      if rem > 0 then
        let w := wStart + 2 * step
        if w <= a then
          let av := avail[w]!
          let take := min rem av
          if take > 0 then
            capSum := capSum + Int64.ofNat take * fInt[w]!
            avail := avail.set! w (av - take)
            rem := rem - take
  return capSum

/-- Fast-path `𝔽₂`-coset Riesz filter on candidate `sc = supp(cand)`.
At the leaf level (`ell + 1 >= r`), performs zero array allocations. -/
@[inline] def f2CandRieszOk (sc : UInt32) (ell wMin r a : Nat) (f2 : F2State)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64) : Bool :=
  if !f2.exact || ell >= MAX_F2_RANK then true
  else if f2Reduce sc f2.ech f2.piv ell == 0 then true
  else if ell + 1 >= r then
    -- Zero-allocation leaf fast path (`maxRemRiesz = 0`)
    let nEven := 1 <<< (ell - 1)
    let rec goLeaf (k : Nat) (delta : Int64) : Int64 :=
      if k >= nEven then delta
      else
        let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
        let delta' := if wt >= wMin then delta + fInt[wt]! else delta
        goLeaf (k + 1) delta'
    termination_by nEven - k
    f2.curRiesz + goLeaf 0 0 > rieszRhs
  else Id.run do
    let nEven := 1 <<< (ell - 1)
    let mut delta : Int64 := 0
    let mut used := f2.usedWt
    for k in [0 : nEven] do
      let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
      used := used.set! wt (used[wt]! + 1)
      if wt >= wMin then delta := delta + fInt[wt]!
    let remCap := maxRemRiesz (ell + 1) r a profile used binomA fInt
    return f2.curRiesz + delta + remCap > rieszRhs

def f2PushAndCheck (sc : UInt32) (ell wEll r a : Nat) (f2 : F2State)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64) : Option F2State :=
  if !f2.exact || ell >= MAX_F2_RANK then
    some { f2 with exact := false }
  else
    let red := f2Reduce sc f2.ech f2.piv ell
    if red == 0 then some { f2 with exact := false }
    else Id.run do
      let nEven := 1 <<< (ell - 1)
      let mut delta : Int64 := 0
      let mut odd := f2.odd
      let mut even := f2.even
      let mut used := f2.usedWt
      for k in [0 : nEven] do
        let newOdd := sc ^^^ even[k]!
        let newEven := sc ^^^ odd[k]!
        odd := odd.set! (nEven + k) newOdd
        even := even.set! (nEven + k) newEven
        let wt := (popcount32 newOdd).toNat
        used := used.set! wt (used[wt]! + 1)
        if wt >= wEll then delta := delta + fInt[wt]!
      let ech := f2.ech.set! ell red
      let piv := f2.piv.set! ell ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 red))
      let curRiesz := f2.curRiesz + delta
      let remCap := maxRemRiesz (ell + 1) r a profile used binomA fInt
      if curRiesz + remCap <= rieszRhs then return none
      else return some { exact := true, ech, piv, odd, even, usedWt := used, curRiesz }

/-! ## §7. Exact Leaf Verification (Witness-Finder / Explicit-Checker Split) -/

def PIV_INV_LIM : Int64 := 1000000

/-- Heuristic witness finder: finds `r` pivot columns and computes `(pivCols, nonPiv, inv, dAbs)`
via Bareiss fraction-free Gauss-Jordan. Never unfolded in soundness proofs; its output is
explicitly verified by `verifyPivotInvInt64`. -/
def findPivotInverse (rows : Array BitRow) (r a : Nat) :
    Option (Array Nat × Array Nat × Array Int64 × Int64) := Id.run do
  let mut ge : Array Int64 := Array.replicate (r * a) 0
  for i in [0 : r] do
    let br := rows[i]!
    for c in [0 : a] do
      ge := ge.set! (i * a + c) (br.entry c)
  let mut pivCols : Array Nat := Array.mkEmpty r
  let mut isPiv : Array Bool := Array.replicate a false
  let mut rowIdx := 0
  let mut gePrev : Int64 := 1
  for col in [0 : a] do
    if rowIdx == r then break
    let mut pivOpt : Option Nat := none
    for rr in [rowIdx : r] do
      if ge[rr * a + col]! != 0 then
        pivOpt := some rr
        break
    match pivOpt with
    | none => pure ()
    | some p =>
      if p != rowIdx then
        for c in [col : a] do
          let tmp := ge[rowIdx * a + c]!
          ge := ge.set! (rowIdx * a + c) ge[p * a + c]!
          ge := ge.set! (p * a + c) tmp
      pivCols := pivCols.push col
      isPiv := isPiv.set! col true
      let pv := ge[rowIdx * a + col]!
      if gePrev == 1 then
        for rr in [rowIdx + 1 : r] do
          let f := ge[rr * a + col]!
          for c in [col + 1 : a] do
            ge := ge.set! (rr * a + c) (ge[rr * a + c]! * pv - f * ge[rowIdx * a + c]!)
      else
        for rr in [rowIdx + 1 : r] do
          let f := ge[rr * a + col]!
          for c in [col + 1 : a] do
            ge := ge.set! (rr * a + c) ((ge[rr * a + c]! * pv - f * ge[rowIdx * a + c]!) / gePrev)
      gePrev := pv
      rowIdx := rowIdx + 1
  if pivCols.size != r then return none

  let mut nonPiv : Array Nat := Array.mkEmpty (a - r)
  for c in [0 : a] do
    if !isPiv[c]! then nonPiv := nonPiv.push c

  let mut hi : Array Int64 := Array.replicate (r * r) 0
  let mut inv : Array Int64 := Array.replicate (r * r) 0
  for i in [0 : r] do
    let br := rows[i]!
    for j in [0 : r] do
      hi := hi.set! (i * r + j) (br.entry pivCols[j]!)
    inv := inv.set! (i * r + i) 1
  let mut prev : Int64 := 1
  for k in [0 : r] do
    if hi[k * r + k]! == 0 then
      let mut swapR : Option Nat := none
      for rr in [k + 1 : r] do
        if hi[rr * r + k]! != 0 then
          swapR := some rr
          break
      match swapR with
      | none => return none
      | some rr =>
        for j in [k : r] do
          let tmp := hi[k * r + j]!
          hi := hi.set! (k * r + j) hi[rr * r + j]!
          hi := hi.set! (rr * r + j) tmp
        for j in [0 : r] do
          let tmp := inv[k * r + j]!
          inv := inv.set! (k * r + j) inv[rr * r + j]!
          inv := inv.set! (rr * r + j) tmp
    let piv := hi[k * r + k]!
    for i in [0 : r] do
      if i != k then
        let mik := hi[i * r + k]!
        for j in [k + 1 : r] do
          hi := hi.set! (i * r + j) ((hi[i * r + j]! * piv - mik * hi[k * r + j]!) / prev)
        for j in [0 : r] do
          inv := inv.set! (i * r + j) ((inv[i * r + j]! * piv - mik * inv[k * r + j]!) / prev)
    prev := piv
  if prev == 0 then return none
  let dAbs : Int64 := if prev < 0 then -prev else prev
  if prev < 0 then
    for idx in [0 : r * r] do
      inv := inv.set! idx (-inv[idx]!)
  return some (pivCols, nonPiv, inv, dAbs)

/-- Explicit verification of pivot witness `(pivCols, nonPiv, inv, dAbs)`:
1. `r ≤ 7`, `a ≤ 20`, `pivCols ++ nonPiv` is a bijection onto `0..a-1`,
2. `0 < dAbs ≤ PIV_INV_LIM`, `∀ idx, |inv[idx]| ≤ PIV_INV_LIM` (guarantees zero `Int64` overflow),
3. `inv * H_piv == dAbs * I_r`. -/
def verifyPivotInvInt64 (rows : Array BitRow) (pivCols nonPiv : Array Nat) (inv : Array Int64)
    (dAbs : Int64) (r a : Nat) : Bool := Id.run do
  if r == 0 || r > 7 || a > 20 || r > a then return false
  if pivCols.size != r || nonPiv.size != a - r || inv.size != r * r then return false
  if dAbs <= 0 || dAbs > PIV_INV_LIM then return false
  let mut seen : Array Bool := Array.replicate a false
  for c in pivCols do
    if c >= a || seen[c]! then return false
    seen := seen.set! c true
  for c in nonPiv do
    if c >= a || seen[c]! then return false
    seen := seen.set! c true
  for idx in [0 : r * r] do
    let v := inv[idx]!
    if v < -PIV_INV_LIM || v > PIV_INV_LIM then return false
  for i in [0 : r] do
    for j in [0 : r] do
      let mut s : Int64 := 0
      let pc := pivCols[j]!
      for k in [0 : r] do
        s := s + inv[i * r + k]! * rows[k]!.entry pc
      let target : Int64 := if i == j then dAbs else 0
      if s != target then return false
  return true

/-- Check ternary span of `rows[0..r-1]` (`r ≤ 7`, `a ≤ 20`):
Returns `true` if the basis is STILL ADMITTED (or if witness check conservatively bails out);
returns `false` ONLY if PROVABLY REJECTED (wt ≤ 2, greediness violation, or Riesz `≤ rhs`). -/
def checkTernarySpanFast (rows : Array BitRow) (profile : Array Nat) (r a : Nat)
    (checkRiesz : Bool) (dNum dDen : Int64) : Bool := Id.run do
  if dNum < 0 || dNum > 20000 || dDen <= 0 || dDen > 10000 then return true
  let some (pivCols, nonPiv, inv, dAbs) := findPivotInverse rows r a | return true
  if !verifyPivotInvInt64 rows pivCols nonPiv inv dAbs r a then return true
  let nNonPiv := nonPiv.size

  -- Precompute adjH[i * nNonPiv + j] = ∑_k inv[i, k] * rows[k][nonPiv[j]]
  let mut adjH : Array Int64 := Array.replicate (r * nNonPiv) 0
  for i in [0 : r] do
    for j in [0 : nNonPiv] do
      let col := nonPiv[j]!
      let mut s : Int64 := 0
      for k in [0 : r] do
        s := s + inv[i * r + k]! * rows[k]!.entry col
      adjH := adjH.set! (i * nNonPiv + j) s

  let rieszTerm (wt : Nat) : Int64 :=
    let wi := Int64.ofNat wt
    let shift := UInt64.ofNat (a - wt)
    (2 * (dNum + wi * dDen)) * ((1 : UInt64) <<< shift).toInt64

  let checkGreedy (xiPos xiNeg : UInt32) (wt : Nat) : Bool := Id.run do
    for kRev in [0 : r] do
      let k := r - 1 - kRev
      let mut ck : Int64 := 0
      for i in [0 : r] do
        let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
        if (xiPos &&& bit) != 0 then ck := ck + inv[i * r + k]!
        else if (xiNeg &&& bit) != 0 then ck := ck - inv[i * r + k]!
      if ck != 0 then
        return wt >= profile[k]!
    return true

  let rieszRhs := dNum * ((1 : UInt64) <<< UInt64.ofNat a).toInt64

  if nNonPiv == 1 then
    let rec enum1 (pos : Nat) (firstNz : Bool) (wtXi : Nat) (xiP xiN : UInt32)
        (a0 rLhs : Int64) : Option Int64 :=
      if pos >= r then
        if !firstNz then some rLhs
        else
          let wt :=
            if a0 == 0 then wtXi
            else if a0 == dAbs || a0 == -dAbs then wtXi + 1
            else 0
          if wt == 0 then some rLhs
          else if wt <= 2 then none
          else if wt % 2 == 1 then
            if !checkGreedy xiP xiN wt then none
            else some (if checkRiesz then rLhs + rieszTerm wt else rLhs)
          else some (if checkRiesz then rLhs - rieszTerm wt else rLhs)
      else
        match enum1 (pos + 1) firstNz wtXi xiP xiN a0 rLhs with
        | none => none
        | some r1 =>
          let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
          let h0 := adjH[pos]!
          match enum1 (pos + 1) true (wtXi + 1) (xiP ||| bit) xiN (a0 + h0) r1 with
          | none => none
          | some r2 =>
            if firstNz then enum1 (pos + 1) true (wtXi + 1) xiP (xiN ||| bit) (a0 - h0) r2
            else some r2
    termination_by r - pos
    match enum1 0 false 0 0 0 0 0 with
    | none => return false
    | some rLhs => return if checkRiesz then rLhs > rieszRhs else true
  else if nNonPiv == 2 then
    let rec enum2 (pos : Nat) (firstNz : Bool) (wtXi : Nat) (xiP xiN : UInt32)
        (a0 a1 rLhs : Int64) : Option Int64 :=
      if pos >= r then
        if !firstNz then some rLhs
        else
          let w0 := if a0 == 0 then 0 else if a0 == dAbs || a0 == -dAbs then 1 else 99
          if w0 == 99 then some rLhs
          else
            let w1 := if a1 == 0 then 0 else if a1 == dAbs || a1 == -dAbs then 1 else 99
            if w1 == 99 then some rLhs
            else
              let wt := wtXi + w0 + w1
              if wt <= 2 then none
              else if wt % 2 == 1 then
                if !checkGreedy xiP xiN wt then none
                else some (if checkRiesz then rLhs + rieszTerm wt else rLhs)
              else some (if checkRiesz then rLhs - rieszTerm wt else rLhs)
      else
        match enum2 (pos + 1) firstNz wtXi xiP xiN a0 a1 rLhs with
        | none => none
        | some r1 =>
          let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
          let h0 := adjH[pos * 2]!
          let h1 := adjH[pos * 2 + 1]!
          match enum2 (pos + 1) true (wtXi + 1) (xiP ||| bit) xiN (a0 + h0) (a1 + h1) r1 with
          | none => none
          | some r2 =>
            if firstNz then enum2 (pos + 1) true (wtXi + 1) xiP (xiN ||| bit) (a0 - h0) (a1 - h1) r2
            else some r2
    termination_by r - pos
    match enum2 0 false 0 0 0 0 0 0 with
    | none => return false
    | some rLhs => return if checkRiesz then rLhs > rieszRhs else true
  else if nNonPiv == 3 then
    let rec enum3 (pos : Nat) (firstNz : Bool) (wtXi : Nat) (xiP xiN : UInt32)
        (a0 a1 a2 rLhs : Int64) : Option Int64 :=
      if pos >= r then
        if !firstNz then some rLhs
        else
          let w0 := if a0 == 0 then 0 else if a0 == dAbs || a0 == -dAbs then 1 else 99
          if w0 == 99 then some rLhs
          else
            let w1 := if a1 == 0 then 0 else if a1 == dAbs || a1 == -dAbs then 1 else 99
            if w1 == 99 then some rLhs
            else
              let w2 := if a2 == 0 then 0 else if a2 == dAbs || a2 == -dAbs then 1 else 99
              if w2 == 99 then some rLhs
              else
                let wt := wtXi + w0 + w1 + w2
                if wt <= 2 then none
                else if wt % 2 == 1 then
                  if !checkGreedy xiP xiN wt then none
                  else some (if checkRiesz then rLhs + rieszTerm wt else rLhs)
                else some (if checkRiesz then rLhs - rieszTerm wt else rLhs)
      else
        match enum3 (pos + 1) firstNz wtXi xiP xiN a0 a1 a2 rLhs with
        | none => none
        | some r1 =>
          let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
          let base := pos * 3
          let h0 := adjH[base]!; let h1 := adjH[base + 1]!; let h2 := adjH[base + 2]!
          match enum3 (pos + 1) true (wtXi + 1) (xiP ||| bit) xiN (a0 + h0) (a1 + h1) (a2 + h2) r1 with
          | none => none
          | some r2 =>
            if firstNz then
              enum3 (pos + 1) true (wtXi + 1) xiP (xiN ||| bit) (a0 - h0) (a1 - h1) (a2 - h2) r2
            else some r2
    termination_by r - pos
    match enum3 0 false 0 0 0 0 0 0 0 with
    | none => return false
    | some rLhs => return if checkRiesz then rLhs > rieszRhs else true
  else
    let rec enumGen (pos : Nat) (firstNz : Bool) (wtXi : Nat) (xiP xiN : UInt32)
        (acc : Array Int64) (rLhs : Int64) : Option (Array Int64 × Int64) :=
      if pos >= r then
        if !firstNz then some (acc, rLhs)
        else
          let wtOpt : Option Nat := Id.run do
            let mut wt := wtXi
            for j in [0 : nNonPiv] do
              let num := acc[j]!
              if num == 0 then pure ()
              else if num == dAbs || num == -dAbs then wt := wt + 1
              else return none
            return some wt
          match wtOpt with
          | none => some (acc, rLhs)
          | some wt =>
            if wt <= 2 then none
            else if wt % 2 == 1 then
              if !checkGreedy xiP xiN wt then none
              else some (acc, if checkRiesz then rLhs + rieszTerm wt else rLhs)
            else some (acc, if checkRiesz then rLhs - rieszTerm wt else rLhs)
      else
        match enumGen (pos + 1) firstNz wtXi xiP xiN acc rLhs with
        | none => none
        | some (acc1, r1) =>
          let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
          let base := pos * nNonPiv
          let accPos := Id.run do
            let mut v := acc1
            for j in [0 : nNonPiv] do v := v.set! j (v[j]! + adjH[base + j]!)
            return v
          match enumGen (pos + 1) true (wtXi + 1) (xiP ||| bit) xiN accPos r1 with
          | none => none
          | some (acc2, r2) =>
            if firstNz then
              let accNeg := Id.run do
                let mut v := acc2
                for j in [0 : nNonPiv] do v := v.set! j (v[j]! - 2 * adjH[base + j]!)
                return v
              match enumGen (pos + 1) true (wtXi + 1) xiP (xiN ||| bit) accNeg r2 with
              | none => none
              | some (acc3, r3) =>
                let accRest := Id.run do
                  let mut v := acc3
                  for j in [0 : nNonPiv] do v := v.set! j (v[j]! + adjH[base + j]!)
                  return v
                some (accRest, r3)
            else
              let accRest := Id.run do
                let mut v := acc2
                for j in [0 : nNonPiv] do v := v.set! j (v[j]! - adjH[base + j]!)
                return v
              some (accRest, r2)
    termination_by r - pos
    match enumGen 0 false 0 0 0 (Array.replicate nNonPiv 0) 0 with
    | none => return false
    | some (_, rLhs) => return if checkRiesz then rLhs > rieszRhs else true

/-- Heuristic witness finder for lattice saturation: computes unimodular column-HNF `(matM, bSat)`
such that `H = matM * bSat` with `matM` lower-triangular. Never unfolded in soundness proofs! -/
def computeSaturationWitness (rows : Array BitRow) (r a : Nat) :
    Option (Array (Array Int) × Array (Array Int)) := Id.run do
  let mut m : Array (Array Int) := Array.ofFn fun (i : Fin r) =>
    Array.ofFn fun (c : Fin a) => (rows[i.1]!.entry c.1).toInt
  let mut uinv : Array (Array Int) := Array.ofFn fun (i : Fin a) =>
    Array.ofFn fun (j : Fin a) => if i.1 == j.1 then (1 : Int) else 0
  for i in [0 : r] do
    let mut done := false
    for _ in [0 : 128] do
      if !done then
        let mut bestJ : Option Nat := none
        let mut bestV : Nat := 0
        for j in [i : a] do
          let v := (m[i]![j]!).natAbs
          if v > 0 && (bestJ.isNone || v < bestV) then
            bestV := v
            bestJ := some j
        match bestJ with
        | none => return none
        | some bj =>
          if bj != i then
            for rr in [0 : r] do
              let row := m[rr]!
              let tmp := row[i]!
              m := m.set! rr ((row.set! i row[bj]!).set! bj tmp)
            let tmpU := uinv[i]!
            uinv := uinv.set! i uinv[bj]!
            uinv := uinv.set! bj tmpU
          if m[i]![i]! < 0 then
            for rr in [0 : r] do
              let row := m[rr]!
              m := m.set! rr (row.set! i (-row[i]!))
            let rowU := uinv[i]!
            uinv := uinv.set! i (rowU.map (- ·))
          let piv := m[i]![i]!
          let mut allZero := true
          for j in [i + 1 : a] do
            let x := m[i]![j]!
            if x != 0 then
              let q0 := x / piv
              let q := if q0 == 0 then (if x > 0 then (1 : Int) else -1) else q0
              for rr in [0 : r] do
                let row := m[rr]!
                m := m.set! rr (row.set! j (row[j]! - q * row[i]!))
              let rowI := uinv[i]!
              let rowJ := uinv[j]!
              let mut newRowI := rowI
              for cc in [0 : a] do
                newRowI := newRowI.set! cc (newRowI[cc]! + q * rowJ[cc]!)
              uinv := uinv.set! i newRowI
              if m[i]![j]! != 0 then allZero := false
          if allZero then done := true
  let matM : Array (Array Int) := Array.ofFn fun (i : Fin r) =>
    Array.ofFn fun (j : Fin r) => m[i.1]![j.1]!
  let bSat : Array (Array Int) := Array.ofFn fun (i : Fin r) => uinv[i.1]!
  return some (matM, bSat)

/-- Explicit checker for a lower-triangular saturation witness `(matM, bSat)`:
checks `matM` is `r × r` lower-triangular, `detM = ∏ |matM[i,i]| > 1`, `detH < gMin * detM^2`,
and `H == matM * bSat`. Since `det(G(H)) = detM^2 * det(G(bSat))`, certifies `det(G(bSat)) < gMin`! -/
def verifySaturationWitness (rows : Array BitRow) (r a detH gMin : Nat)
    (matM bSat : Array (Array Int)) : Bool := Id.run do
  if gMin <= 1 || matM.size != r || bSat.size != r then return false
  for i in [0 : r] do
    if matM[i]!.size != r || bSat[i]!.size != a then return false
    for j in [i + 1 : r] do
      if matM[i]![j]! != 0 then return false
  let mut detM : Nat := 1
  for i in [0 : r] do
    detM := detM * matM[i]![i]!.natAbs
  if detM <= 1 then return false
  if detH >= gMin * detM * detM then return false
  for i in [0 : r] do
    let br := rows[i]!
    for c in [0 : a] do
      let mut s : Int := 0
      for k in [0 : r] do
        s := s + matM[i]![k]! * bSat[k]![c]!
      if s != (br.entry c).toInt then return false
  return true

def checkSaturationLt (rows : Array BitRow) (r a detH gMin : Nat) : Bool :=
  if gMin <= 1 then false
  else
    match computeSaturationWitness rows r a with
    | none => false
    | some (matM, bSat) => verifySaturationWitness rows r a detH gMin matM bSat

/-- Orbit kernel key for refuting an admitted leaf `H`:
`ker` is a pre-verified `(a - r) × a` integer kernel basis whose orbit has been refuted by a
sound `TernaryRieszSOSCert`. -/
structure OrbitMatchKey where
  ker : Array (Array Int)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verify that `(perm, signs)` is a valid signed permutation on `0..a-1` satisfying
`∀ k < r, ∀ d < ker.size, ∑ c < a, H[k][c] * signs[c] * ker[d][perm[c]] = 0`. -/
def verifyOrbitMatch (rows : Array BitRow) (r a : Nat) (ker : Array (Array Int))
    (perm : Array Nat) (signs : Array Int) : Bool := Id.run do
  if perm.size != a || signs.size != a || ker.size == 0 then return false
  let mut seen : Array Bool := Array.replicate a false
  for c in [0 : a] do
    let p := perm[c]!
    if p >= a || seen[p]! then return false
    seen := seen.set! p true
    let s := signs[c]!
    if s != 1 && s != -1 then return false
  for k in [0 : r] do
    let br := rows[k]!
    for d in [0 : ker.size] do
      let kd := ker[d]!
      if kd.size != a then return false
      let mut sum : Int := 0
      for c in [0 : a] do
        let hkc := (br.entry c).toInt
        if hkc != 0 then
          sum := sum + hkc * signs[c]! * kd[perm[c]!]!
      if sum != 0 then return false
  return true

/-- Heuristic witness finder for signed permutation matching leaf `H` to `ker`.
Never unfolded in soundness proofs; output is verified by `verifyOrbitMatch`. -/
def findOrbitMatchWitness (rows : Array BitRow) (r a : Nat) (ker : Array (Array Int)) :
    Option (Array Nat × Array Int) := Id.run do
  let dKer := ker.size
  if dKer == 0 then return none
  let mut finishAt : Array (Array Nat) := Array.replicate a #[]
  for k in [0 : r] do
    let sup := rows[k]!.supp
    if sup != 0 then
      let mx := msbIdx32 sup
      if mx < a then
        finishAt := finishAt.set! mx (finishAt[mx]!.push k)
  let rec backtrack (col : Nat) (usedMask : UInt32) (perm : Array Nat) (signs : Array Int) :
      Option (Array Nat × Array Int) :=
    if col >= a then
      if verifyOrbitMatch rows r a ker perm signs then some (perm, signs) else none
    else Id.run do
      let finRows := finishAt[col]!
      for p in [0 : a] do
        let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat p
        if (usedMask &&& bit) == 0 then
          let perm' := perm.set! col p
          for s in #[(1 : Int), -1] do
            let signs' := signs.set! col s
            let mut ok := true
            for k in finRows do
              let br := rows[k]!
              for d in [0 : dKer] do
                let kd := ker[d]!
                let mut sum : Int := 0
                for c in [0 : col + 1] do
                  let hkc := (br.entry c).toInt
                  if hkc != 0 then
                    sum := sum + hkc * signs'[c]! * kd[perm'[c]!]!
                if sum != 0 then
                  ok := false
                  break
              if !ok then break
            if ok then
              match backtrack (col + 1) (usedMask ||| bit) perm' signs' with
              | some wit => return some wit
              | none => pure ()
      return none
  termination_by a - col
  return backtrack 0 0 (Array.replicate a 0) (Array.replicate a 1)

def findAndVerifyOrbitMatch (rows : Array BitRow) (r a : Nat) (ker : Array (Array Int)) : Bool :=
  match findOrbitMatchWitness rows r a ker with
  | none => false
  | some (perm, signs) => verifyOrbitMatch rows r a ker perm signs

def matchesAnyOrbit (rows : Array BitRow) (r a : Nat) (certs : Array OrbitMatchKey) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i >= certs.size then false
    else if findAndVerifyOrbitMatch rows r a certs[i]!.ker then true
    else go (i + 1)
  termination_by certs.size - i
  go 0

/-! ## §8. Core DFS Engine (Total Structural Recursion on `fuel`) -/

structure AvailCand where
  br   : BitRow
  rVal : Int64
  deriving Inhabited

structure ProfileShared where
  n        : Nat
  r        : Nat
  a        : Nat
  gMin     : Nat
  gMinI64  : Int64
  dNum     : Int64
  dDen     : Int64
  profile  : Array Nat
  remProds : Array Nat
  eqStart  : Nat
  cands    : CandTable
  fInt     : Array Int64
  binomA   : Array Nat
  rieszRhs : Int64
  certs    : Array OrbitMatchKey
  deriving Inhabited

structure DfsState where
  brows  : Array BitRow
  kNews  : Array Nat
  uCurr  : Nat
  dPrev  : Array Int64
  uRows  : Array Int64
  blocks : Array UInt32
  f2     : F2State
  deriving Inhabited

/-- Evaluate a leaf basis `rows` with exact Gram determinant `detH = r_{r-1}(last)`.
Returns `true` iff the leaf is PROVABLY ELIMINATED (`detH < gMin`, rejected by ternary span/Riesz,
saturated `g_sat < gMin`, OR matched to a pre-verified orbit refutation certificate). -/
@[inline] def evalLeaf (sh : ProfileShared) (brows : Array BitRow) (detH : Int64) : Bool :=
  if detH < sh.gMinI64 then true
  else if !checkTernarySpanFast brows sh.profile sh.r sh.a true sh.dNum sh.dDen then true
  else if checkSaturationLt brows sh.r sh.a detH.toInt.toNat sh.gMin then true
  else if sh.certs.size > 0 && matchesAnyOrbit brows sh.r sh.a sh.certs then true
  else false

/-- Insert `val` into descending top-`k` array `top[0..k-1]` (zero `while`). -/
@[inline] def insertTopK (top : Array Int64) (k : Nat) (val : Int64) : Array Int64 :=
  if k == 0 || val <= top[k - 1]! then top
  else
    let rec go (pos : Nat) (t : Array Int64) : Array Int64 :=
      match pos with
      | 0 => t.set! 0 val
      | pos' + 1 =>
        if val > t[pos']! then
          go pos' (t.set! (pos' + 1) t[pos']!)
        else
          t.set! (pos' + 1) val
    go (k - 1) top

@[inline] def prodTopNat (top : Array Int64) (k : Nat) : Nat := Id.run do
  let mut p : Nat := 1
  for i in [0 : k] do
    let v := top[i]!
    if v <= 0 then return 0
    p := p * v.toInt.toNat
  return p

@[inline] def powNat (b e : Nat) : Nat :=
  let rec go (e acc : Nat) : Nat :=
    match e with
    | 0 => acc
    | e' + 1 => go e' (acc * b)
  go e 1

/-- Forward-checked equal-weight suffix search when `uCurr == a`, `ell ≥ 2`, and all remaining
rows have equal weight `w = profile[ell]`.
Always enters with strictly descending-lex `avail` (`sliceLex = true`).
Structurally recursive on `fuel` (conservatively returns `false` on `fuel = 0`). -/
def searchEqTail (fuel ell : Nat) (sh : ProfileShared) (st : DfsState)
    (avail : Array AvailCand) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 => Id.run do
    let r := sh.r
    let a := sh.a
    let rem := r - ell
    let m := avail.size
    if m < rem then return true
    let w := sh.profile[ell]!
    let wU : UInt32 := UInt32.ofNat w

    -- Fast path for final row (rem == 1): `item.rVal` IS the exact full Gram determinant `det(G(H))`!
    if rem == 1 then
      let checkBlocks := st.blocks.size > 0
      let mut brows := st.brows
      for item in avail do
        if item.rVal >= sh.gMinI64 then
          if !checkBlocks || blocksOk st.blocks item.br then
            if f2CandRieszOk item.br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs then
              brows := brows.set! ell item.br
              if !evalLeaf sh brows item.rVal then
                return false
      return true

    let need := rem - 1
    let dCurr := st.dPrev[ell]!
    let dCurrNat := dCurr.toInt.toNat
    let dPowRemM1 := powNat dCurrNat (rem - 1)
    let dPowNeedM1 := powNat dCurrNat (need - 1)
    let rhsRem := sh.gMin * dPowRemM1

    -- Dynamic exact-integer Hadamard suffix upper bounds on descending-lex `avail`
    let mut sufNeed : Array Nat := Array.replicate m 0
    let mut sufNeedM1 : Array Nat := Array.replicate m 1
    let mut top := Array.replicate need (0 : Int64)
    for idxRev in [0 : m] do
      let i := m - 1 - idxRev
      let pm1 := prodTopNat top (need - 1)
      let pn := pm1 * (if top[need - 1]! <= 0 then 0 else top[need - 1]!.toInt.toNat)
      sufNeed := sufNeed.set! i pn
      sufNeedM1 := sufNeedM1.set! i pm1
      top := insertTopK top need avail[i]!.rVal

    let maxI := m - need
    let doPrefix := ell < r - 1

    for i in [0 : maxI] do
      let item := avail[i]!
      let spNeed := sufNeed[i]!
      let spNeedM1 := sufNeedM1[i]!
      if item.rVal <= 0 || item.rVal.toInt.toNat * spNeed < rhsRem then
        continue
      if st.blocks.size > 0 && !blocksOk st.blocks item.br then
        continue
      let some (dNew, uNew) := pushOrthRow item.br ell a st.dPrev st.uRows | return false
      if dNew.toInt.toNat * spNeed < rhsRem then
        continue
      let some f2New := f2PushAndCheck item.br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs
        | continue

      let browsNew := st.brows.set! ell item.br
      let remCands := m - 1 - i
      if doPrefix && remCands > 192 then
        if !checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen then
          continue

      let include3 := need == 1 || remCands <= 128
      let newPairs := buildNewPairs23 st.brows ell item.br include3
      let dNewNat := dNew.toInt.toNat
      let maxRNew := dNewNat * w
      let rhsNextSingle := sh.gMin * dPowNeedM1
      let nextRThreshNat :=
        if spNeedM1 == 0 then maxRNew + 1
        else min ((rhsNextSingle + spNeedM1 - 1) / spNeedM1) (maxRNew + 1)
      if nextRThreshNat > maxRNew then continue
      let nextRThresh : Int64 := Int64.ofNat nextRThreshNat
      let rhsNextGroup := sh.gMin * powNat dNewNat (need - 1)
      let checkF2Next := f2New.exact && (ell + 1) < MAX_F2_RANK

      let mut nextAvail : Array AvailCand := Array.mkEmpty remCands
      let mut nextTop := Array.replicate need (0 : Int64)
      for j in [i + 1 : m] do
        let c := avail[j]!
        let proj := c.br.dotInt64 uNew 0
        let rNew := (dNew * c.rVal - proj * proj) / dCurr
        if rNew >= nextRThresh && rNew > 0 then
          if c.br.pairOk item.br then
            if allPairOkOddMin newPairs c.br wU then
              if !checkF2Next || f2CandRieszOk c.br.supp (ell + 1) w r a f2New sh.profile sh.binomA sh.fInt sh.rieszRhs then
                nextTop := insertTopK nextTop need rNew
                nextAvail := nextAvail.push { br := c.br, rVal := rNew }

      if nextAvail.size < need then continue
      if prodTopNat nextTop need < rhsNextGroup then continue

      if doPrefix && remCands <= 192 then
        if !checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen then
          continue

      let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item.br a 0 else st.blocks
      let dPrevNew := st.dPrev.set! (ell + 1) dNew
      let mut uRowsNew := st.uRows
      for c in [0 : a] do uRowsNew := uRowsNew.set! (ell * a + c) uNew[c]!
      let stNew : DfsState := {
        brows := browsNew
        kNews := st.kNews.set! ell 0
        uCurr := a
        dPrev := dPrevNew
        uRows := uRowsNew
        blocks := blocksNew
        f2 := f2New
      }
      if !searchEqTail fuel' (ell + 1) sh stNew nextAvail then
        return false
    return true

/-- General DFS recursion for level `ell`. Structurally recursive on `fuel`.
Returns `true` iff EVERY leaf in subtree is eliminated. -/
def searchRec (fuel ell : Nat) (sh : ProfileShared) (st : DfsState) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 => Id.run do
    let r := sh.r
    let a := sh.a
    if ell == r then
      if st.uCurr != a then return true
      return evalLeaf sh st.brows st.dPrev[r]!

    let w := sh.profile[ell]!
    let wU : UInt32 := UInt32.ofNat w
    let u := st.uCurr
    let remProd := sh.remProds[ell]!
    let maxRv := GRAM_LIM_NAT * w
    let rThreshNat := min ((sh.gMin + remProd - 1) / remProd) (maxRv + 1)
    if rThreshNat > maxRv then return true
    let rThresh : Int64 := Int64.ofNat rThreshNat
    let pairs2 := buildPairs23 st.brows ell

    -- Transition into forward-checked equal-weight suffix search when `u == a`, `ell >= 2`, `ell >= eqStart`
    if u == a && ell >= 2 && ell >= sh.eqStart && ell + 2 <= r then
      let cands := sh.cands.get ell a 0
      let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && st.kNews[ell - 1]! == 0
      let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      let rem := r - ell
      let dCurrNat := st.dPrev[ell]!.toInt.toNat
      let rhsRem := sh.gMin * powNat dCurrNat (rem - 1)
      let mut avail0 : Array AvailCand := Array.mkEmpty (cands.size - startIdx)
      let mut top := Array.replicate rem (0 : Int64)
      for ci in [startIdx : cands.size] do
        let br := cands[ci]!
        let rv := computeR br ell a st.dPrev st.uRows
        if rv >= rThresh && rv > 0 then
          if allPairOk st.brows ell br then
            if allPairOkOddMin pairs2 br wU then
              if f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs then
                top := insertTopK top rem rv
                avail0 := avail0.push { br, rVal := rv }
      if avail0.size < rem then return true
      if prodTopNat top rem < rhsRem then return true
      return searchEqTail rem ell sh st avail0

    let mut remMaxSum := 0
    for i in [ell + 1 : r] do remMaxSum := remMaxSum + sh.profile[i]!
    let minKNew := (a - u) - min (a - u) remMaxSum
    let maxKNew := min w (a - u)
    let doPrefix := ell >= 1 && ell < r - 1

    for kNew in [minKNew : maxKNew + 1] do
      let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! &&
                        kNew == 0 && st.kNews[ell - 1]! == 0
      let cands := sh.cands.get ell u kNew
      let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      let uNext := u + kNew
      for ci in [startIdx : cands.size] do
        let br := cands[ci]!
        if ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br then
          continue
        let rv := computeR br ell a st.dPrev st.uRows
        if rv < rThresh || rv <= 0 then
          continue
        if !allPairOk st.brows ell br then
          continue
        if !allPairOkOddMin pairs2 br wU then
          continue
        if !f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs then
          continue

        let browsNew := st.brows.set! ell br
        if ell + 1 == r then
          if uNext == a then
            if !evalLeaf sh browsNew rv then
              return false
          continue

        let some (dNew, uNew) := pushOrthRow br ell a st.dPrev st.uRows | return false
        if dNew < rThresh then continue
        let some f2New := f2PushAndCheck br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs
          | continue
        let blocksNew := refineBlocks st.blocks br u kNew
        if doPrefix then
          if !checkTernarySpanFast browsNew sh.profile (ell + 1) uNext false sh.dNum sh.dDen then
            continue

        let dPrevNew := st.dPrev.set! (ell + 1) dNew
        let mut uRowsNew := st.uRows
        for c in [0 : a] do uRowsNew := uRowsNew.set! (ell * a + c) uNew[c]!
        let stNew : DfsState := {
          brows := browsNew
          kNews := st.kNews.set! ell kNew
          uCurr := uNext
          dPrev := dPrevNew
          uRows := uRowsNew
          blocks := blocksNew
          f2 := f2New
        }
        if !searchRec fuel' (ell + 1) sh stNew then
          return false
    return true

/-- Build `ProfileShared` and initial level-1 `DfsState` (`h_0 = (1^{w_0}, 0^{a - w_0})`). -/
def initProfile (n r a gMin dNum dDen : Nat) (profile : Array Nat)
    (certs : Array OrbitMatchKey) : ProfileShared × DfsState := Id.run do
  let mut remProds : Array Nat := Array.replicate r 1
  for ell in [0 : r] do
    let mut p := 1
    for i in [ell + 1 : r] do p := p * profile[i]!
    remProds := remProds.set! ell p
  let mut eqStart := r - 1
  let lastW := profile[r - 1]!
  for step in [0 : r - 1] do
    let idx := r - 2 - step
    if eqStart == idx + 1 && profile[idx]! == lastW then
      eqStart := idx
  let dNumI := Int64.ofNat dNum
  let dDenI := Int64.ofNat dDen
  let mut fInt : Array Int64 := Array.replicate (a + 1) 0
  let mut binomA : Array Nat := Array.replicate (a + 1) 0
  let codimR := a - min a r
  for u in [0 : a + 1] do
    if u >= 3 && u % 2 == 1 then
      binomA := binomA.set! u (subspaceOddWtCap a codimR u)
      let term := (2 * (dNumI + Int64.ofNat u * dDenI)) *
                  ((1 : UInt64) <<< UInt64.ofNat (a - u)).toInt64
      fInt := fInt.set! u term
  let rieszRhs := dNumI * ((1 : UInt64) <<< UInt64.ofNat a).toInt64
  let cands := CandTable.build profile a
  let sh : ProfileShared := {
    n, r, a, gMin
    gMinI64 := Int64.ofNat gMin
    dNum := dNumI, dDen := dDenI
    profile, remProds, eqStart, cands, fInt, binomA, rieszRhs, certs
  }
  let w0 := profile[0]!
  let s0Mask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat w0) - 1
  let br0 : BitRow := { pos := s0Mask, neg := 0, wt := UInt32.ofNat w0 }
  let mut brows := Array.replicate r default
  brows := brows.set! 0 br0
  let mut kNews := Array.replicate r 0
  kNews := kNews.set! 0 w0
  let mut dPrev := Array.replicate (r + 1) (1 : Int64)
  dPrev := dPrev.set! 1 (Int64.ofNat w0)
  let mut uRows := Array.replicate (r * a) (0 : Int64)
  for c in [0 : w0] do uRows := uRows.set! c 1
  let blocks : Array UInt32 := if w0 >= 2 then #[s0Mask] else #[]
  let mut ech := Array.replicate r (0 : UInt32)
  ech := ech.set! 0 s0Mask
  let mut piv := Array.replicate r (0 : UInt32)
  piv := piv.set! 0 ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 s0Mask))
  let mut odd := Array.replicate 64 (0 : UInt32)
  odd := odd.set! 0 s0Mask
  let even := Array.replicate 64 (0 : UInt32)
  let mut usedWt := Array.replicate (a + 1) 0
  usedWt := usedWt.set! w0 1
  let f2 : F2State := { exact := true, ech, piv, odd, even, usedWt, curRiesz := fInt[w0]! }
  let st0 : DfsState := { brows, kNews, uCurr := w0, dPrev, uRows, blocks, f2 }
  return (sh, st0)

/-- Expand prefix tasks down to depth `splitEll` for deterministic sharding across CPU cores.
Structurally recursive on `fuel`. -/
def expandTasks (fuel ell splitEll : Nat) (sh : ProfileShared) (st : DfsState)
    (acc : Array (Nat × DfsState)) : Option (Array (Nat × DfsState)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => Id.run do
    if ell == splitEll || ell == sh.r then
      return some (acc.push (ell, st))
    let r := sh.r
    let a := sh.a
    let w := sh.profile[ell]!
    let wU : UInt32 := UInt32.ofNat w
    let u := st.uCurr
    let remProd := sh.remProds[ell]!
    let maxRv := GRAM_LIM_NAT * w
    let rThreshNat := min ((sh.gMin + remProd - 1) / remProd) (maxRv + 1)
    if rThreshNat > maxRv then return some acc
    let rThresh : Int64 := Int64.ofNat rThreshNat
    let pairs2 := buildPairs23 st.brows ell
    let mut remMaxSum := 0
    for i in [ell + 1 : r] do remMaxSum := remMaxSum + sh.profile[i]!
    let minKNew := (a - u) - min (a - u) remMaxSum
    let maxKNew := min w (a - u)
    let mut tasks := acc
    for kNew in [minKNew : maxKNew + 1] do
      let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! &&
                        kNew == 0 && st.kNews[ell - 1]! == 0
      let cands := sh.cands.get ell u kNew
      let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      let uNext := u + kNew
      for ci in [startIdx : cands.size] do
        let br := cands[ci]!
        if ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br then continue
        let rv := computeR br ell a st.dPrev st.uRows
        if rv < rThresh || rv <= 0 then continue
        if !allPairOk st.brows ell br then continue
        if !allPairOkOddMin pairs2 br wU then continue
        if !f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs then continue
        let some (dNew, uNew) := pushOrthRow br ell a st.dPrev st.uRows | return none
        if dNew < rThresh then continue
        let some f2New := f2PushAndCheck br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs
          | continue
        let browsNew := st.brows.set! ell br
        if !checkTernarySpanFast browsNew sh.profile (ell + 1) uNext false sh.dNum sh.dDen then
          continue
        let blocksNew := if ell + 1 < r then refineBlocks st.blocks br u kNew else st.blocks
        let dPrevNew := st.dPrev.set! (ell + 1) dNew
        let mut uRowsNew := st.uRows
        for c in [0 : a] do uRowsNew := uRowsNew.set! (ell * a + c) uNew[c]!
        let stNew : DfsState := {
          brows := browsNew
          kNews := st.kNews.set! ell kNew
          uCurr := uNext
          dPrev := dPrevNew
          uRows := uRowsNew
          blocks := blocksNew
          f2 := f2New
        }
        match expandTasks fuel' (ell + 1) splitEll sh stNew tasks with
        | none => return none
        | some tasks' => tasks := tasks'
    return some tasks

/-- Parameter sanity guard ensuring zero `Int64` wraparound across all arithmetic paths. -/
def validProfileParams (r a gMin dNum dDen : Nat) (profile : Array Nat) : Bool := Id.run do
  if r == 0 || r > 7 || r >= a || a > 20 || profile.size != r then return false
  if gMin == 0 || gMin > 1000000000 || dNum > 20000 || dDen == 0 || dDen > 10000 then return false
  for i in [0 : r] do
    let wi := profile[i]!
    if wi < 3 || wi > a || wi % 2 == 0 then return false
    if i > 0 && profile[i - 1]! > wi then return false
  return true

/-- Entry point 1: Verify an entire profile in one call. -/
def checkProfile (n r a gMin dNum dDen : Nat) (profile : Array Nat)
    (certs : Array OrbitMatchKey := #[]) : Bool :=
  if !validProfileParams r a gMin dNum dDen profile then false
  else
    let (sh, st0) := initProfile n r a gMin dNum dDen profile certs
    searchRec (r + 1) 1 sh st0

/-- Count expanded tasks at `splitEll` (used to emit balanced shard ranges). -/
def countProfileTasks (n r a gMin dNum dDen : Nat) (profile : Array Nat) (splitEll : Nat) : Nat :=
  if !validProfileParams r a gMin dNum dDen profile then 0
  else
    let (sh, st0) := initProfile n r a gMin dNum dDen profile #[]
    match expandTasks (r + 1) 1 splitEll sh st0 #[] with
    | none => 0
    | some tasks => tasks.size

/-- Entry point 2: Verify tasks `[taskLo, taskHi)` of a profile expanded to `splitEll`. -/
def checkProfileTaskRange (n r a gMin dNum dDen : Nat) (profile : Array Nat)
    (splitEll taskLo taskHi : Nat) (certs : Array OrbitMatchKey := #[]) : Bool :=
  if !validProfileParams r a gMin dNum dDen profile then false
  else
    let (sh, st0) := initProfile n r a gMin dNum dDen profile certs
    match expandTasks (r + 1) 1 splitEll sh st0 #[] with
    | none => false
    | some tasks => Id.run do
      let hi := min taskHi tasks.size
      for idx in [taskLo : hi] do
        let (startEll, st) := tasks[idx]!
        if !searchRec (r + 1) startEll sh st then
          return false
      return true

/-! ## §9. Exact Rational Ternary-SOS Riesz-Positivstellensatz Orbit Refutation Verifier -/

/-- Exact rational pair `(num, den)` with `den > 0` (pure `Init`, zero Mathlib). -/
structure RatQ where
  num : Int
  den : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

@[inline] def RatQ.mkNorm (n : Int) (d : Nat) : RatQ :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

@[inline] def RatQ.zero : RatQ := ⟨0, 1⟩
@[inline] def RatQ.one : RatQ := ⟨1, 1⟩
@[inline] def RatQ.ofInt (n : Int) : RatQ := ⟨n, 1⟩

@[inline] def RatQ.add (x y : RatQ) : RatQ :=
  RatQ.mkNorm (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den)

@[inline] def RatQ.sub (x y : RatQ) : RatQ :=
  RatQ.mkNorm (x.num * (y.den : Int) - y.num * (x.den : Int)) (x.den * y.den)

@[inline] def RatQ.mul (x y : RatQ) : RatQ :=
  RatQ.mkNorm (x.num * y.num) (x.den * y.den)

@[inline] def RatQ.neg (x : RatQ) : RatQ :=
  ⟨-x.num, x.den⟩

@[inline] def RatQ.le (x y : RatQ) : Bool :=
  decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int))

@[inline] def RatQ.lt (x y : RatQ) : Bool :=
  decide (x.num * (y.den : Int) < y.num * (x.den : Int))

@[inline] def RatQ.eq (x y : RatQ) : Bool :=
  x.den > 0 && y.den > 0 && decide (x.num * (y.den : Int) = y.num * (x.den : Int))

/-- Exact rational weighted sum-of-squares term `d * |∑_j c_j e^{2π i (m_j · u)}|^2` with `d ≥ 0`
and integer coefficients `c_j ∈ ℤ`. -/
structure SOSTermQ where
  weight : RatQ
  terms  : Array (Array Int × Int)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete exact rational certificate for our Ternary-SOS Riesz-Positivstellensatz refutation
of a relation lattice orbit `(r, a, ker)` inside `n` runners (`a ≤ n`).
`fgTern` holds `(h, f_h, g_h)` sorted strictly ascending by `vecLtI` (canonical ternary `h`). -/
structure TernaryRieszSOSCert where
  ker     : Array (Array Int)
  kPivots : Array Nat
  kAInv   : Array (Array Int)
  kDet    : Int
  xHi     : RatQ
  yCut    : RatQ
  tVal    : RatQ
  fgTern  : Array (Array Int × RatQ × RatQ)
  sosF    : Array SOSTermQ
  sosG    : Array SOSTermQ
  strips  : Array (Array SOSTermQ × Array SOSTermQ)
  deriving BEq, DecidableEq, Repr, Inhabited

def vecAddI (u v : Array Int) : Array Int :=
  Array.ofFn fun (i : Fin u.size) => u[i.1]! + v[i.1]!

def vecSubI (u v : Array Int) : Array Int :=
  Array.ofFn fun (i : Fin u.size) => u[i.1]! - v[i.1]!

def vecNegI (u : Array Int) : Array Int :=
  u.map (- ·)

def isZeroVecI (u : Array Int) : Bool :=
  u.all (· == 0)

def kerMulVec (ker : Array (Array Int)) (h : Array Int) : Array Int :=
  Array.ofFn fun (d : Fin ker.size) => Id.run do
    let kd := ker[d.1]!
    let mut s : Int := 0
    for c in [0 : h.size] do
      s := s + kd[c]! * h[c]!
    return s

def vecLtI (u v : Array Int) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i >= u.size then false
    else if u[i]! < v[i]! then true
    else if u[i]! > v[i]! then false
    else go (i + 1)
  termination_by u.size - i
  go 0

/-- Combine duplicate frequency keys in a `List.mergeSort`-sorted `(freq, coeff)` list, dropping zeros. -/
def normalizePoly (ps : Array (Array Int × RatQ)) : Array (Array Int × RatQ) := Id.run do
  let sorted := (ps.toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray
  let mut out : Array (Array Int × RatQ) := Array.mkEmpty sorted.size
  for (fr, c) in sorted do
    if c.num != 0 then
      if out.size > 0 && out[out.size - 1]!.1 == fr then
        let prev := out[out.size - 1]!.2
        let sum := prev.add c
        if sum.num == 0 then out := out.pop
        else out := out.set! (out.size - 1) (fr, sum)
      else
        out := out.push (fr, c)
  return out

def expandSOSTerms (dKer : Nat) (sos : Array SOSTermQ) : Array (Array Int × RatQ) := Id.run do
  let mut acc : Array (Array Int × RatQ) := #[]
  for st in sos do
    let w := st.weight
    if w.num != 0 then
      let ts := st.terms
      let mut termAcc : Array (Array Int × Int) := Array.mkEmpty (ts.size * ts.size)
      for i in [0 : ts.size] do
        let (mi, ci) := ts[i]!
        for j in [0 : ts.size] do
          let (mj, cj) := ts[j]!
          if mi.size == dKer && mj.size == dKer then
            let prod := ci * cj
            if prod != 0 then
              termAcc := termAcc.push (vecSubI mi mj, prod)
      let sorted := (termAcc.toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray
      let mut curFr : Array Int := #[]
      let mut curSum : Int := 0
      let mut hasCur := false
      for (fr, v) in sorted do
        if hasCur && curFr == fr then
          curSum := curSum + v
        else
          if hasCur && curSum != 0 then
            acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
          curFr := fr
          curSum := v
          hasCur := true
      if hasCur && curSum != 0 then
        acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
  return normalizePoly acc

def mulCosSubYCut (ki : Array Int) (yCut : RatQ) (poly : Array (Array Int × RatQ)) :
    Array (Array Int × RatQ) := Id.run do
  let half : RatQ := ⟨1, 2⟩
  let negY := yCut.neg
  let mut acc : Array (Array Int × RatQ) := Array.mkEmpty (poly.size * 3)
  for (fr, c) in poly do
    let ch := c.mul half
    acc := acc.push (vecAddI fr ki, ch)
    acc := acc.push (vecSubI fr ki, ch)
    acc := acc.push (fr, c.mul negY)
  return normalizePoly acc

def polyEq (p q : Array (Array Int × RatQ)) : Bool :=
  let pn := normalizePoly p
  let qn := normalizePoly q
  if pn.size != qn.size then false
  else Id.run do
    for i in [0 : pn.size] do
      if pn[i]!.1 != qn[i]!.1 || !pn[i]!.2.eq qn[i]!.2 then return false
    return true

/-- Check that `ker` has full rank `dKer = a - r` via `kAInv * ker[:, kPivots] = kDet * I`. -/
def checkKerFullRank (a dKer : Nat) (ker : Array (Array Int)) (kPivots : Array Nat)
    (kAInv : Array (Array Int)) (kDet : Int) : Bool := Id.run do
  if ker.size != dKer || kPivots.size != dKer || kAInv.size != dKer || kDet <= 0 then return false
  for d in [0 : dKer] do
    if ker[d]!.size != a || kAInv[d]!.size != dKer then return false
  for j in [0 : dKer] do
    if kPivots[j]! >= a then return false
  for i in [0 : dKer] do
    for j in [0 : dKer] do
      let pj := kPivots[j]!
      let mut s : Int := 0
      for k in [0 : dKer] do
        s := s + kAInv[i]![k]! * ker[k]![pj]!
      let tgt : Int := if i == j then kDet else 0
      if s != tgt then return false
  return true

abbrev FGTernAcc :=
  Array (Array Int × RatQ) × Array (Array Int × RatQ) × Array (Array Int × RatQ) × RatQ × Option (Array Int)

/-- Scan ternary vector `h` of length `a`, returning `some (wt, firstNz)` if all entries lie in `{-1, 0, 1}`. -/
def scanTernaryVec (a : Nat) (h : Array Int) : Option (Nat × Int) :=
  let rec go (c wt : Nat) (firstNz : Int) : Option (Nat × Int) :=
    if c >= a then some (wt, firstNz)
    else
      let x := h[c]!
      if x != -1 && x != 0 && x != 1 then none
      else if x != 0 then go (c + 1) (wt + 1) (if firstNz == 0 then x else firstNz)
      else go (c + 1) wt firstNz
  termination_by a - c
  go 0 0 0

/-- Single validated entry step of the `fgTern` table in `checkTernaryRieszSOSCert`. -/
def fgTernStep (a mOut maxEvenOut maxOddOut : Nat) (ker : Array (Array Int))
    (tVal mOutSubT : RatQ) (st : FGTernAcc) (item : Array Int × RatQ × RatQ) : Option FGTernAcc :=
  let (fProj, gProj, dProj, mainObj, prevH) := st
  let (h, fh, gh) := item
  if h.size != a || fh.den == 0 || gh.den == 0 then none
  else if (match prevH with | some ph => !vecLtI ph h | none => false) then none
  else
    match scanTernaryVec a h with
    | none => none
    | some (wt, firstNz) =>
      if wt > 0 && firstNz != 1 then none
      else
        let kh := kerMulVec ker h
        let inSpan := isZeroVecI kh
        let mult : RatQ := if wt == 0 then RatQ.one else RatQ.ofInt 2
        let mainObj' := if inSpan then mainObj.add (mult.mul (gh.add (mOutSubT.mul fh))) else mainObj
        let endOk : Bool :=
          if wt % 2 == 0 then
            let wMin := if wt == 0 || inSpan then 2 else 0
            (wMin > mOut || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * wMin : Int))).mul fh)).le RatQ.zero) &&
            (maxEvenOut > mOut || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxEvenOut : Int))).mul fh)).le RatQ.zero)
          else if mOut >= 1 then
            (1 > mOut || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * 1 : Int))).mul fh))) &&
            (maxOddOut > mOut || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxOddOut : Int))).mul fh)))
          else true
        if !endOk then none
        else
          let dh := gh.sub (tVal.mul fh)
          if wt == 0 then
            some (fProj.push (kh, fh), gProj.push (kh, gh), dProj.push (kh, dh), mainObj', some h)
          else
            let negKh := vecNegI kh
            some (fProj.push (kh, fh) |>.push (negKh, fh),
                  gProj.push (kh, gh) |>.push (negKh, gh),
                  dProj.push (kh, dh) |>.push (negKh, dh), mainObj', some h)

def allSOSWeightsOk (sos : Array SOSTermQ) : Bool :=
  sos.all fun st => st.weight.den != 0 && RatQ.zero.le st.weight

def checkStrip (dKer : Nat) (ker : Array (Array Int)) (yCut : RatQ)
    (dProj : Array (Array Int × RatQ)) (i : Nat) (strip : Array SOSTermQ × Array SOSTermQ) : Bool :=
  let (sTerms, pTerms) := strip
  if !allSOSWeightsOk sTerms || !allSOSWeightsOk pTerms then false
  else
    let ki : Array Int := Array.ofFn fun (d : Fin dKer) => ker[d.1]![i]!
    let sPoly := expandSOSTerms dKer sTerms
    let pPoly := expandSOSTerms dKer pTerms
    polyEq dProj (sPoly ++ mulCosSubYCut ki yCut pPoly)

/-- Verify an exact rational `TernaryRieszSOSCert` for `(n, r, a)` (`a ≤ n`). -/
def checkTernaryRieszSOSCert (n r a : Nat) (cert : TernaryRieszSOSCert) : Bool :=
  if n < 2 || r >= a || a > n then false
  else
    let dKer := a - r
    if !checkKerFullRank a dKer cert.ker cert.kPivots cert.kAInv cert.kDet then false
    else if cert.xHi.den == 0 || cert.yCut.den == 0 || cert.tVal.den == 0 then false
    else if !RatQ.zero.lt cert.xHi || !cert.xHi.le ⟨3141592, 1000000⟩ then false
    else if !(RatQ.mkNorm (2 * 3141593) 1000000).le (cert.xHi.mul (RatQ.ofInt ((n + 1 : Nat) : Int))) then false
    else
      let x2 := cert.xHi.mul cert.xHi
      let x4 := x2.mul x2
      let x6 := x4.mul x2
      let tay := RatQ.one.sub (x2.mul ⟨1, 2⟩) |>.add (x4.mul ⟨1, 24⟩) |>.sub (x6.mul ⟨1, 720⟩)
      if !cert.yCut.lt RatQ.one || !cert.yCut.le tay then false
      else if !(cert.tVal.mul (RatQ.one.sub cert.yCut)).eq (RatQ.one.add cert.yCut) then false
      else
        let mOut : Nat := n - a
        let maxEvenOut : Nat := if mOut % 2 == 0 then mOut else mOut - 1
        let maxOddOut : Nat := if mOut % 2 == 1 then mOut else mOut - 1
        let mOutSubT := (RatQ.ofInt (mOut : Int)).sub cert.tVal
        let initAcc : FGTernAcc := (#[], #[], #[], RatQ.zero, none)
        match cert.fgTern.foldl
            (fun acc item => acc.bind fun st => fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT st item)
            (some initAcc) with
        | none => false
        | some (fProj, gProj, dProj, mainObj, _) =>
          mainObj.lt RatQ.zero &&
          allSOSWeightsOk cert.sosF && polyEq fProj (expandSOSTerms dKer cert.sosF) &&
          allSOSWeightsOk cert.sosG && polyEq gProj (expandSOSTerms dKer cert.sosG) &&
          cert.strips.size == a &&
          (List.range a).all fun i => checkStrip dKer cert.ker cert.yCut dProj i cert.strips[i]!

/-- Fast linear-time whitespace-separated signed integer scanner from a `String` literal.
Never unfolded in soundness proofs; `checkEncodedSOSCert` verifies the decoded `TernaryRieszSOSCert`
directly via `checkTernaryRieszSOSCert`. -/
def parseIntArray (s : String) : Array Int := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  let mut out : Array Int := Array.mkEmpty (n / 4 + 1)
  let mut inNum := false
  let mut neg := false
  let mut acc : Nat := 0
  for i in [0 : n] do
    let b := bs[i]!
    if b == 45 then -- '-'
      if inNum then
        out := out.push (if neg then -(acc : Int) else (acc : Int))
        acc := 0
      inNum := true
      neg := true
    else if b >= 48 && b <= 57 then -- '0'..'9'
      if !inNum then
        inNum := true
        neg := false
        acc := 0
      acc := acc * 10 + (b - 48).toNat
    else
      if inNum then
        out := out.push (if neg then -(acc : Int) else (acc : Int))
        inNum := false
        neg := false
        acc := 0
  if inNum then
    out := out.push (if neg then -(acc : Int) else (acc : Int))
  return out

/-- Decode a compact integer-stream `TernaryRieszSOSCert` string. -/
def decodeSOSCert (raw : String) : Option TernaryRieszSOSCert := Id.run do
  let arr := parseIntArray raw
  let len := arr.size
  let mut pos : Nat := 0
  if pos + 2 > len then return none
  let dKer := arr[pos]!.toNat; pos := pos + 1
  let a := arr[pos]!.toNat; pos := pos + 1
  if pos + dKer * a + dKer + dKer * dKer + 7 > len then return none
  let mut ker : Array (Array Int) := Array.mkEmpty dKer
  for _ in [0 : dKer] do
    let mut row : Array Int := Array.mkEmpty a
    for _ in [0 : a] do
      row := row.push arr[pos]!; pos := pos + 1
    ker := ker.push row
  let mut kPivots : Array Nat := Array.mkEmpty dKer
  for _ in [0 : dKer] do
    kPivots := kPivots.push arr[pos]!.toNat; pos := pos + 1
  let mut kAInv : Array (Array Int) := Array.mkEmpty dKer
  for _ in [0 : dKer] do
    let mut row : Array Int := Array.mkEmpty dKer
    for _ in [0 : dKer] do
      row := row.push arr[pos]!; pos := pos + 1
    kAInv := kAInv.push row
  let kDet := arr[pos]!; pos := pos + 1
  let xHi : RatQ := ⟨arr[pos]!, arr[pos + 1]!.toNat⟩; pos := pos + 2
  let yCut : RatQ := ⟨arr[pos]!, arr[pos + 1]!.toNat⟩; pos := pos + 2
  let tVal : RatQ := ⟨arr[pos]!, arr[pos + 1]!.toNat⟩; pos := pos + 2

  if pos >= len then return none
  let nFG := arr[pos]!.toNat; pos := pos + 1
  if pos + nFG * (a + 4) > len then return none
  let mut fgTern : Array (Array Int × RatQ × RatQ) := Array.mkEmpty nFG
  for _ in [0 : nFG] do
    let mut h : Array Int := Array.mkEmpty a
    for _ in [0 : a] do
      h := h.push arr[pos]!; pos := pos + 1
    let fh : RatQ := ⟨arr[pos]!, arr[pos + 1]!.toNat⟩
    let gh : RatQ := ⟨arr[pos + 2]!, arr[pos + 3]!.toNat⟩
    pos := pos + 4
    fgTern := fgTern.push (h, fh, gh)

  let readSOS (p0 : Nat) : Option (Array SOSTermQ × Nat) := Id.run do
    let mut p := p0
    if p >= len then return none
    let nTerms := arr[p]!.toNat; p := p + 1
    let mut sos : Array SOSTermQ := Array.mkEmpty nTerms
    for _ in [0 : nTerms] do
      if p + 3 > len then return none
      let w : RatQ := ⟨arr[p]!, arr[p + 1]!.toNat⟩
      let nPairs := arr[p + 2]!.toNat
      p := p + 3
      if p + nPairs * (dKer + 1) > len then return none
      let mut ts : Array (Array Int × Int) := Array.mkEmpty nPairs
      for _ in [0 : nPairs] do
        let mut m : Array Int := Array.mkEmpty dKer
        for _ in [0 : dKer] do
          m := m.push arr[p]!; p := p + 1
        let c := arr[p]!; p := p + 1
        ts := ts.push (m, c)
      sos := sos.push ⟨w, ts⟩
    return some (sos, p)

  let some (sosF, p1) := readSOS pos | return none
  let some (sosG, p2) := readSOS p1 | return none
  let mut pCur := p2
  let mut strips : Array (Array SOSTermQ × Array SOSTermQ) := Array.mkEmpty a
  for _ in [0 : a] do
    let some (sT, pA) := readSOS pCur | return none
    let some (pT, pB) := readSOS pA | return none
    strips := strips.push (sT, pT)
    pCur := pB

  return some { ker, kPivots, kAInv, kDet, xHi, yCut, tVal, fgTern, sosF, sosG, strips }

/-- Decode and verify an encoded `TernaryRieszSOSCert` against `(n, r, a, ker)`. -/
def checkEncodedSOSCert (n r a : Nat) (ker : Array (Array Int)) (raw : String) : Bool :=
  match decodeSOSCert raw with
  | none => false
  | some cert => cert.ker == ker && checkTernaryRieszSOSCert n r a cert

/-- Verify an array of `(OrbitMatchKey, encodedCert)` pairs for cell `(n, r, a)`. -/
def checkEncodedSOSCerts (n r a : Nat) (entries : Array (OrbitMatchKey × String)) : Bool :=
  entries.all fun (k, raw) => checkEncodedSOSCert n r a k.ker raw

end LonelyRunner.FastGenum
