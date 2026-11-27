module

@[expose] public section

/-!
# Precompiled Native `UInt64` Extended Sieve & `LRC1` Bytecode Engine (`FastSieve`)

Zero-Mathlib pure-`Init` computational core for `LonelyRunner.Sieve.FastCertChecker`,
compiled as a precompiled native shared library (`precompileModules = true` in `lakefile.toml`)
so every downstream `native_decide` call runs native `-O3` machine code instead of the
Lean IR interpreter (~30×–400× faster than interpreted `CoverChecker`).

All soundness proofs live in `LonelyRunner/Sieve/FastCertChecker.lean` and depend strictly
on `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner

/-! ### Self-contained pure-`Init` arithmetic & list primitives -/

@[inline] def fastDistToIntNat (a q : Nat) : Nat :=
  let r := a % q
  let d := q - r
  if r ≤ d then r else d

@[inline] def fastGapHoldsNat (n t q v : Nat) : Bool :=
  decide (q ≤ (n + 1) * fastDistToIntNat (t * v) q)

@[inline] def fastIsBadTime (n p t v : Nat) : Bool :=
  decide ((n + 1) * fastDistToIntNat (t * v) p < p)

@[specialize] def fastAllRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && fastAllRange k f

def fastGcdSkip (skip : Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | idx, acc, x :: xs =>
    if idx == skip then fastGcdSkip skip (idx + 1) acc xs
    else fastGcdSkip skip (idx + 1) (Nat.gcd acc x) xs

def fastIsGcdCoprime (ell p : Nat) (v : List Nat) : Bool :=
  let q := ell * p
  fastAllRange v.length fun i => decide (Nat.gcd (fastGcdSkip i 0 0 v) q = 1)

def fastCheckWitnessAt (n q t : Nat) : List Nat → Bool
  | [] => true
  | vi :: rest => fastGapHoldsNat n t q vi && fastCheckWitnessAt n q t rest

def fastHasTimeWitnessLoop (n q : Nat) (v : List Nat) : Nat → Bool
  | 0 => false
  | t + 1 => fastCheckWitnessAt n q (t + 1) v || fastHasTimeWitnessLoop n q v t

def fastHasTimeWitnessHalf (n ell p : Nat) (v : List Nat) : Bool :=
  let q := ell * p
  fastHasTimeWitnessLoop n q v (q / 2)

def fastIsImproperBase (n ell p : Nat) (v : List Nat) : Bool :=
  fastIsGcdCoprime ell p v && !fastHasTimeWitnessHalf n ell p v

def fastNoDivisorFrom (d : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | k, fuel + 1 =>
    if d < k * k then true
    else if d % k == 0 then false
    else fastNoDivisorFrom d (k + 1) fuel

def fastIsPrimeBool (d : Nat) : Bool :=
  decide (2 ≤ d) && fastNoDivisorFrom d 2 d

def fastAllExceptDvd (skip d : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | idx, x :: xs =>
    (idx == skip || x % d == 0) && fastAllExceptDvd skip d (idx + 1) xs

def fastCountNotDvd (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % d == 0 then 0 else 1) + fastCountNotDvd d xs

def fastCoverersList (n p half t : Nat) : List Nat :=
  (List.range' 1 half).filter fun v => fastIsBadTime n p (t + 1) v

def fastCoverersTable (n p half : Nat) : Array (List Nat) :=
  Array.ofFn fun i : Fin half => fastCoverersList n p half i.val

def fastGoodMaskFor (n q ui : Nat) (ts : List Nat) : UInt64 :=
  ts.foldr (fun t acc => (acc <<< 1) ||| (if fastGapHoldsNat n t q ui then 1 else 0)) 0

def fastAllBitsMask (ts : List Nat) : UInt64 :=
  ts.foldr (fun _ acc => (acc <<< 1) ||| 1) 0

def fastStepsProd : List (Nat × Bool) → Nat
  | [] => 1
  | (c, _) :: rest => c * fastStepsProd rest

def fastValidFixStepsBool (ell_fix : Nat) : Nat → List (Nat × Bool) → Bool
  | _, [] => true
  | ell, (c, fix0) :: rest =>
    decide (0 < c) && (!fix0 || decide (ell_fix % (c * ell) = 0)) &&
      fastValidFixStepsBool ell_fix (c * ell) rest

def fastFiberLiftsAux (c q_old : Nat) : Bool → List Nat → List (List Nat)
  | _, [] => [[]]
  | fixCur, vi :: rest =>
    let tails := fastFiberLiftsAux c q_old false rest
    if fixCur then
      tails.map (vi :: ·)
    else
      (List.range c).flatMap fun a => tails.map ((vi + a * q_old) :: ·)

/-! ### Section 1: Unboxed 256-bit `BitSet4` (`4 × UInt64`, `p ≤ 509`) -/

/-- Unboxed bit test on a single `UInt64` word (`k < 64`). -/
@[inline] def wordTestBit (w : UInt64) (k : Nat) : Bool :=
  ((w >>> k.toUInt64) &&& 1) == 1

/-- Set bit `k` (`k < 64`) in a `UInt64` word. -/
@[inline] def wordSetBit (w : UInt64) (k : Nat) : UInt64 :=
  w ||| ((1 : UInt64) <<< k.toUInt64)

/-- Unboxed SWAR 64-bit Hamming weight (used only by the untrusted MRV heuristic). -/
@[inline] def popcount64 (x : UInt64) : UInt64 :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h01 : UInt64 := 0x0101010101010101
  let x := x - ((x >>> 1) &&& m1)
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x + (x >>> 4)) &&& m4
  (x * h01) >>> 56

/-- Fixed-width 256-bit set (`4 × UInt64`), covering all folded times & residues for `p ≤ 509`. -/
structure BitSet4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, Repr

namespace BitSet4

@[inline] def zero : BitSet4 := ⟨0, 0, 0, 0⟩

@[inline] def test (b : BitSet4) (i : Nat) : Bool :=
  match i / 64 with
  | 0 => wordTestBit b.w0 (i % 64)
  | 1 => wordTestBit b.w1 (i % 64)
  | 2 => wordTestBit b.w2 (i % 64)
  | 3 => wordTestBit b.w3 (i % 64)
  | _ => false

@[inline] def set (b : BitSet4) (i : Nat) : BitSet4 :=
  match i / 64 with
  | 0 => { b with w0 := wordSetBit b.w0 (i % 64) }
  | 1 => { b with w1 := wordSetBit b.w1 (i % 64) }
  | 2 => { b with w2 := wordSetBit b.w2 (i % 64) }
  | 3 => { b with w3 := wordSetBit b.w3 (i % 64) }
  | _ => b

@[inline] def or (a b : BitSet4) : BitSet4 :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

@[inline] def andNot (a b : BitSet4) : BitSet4 :=
  ⟨a.w0 &&& ~~~b.w0, a.w1 &&& ~~~b.w1, a.w2 &&& ~~~b.w2, a.w3 &&& ~~~b.w3⟩

@[inline] def isSubsetOf (a b : BitSet4) : Bool :=
  ((a.w0 &&& ~~~b.w0) ||| (a.w1 &&& ~~~b.w1) |||
   (a.w2 &&& ~~~b.w2) ||| (a.w3 &&& ~~~b.w3)) == 0

/-- Untrusted popcount of `a \ b` (used solely by the MRV branching heuristic). -/
@[inline] def countAndNot (a b : BitSet4) : UInt64 :=
  popcount64 (a.w0 &&& ~~~b.w0) + popcount64 (a.w1 &&& ~~~b.w1) +
  popcount64 (a.w2 &&& ~~~b.w2) + popcount64 (a.w3 &&& ~~~b.w3)

def fullAux : Nat → BitSet4 → BitSet4
  | 0, acc => acc
  | k + 1, acc => fullAux k (acc.set k)

def full (m : Nat) : BitSet4 := fullAux m zero

/-- Trusted count of set bits of `b` in `{0, …, n-1}`. -/
def countLt (b : BitSet4) : Nat → Nat
  | 0 => 0
  | n + 1 => (if b.test n then 1 else 0) + b.countLt n

/-- Trusted count of bits in `{0, …, n-1}` that are set in both `a` and `b`. -/
def countAndLt (a b : BitSet4) : Nat → Nat
  | 0 => 0
  | n + 1 => (if a.test n && b.test n then 1 else 0) + a.countAndLt b n

end BitSet4

/-- Insert `c` into a descending list. -/
def capInsertDesc (c : Nat) : List Nat → List Nat
  | [] => [c]
  | x :: xs => if x ≤ c then c :: x :: xs else x :: capInsertDesc c xs

/-- Sum of a list of `Nat`. -/
def capSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + capSum xs

/-- Capacities `c_v = |mask_v ∩ U|` for `fuel` allowed indices starting at `v`, descending. -/
def capCollectFrom (half : Nat) (uncov forb : BitSet4) (masks : Array BitSet4) :
    Nat → Nat → List Nat
  | _, 0 => []
  | v, n + 1 =>
    let rest := capCollectFrom half uncov forb masks (v + 1) n
    if forb.test v then
      rest
    else
      capInsertDesc ((masks[v]?.getD BitSet4.zero).countAndLt uncov half) rest

/-- Maximum of a list of capacities. -/
def capMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (capMax xs)

/-- Cut 1 (relaxation): `|U| ≤ rem · max c_v`. Sound for the `rem`-largest cut
(since that sum is `≤ rem · max`), and the bound is a single `Nat` compare. -/
def capOK (half rem : Nat) (full covered forb : BitSet4) (masks : Array BitSet4) : Bool :=
  let uncov := full.andNot covered
  let need := uncov.countLt half
  let mx := capMax (capCollectFrom half uncov forb masks 1 half)
  decide (need ≤ rem * mx)

/-! ### Section 2: `BitSet4` Bad-Time Masks & Register-Only De Bruijn MRV Heuristic -/

def badTimeMask4Aux (n p v : Nat) : Nat → BitSet4 → BitSet4
  | 0, acc => acc
  | t + 1, acc =>
    let acc' := if fastIsBadTime n p (t + 1) v then acc.set t else acc
    badTimeMask4Aux n p v t acc'

def badTimeMask4 (n p half v : Nat) : BitSet4 :=
  badTimeMask4Aux n p v half BitSet4.zero

/-- Precomputed `BitSet4` bad-time masks for speeds `0 .. half`. -/
def maskTable4 (n p half : Nat) : Array BitSet4 :=
  Array.ofFn fun v : Fin (half + 1) => badTimeMask4 n p half v.val

/-- Untrusted `BitSet4` of coverer speeds for each folded time `t < half` (for MRV `popcount64`). -/
def covererBitsTable4 (_n _p half : Nat) (covTable : Array (List Nat)) : Array BitSet4 :=
  Array.ofFn fun t : Fin half =>
    ((covTable[t.val]?).getD []).foldl (fun acc v => acc.set v) BitSet4.zero

/-- Untrusted 64-entry De Bruijn lookup table for O(1) trailing-zero bit index (`0..63`). -/
def debruijn64 : Array Nat :=
  #[0, 1, 2, 53, 3, 7, 54, 27, 4, 38, 41, 8, 34, 55, 48, 28,
    62, 5, 39, 46, 44, 42, 22, 9, 24, 35, 59, 56, 49, 18, 29, 11,
    63, 52, 6, 26, 37, 40, 33, 47, 61, 45, 43, 21, 23, 58, 17, 10,
    51, 25, 36, 32, 60, 20, 57, 16, 50, 31, 19, 15, 30, 14, 13, 12]

/-- Untrusted O(1) trailing-zero index of an isolated lowest-set-bit `lsb = w &&& (0 - w)`. -/
@[inline] def ctz64Lsb (lsb : UInt64) : Nat :=
  let c : UInt64 := 0x022fdd63cc95386d
  let idx := ((lsb * c) >>> 58).toNat
  debruijn64.getD idx 0

/-- Untrusted register-only MRV scan over one 64-bit uncovered word, packing
`(bestDeg <<< 16) ||| bestT` into a single `UInt64` (zero heap allocation). -/
def pickMrvWord (covBits : Array BitSet4) (forb : BitSet4) (base : Nat) :
    Nat → UInt64 → UInt64 → UInt64
  | 0, _, best => best
  | rem + 1, w, best =>
    if w == 0 then best
    else
      let lsb := w &&& (0 - w)
      let t := base + ctz64Lsb lsb
      let deg := (covBits[t]?.getD BitSet4.zero).countAndNot forb
      if deg == 0 then
        t.toUInt64
      else
        let bestDeg := best >>> 16
        let best' := if deg < bestDeg then (deg <<< 16) ||| t.toUInt64 else best
        pickMrvWord covBits forb base rem (w ^^^ lsb) best'

/-- Untrusted register-only MRV time selector across all 4 words (`0..255`).
Returns packed `(deg <<< 16) ||| t`, or `0xFFFF0000` when `full ⊆ covered`. -/
@[inline] def pickMrvTime4Packed (full : BitSet4) (covBits : Array BitSet4)
    (covered forb : BitSet4) : UInt64 :=
  let init : UInt64 := 0xFFFF0000
  let u0 := full.w0 &&& ~~~covered.w0
  let b0 := if u0 == 0 then init else pickMrvWord covBits forb 0 64 u0 init
  if (b0 >>> 16) == 0 then b0
  else
    let u1 := full.w1 &&& ~~~covered.w1
    let b1 := if u1 == 0 then b0 else pickMrvWord covBits forb 64 64 u1 b0
    if (b1 >>> 16) == 0 then b1
    else
      let u2 := full.w2 &&& ~~~covered.w2
      let b2 := if u2 == 0 then b1 else pickMrvWord covBits forb 128 64 u2 b1
      if (b2 >>> 16) == 0 then b2
      else
        let u3 := full.w3 &&& ~~~covered.w3
        if u3 == 0 then b2 else pickMrvWord covBits forb 192 64 u3 b2

/-- Untrusted O(1) first uncovered folded time `< 256` from `uncov = full \ covered`
(returns `256` if none; soundness always checks `decide (t < half) && !covered.test t`). -/
@[inline] def firstUncovered4Fast (uncov : BitSet4) : Nat :=
  if uncov.w0 != 0 then ctz64Lsb (uncov.w0 &&& (0 - uncov.w0))
  else if uncov.w1 != 0 then 64 + ctz64Lsb (uncov.w1 &&& (0 - uncov.w1))
  else if uncov.w2 != 0 then 128 + ctz64Lsb (uncov.w2 &&& (0 - uncov.w2))
  else if uncov.w3 != 0 then 192 + ctz64Lsb (uncov.w3 &&& (0 - uncov.w3))
  else 256

/-! ### Section 3: Precomputed 128-Time `LevelTableU64` (Shared Across All Covers!) -/

/-- Build prioritized list of up to 128 hot witness times `< q = ell * p`:
first multiples `k * p` (`1 ≤ k * p ≤ q / 2`), then times coprime to `ell`, then remaining. -/
def hotWitnessTimes (ell p : Nat) : List Nat × List Nat :=
  let q := ell * p
  let halfQ := q / 2
  let multP := (List.range' 1 (ell / 2)).map (· * p)
  let copEll := (List.range' 1 halfQ).filter fun t => t % p != 0 && Nat.gcd t ell == 1
  let rest := (List.range' 1 halfQ).filter fun t => t % p != 0 && Nat.gcd t ell != 1
  let all := (multP ++ copEll ++ rest).filter (fun t => decide (0 < t) && decide (t < q))
  (all.take 64, (all.drop 64).take 64)

/-- Precomputed 128-time witness mask table for level `(n, ell, p)` (built ONCE per level). -/
structure LevelTableU64 where
  ell : Nat
  ts0 : List Nat
  ts1 : List Nat
  init0 : UInt64
  init1 : UInt64
  good0 : Array UInt64
  good1 : Array UInt64
  ellPrimes : List Nat

def buildLevelTableU64 (n ell p : Nat) : LevelTableU64 :=
  let q := ell * p
  let (ts0, ts1) := hotWitnessTimes ell p
  let init0 := fastAllBitsMask ts0
  let init1 := fastAllBitsMask ts1
  let good0 := Array.ofFn fun r : Fin q => fastGoodMaskFor n q r.val ts0
  let good1 := Array.ofFn fun r : Fin q => fastGoodMaskFor n q r.val ts1
  let ellPrimes := (List.range' 2 ell).filter fun d => ell % d == 0 && fastIsPrimeBool d
  { ell, ts0, ts1, init0, init1, good0, good1, ellPrimes }

/-- Preload `LevelTableU64` for every level in `levels`. -/
def preloadLevelTables (n p : Nat) : List Nat → List LevelTableU64
  | [] => []
  | ell :: rest => buildLevelTableU64 n ell p :: preloadLevelTables n p rest

/-- Lookup a preloaded `LevelTableU64`, falling back to building it on demand if absent. -/
def getLevelTable (n p ell : Nat) (cache : List LevelTableU64) : LevelTableU64 :=
  match cache.find? (fun t => t.ell == ell) with
  | some tbl => tbl
  | none => buildLevelTableU64 n ell p

/-- Fast `hasFewExceptionPrime` check over the prime divisors `ellPrimes` of `ell`. -/
def hasFewExceptionFast (n : Nat) (ellPrimes : List Nat) (v : List Nat) : Bool :=
  ellPrimes.any fun d =>
    let e := fastCountNotDvd d v
    decide (1 ≤ e) && decide (e < n) && decide (e * ((2 * d - 1) / (n + 1) + 1) < d)

/-- Fast one-way extended improperness check (`fewExcept` + `GCD` + full half-grid witness). -/
def isExtImproperFast (n ell p : Nat) (ellPrimes : List Nat) (v : List Nat) : Bool :=
  !hasFewExceptionFast n ellPrimes v && fastIsImproperBase n ell p v

/-! ### Section 4: Allocation-Free Innermost-3-Coord `fastLiftChainU64` -/

@[specialize] def liftLast1U64 (q_old : Nat) (good0 good1 : Array UInt64) (v_last : Nat)
    (m0 m1 : UInt64) (slowLeaf : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ui := v_last + k * q_old
    let nm0 := m0 &&& good0.getD ui 0
    let nm1 := m1 &&& good1.getD ui 0
    ((nm0 ||| nm1) != 0 || slowLeaf ui) &&
      liftLast1U64 q_old good0 good1 v_last m0 m1 slowLeaf k

@[specialize] def liftLast2U64 (c q_old : Nat) (good0 good1 : Array UInt64) (v1 v2 : Nat)
    (m0 m1 : UInt64) (slowLeaf2 : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let u1 := v1 + k * q_old
    let nm0 := m0 &&& good0.getD u1 0
    let nm1 := m1 &&& good1.getD u1 0
    liftLast1U64 q_old good0 good1 v2 nm0 nm1 (fun u2 => slowLeaf2 u1 u2) c &&
      liftLast2U64 c q_old good0 good1 v1 v2 m0 m1 slowLeaf2 k

@[specialize] def liftLast3U64 (c q_old : Nat) (good0 good1 : Array UInt64) (v0 v1 v2 : Nat)
    (m0 m1 : UInt64) (slowLeaf3 : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let u0 := v0 + k * q_old
    let nm0 := m0 &&& good0.getD u0 0
    let nm1 := m1 &&& good1.getD u0 0
    liftLast2U64 c q_old good0 good1 v1 v2 nm0 nm1 (fun u1 u2 => slowLeaf3 u0 u1 u2) c &&
      liftLast3U64 c q_old good0 good1 v0 v1 v2 m0 m1 slowLeaf3 k

/-- Complete fiber lifting over remaining coordinates `rows`, dispatching to the
allocation-free 1/2/3-coord unrolled loops at the bottom of the recursion. -/
def fastLiftFiberU64 (n ell p c : Nat) (tbl : LevelTableU64) (nextStep : List Nat → Bool) :
    Bool → List Nat → List Nat → UInt64 → UInt64 → Bool
  | _, [], accRev, m0, m1 =>
    if (m0 ||| m1) != 0 then
      true
    else
      let u := accRev.reverse
      !isExtImproperFast n (c * ell) p tbl.ellPrimes u || nextStep u
  | false, [v_last], accRev, m0, m1 =>
    liftLast1U64 (ell * p) tbl.good0 tbl.good1 v_last m0 m1 (fun ui =>
      let u := (ui :: accRev).reverse
      !isExtImproperFast n (c * ell) p tbl.ellPrimes u || nextStep u) c
  | false, [v1, v2], accRev, m0, m1 =>
    liftLast2U64 c (ell * p) tbl.good0 tbl.good1 v1 v2 m0 m1 (fun u1 u2 =>
      let u := (u2 :: u1 :: accRev).reverse
      !isExtImproperFast n (c * ell) p tbl.ellPrimes u || nextStep u) c
  | false, [v0, v1, v2], accRev, m0, m1 =>
    liftLast3U64 c (ell * p) tbl.good0 tbl.good1 v0 v1 v2 m0 m1 (fun u0 u1 u2 =>
      let u := (u2 :: u1 :: u0 :: accRev).reverse
      !isExtImproperFast n (c * ell) p tbl.ellPrimes u || nextStep u) c
  | true, vi :: rest, accRev, m0, m1 =>
    let nm0 := m0 &&& tbl.good0.getD vi 0
    let nm1 := m1 &&& tbl.good1.getD vi 0
    fastLiftFiberU64 n ell p c tbl nextStep false rest (vi :: accRev) nm0 nm1
  | false, vi :: rest, accRev, m0, m1 =>
    let q_old := ell * p
    fastAllRange c fun a =>
      let ui := vi + a * q_old
      let nm0 := m0 &&& tbl.good0.getD ui 0
      let nm1 := m1 &&& tbl.good1.getD ui 0
      fastLiftFiberU64 n ell p c tbl nextStep false rest (ui :: accRev) nm0 nm1

/-- Multi-step fast `UInt64` lift chain using preloaded `LevelTableU64` cache. -/
def fastLiftChainU64 (n p : Nat) (cache : List LevelTableU64) :
    Nat → List (Nat × Bool) → List Nat → Bool
  | _, [], _ => false
  | ell, (c, fix0) :: rest, v =>
    let tbl := getLevelTable n p (c * ell) cache
    fastLiftFiberU64 n ell p c tbl (fastLiftChainU64 n p cache (c * ell) rest)
      fix0 v [] tbl.init0 tbl.init1

/-! ### Section 5: Unboxed `BitSet4` MRV Cover Search (`fastCoverChainSearch`) -/

/-- Progressive-forbidding candidate loop over `BitSet4` (`@[specialize]` eliminates closure allocs). -/
@[specialize] def allCandsForb4 (body : Nat → BitSet4 → Bool) : List Nat → BitSet4 → Bool
  | [], _ => true
  | v :: vs, forb =>
    if forb.test v then
      allCandsForb4 body vs forb
    else
      body v forb && allCandsForb4 body vs (forb.set v)

/-- Zero-allocation leaf candidate loop at `rem = 1` (never allocates `forb.set v`). -/
@[specialize] def allCandsLeaf4 (body : Nat → Bool) (forb : BitSet4) : List Nat → Bool
  | [] => true
  | v :: vs =>
    if forb.test v then
      allCandsLeaf4 body forb vs
    else
      body v && allCandsLeaf4 body forb vs

/-- Fast `BitSet4` MRV level-1 cover search calling `fastLiftChainU64` on completed covers.
Pure structural recursion on `rem : Nat`. -/
def fastCoverSearchU64 (n p half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (steps : List (Nat × Bool)) :
    Nat → BitSet4 → BitSet4 → List Nat → Bool
  | 0, covered, _, accRev =>
    !full.isSubsetOf covered || fastLiftChainU64 n p cache 1 steps accRev.reverse
  | 1, covered, forb, accRev =>
    let uncov := full.andNot covered
    let t := firstUncovered4Fast uncov
    if decide (t < half) then
      !covered.test t &&
        allCandsLeaf4
          (fun v =>
            !uncov.isSubsetOf (masks[v]?.getD BitSet4.zero) ||
              fastLiftChainU64 n p cache 1 steps (v :: accRev).reverse)
          forb ((covTable[t]?).getD [])
    else
      allCandsLeaf4
        (fun v => fastLiftChainU64 n p cache 1 steps (v :: accRev).reverse)
        forb (List.range' 1 half)
  | rem' + 2, covered, forb, accRev =>
    if capOK half (rem' + 2) full covered forb masks = false then
      true
    else
    let packed := pickMrvTime4Packed full covBits covered forb
    if (packed >>> 16) != 0xFFFF then
      let t := (packed &&& 0xFFFF).toNat
      decide (t < half) && !covered.test t &&
        allCandsForb4
          (fun v f' =>
            fastCoverSearchU64 n p half full masks covBits covTable cache steps
              (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
          ((covTable[t]?).getD []) forb
    else
      allCandsForb4
        (fun v f' =>
          fastCoverSearchU64 n p half full masks covBits covTable cache steps
            (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
        (List.range' 1 half) forb

/-- Collect cumulative step levels (`[c0, c0*c1, ...]`) to preload `LevelTableU64` once. -/
def stepLevels : Nat → List (Nat × Bool) → List Nat
  | _, [] => []
  | ell, (c, _) :: rest => (c * ell) :: stepLevels (c * ell) rest

/-- Standalone fast `UInt64` extended cover-chain verifier (uses `BitSet4` MRV + preloaded
128-time `LevelTableU64` + innermost-3-coord allocation-free lifting + `fewExcept`). -/
def fastCoverChainSearch (n p : Nat) (steps : List (Nat × Bool)) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    if decide (256 ≤ half) then
      false
    else
      let full := BitSet4.full half
      let masks := maskTable4 n p half
      let covTable := fastCoverersTable n p half
      let covBits := covererBitsTable4 n p half covTable
      let cache := preloadLevelTables n p (stepLevels 1 steps)
      fastCoverSearchU64 n p half full masks covBits covTable cache steps
        (n - 1) (masks[1]?.getD BitSet4.zero) BitSet4.zero [1]

/-- Optimal uniform `k = 10` (`n = 9`, `ell = 10`) lifting chain: `5` BEFORE `2`
(`fix0 = true` on `5`, cutting `5^9 → 5^8` and pruning at `ell = 5` before `×2`). -/
def stepsNine : List (Nat × Bool) :=
  [(5, true), (2, false)]

/-- Stage-1 chain for `k = 11` (`n = 10`, `ell = 16 = 2^4`), coprime to `K = 11`.
`fix0` on every doubling so the canonical odd coordinate stays 1. -/
def stepsTen : List (Nat × Bool) :=
  [(2, true), (2, true), (2, true), (2, true)]

/-! ### Section 5b: Multiplicity two-branch level-1 (`J3`)

`two_branch_orbit_decomp` splits every improper tuple into
* Branch 1: injective folded residues (`n` distinct classes in `{1..half}`), or
* Branch 2: the first `n - 1` coordinates already cover, and class `1` is unique
  among them (`(n-1)m < 2h` always for odd `p`).

Searching those two shapes avoids `half^(n-1)` with replacement (needed for small
`p` at `k ≥ 11`, where `half < n` kills Branch 1 entirely). -/

/-- Injective candidate loop: the chosen `v` is forbidden both in the recursive body
and for later siblings (no residue reuse at deeper `rem`). -/
@[specialize] def allCandsInj4 (body : Nat → BitSet4 → Bool) : List Nat → BitSet4 → Bool
  | [], _ => true
  | v :: vs, forb =>
    if forb.test v then
      allCandsInj4 body vs forb
    else
      body v (forb.set v) && allCandsInj4 body vs (forb.set v)

/-- Branch 1: injective cover search (`forb` starts with `{1}`). -/
def fastCoverSearchInjU64 (n p half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (steps : List (Nat × Bool)) :
    Nat → BitSet4 → BitSet4 → List Nat → Bool
  | 0, covered, _, accRev =>
    !full.isSubsetOf covered || fastLiftChainU64 n p cache 1 steps accRev.reverse
  | 1, covered, forb, accRev =>
    let uncov := full.andNot covered
    let t := firstUncovered4Fast uncov
    if decide (t < half) then
      !covered.test t &&
        allCandsLeaf4
          (fun v =>
            !uncov.isSubsetOf (masks[v]?.getD BitSet4.zero) ||
              fastLiftChainU64 n p cache 1 steps (v :: accRev).reverse)
          forb ((covTable[t]?).getD [])
    else
      allCandsLeaf4
        (fun v => fastLiftChainU64 n p cache 1 steps (v :: accRev).reverse)
        forb (List.range' 1 half)
  | rem' + 2, covered, forb, accRev =>
    let packed := pickMrvTime4Packed full covBits covered forb
    if (packed >>> 16) != 0xFFFF then
      let t := (packed &&& 0xFFFF).toNat
      decide (t < half) && !covered.test t &&
        allCandsInj4
          (fun v f' =>
            fastCoverSearchInjU64 n p half full masks covBits covTable cache steps
              (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
          ((covTable[t]?).getD []) forb
    else
      allCandsInj4
        (fun v f' =>
          fastCoverSearchInjU64 n p half full masks covBits covTable cache steps
            (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
        (List.range' 1 half) forb

/-- Branch 2 prefix: cover with `n - 1` coordinates (`1` unique via `forb`), then the last
coordinate ranges over `{1, …, half}` with no forbidding. -/
def fastCoverSearchPrefU64 (n p half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (steps : List (Nat × Bool)) :
    Nat → BitSet4 → BitSet4 → List Nat → Bool
  | 0, covered, _, accRev =>
    !full.isSubsetOf covered ||
      allCandsLeaf4
        (fun v => fastLiftChainU64 n p cache 1 steps (v :: accRev).reverse)
        BitSet4.zero (List.range' 1 half)
  | 1, covered, forb, accRev =>
    let uncov := full.andNot covered
    let t := firstUncovered4Fast uncov
    if decide (t < half) then
      !covered.test t &&
        allCandsLeaf4
          (fun v =>
            fastCoverSearchPrefU64 n p half full masks covBits covTable cache steps
              0 (covered.or (masks[v]?.getD BitSet4.zero)) forb (v :: accRev))
          forb ((covTable[t]?).getD [])
    else
      allCandsLeaf4
        (fun v =>
          fastCoverSearchPrefU64 n p half full masks covBits covTable cache steps
            0 (covered.or (masks[v]?.getD BitSet4.zero)) forb (v :: accRev))
        forb (List.range' 1 half)
  | rem' + 2, covered, forb, accRev =>
    let packed := pickMrvTime4Packed full covBits covered forb
    if (packed >>> 16) != 0xFFFF then
      let t := (packed &&& 0xFFFF).toNat
      decide (t < half) && !covered.test t &&
        allCandsForb4
          (fun v f' =>
            fastCoverSearchPrefU64 n p half full masks covBits covTable cache steps
              (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
          ((covTable[t]?).getD []) forb
    else
      allCandsForb4
        (fun v f' =>
          fastCoverSearchPrefU64 n p half full masks covBits covTable cache steps
            (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
        (List.range' 1 half) forb

/-- Two-branch multiplicity-guided cover-chain verifier. -/
def fastCoverChainSearchMult (n p : Nat) (steps : List (Nat × Bool)) : Bool :=
  if decide (n ≤ 1) then
    false
  else
    let half := (p - 1) / 2
    if decide (256 ≤ half) then
      false
    else
      let full := BitSet4.full half
      let masks := maskTable4 n p half
      let covTable := fastCoverersTable n p half
      let covBits := covererBitsTable4 n p half covTable
      let cache := preloadLevelTables n p (stepLevels 1 steps)
      let covered1 := masks[1]?.getD BitSet4.zero
      let forb1 := BitSet4.zero.set 1
      let branch1 :=
        if decide (half < n) then
          true
        else
          fastCoverSearchInjU64 n p half full masks covBits covTable cache steps
            (n - 1) covered1 forb1 [1]
      -- Branch 2 forbids nothing in the prefix (`BitSet4.zero`, not `forb1`):
      -- after `fix0`, class `1` may still have multiplicity ≥ 3, so unique-`1`
      -- is not complete. Prefix cover + free last still cuts the `half^n` fibre.
      let branch2 :=
        fastCoverSearchPrefU64 n p half full masks covBits covTable cache steps
          (n - 2) covered1 BitSet4.zero [1]
      branch1 && branch2

/-! ### Section 5c: Tight-orbit stage-1 (`fastTightOrbitChainSearch`)

Same cover + lift engine as `fastCoverChainSearch`, but a completed leaf may be
ext-improper if its residues mod `p` lie in the signed unit-orbit of `(1,…,n)`.
`fastCoverChainSearch`'s type signature is unchanged. `BitSet4` still requires
`half < 256` (`p ≤ 509`). -/

def fastInvModAux (a p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if a * n % p == 1 then n else fastInvModAux a p n

/-- Brute-force inverse of `a` modulo `p` (`0` if none). -/
def fastInvMod (a p : Nat) : Nat :=
  fastInvModAux a p p

/-- Assign each residue in `rs` to a distinct `k ∈ ks` with `r ≡ ± c k (mod p)`. -/
def fastTightAssign (p c : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | ks, r :: rest =>
    ks.any fun k =>
      let t := c * k % p
      (r == t || r == (p - t) % p) &&
        fastTightAssign p c (ks.filter (fun x => x != k)) rest

/-- Residues `v_i % p` are a signed permutation of `c·(1,…,n)` for some unit `c`. -/
def fastInTightOrbit (p : Nat) (v : List Nat) : Bool :=
  let n := v.length
  if n == 0 || decide (p < 2) then
    false
  else
    let rs := v.map (fun x => x % p)
    rs.all (fun r => r != 0) &&
      match rs with
      | [] => false
      | r0 :: _ =>
        let ks := (List.range n).map (fun i => i + 1)
        ks.any fun k =>
          let inv := fastInvMod k p
          (k * inv % p == 1) &&
            ((let c1 := r0 * inv % p
              c1 != 0 && Nat.gcd c1 p == 1 && fastTightAssign p c1 ks rs) ||
              (let c2 := (p - r0) % p * inv % p
               c2 != 0 && Nat.gcd c2 p == 1 && fastTightAssign p c2 ks rs))

/-- Lift chain whose empty-step leaf accepts the tight orbit instead of demanding emptiness. -/
def fastLiftChainU64Orbit (n p : Nat) (cache : List LevelTableU64) :
    Nat → List (Nat × Bool) → List Nat → Bool
  | _, [], v => fastInTightOrbit p v
  | ell, (c, fix0) :: rest, v =>
    let tbl := getLevelTable n p (c * ell) cache
    fastLiftFiberU64 n ell p c tbl (fastLiftChainU64Orbit n p cache (c * ell) rest)
      fix0 v [] tbl.init0 tbl.init1

/-- `fastCoverSearchU64` with the tight-orbit lift chain. -/
def fastCoverSearchU64Orbit (n p half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (steps : List (Nat × Bool)) :
    Nat → BitSet4 → BitSet4 → List Nat → Bool
  | 0, covered, _, accRev =>
    !full.isSubsetOf covered || fastLiftChainU64Orbit n p cache 1 steps accRev.reverse
  | 1, covered, forb, accRev =>
    let uncov := full.andNot covered
    let t := firstUncovered4Fast uncov
    if decide (t < half) then
      !covered.test t &&
        allCandsLeaf4
          (fun v =>
            !uncov.isSubsetOf (masks[v]?.getD BitSet4.zero) ||
              fastLiftChainU64Orbit n p cache 1 steps (v :: accRev).reverse)
          forb ((covTable[t]?).getD [])
    else
      allCandsLeaf4
        (fun v => fastLiftChainU64Orbit n p cache 1 steps (v :: accRev).reverse)
        forb (List.range' 1 half)
  | rem' + 2, covered, forb, accRev =>
    if capOK half (rem' + 2) full covered forb masks = false then
      true
    else
    let packed := pickMrvTime4Packed full covBits covered forb
    if (packed >>> 16) != 0xFFFF then
      let t := (packed &&& 0xFFFF).toNat
      decide (t < half) && !covered.test t &&
        allCandsForb4
          (fun v f' =>
            fastCoverSearchU64Orbit n p half full masks covBits covTable cache steps
              (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
          ((covTable[t]?).getD []) forb
    else
      allCandsForb4
        (fun v f' =>
          fastCoverSearchU64Orbit n p half full masks covBits covTable cache steps
            (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev))
        (List.range' 1 half) forb

/-- Stage-1 certificate: every ext-improper survivor at `stepsProd steps` lies in the
tight orbit modulo `p`. Fails closed for `p ≥ 513` (`half ≥ 256`). -/
def fastTightOrbitChainSearch (n p : Nat) (steps : List (Nat × Bool)) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    if decide (256 ≤ half) then
      false
    else
      let full := BitSet4.full half
      let masks := maskTable4 n p half
      let covTable := fastCoverersTable n p half
      let covBits := covererBitsTable4 n p half covTable
      let cache := preloadLevelTables n p (stepLevels 1 steps)
      fastCoverSearchU64Orbit n p half full masks covBits covTable cache steps
        (n - 1) (masks[1]?.getD BitSet4.zero) BitSet4.zero [1]

/-! ### Section 6: Streaming `LRC1` Binary Bytecode Replay (`fastVerifyLrc1`) -/

@[inline] def readByte (data : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if h : pos < data.size then some (data[pos], pos + 1) else none

def readVarU32Aux (data : ByteArray) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, pos, shift, acc =>
    match readByte data pos with
    | none => none
    | some (b, pos') =>
      let val := acc ||| ((b.toNat &&& 0x7F) <<< shift)
      if (b.toNat &&& 0x80) == 0 then
        some (val, pos')
      else
        readVarU32Aux data fuel pos' (shift + 7) val

@[inline] def readVarU32 (data : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  readVarU32Aux data 5 pos 0 0

def readStepsAux (data : ByteArray) : Nat → Nat → Option (List (Nat × Bool) × Nat)
  | 0, pos => some ([], pos)
  | k + 1, pos =>
    match readVarU32 data pos with
    | none => none
    | some (c, pos1) =>
      match readByte data pos1 with
      | none => none
      | some (fb, pos2) =>
        match readStepsAux data k pos2 with
        | none => none
        | some (rest, pos3) => some ((c, fb != 0) :: rest, pos3)

@[specialize] def replayList {α : Type} (body : α → Nat → Option Nat) : List α → Nat → Option Nat
  | [], pos => some pos
  | x :: xs, pos =>
    match body x pos with
    | none => none
    | some pos' => replayList body xs pos'

@[specialize] def replayCands4 (body : Nat → BitSet4 → Nat → Option Nat) :
    List Nat → BitSet4 → Nat → Option Nat
  | [], _, pos => some pos
  | v :: vs, forb, pos =>
    if forb.test v then
      replayCands4 body vs forb pos
    else
      match body v forb pos with
      | none => none
      | some pos' => replayCands4 body vs (forb.set v) pos'

/-- Streaming `LRC1` lift-node verifier (opcodes `4..8`, including hybrid `8 = LIFT_AUTO`). -/
def replayLiftBytecode (n p ell_target ell_fix : Nat) (cache : List LevelTableU64)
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
                  (fun w pcur => replayLiftBytecode n p ell_target ell_fix cache data fuel' (c * ell) w pcur)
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
                fastLiftChainU64 n p cache ell steps v then some pos3 else none
      else
        none

/-- Streaming `LRC1` cover-node verifier (opcodes `0..3` + `9 = COVER_AUTO`). -/
def replayCoverBytecode (n p ell_target ell_fix half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (cache : List LevelTableU64) (data : ByteArray) :
    Nat → BitSet4 → BitSet4 → List Nat → Nat → Option Nat
  | rem, covered, forb, accRev, pos =>
    match readByte data pos with
    | none => none
    | some (op, pos1) =>
      if op == 9 then
        match readVarU32 data pos1 with
        | none => none
        | some (nSteps, pos2) =>
          match readStepsAux data nSteps pos2 with
          | none => none
          | some (steps, pos3) =>
            if decide (fastStepsProd steps = ell_target) &&
                fastValidFixStepsBool ell_fix 1 steps &&
                fastCoverSearchU64 n p half full masks covBits covTable cache steps
                  rem covered forb accRev then some pos3 else none
      else
        match rem with
        | 0 =>
          if op == 0 then
            match readVarU32 data pos1 with
            | none => none
            | some (t, pos2) =>
              if decide (t < half) && !covered.test t then some pos2 else none
          else if op == 1 then
            replayLiftBytecode n p ell_target ell_fix cache data (ell_target + 1) 1 accRev.reverse pos1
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
                  replayCands4
                    (fun v f' pcur =>
                      replayCoverBytecode n p ell_target ell_fix half full masks covBits covTable
                        cache data rem' (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev) pcur)
                    ((covTable[t]?).getD []) forb pos3
                else none
          else if op == 3 then
            match readVarU32 data pos1 with
            | none => none
            | some (_childCount, pos2) =>
              replayCands4
                (fun v f' pcur =>
                  replayCoverBytecode n p ell_target ell_fix half full masks covBits covTable
                    cache data rem' (covered.or (masks[v]?.getD BitSet4.zero)) f' (v :: accRev) pcur)
                (List.range' 1 half) forb pos2
          else
            none

def parseLrc1Header (n p ell_target ell_fix : Nat) (data : ByteArray) : Option Nat :=
  if h : 4 ≤ data.size then
    if data[0] == 0x4C && data[1] == 0x52 && data[2] == 0x43 && data[3] == 0x31 then
      match readVarU32 data 4 with
      | none => none
      | some (hn, p1) =>
        match readVarU32 data p1 with
        | none => none
        | some (hp, p2) =>
          match readVarU32 data p2 with
          | none => none
          | some (hell, p3) =>
            match readVarU32 data p3 with
            | none => none
            | some (hfix, p4) =>
              if hn == n && hp == p && hell == ell_target && hfix == ell_fix then
                some p4
              else none
    else none
  else none

/-- Top-level streaming `LRC1` bytecode verifier (precompiled native machine code). -/
def fastVerifyLrc1 (n p ell_target ell_fix : Nat) (preloadLevels : List Nat) (data : ByteArray) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    if decide (256 ≤ half) then
      false
    else
      match parseLrc1Header n p ell_target ell_fix data with
      | none => false
      | some pos0 =>
        let full := BitSet4.full half
        let masks := maskTable4 n p half
        let covTable := fastCoverersTable n p half
        let covBits := covererBitsTable4 n p half covTable
        let cache := preloadLevelTables n p preloadLevels
        match replayCoverBytecode n p ell_target ell_fix half full masks covBits covTable
            cache data (n - 1) (masks[1]?.getD BitSet4.zero) BitSet4.zero [1] pos0 with
        | some posEnd => posEnd == data.size
        | none => false

/-! ### Section 7: Untrusted Compact `String` Loaders (`decodeHex` / `decodeBase64`) -/

@[inline] def hexNibble (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

def decodeHex (s : String) : ByteArray := Id.run do
  let bytes := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  let mut hi : Option UInt8 := none
  for b in bytes do
    match hexNibble b with
    | none => pure ()
    | some nib =>
      match hi with
      | none => hi := some nib
      | some h =>
        out := out.push ((h <<< 4) ||| nib)
        hi := none
  return out

@[inline] def b64Val (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b - 65)
  else if 97 ≤ b && b ≤ 122 then some (b - 71)
  else if 48 ≤ b && b ≤ 57 then some (b + 4)
  else if b == 43 then some 62
  else if b == 47 then some 63
  else none

def decodeBase64 (s : String) : ByteArray := Id.run do
  let bytes := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity ((bytes.size * 3) / 4)
  let mut buf : UInt32 := 0
  let mut bits : UInt32 := 0
  for b in bytes do
    match b64Val b with
    | none => pure ()
    | some v =>
      buf := (buf <<< 6) ||| v.toUInt32
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        out := out.push ((buf >>> bits) &&& 0xFF).toUInt8
  return out

end LonelyRunner
