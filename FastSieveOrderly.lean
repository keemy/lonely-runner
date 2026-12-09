module

public import FastSieve

@[expose] public section

/-!
# Precompiled Native `O3 + O4 + LEAF` Orderly Cover Search Engine (`FastSieveOrderly`)

Additive precompiled `lean_lib` (`precompileModules = true` in `lakefile.toml`) that imports
`FastSieve` without modifying it (preserving all cached `Nine`/`Ten`/`ElevenRunners` `.olean`s).

Implements the round-8 orderly root rule (`O3` forbid propagation + `O4` second-level `(ρ, σ)`
tie-break + exact `LEAF` canonical-copy dedupe, with `fix0` OFF on all lifting steps):
1. `invTable`, `ratioTable`: precomputed `x^(p-2) mod p` and `fold(a * b⁻¹)` tables.
2. `rankTableFromList`, `buildOrderlyRank1`: root rank `ρ` and depth-2 rank `σ = rank1 ρ`.
3. `forbPropTable`: O3 forbid propagation `F_s = s·R_{<ρ} ∪ s·R_{<ρ}⁻¹`.
4. `o4CutCheck`: O4 cut testing whether any copy `s⁻¹T` ties at the root (`fold(s·r_ρ) ∈ prefix`)
   and achieves `rank1 ρ (a/s) < σ`.
5. `leafIsCanonical`: exact LEAF dedupe keeping only covers whose key `(ρ, σ, sorted tuple)` is
   minimal among all copies `s⁻¹T`.
6. `orderlyCoverChainSearch` (emptiness) and `orderlyTightOrbitChainSearch` (stage-1 tight orbit).

All soundness proofs live in `LonelyRunner/Sieve/OrderlySieve.lean` and
`LonelyRunner/Sieve/OrderlyCertChecker.lean` with strictly standard axioms.
-/

namespace LonelyRunner

/-! ### Section 1: Pure-`Init` Modular Folding, Inverse, and Ratio Tables -/

/-- Pure-`Init` mirror of `foldP`: representative of `±x (mod p)` in `[0, (p-1)/2]`. -/
@[inline] def fastFoldP (p x : Nat) : Nat :=
  let r := x % p
  if p < 2 * r then p - r else r

/-- Structural modular exponentiation `a^e mod m` (only called `≤ 254` times at table setup). -/
def fastModPow (a : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (a * fastModPow a e m) % m

/-- Precomputed Fermat inverse table `inv[x] = x^(p-2) mod p` for `0 ≤ x ≤ half`. -/
def invTable (p half : Nat) : Array Nat :=
  Array.ofFn fun i : Fin (half + 1) => fastModPow i.val (p - 2) p

/-- Flat `(half+1) × (half+1)` ratio table: `ratio[a * (half+1) + b] = foldP p (a * inv[b])`. -/
def ratioTable (p half : Nat) (inv : Array Nat) : Array Nat :=
  let stride := half + 1
  Array.ofFn fun idx : Fin (stride * stride) =>
    let a := idx.val / stride
    let b := idx.val % stride
    fastFoldP p (a * inv.getD b 0)

/-- Lookup `foldP p (a * b⁻¹)` in the flat ratio table. -/
@[inline] def ratioGet (ratio : Array Nat) (stride a b : Nat) : Nat :=
  ratio.getD (a * stride + b) 0

/-- Precomputed `mulR[s] = foldP p (s * r_rho)` table for a fixed root coverer `r_rho`. -/
def mulRTable (p half r_rho : Nat) : Array Nat :=
  Array.ofFn fun s : Fin (half + 1) => fastFoldP p (s.val * r_rho)

/-! ### Section 2: Rank Tables, O3 Forbid Propagation, O4 Cut, and Exact LEAF Dedupe -/

/-- Index of `v` in `l`, or `dflt` if not present. -/
def rankInListAux (v : Nat) : Nat → List Nat → Nat → Nat
  | _, [], dflt => dflt
  | idx, x :: xs, dflt => if x == v then idx else rankInListAux v (idx + 1) xs dflt

/-- Lookup table of size `half + 1` mapping `v` to its rank in `l` (or `half + 1` if absent). -/
def rankTableFromList (half : Nat) (l : List Nat) : Array Nat :=
  let dflt := half + 1
  Array.ofFn fun v : Fin (half + 1) => rankInListAux v.val 0 l dflt

/-- Build a `BitSet4` containing every element of `l`. -/
def bitSetOfList : List Nat → BitSet4
  | [] => BitSet4.zero
  | x :: xs => (bitSetOfList xs).set x

/-- O3 forbid set `F_s = s·R_{<ρ} ∪ s·R_{<ρ}⁻¹` for a single speed `s`. -/
def forbPropFor (p : Nat) (inv : Array Nat) (prevRoot : List Nat) (s : Nat) : BitSet4 :=
  prevRoot.foldl
    (fun acc r =>
      let f1 := fastFoldP p (s * r)
      let f2 := fastFoldP p (s * inv.getD r 0)
      (acc.set f1).set f2)
    BitSet4.zero

/-- O3 forbid propagation table for root subtree `rho` (`ofTable[s] = F_s`). -/
def forbPropTable (p half : Nat) (inv : Array Nat) (rootCovs : List Nat) (rho : Nat) :
    Array BitSet4 :=
  let prevRoot := rootCovs.take rho
  Array.ofFn fun s : Fin (half + 1) => forbPropFor p inv prevRoot s.val

/-- Depth-2 MRV time `tau1(rho)` (or `half` if none) and `rank1(rho)` table for root subtree `rho`. -/
def buildTau1Entry (half : Nat) (full : BitSet4) (masks covBits : Array BitSet4)
    (covTable : Array (List Nat)) (rootCovs : List Nat) (covered1 : BitSet4) (rho : Nat) :
    Nat × Array Nat :=
  let r_rho := rootCovs.getD rho 0
  let cov2 := covered1.or (masks[r_rho]?.getD BitSet4.zero)
  let forb2 := bitSetOfList (rootCovs.take rho)
  let packed := pickMrvTime4Packed full covBits cov2 forb2
  if (packed >>> 16) != 0xFFFF then
    let t1 := (packed &&& 0xFFFF).toNat
    if decide (t1 < half) && !cov2.test t1 then
      (t1, rankTableFromList half ((covTable[t1]?).getD []))
    else
      (half, Array.replicate (half + 1) (half + 1))
  else
    (half, Array.replicate (half + 1) (half + 1))

/-- Precompute `(tau1(rho), rank1(rho))` for every `rho < rootCovs.length`. -/
def buildTau1Tables (half : Nat) (full : BitSet4) (masks covBits : Array BitSet4)
    (covTable : Array (List Nat)) (rootCovs : List Nat) (covered1 : BitSet4) :
    Array Nat × Array (Array Nat) :=
  let entries := Array.ofFn fun idx : Fin rootCovs.length =>
    buildTau1Entry half full masks covBits covTable rootCovs covered1 idx.val
  (entries.map Prod.fst, entries.map Prod.snd)

/-- Check if any `a ∈ acc` satisfies `rank1Rho[ratio(a, s)] < sigma`. -/
def o4HasSmallRank (ratio rank1Rho : Array Nat) (stride sigma s : Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
    decide (rank1Rho.getD (ratioGet ratio stride a s) stride < sigma) ||
      o4HasSmallRank ratio rank1Rho stride sigma s rest

/-- O4 inner loop over candidate scaling elements `s ∈ acc`. -/
def o4CutLoop (ratio mulR rank1Rho : Array Nat) (stride sigma : Nat)
    (pre : BitSet4) (accRev : List Nat) : List Nat → Bool
  | [] => false
  | s :: rest =>
    (s != 1 && pre.test (mulR.getD s 0) &&
      o4HasSmallRank ratio rank1Rho stride sigma s accRev) ||
      o4CutLoop ratio mulR rank1Rho stride sigma pre accRev rest

/-- O4 cut: returns `true` if some copy `s⁻¹T` ties at the root (`fold(s·r_ρ) ∈ accRev`)
and has a prefix element `a ∈ accRev` with `rank1 ρ (a/s) < sigma`.
Disabled automatically when `sigma == 0`. -/
@[inline] def o4CutCheck (ratio mulR rank1Rho : Array Nat) (stride sigma : Nat)
    (accRev : List Nat) : Bool :=
  if sigma == 0 then
    false
  else
    let pre := bitSetOfList accRev
    o4CutLoop ratio mulR rank1Rho stride sigma pre accRev accRev

/-- Insertion sort on small `List Nat` (`n ≤ 15`). -/
def listInsertSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: listInsertSort x ys

def sortListNat : List Nat → List Nat
  | [] => []
  | x :: xs => listInsertSort x (sortListNat xs)

/-- Strict lexicographic comparison on `List Nat`. -/
def listLexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else listLexLt xs ys

/-- Minimum rank of elements of `l` under `rankArr` (with default `dflt`). -/
def minRankInList (rankArr : Array Nat) (dflt : Nat) : List Nat → Nat
  | [] => dflt
  | x :: xs => min (rankArr.getD x dflt) (minRankInList rankArr dflt xs)

/-- Returns `true` iff the copy `s⁻¹ · acc` has a strictly smaller key `(ρ, σ, sorted)` than `acc`. -/
def leafCopyLt (ratio rootRank : Array Nat) (rank1Tables : Array (Array Nat))
    (stride dflt rhoT sigmaT : Nat) (sortedT : List Nat) (acc : List Nat) (s : Nat) : Bool :=
  let copy := acc.map (fun a => ratioGet ratio stride a s)
  let rhoU := minRankInList rootRank dflt copy
  if rhoU < rhoT then
    true
  else if rhoT < rhoU then
    false
  else
    let rank1Rho := rank1Tables.getD rhoT #[]
    let sigmaU := minRankInList rank1Rho dflt copy
    if sigmaU < sigmaT then
      true
    else if sigmaT < sigmaU then
      false
    else
      listLexLt (sortListNat copy) sortedT

/-- Loop over all `s ∈ acc` checking if any copy `s⁻¹ · acc` beats `acc`. -/
def leafIsCanonicalLoop (ratio rootRank : Array Nat) (rank1Tables : Array (Array Nat))
    (stride dflt rhoT sigmaT : Nat) (sortedT : List Nat) (acc : List Nat) : List Nat → Bool
  | [] => true
  | s :: rest =>
    if s == 1 then
      leafIsCanonicalLoop ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc rest
    else if leafCopyLt ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc s then
      false
    else
      leafIsCanonicalLoop ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc rest

/-- Exact LEAF dedupe: returns `true` iff no copy `s⁻¹ · acc` has a strictly smaller key
`(ρ, σ, sorted)` than `acc`. -/
def leafIsCanonical (ratio rootRank : Array Nat) (rank1Tables : Array (Array Nat))
    (stride dflt rhoT : Nat) (acc : List Nat) : Bool :=
  let rank1Rho := rank1Tables.getD rhoT #[]
  let sigmaT := minRankInList rank1Rho dflt acc
  let sortedT := sortListNat acc
  leafIsCanonicalLoop ratio rootRank rank1Tables stride dflt rhoT sigmaT sortedT acc acc

/-! ### Section 3: Orderly Cover DFS (`O3 + O4 + LEAF`) -/

/-- Progressive-forbidding candidate loop with O3 child forbid propagation:
choosing `v` passes `forb.or ofTable[v]` to the child and `forb.set v` to later siblings. -/
@[specialize] def allCandsForbO3 (ofTable : Array BitSet4) (body : Nat → BitSet4 → Bool) :
    List Nat → BitSet4 → Bool
  | [], _ => true
  | v :: vs, forb =>
    if forb.test v then
      allCandsForbO3 ofTable body vs forb
    else
      body v (forb.or (ofTable.getD v BitSet4.zero)) &&
        allCandsForbO3 ofTable body vs (forb.set v)

/-- Indexed progressive-forbidding loop used at depth 1 (root `ρ`) and depth 2 (`σ`). -/
@[specialize] def allCandsIdxForb (body : Nat → Nat → BitSet4 → Bool) :
    Nat → List Nat → BitSet4 → Bool
  | _, [], _ => true
  | idx, v :: vs, forb =>
    if forb.test v then
      allCandsIdxForb body (idx + 1) vs forb
    else
      body idx v forb && allCandsIdxForb body (idx + 1) vs (forb.set v)

/-- Orderly `BitSet4` MRV cover search inside root subtree `rho` (and optional depth-2 `sigma`),
with O3 forbid propagation, O4 tie-break cut, capacity cut, and exact LEAF dedupe. -/
@[specialize] def orderlyCoverSearchU64 (half : Nat) (full : BitSet4)
    (masks covBits : Array BitSet4) (covTable : Array (List Nat))
    (ratio rootRank : Array Nat) (rank1Tables : Array (Array Nat))
    (ofTable : Array BitSet4) (mulR rank1Rho : Array Nat)
    (rho sigma : Nat) (leafCheck : List Nat → Bool) :
    Nat → BitSet4 → BitSet4 → List Nat → Bool
  | 0, covered, _, accRev =>
    !full.isSubsetOf covered ||
      !leafIsCanonical ratio rootRank rank1Tables (half + 1) (half + 1) rho accRev ||
      leafCheck accRev.reverse
  | 1, covered, forb, accRev =>
    let uncov := full.andNot covered
    let t := firstUncovered4Fast uncov
    if decide (t < half) then
      !covered.test t &&
        allCandsLeaf4
          (fun v =>
            !uncov.isSubsetOf (masks[v]?.getD BitSet4.zero) ||
              !leafIsCanonical ratio rootRank rank1Tables (half + 1) (half + 1) rho (v :: accRev) ||
              leafCheck (v :: accRev).reverse)
          forb ((covTable[t]?).getD [])
    else
      allCandsLeaf4
        (fun v =>
          !leafIsCanonical ratio rootRank rank1Tables (half + 1) (half + 1) rho (v :: accRev) ||
            leafCheck (v :: accRev).reverse)
        forb (List.range' 1 half)
  | rem' + 2, covered, forb, accRev =>
    if o4CutCheck ratio mulR rank1Rho (half + 1) sigma accRev then
      true
    else if capOK half (rem' + 2) full covered forb masks = false then
      true
    else
      let packed := pickMrvTime4Packed full covBits covered forb
      if (packed >>> 16) != 0xFFFF then
        let t := (packed &&& 0xFFFF).toNat
        decide (t < half) && !covered.test t &&
          allCandsForbO3 ofTable
            (fun v fChild =>
              orderlyCoverSearchU64 half full masks covBits covTable
                ratio rootRank rank1Tables ofTable mulR rank1Rho rho sigma leafCheck
                (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) fChild (v :: accRev))
            ((covTable[t]?).getD []) forb
      else
        allCandsForbO3 ofTable
          (fun v fChild =>
            orderlyCoverSearchU64 half full masks covBits covTable
              ratio rootRank rank1Tables ofTable mulR rank1Rho rho sigma leafCheck
              (rem' + 1) (covered.or (masks[v]?.getD BitSet4.zero)) fChild (v :: accRev))
          (List.range' 1 half) forb

/-- Generic top-level orderly (`O3 + O4 + LEAF`) cover search parameterized by `leafCheck`. -/
@[specialize] def orderlyCoverSearchTop (n p : Nat) (leafCheck : List Nat → Bool) : Bool :=
  if decide (n < 2) || decide (p ≤ 2) then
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
      let covered1 := masks[1]?.getD BitSet4.zero
      let packed0 := pickMrvTime4Packed full covBits covered1 BitSet4.zero
      if (packed0 >>> 16) != 0xFFFF then
        let t0 := (packed0 &&& 0xFFFF).toNat
        if decide (t0 < half) && !covered1.test t0 then
          let inv := invTable p half
          let ratio := ratioTable p half inv
          let rootCovs := (covTable[t0]?).getD []
          let rootRank := rankTableFromList half rootCovs
          let (tau1Times, rank1Tables) :=
            buildTau1Tables half full masks covBits covTable rootCovs covered1
          allCandsIdxForb
            (fun rho r_rho forbSib =>
              let ofTable := forbPropTable p half inv rootCovs rho
              let mulR := mulRTable p half r_rho
              let forbChild :=
                (forbSib.or (ofTable.getD 1 BitSet4.zero)).or (ofTable.getD r_rho BitSet4.zero)
              let covChild := covered1.or (masks[r_rho]?.getD BitSet4.zero)
              let remChild := n - 2
              let t1 := tau1Times.getD rho half
              let rank1Rho := rank1Tables.getD rho #[]
              if decide (0 < remChild) && decide (t1 < half) && !covChild.test t1 then
                allCandsIdxForb
                  (fun sigma v forb2 =>
                    let forbNext := forb2.or (ofTable.getD v BitSet4.zero)
                    let covNext := covChild.or (masks[v]?.getD BitSet4.zero)
                    orderlyCoverSearchU64 half full masks covBits covTable
                      ratio rootRank rank1Tables ofTable mulR rank1Rho rho sigma leafCheck
                      (remChild - 1) covNext forbNext [v, r_rho, 1])
                  0 ((covTable[t1]?).getD []) forbChild
              else
                orderlyCoverSearchU64 half full masks covBits covTable
                  ratio rootRank rank1Tables ofTable mulR rank1Rho rho 0 leafCheck
                  remChild covChild forbChild [r_rho, 1])
            0 rootCovs BitSet4.zero
        else
          false
      else
        false

/-- Standalone orderly (`O3 + O4 + LEAF`, `fix0` OFF) extended cover-chain emptiness verifier. -/
def orderlyCoverChainSearch (n p : Nat) (steps : List (Nat × Bool)) : Bool :=
  let cache := preloadLevelTables n p (stepLevels 1 steps)
  orderlyCoverSearchTop n p (fastLiftChainU64 n p cache 1 steps)

/-- Standalone orderly (`O3 + O4 + LEAF`, `fix0` OFF) stage-1 tight-orbit verifier. -/
def orderlyTightOrbitChainSearch (n p : Nat) (steps : List (Nat × Bool)) : Bool :=
  let cache := preloadLevelTables n p (stepLevels 1 steps)
  orderlyCoverSearchTop n p (fastLiftChainU64Orbit n p cache 1 steps)

/-- `k = 10` (`n = 9`, `ell = 10`) orderly lifting chain (`fix0` OFF on all steps). -/
def stepsNineOrderly : List (Nat × Bool) :=
  [(5, false), (2, false)]

/-- `k = 11` (`n = 10`, `ell = 16`) stage-1 orderly lifting chain (`fix0` OFF on all steps). -/
def stepsTenOrderly : List (Nat × Bool) :=
  [(2, false), (2, false), (2, false), (2, false)]

end LonelyRunner
