/-!
# `QuarticN2KernelInit`: Zero-Mathlib `Init`-Only Strict-CBV Kernel Checker Pilot

Standalone `Init`-only (ZERO `Mathlib` imports) computational kernel for Wave N2 / Boosted
quartic certificates, implementing Silver's `LaneFarkasVM` strict Call-By-Value (`letNat` /
`letList`) forcing pattern plus unreduced nonnegative/signed rational arithmetic (`QPos`/`Q`,
avoiding `Nat.gcd` overhead and using kernel-primitive GMP `Nat.pow`).

Intended for `decide +kernel` benchmarking against `native_decide` on real `CertData18`
(`B00.cert`, `N04a.cert`, `N10a.cert`) shards.
-/

namespace LonelyRunner.QuarticN2KernelInit

set_option maxRecDepth 2000000

/-! ## §1  Strict Call-By-Value Forcing Combinators (`letNat` / `letInt` / `letList`) -/

@[inline] def letNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[inline] def letInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => letNat n fun n' => k (Int.ofNat n')
  | Int.negSucc n => letNat n fun n' => k (Int.negSucc n')

@[inline] def letBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

@[inline] def letList {α β : Type} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | a :: as => k (a :: as)

/-! ## §2  Unreduced Rational Types (`QPos`, `Q`) with Strict CBV Arithmetic -/

/-- Unreduced nonnegative rational `num / den` (`den > 0`). Zero `Nat.gcd` overhead in kernel. -/
structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

@[inline] def letQPos {α : Type} (q : QPos) (k : QPos → α) : α :=
  letNat q.num fun n => letNat q.den fun d => k ⟨n, d⟩

@[inline] def QPos.le (a b : QPos) : Bool :=
  letNat (a.num * b.den) fun lhs =>
  letNat (b.num * a.den) fun rhs =>
    Nat.ble lhs rhs

@[inline] def QPos.lt (a b : QPos) : Bool :=
  letNat (a.num * b.den) fun lhs =>
  letNat (b.num * a.den) fun rhs =>
    Nat.blt lhs rhs

@[inline] def QPos.eq (a b : QPos) : Bool :=
  letNat (a.num * b.den) fun lhs =>
  letNat (b.num * a.den) fun rhs =>
    Nat.beq lhs rhs

@[inline] def QPos.add (a b : QPos) : QPos :=
  letNat (a.num * b.den + b.num * a.den) fun n =>
  letNat (a.den * b.den) fun d => ⟨n, d⟩

@[inline] def QPos.mul (a b : QPos) : QPos :=
  letNat (a.num * b.num) fun n =>
  letNat (a.den * b.den) fun d => ⟨n, d⟩

@[inline] def QPos.div (a b : QPos) : QPos :=
  letNat (a.num * b.den) fun n =>
  letNat (a.den * b.num) fun d => ⟨n, d⟩

@[inline] def QPos.pow (a : QPos) (k : Nat) : QPos :=
  letNat (a.num ^ k) fun n =>
  letNat (a.den ^ k) fun d => ⟨n, d⟩

@[inline] def QPos.min (a b : QPos) : QPos :=
  if a.le b then a else b

@[inline] def QPos.max (a b : QPos) : QPos :=
  if a.le b then b else a

@[inline] def QPos.subTrunc (a b : QPos) : QPos :=
  letNat (a.num * b.den) fun lhs =>
  letNat (b.num * a.den) fun rhs =>
    if Nat.ble lhs rhs then ⟨0, 1⟩
    else
      letNat (lhs - rhs) fun n =>
      letNat (a.den * b.den) fun d => ⟨n, d⟩

/-! ## §3  Lagrange `M_in` / `M_out` Unimodal Bracket Checkers (Strict CBV) -/

structure LagrangeMinCertInit where
  mu : QPos
  tL : QPos
  tR : QPos
  kExp : Nat
  bound : QPos
  deriving DecidableEq, Repr

structure LagrangeMoutCertInit where
  mu : QPos
  tL : QPos
  tR : QPos
  kExp : Nat
  bound : QPos
  deriving DecidableEq, Repr

/-- Exact strict-CBV check of `QuarticSharpCore.checkLagrangeMinCert` (zero `Nat.gcd`). -/
def checkLagrangeMinCBV (c : LagrangeMinCertInit) : Bool :=
  let mn := c.mu.num; let md := c.mu.den
  let ln := c.tL.num; let ld := c.tL.den
  let rn := c.tR.num; let rd := c.tR.den
  let bn := c.bound.num; let bd := c.bound.den
  let kExp := c.kExp
  if md == 0 || ld == 0 || rd == 0 || bd == 0 || kExp == 0 || bn == 0 || ln == 0 then false
  else if !(Nat.ble (ln * rd) (rn * ld) && Nat.ble rn rd) then false
  else
  letNat (ln * ln) fun ln2 =>
  letNat (ln2 * ln2) fun ln4 =>
  letNat (ln4 * ln4) fun ln8 =>
  letNat (ld * ld) fun ld2 =>
  letNat (ld2 * ld2) fun ld4 =>
  letNat (ld4 * ld2 * ld) fun ld7 =>
  letNat (ld + ln) fun sL =>
  if !Nat.ble (mn * ln8 * (8 * ld + 7 * ln)) (8 * md * ld7 * (sL * sL)) then false
  else
  letNat (rn * rn) fun rn2 =>
  letNat (rn2 * rn2) fun rn4 =>
  letNat (rn4 * rn4) fun rn8 =>
  letNat (rd * rd) fun rd2 =>
  letNat (rd2 * rd2) fun rd4 =>
  letNat (rd4 * rd4) fun rd8 =>
  let rOk :=
    if Nat.beq rn rd then true
    else
      letNat (rd4 * rd2 * rd) fun rd7 =>
      letNat (rd + rn) fun sR =>
      Nat.ble (8 * md * rd7 * (sR * sR)) (mn * rn8 * (8 * rd + 7 * rn))
  if !rOk then false
  else
  letNat (mn * ln8) fun yn =>
  letNat (md * ld7 * sL * kExp) fun yd =>
  letNat (yn * yn) fun yn2 =>
  letNat (yd * yd) fun yd2 =>
  letNat (yd2 * yd2) fun yd4 =>
  letNat (24 * yd4 + 24 * yn * (yd2 * yd) + 12 * yn2 * yd2 + 4 * (yn2 * yn) * yd + yn2 * yn2) fun stepN =>
  letNat (24 * yd4) fun stepD =>
  letNat (stepN ^ kExp) fun expN =>
  letNat (stepD ^ kExp) fun expD =>
  Nat.ble (rn8 * bd * expD) (rd8 * bn * expN)

/-- Exact strict-CBV check of `QuarticSharpCore.checkLagrangeMoutCert` (zero `Nat.gcd`). -/
def checkLagrangeMoutCBV (n : Nat) (c : LagrangeMoutCertInit) : Bool :=
  if Nat.blt n 8 then false else
  let n8 := n - 8
  let mn := c.mu.num; let md := c.mu.den
  let ln := c.tL.num; let ld := c.tL.den
  let rn := c.tR.num; let rd := c.tR.den
  let bn := c.bound.num; let bd := c.bound.den
  let kExp := c.kExp
  if md == 0 || ld == 0 || rd == 0 || bd == 0 || kExp == 0 || bn == 0 || ln == 0 then false
  else if !(Nat.ble (ln * rd) (rn * ld) && Nat.ble rn rd) then false
  else
  letNat (ln * ln) fun ln2 =>
  letNat (ln2 * ln2) fun ln4 =>
  letNat (ln4 * ln4) fun ln8 =>
  letNat (ld * ld) fun ld2 =>
  letNat (ld2 * ld2) fun ld4 =>
  letNat (ld4 * ld2 * ld) fun ld7 =>
  letNat (ld4 * ld4) fun ld8 =>
  letNat (ld + ln) fun sL =>
  -- (n-8)*tL + mu * tL^8 * (8 + 7*tL) / (1 + tL) <= 8
  -- Multiply by md * ld^8 * sL:
  -- n8 * ln * md * ld7 * sL + mn * ln8 * (8 * ld + 7 * ln) <= 8 * md * ld8 * sL
  if !Nat.ble (n8 * ln * md * ld7 * sL + mn * ln8 * (8 * ld + 7 * ln)) (8 * md * ld8 * sL) then false
  else
  letNat (rn * rn) fun rn2 =>
  letNat (rn2 * rn2) fun rn4 =>
  letNat (rn4 * rn4) fun rn8 =>
  letNat (rd * rd) fun rd2 =>
  letNat (rd2 * rd2) fun rd4 =>
  letNat (rd4 * rd4) fun rd8 =>
  let rOk :=
    if Nat.beq rn rd then true
    else
      letNat (rd4 * rd2 * rd) fun rd7 =>
      letNat (rd + rn) fun sR =>
      Nat.ble (8 * md * rd8 * sR) (n8 * rn * md * rd7 * sR + mn * rn8 * (8 * rd + 7 * rn))
  if !rOk then false
  else
  -- tR^8 <= bound * (1 + tL)^n * taylorExpLoQ kExp (mu * tL^8 / (1 + tL))
  letNat (mn * ln8) fun yn =>
  letNat (md * ld7 * sL * kExp) fun yd =>
  letNat (yn * yn) fun yn2 =>
  letNat (yd * yd) fun yd2 =>
  letNat (yd2 * yd2) fun yd4 =>
  letNat (24 * yd4 + 24 * yn * (yd2 * yd) + 12 * yn2 * yd2 + 4 * (yn2 * yn) * yd + yn2 * yn2) fun stepN =>
  letNat (24 * yd4) fun stepD =>
  letNat (stepN ^ kExp) fun expN =>
  letNat (stepD ^ kExp) fun expD =>
  letNat (sL ^ n) fun sLn =>
  letNat (ld ^ n) fun ldn =>
  Nat.ble (rn8 * bd * ldn * expD) (rd8 * bn * sLn * expN)

/-! ## §4  `checkExpDivPowCBV` & `checkRatLogCBV` (Strict CBV) -/

/-- Exact strict-CBV check of `QuarticSharpCore.checkExpDivPowQ` for `x = xNeg ? -|x| : |x|`. -/
def checkExpDivPowCBV (kExp m : Nat) (xNeg : Bool) (xAbs W cap : QPos) : Bool :=
  if kExp == 0 || W.num == 0 || W.den == 0 || cap.num == 0 || cap.den == 0 || xAbs.den == 0 then false
  else
  letNat (W.num ^ m) fun wn =>
  letNat (W.den ^ m) fun wd =>
  letNat (xAbs.num) fun yn =>
  letNat (xAbs.den * kExp) fun yd =>
  if xNeg || yn == 0 then
    -- x <= 0: 1 <= cap * W^m * taylorExpLoQ kExp (-x)
    letNat (yn * yn) fun yn2 =>
    letNat (yd * yd) fun yd2 =>
    letNat (yd2 * yd2) fun yd4 =>
    letNat (24 * yd4 + 24 * yn * (yd2 * yd) + 12 * yn2 * yd2 + 4 * (yn2 * yn) * yd + yn2 * yn2) fun stepN =>
    letNat (24 * yd4) fun stepD =>
    letNat (stepN ^ kExp) fun expN =>
    letNat (stepD ^ kExp) fun expD =>
    Nat.ble (cap.den * wd * expD) (cap.num * wn * expN)
  else
    -- x > 0: step = 1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120 > 0 and 1 <= cap * W^m * step^kExp
    letNat (yn * yn) fun yn2 =>
    letNat (yn2 * yn) fun yn3 =>
    letNat (yn2 * yn2) fun yn4 =>
    letNat (yn4 * yn) fun yn5 =>
    letNat (yd * yd) fun yd2 =>
    letNat (yd2 * yd) fun yd3 =>
    letNat (yd2 * yd2) fun yd4 =>
    letNat (yd4 * yd) fun yd5 =>
    letNat (120 * yd5 + 60 * yn2 * yd3 + 5 * yn4 * yd) fun posPart =>
    letNat (120 * yn * yd4 + 20 * yn3 * yd2 + yn5) fun negPart =>
    if Nat.ble posPart negPart then false
    else
      letNat (posPart - negPart) fun stepN =>
      letNat (120 * yd5) fun stepD =>
      letNat (stepN ^ kExp) fun expN =>
      letNat (stepD ^ kExp) fun expD =>
      Nat.ble (cap.den * wd * expD) (cap.num * wn * expN)

/-- Exact strict-CBV Horner evaluator for `∑_{i=0}^{t-1} (rn/rd)^i / i!`. -/
def taylorHornerCBV (rn rd : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    letNat (den * rd * (k + 1) + rn * num) fun num' =>
    letNat (den * rd * (k + 1)) fun den' =>
      taylorHornerCBV rn rd k num' den'

/-- Exact strict-CBV check of `Staged.checkRatLogCert`:
    `(ratio)^n < (2718281828/1000000000)^m * ∑_{i<t} r^i / i!`. -/
def checkRatLogCBV (n : Nat) (ratio B : QPos) (m t : Nat) (r : QPos) : Bool :=
  if ratio.num == 0 || ratio.den == 0 || B.den == 0 || r.den == 0 then false
  else
  -- m + r <= 2 * B
  letNat ((m * r.den + r.num) * B.den) fun mrLhs =>
  letNat (2 * B.num * r.den) fun mrRhs =>
  if !Nat.ble mrLhs mrRhs then false
  else
  letNat (ratio.num ^ n) fun lhsN =>
  letNat (ratio.den ^ n) fun lhsD =>
  letNat (679570457 ^ m) fun eN =>
  letNat (250000000 ^ m) fun eD =>
  let (sN, sD) := if t == 0 then (0, 1) else taylorHornerCBV r.num r.den (t - 1) 1 1
  letNat sN fun sN' =>
  letNat sD fun sD' =>
  letNat (lhsN * eD * sD') fun L =>
  letNat (lhsD * eN * sN') fun R =>
  Nat.blt L R

/-! ## §5  `checkTangEdgeCBV` & `checkRppN2CellCBV` (Strict CBV) -/

def quarticTangentsInit : List (QPos × QPos) := [
  (⟨389, 250⟩, ⟨9801, 2000⟩),
  (⟨83, 50⟩, ⟨397, 250⟩),
  (⟨3389, 2000⟩, ⟨142, 125⟩),
  (⟨3043, 2000⟩, ⟨937, 125⟩),
  (⟨3423, 2000⟩, ⟨387, 400⟩),
  (⟨1729, 1000⟩, ⟨827, 1000⟩),
  (⟨873, 500⟩, ⟨1419, 2000⟩),
  (⟨3527, 2000⟩, ⟨611, 1000⟩),
  (⟨3561, 2000⟩, ⟨66, 125⟩),
  (⟨3613, 2000⟩, ⟨427, 1000⟩),
  (⟨733, 400⟩, ⟨139, 400⟩),
  (⟨1867, 1000⟩, ⟨267, 1000⟩),
  (⟨1487, 1000⟩, ⟨23643, 2000⟩),
  (⟨581, 400⟩, ⟨19307, 1000⟩),
  (⟨567, 400⟩, ⟨1643, 50⟩),
  (⟨2731, 2000⟩, ⟨1999, 25⟩),
  (⟨2627, 2000⟩, ⟨5609, 25⟩),
  (⟨2523, 2000⟩, ⟨766, 1⟩),
  (⟨2419, 2000⟩, ⟨3464, 1⟩),
  (⟨463, 400⟩, ⟨24561, 1⟩),
  (⟨221, 200⟩, ⟨396019, 1⟩),
  (⟨421, 400⟩, ⟨47669532, 1⟩),
  (⟨407, 400⟩, ⟨99854115480, 1⟩)
]

def checkTangentsLoop (hasK0 : Bool) (k : Nat) (r2_4 wEff hUp rhsSq : QPos) :
    List (QPos × QPos) → Bool
  | [] => false
  | (a, b) :: rest =>
    let qUp :=
      if hasK0 then
        QPos.add (QPos.add ⟨2, 1⟩ (QPos.mul ⟨k - 1, 1⟩ a)) (QPos.mul b wEff)
      else
        QPos.add (QPos.mul ⟨k, 1⟩ a) (QPos.mul b wEff)
    letQPos qUp fun qUp' =>
    if (QPos.mul (QPos.mul r2_4 qUp') hUp).le rhsSq then true
    else checkTangentsLoop hasK0 k r2_4 wEff hUp rhsSq rest

/-- Exact strict-CBV check of `QuarticIgnitionBridge.checkTangEdgeQ`. -/
def checkTangEdgeCBV (hasK0 : Bool) (k : Nat) (r wHi hUp rhsSq : QPos) : Bool :=
  if k == 0 then true
  else
  letQPos (QPos.mul ⟨4, 1⟩ (QPos.mul r r)) fun r2_4 =>
  if (QPos.mul (QPos.mul r2_4 ⟨2 * k, 1⟩) hUp).le rhsSq then true
  else if hasK0 && k == 1 then
    (QPos.mul (QPos.mul r2_4 ⟨2, 1⟩) hUp).le rhsSq
  else
    let wEff := if hasK0 then QPos.subTrunc wHi ⟨1, 2⟩ else wHi
    letQPos wEff fun wEff' =>
    checkTangentsLoop hasK0 k r2_4 wEff' hUp rhsSq quarticTangentsInit

structure RppN2CellInit where
  wLo : QPos
  wHi : QPos
  lam : QPos
  alphaSq : QPos
  r1 : QPos
  r2 : QPos
  deriving DecidableEq, Repr

def maxNonSupCard (n j s kStar rho : Nat) : Nat :=
  if rho <= j - s - 2 then n + rho - j - kStar else n - s - kStar

def maxNonSupSdiffCard (n j s kStar rho : Nat) : Nat :=
  if rho <= j - s - 1 then n + rho - j - 1 - kStar else n - s - kStar

def allRangeCBV (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
    if f idx then
      letNat (idx + 1) fun idx' => allRangeCBV f rem idx'
    else false

/-- Exact strict-CBV check of `QuarticN2Kernel.checkRppN2CellQ`. -/
def checkRppN2CellCBV (n j s kG : Nat) (W_hi : QPos) (caseA : Bool) (c : RppN2CellInit) : Bool :=
  if !(2 <= j - s && j <= n - 2 && 2 <= kG && kG <= n - j && 0 < W_hi.num &&
       c.wLo.le c.wHi && c.lam.le ⟨1, 1⟩ && (c.lam.num == 0 || 0 < c.wLo.num) &&
       0 < c.alphaSq.num && c.alphaSq.le ⟨1, 1⟩) then false
  else
  let oneMinus2g : QPos := ⟨n - 1, n + 1⟩
  letQPos (QPos.mul oneMinus2g oneMinus2g) fun om2gSq =>
  letQPos (QPos.mul c.r1 c.r1) fun r1Sq =>
  letQPos (QPos.mul c.r2 c.r2) fun r2Sq =>
  if !r1Sq.le (QPos.mul c.alphaSq r2Sq) then false
  else if !(QPos.mul ⟨8, 1⟩ r1Sq).le om2gSq then false
  else
  letQPos (QPos.mul c.lam c.lam) fun lamSq =>
  letQPos (QPos.subTrunc ⟨1, 1⟩ c.lam) fun oneMinusLam =>
  letQPos (QPos.mul oneMinusLam oneMinusLam) fun omLamSq =>
  let hOffSingle : QPos :=
    if c.lam.num == 0 then ⟨1, 1⟩
    else QPos.add ⟨1, 1⟩ (QPos.div (QPos.mul lamSq ⟨1, 2⟩) c.wLo)
  letQPos hOffSingle fun hOffSingle' =>
  if !(QPos.mul (QPos.mul ⟨8, 1⟩ r2Sq) hOffSingle').le om2gSq then false
  else if !Nat.ble (2 * kG) (2 * (n + 1)) then false
  else
  let wGHi :=
    if caseA then QPos.min c.wHi (QPos.min ⟨kG, 2⟩ W_hi)
    else QPos.min c.wHi (QPos.min ⟨kG, 2⟩ (QPos.subTrunc W_hi ⟨1, 2⟩))
  let wOffHi :=
    if caseA then QPos.subTrunc W_hi (QPos.max ⟨1, 2⟩ c.wLo)
    else QPos.subTrunc W_hi c.wLo
  let hGUp := QPos.add ⟨1, 1⟩ (QPos.mul omLamSq (QPos.subTrunc ⟨1, 1⟩ (QPos.div c.wLo W_hi)))
  letQPos wGHi fun wGHi' =>
  letQPos wOffHi fun wOffHi' =>
  letQPos hGUp fun hGUp' =>
  let rhsG : QPos := ⟨2 * (n + 1) - 2 * kG, n + 1⟩
  if !checkTangEdgeCBV caseA kG c.r1 wGHi' hGUp' (QPos.mul rhsG rhsG) then false
  else
  -- Superset H >= G_*
  let supOk := allRangeCBV (fun off =>
    let rho := off + 3
    let maxA := if rho <= j - s then n + rho - j - 2 - kG else n - s - kG
    allRangeCBV (fun aOff =>
      let kA := aOff + 1
      let kH := kG + kA
      letQPos (QPos.min ⟨kA, 2⟩ wOffHi') fun wA =>
      letQPos (if c.lam.num == 0 then ⟨0, 1⟩ else QPos.div (QPos.mul lamSq wA) c.wLo) fun tl =>
      letQPos (QPos.add ⟨rho, 1⟩ tl) fun hA =>
      letQPos (QPos.min ⟨kH, 2⟩ (QPos.min (QPos.add c.wHi ⟨kA, 2⟩) W_hi)) fun wHTrue =>
      letQPos (QPos.min ⟨kH, 2⟩ (QPos.min (QPos.add c.wHi ⟨kA, 2⟩) (QPos.subTrunc W_hi ⟨1, 2⟩))) fun wHFalse =>
      letQPos (QPos.add (QPos.add ⟨rho - 1, 1⟩ (QPos.mul omLamSq (QPos.subTrunc ⟨1, 1⟩ (QPos.div (QPos.max ⟨1, 2⟩ c.wLo) W_hi)))) tl) fun hHTrue =>
      letQPos (QPos.add (QPos.add ⟨rho - 1, 1⟩ (QPos.mul omLamSq (QPos.subTrunc ⟨1, 1⟩ (QPos.div c.wLo W_hi)))) tl) fun hHFalse =>
      let directOk :=
        if !Nat.ble (2 * kH) (rho * (n + 1)) then false
        else
          let rhs : QPos := ⟨rho * (n + 1) - 2 * kH, n + 1⟩
          letQPos (QPos.mul rhs rhs) fun rhsSq =>
          checkTangEdgeCBV true kH c.r2 wHTrue hHTrue rhsSq &&
          (caseA || checkTangEdgeCBV false kH c.r2 wHFalse hHFalse rhsSq)
      if directOk then true
      else
        if !Nat.ble (2 * kA) ((rho - 2) * (n + 1)) then false
        else
          let rhs : QPos := ⟨(rho - 2) * (n + 1) - 2 * kA, n + 1⟩
          letQPos (QPos.mul rhs rhs) fun rhsSq =>
          checkTangEdgeCBV (!caseA) kA c.r2 wA hA rhsSq &&
          checkTangEdgeCBV false kA c.r2 wA hA rhsSq
    ) maxA 0
  ) (j - s - 1) 0
  if !supOk then false
  else
  -- Non-superset H
  allRangeCBV (fun off =>
    let rho := off + 2
    let maxDisj := maxNonSupCard n j s kG rho
    let maxSd := maxNonSupSdiffCard n j s kG rho
    allRangeCBV (fun dOff =>
      let kD := dOff + 1
      letQPos (QPos.min ⟨kD, 2⟩ wOffHi') fun wD =>
      letQPos (if c.lam.num == 0 then ⟨rho, 1⟩ else QPos.add ⟨rho, 1⟩ (QPos.div (QPos.mul lamSq wD) c.wLo)) fun hD =>
      if !Nat.ble (2 * kD) (rho * (n + 1)) then false
      else
        let rhs : QPos := ⟨rho * (n + 1) - 2 * kD, n + 1⟩
        letQPos (QPos.mul rhs rhs) fun rhsSq =>
        checkTangEdgeCBV (!caseA) kD c.r2 wD hD rhsSq &&
        checkTangEdgeCBV false kD c.r2 wD hD rhsSq
    ) maxDisj 0 &&
    allRangeCBV (fun sOff =>
      let kA := sOff + 1
      letQPos (QPos.min ⟨kA, 2⟩ wOffHi') fun wA =>
      letQPos (if c.lam.num == 0 then ⟨rho, 1⟩ else QPos.add ⟨rho, 1⟩ (QPos.div (QPos.mul lamSq wA) c.wLo)) fun hA =>
      if !Nat.ble (2 * kA) ((rho - 1) * (n + 1)) then false
      else
        let rhs : QPos := ⟨(rho - 1) * (n + 1) - 2 * kA, n + 1⟩
        letQPos (QPos.mul rhs rhs) fun rhsSq =>
        checkTangEdgeCBV (!caseA) kA c.r2 wA hA rhsSq &&
        checkTangEdgeCBV false kA c.r2 wA hA rhsSq
    ) maxSd 0
  ) (j - s - 1) 0

/-! ## §6  Batch Strict-CBV Runners (`letList`) -/

def allLminCBV : List LagrangeMinCertInit → Bool
  | [] => true
  | c :: cs => if checkLagrangeMinCBV c then allLminCBV cs else false

def allLmoutCBV (n : Nat) : List LagrangeMoutCertInit → Bool
  | [] => true
  | c :: cs => if checkLagrangeMoutCBV n c then allLmoutCBV n cs else false

def allRppN2CellsCBV : List (Nat × Nat × Nat × Nat × QPos × Bool × RppN2CellInit) → Bool
  | [] => true
  | (n, j, s, kG, wHi, caseA, c) :: cs =>
    if checkRppN2CellCBV n j s kG wHi caseA c then allRppN2CellsCBV cs else false

end LonelyRunner.QuarticN2KernelInit
