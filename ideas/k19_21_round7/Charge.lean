import FastGenum

open LonelyRunner.FastGenum
namespace TestPrefix
set_option maxRecDepth 4096
set_option maxHeartbeats 0

-- Numeric checks only. The comparison with the grid average is a separate theorem.
def check (n a : Nat) (rows : Array (Array Int)) (raw : String) (expected : RatQ) : Bool := Id.run do
  let some c := decodeSOSCert raw | return false
  if !checkTernaryRieszSOSCert n 4 6 c then return false
  if a ≤ 6 || a > n || rows.size != 5 then return false
  if !(rows.all fun z => z.size == a && z.all (fun x => x.natAbs ≤ 1)) then return false
  for i in [0:4] do
    if !(isZeroVecI (rows[i]!.extract 6 a)) then return false
    if !(isZeroVecI (kerMulVec c.ker (rows[i]!.extract 0 6))) then return false
  if !((rows[4]!.extract 6 a).all (fun x => x.natAbs == 1)) then return false
  let proj := kerMulVec c.ker (rows[4]!.extract 0 6)
  let u := a - 6
  let w := (RatQ.ofInt ((n : Int) - 6)).sub c.tVal
  let mut total := RatQ.zero
  for (h,f,g) in c.fgTern do
    let p := kerMulVec c.ker h
    let mult := if isZeroVecI h then (1 : Int) else 2
    if isZeroVecI p then
      total := total.add ((g.add (w.mul f)).mul (RatQ.ofInt mult))
    let mass := h.foldl (fun j x => j+x.natAbs) 0
    if (mass + u) % 2 == 1 then
      let coeff := g.add ((w.sub (RatQ.ofInt (2*(u:Int)))).mul f)
      let cost := coeff.mul ⟨mult * (-1)^u, 2^u⟩
      if RatQ.zero.lt cost then
        if p == proj then total := total.add cost
        if p == vecNegI proj then total := total.add cost
  return total.lt RatQ.zero && total.eq expected
end TestPrefix
