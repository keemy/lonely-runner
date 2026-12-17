import Std
namespace LonelyRunner.RoundFour

/-- A bounded outer decoder for QCert1. The standard checker still validates the expanded bytes. -/
def expand (input : String) (expected : Nat) : Option String := Id.run do
  let data := input.toUTF8
  let mut buf := ByteArray.emptyWithCapacity expected
  let mut pos := 0
  for _ in [:data.size] do
    if pos ≥ data.size then break
    let x := data[pos]!
    pos := pos + 1
    if x == 126 then
      if data.size < pos + 6 then return none
      let mut v := 0
      for _ in [:6] do
        let d := data[pos]!.toNat
        if d < 48 || d ≥ 112 then return none
        pos := pos + 1
        v := v * 64 + (d - 48)
      let back := v / 4096
      let len := v % 4096
      if back == 0 || back > buf.size || len < 8 || buf.size + len > expected then return none
      for _ in [:len] do
        let src := buf[buf.size - back]!
        buf := buf.push src
    else
      if x < 32 || x ≥ 112 || buf.size ≥ expected then return none
      buf := buf.push x
  if pos != data.size || buf.size != expected then return none
  return String.fromUTF8? buf

example : expand "abc~000309" 12 = some "abcabcabcabc" := by decide +kernel
example : expand "~000008" 8 = none := by decide +kernel
example : expand "abc~000309" 11 = none := by decide +kernel
example : expand "abc~000" 3 = none := by decide +kernel
end LonelyRunner.RoundFour
