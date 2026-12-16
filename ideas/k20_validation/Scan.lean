import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
open LonelyRunner.QuarticCertCodec LonelyRunner.StagedCellsN2Delta20
def main (paths : List String) : IO Unit := do
  for r in [1:15] do
    for a in [r+1:20] do
      IO.println s!"cap {r} {a} {capN2_19 r a}"
  let mut i := 0
  for p in paths do
    let bs ← IO.FS.readBinFile p
    let some (count, pos) := readNat bs 0 | throw <| IO.userError "bad count"
    let mut j := pos
    for _ in [:count] do
      let some (sh, pos') := decodeN2ShardAt bs j | throw <| IO.userError "decode"
      j := pos'
      for reg in sh.regions do
        for layer in reg.layers do
          for iv in layer.chains do
            i := i + 1
            for c in iv.cells ++ [iv.overflowCell] do
              let st := (c.steps.getLast?.map (·.next)).getD c.initStage
              IO.println s!"{i} {iv.lo} {iv.hi} {layer.s_cut} {layer.w_cut} {c.r} {c.a} {c.dCell} {c.sMax} {st.row.m} {st.row.X} {st.row.PsNat.getLast?.getD 0} {st.B_stage}"
    unless bs.size == j do throw <| IO.userError "trailing bytes"
