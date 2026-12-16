import LonelyRunner.Sieve.QuarticCertCodec
open LonelyRunner.QuarticCertCodec LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticIgnitionBridge

def recordRow (k g m l c d : Nat) : IO Unit :=
  IO.println s!"{k} {g} {m} {l} {c} {d}"

def ignRows (k : Nat) (w : QuarticStage2WitnessIgnition) : IO Unit := do
  match w with
  | .pdd _ r => recordRow k r.Gp r.m_c r.k_c r.c_c r.d_c
  | .rhoT3wPdd _ r | .wComplPdd _ r => recordRow k r.Gp r.m_c r.k_c r.c_c r.d_c
  | .pddLadder _ r =>
    if let some (m,l,c,d) := r.topPdd then recordRow k r.gTop m l c d
    for b in r.buckets do
      if b.dLo > 1 then recordRow k b.dLo b.m_c b.k_c b.c_c b.d_c
  | _ => pure ()

def main (paths : List String) : IO Unit := do
  for p in paths do
    let name := (p.splitOn "/").getLast!
    IO.println s!"chunk {name}"
    let bs ← IO.FS.readBinFile p
    let some (count, pos) := readNat bs 0 | throw <| IO.userError "bad count"
    let mut j := pos
    for _ in [:count] do
      if name.startsWith "B" then
        let some (sh, pos') := decodeBoostedShardAt bs j | throw <| IO.userError "boost"
        j := pos'
        for reg in sh.regions do
          for iv in reg.chains do
            for c in iv.cells ++ [iv.overflowCell] do
              for st in c.steps ++ c.rounds.flatMap (·.steps) do
                for adv in st.advances do
                  for (k,w) in adv.s2Certs do
                    match w with
                    | .ign z => ignRows k z
                    | .rhoT3wBoostPdd _ _ r => recordRow k r.Gp r.m_c r.k_c r.c_c r.d_c
                    | _ => pure ()
      else
        let some (sh, pos') := decodeN2ShardAt bs j | throw <| IO.userError "N2"
        j := pos'
        for reg in sh.regions do
          for layer in reg.layers do
            for iv in layer.chains do
              for c in iv.cells ++ [iv.overflowCell] do
                for st in c.steps ++ c.rounds.flatMap (·.steps) do
                  for adv in st.advances do
                    for (k,w) in adv.s2Certs do
                      match w with
                      | .ign z => ignRows k z
                      | .tailGePdd _ _ _ r => recordRow k r.Gp r.m_c r.k_c r.c_c r.d_c
                      | .tailLeLagrangePdd _ r => recordRow k r.Gp r.m_c r.k_c r.c_c r.d_c
                      | _ => pure ()
    unless j == bs.size do throw <| IO.userError "trailing data"
