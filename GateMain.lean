import LonelyRunner.Sieve.CoverChecker

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  let b := LonelyRunner.coverChainSearch 6 41 LonelyRunner.stepsSix
  let t1 ← IO.monoMsNow
  IO.println s!"coverChainSearch 6 41 stepsSix = {b} in {t1 - t0} ms"
