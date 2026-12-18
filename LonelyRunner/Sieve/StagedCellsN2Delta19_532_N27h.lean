import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N27h=b2985430b5e14756

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N27h : String := include_str "CertData19_532/N27h.cert"
def bounds_N27h : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N27h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N27h ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some (5339 / 10)) (5333 / 10) (2667 / 5) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N27h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
