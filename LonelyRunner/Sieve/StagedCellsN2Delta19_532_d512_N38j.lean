import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N38j=0f7a3eebcad83682

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N38j : String := include_str "CertData19_532_d512/N38j.cert"
def bounds_N38j : List (ℚ × ℚ) := [(7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N38j_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N38j ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some (5339 / 10)) (5333 / 10) (2667 / 5) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N38j) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
