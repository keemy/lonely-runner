import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11c=1ae74e59a99e33c2

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11c : String := include_str "CertData19/N11c.cert"
def bounds_N11c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N11c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
