import LonelyRunner.Sieve.StagedCellsN2Delta21_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B04b=c4571dae887fa793

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B04b : String := include_str "CertData21/B04b.cert"
def bounds_B04b : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_B04b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B04b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 780) (7649 / 10) 765 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B04b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21
