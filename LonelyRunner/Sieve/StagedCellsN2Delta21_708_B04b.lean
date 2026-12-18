import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B04b=b1015ccb7d49f7a2

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B04b : String := include_str "CertData21_708/B04b.cert"
def bounds_B04b : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_B04b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B04b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 790) (7849 / 10) 785 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B04b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
