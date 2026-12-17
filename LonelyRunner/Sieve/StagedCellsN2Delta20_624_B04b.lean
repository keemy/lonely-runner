import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B04b=15b2f6ef398e1848

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B04b : String := include_str "CertData20_624/B04b.cert"
def bounds_B04b : List (ℚ × ℚ) := [((63 / 50), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_B04b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B04b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B04b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
