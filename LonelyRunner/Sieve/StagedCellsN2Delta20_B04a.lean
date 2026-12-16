import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B04a=1547a0deef72f58d

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B04a : String := include_str "CertData20/B04a.cert"
def bounds_B04a : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10))]

theorem chunk_B04a_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B04a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 710) (6799 / 10) 680 pddCtx_n2_19 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B04a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20
