import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B02=ffb4556921fcf42e

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B02 : String := include_str "CertData18/B02.cert"
def bounds_B02 : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (17 / 2))]

theorem chunk_B02_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B02 ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 545) (5099 / 10) 510 pddCtx_n2_17 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B02) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
