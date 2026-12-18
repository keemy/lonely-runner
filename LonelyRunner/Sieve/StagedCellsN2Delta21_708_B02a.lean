import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B02a=cd531a9e6080426c

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B02a : String := include_str "CertData21_708/B02a.cert"
def bounds_B02a : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_B02a_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B02a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 860) (7999 / 10) 800 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B02a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
