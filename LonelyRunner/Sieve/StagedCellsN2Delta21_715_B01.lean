import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B01=989321200393653c

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B01 : String := include_str "CertData21_715/B01.cert"
def bounds_B01 : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_B01_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B01 ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 920) (8599 / 10) 860 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B01) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
