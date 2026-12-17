import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B04a=b7e273b77cb3f2de

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B04a : String := include_str "CertData19_535/B04a.cert"
def bounds_B04a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_B04a_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B04a ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 618) (5919 / 10) 592 pddCtx_n2_18 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B04a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
