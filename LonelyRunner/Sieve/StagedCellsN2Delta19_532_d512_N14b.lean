import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14b=828112df1d34f2d0

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14b : String := include_str "CertData19_532_d512/N14b.cert"
def bounds_N14b : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N14b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 582) (5789 / 10) 579 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
