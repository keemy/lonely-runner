import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N07b=635158f72b66c88c

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N07b : String := include_str "CertData19_532/N07b.cert"
def bounds_N07b : List (ℚ × ℚ) := [((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N07b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N07b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 605) (5979 / 10) 598 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N07b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
