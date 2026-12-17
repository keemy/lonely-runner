import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B03b=8876b468410ffdff

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B03b : String := include_str "CertData19_535/B03b.cert"
def bounds_B03b : List (ℚ × ℚ) := [((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_B03b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B03b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 655) (6179 / 10) 618 pddCtx_n2_18 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B03b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
