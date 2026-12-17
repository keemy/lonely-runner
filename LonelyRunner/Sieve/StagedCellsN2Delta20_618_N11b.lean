import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11b=bd946b95f5c5d56c

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11b : String := include_str "CertData20_618/N11b.cert"
def bounds_N11b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N11b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 675) (6679 / 10) 668 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
