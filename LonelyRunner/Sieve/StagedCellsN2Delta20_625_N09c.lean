import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09c=bfe3544b4904e4d2

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09c : String := include_str "CertData20_625/N09c.cert"
def bounds_N09c : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N09c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 660) (65099 / 100) 651 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
