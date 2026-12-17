import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10b=ba4eac6b0c823418

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10b : String := include_str "CertData20_621/N10b.cert"
def bounds_N10b : List (ℚ × ℚ) := [((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N10b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (6419 / 10) 642 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
