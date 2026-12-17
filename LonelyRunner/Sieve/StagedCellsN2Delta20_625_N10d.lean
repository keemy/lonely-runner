import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10d=069b32b0756942ab

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10d : String := include_str "CertData20_625/N10d.cert"
def bounds_N10d : List (ℚ × ℚ) := [((13 / 20), (29 / 40))]

theorem chunk_N10d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
