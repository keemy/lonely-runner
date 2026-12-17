import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16d=3a8ed80c1a182ac0

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16d : String := include_str "CertData20_618/N16d.cert"
def bounds_N16d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N16d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 642) (6349 / 10) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
