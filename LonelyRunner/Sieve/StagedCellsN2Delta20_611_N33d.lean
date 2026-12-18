import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N33d=0c5cf21f5707dff2

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33d : String := include_str "CertData20_611/N33d.cert"
def bounds_N33d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N33d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 619) (6159 / 10) 616 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N33d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
