import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30d=5db9e210c5acdc4d

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30d : String := include_str "CertData20_611/N30d.cert"
def bounds_N30d : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N30d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 632) (6269 / 10) 627 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
