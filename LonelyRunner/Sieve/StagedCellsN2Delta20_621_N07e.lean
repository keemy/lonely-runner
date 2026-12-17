import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N07e=c72bf1ac82c9e907

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N07e : String := include_str "CertData20_621/N07e.cert"
def bounds_N07e : List (ℚ × ℚ) := [((41 / 5), (19 / 2))]

theorem chunk_N07e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N07e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 668) (6639 / 10) 664 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N07e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
