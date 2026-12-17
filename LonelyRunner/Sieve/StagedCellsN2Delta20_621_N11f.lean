import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11f=f4beedb5727f0f19

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11f : String := include_str "CertData20_621/N11f.cert"
def bounds_N11f : List (ℚ × ℚ) := [((183 / 200), (19 / 20))]

theorem chunk_N11f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 642) (6349 / 10) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
