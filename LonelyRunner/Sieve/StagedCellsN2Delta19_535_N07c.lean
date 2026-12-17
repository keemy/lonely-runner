import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N07c=b039d1703b32fddf

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N07c : String := include_str "CertData19_535/N07c.cert"
def bounds_N07c : List (ℚ × ℚ) := [((41 / 5), 9)]

theorem chunk_N07c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N07c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 582) (5759 / 10) 576 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N07c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
