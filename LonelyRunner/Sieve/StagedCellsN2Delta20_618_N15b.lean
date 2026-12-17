import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15b=f8324a403d4022c2

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15b : String := include_str "CertData20_618/N15b.cert"
def bounds_N15b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N15b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (6419 / 10) 642 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
