import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14b=4283412be66277d0

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14b : String := include_str "CertData20_618/N14b.cert"
def bounds_N14b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N14b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 660) (6509 / 10) 651 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
