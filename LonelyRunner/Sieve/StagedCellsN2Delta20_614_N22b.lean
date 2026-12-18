import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22b=19e61f6f68f4bf39

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22b : String := include_str "CertData20_614/N22b.cert"
def bounds_N22b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N22b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 644) (6389 / 10) 639 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
