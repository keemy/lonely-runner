import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23b=4c27f33a777a6350

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23b : String := include_str "CertData20_614/N23b.cert"
def bounds_N23b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N23b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 639) (6339 / 10) 634 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
