import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N26b=59bf10324498dece

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N26b : String := include_str "CertData20_611/N26b.cert"
def bounds_N26b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N26b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N26b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 652) (6469 / 10) 647 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N26b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
