import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B02b=e4dea1b417aae7a1

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B02b : String := include_str "CertData21_715/B02b.cert"
def bounds_B02b : List (ℚ × ℚ) := [(1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20))]

theorem chunk_B02b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B02b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 860) (7999 / 10) 800 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B02b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
