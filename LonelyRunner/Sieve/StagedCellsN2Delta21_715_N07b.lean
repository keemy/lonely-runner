import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N07b=c89dabf73625d6db

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N07b : String := include_str "CertData21_715/N07b.cert"
def bounds_N07b : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N07b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N07b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 780) (7719 / 10) 772 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N07b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
