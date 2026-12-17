import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B03a=30137d81e1f2409e

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B03a : String := include_str "CertData21_718/B03a.cert"
def bounds_B03a : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50))]

theorem chunk_B03a_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B03a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 800) (7799 / 10) 780 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B03a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
