import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B02c=e64110124d0d79dd

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B02c : String := include_str "CertData21_718/B02c.cert"
def bounds_B02c : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_B02c_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B02c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 860) (7999 / 10) 800 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B02c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
