import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N08b=c4113929f8a68025

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N08b : String := include_str "CertData21_708/N08b.cert"
def bounds_N08b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N08b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N08b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some (1545 / 2)) (7649 / 10) 765 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N08b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
