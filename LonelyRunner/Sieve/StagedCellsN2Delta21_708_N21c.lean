import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N21c=f5ebdc99446ff411

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21c : String := include_str "CertData21_708/N21c.cert"
def bounds_N21c : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N21c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 709) (70887 / 100) (17722 / 25) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N21c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
