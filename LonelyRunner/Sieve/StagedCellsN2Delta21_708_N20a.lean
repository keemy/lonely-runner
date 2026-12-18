import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20a=2452cf4d001db7bf

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20a : String := include_str "CertData21_708/N20a.cert"
def bounds_N20a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100))]

theorem chunk_N20a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 710) (7089 / 10) 709 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
