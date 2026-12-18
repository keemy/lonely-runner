import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20j=b797393e591892dc

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20j : String := include_str "CertData21_708/N20j.cert"
def bounds_N20j : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N20j_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20j ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 710) (7089 / 10) 709 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20j) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
