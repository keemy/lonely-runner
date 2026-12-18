import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N34k=ace2d7700e79abcb

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N34k : String := include_str "CertData20_611/N34k.cert"
def bounds_N34k : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N34k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N34k ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 616) (6149 / 10) 615 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N34k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
