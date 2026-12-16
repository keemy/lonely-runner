import LonelyRunner.Sieve.StagedCellsN2Delta21_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11b=732c369881204f46

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11b : String := include_str "CertData21/N11b.cert"
def bounds_N11b : List (ℚ × ℚ) := [((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N11b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (72499 / 100) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21
