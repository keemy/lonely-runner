import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11b=54d57cfca62ecce2

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11b : String := include_str "CertData19/N11b.cert"
def bounds_N11b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N11b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
