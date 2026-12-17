import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N18d=1fc9fbbfe6347a0a

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N18d : String := include_str "CertData19_535/N18d.cert"
def bounds_N18d : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N18d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N18d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 537) (53589 / 100) (5359 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N18d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
