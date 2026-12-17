import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14a=5776f96985ac57b4

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14a : String := include_str "CertData20_624/N14a.cert"
def bounds_N14a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50))]

theorem chunk_N14a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 626) (31237 / 50) (2499 / 4) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
