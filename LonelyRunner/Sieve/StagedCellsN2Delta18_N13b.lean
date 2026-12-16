import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13b=aaf757b7f5eae0c6

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13b : String := include_str "CertData18/N13b.cert"
def bounds_N13b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N13b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13b ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 471) (46649 / 100) (933 / 2) pddCtx_n2_17 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
