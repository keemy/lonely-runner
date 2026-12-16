import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13d=72d4f90398602677

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13d : String := include_str "CertData18/N13d.cert"
def bounds_N13d : List (ℚ × ℚ) := [((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (17 / 2))]

theorem chunk_N13d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13d ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 471) (46649 / 100) (933 / 2) pddCtx_n2_17 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
