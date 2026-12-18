import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N21d=b1c68a4bb4a85a69

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21d : String := include_str "CertData21_708/N21d.cert"
def bounds_N21d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N21d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 709) (70887 / 100) (17722 / 25) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N21d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
