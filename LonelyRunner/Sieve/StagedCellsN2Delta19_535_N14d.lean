import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14d=454903131d6e7128

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14d : String := include_str "CertData19_535/N14d.cert"
def bounds_N14d : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20))]

theorem chunk_N14d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 552) (5459 / 10) 546 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
