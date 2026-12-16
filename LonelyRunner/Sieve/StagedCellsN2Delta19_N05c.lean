import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N05c=5fb2859b9af3a0ab

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N05c : String := include_str "CertData19/N05c.cert"
def bounds_N05c : List (ℚ × ℚ) := [((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N05c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N05c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 579) (57599 / 100) 576 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N05c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
