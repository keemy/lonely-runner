import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14c=46ce8e0af7a78339

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14c : String := include_str "CertData19_535/N14c.cert"
def bounds_N14c : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N14c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 552) (5459 / 10) 546 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
