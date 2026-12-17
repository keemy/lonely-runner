import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17f=75585f8d8b70a777

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17f : String := include_str "CertData19_535/N17f.cert"
def bounds_N17f : List (ℚ × ℚ) := [((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N17f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17f ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 539) (5369 / 10) 537 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
