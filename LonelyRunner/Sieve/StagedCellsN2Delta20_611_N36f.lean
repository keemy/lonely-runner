import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N36f=d4be46ea33fe3bde

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36f : String := include_str "CertData20_611/N36f.cert"
def bounds_N36f : List (ℚ × ℚ) := [((21 / 25), (22 / 25))]

theorem chunk_N36f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 614) (6119 / 10) 612 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N36f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
