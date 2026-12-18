import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N36l=9f150b0d495abde1

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36l : String := include_str "CertData20_611/N36l.cert"
def bounds_N36l : List (ℚ × ℚ) := [((41 / 40), (21 / 20))]

theorem chunk_N36l_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36l ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 614) (6119 / 10) 612 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N36l) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
