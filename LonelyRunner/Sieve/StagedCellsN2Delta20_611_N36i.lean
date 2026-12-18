import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N36i=5752a3bb215bfce6

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36i : String := include_str "CertData20_611/N36i.cert"
def bounds_N36i : List (ℚ × ℚ) := [((19 / 20), (39 / 40))]

theorem chunk_N36i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36i ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 614) (6119 / 10) 612 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N36i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
