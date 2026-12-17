import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10f=94d5ba7421ee52ba

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10f : String := include_str "CertData20_624/N10f.cert"
def bounds_N10f : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N10f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 660) (65099 / 100) 651 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
