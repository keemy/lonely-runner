import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N29b=c2f7e73bc02296cf

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N29b : String := include_str "CertData20_611/N29b.cert"
def bounds_N29b : List (ℚ × ℚ) := [((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N29b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N29b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 637) (6319 / 10) 632 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N29b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
