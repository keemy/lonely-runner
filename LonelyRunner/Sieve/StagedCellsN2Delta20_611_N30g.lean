import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30g=73240d77ee60c662

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30g : String := include_str "CertData20_611/N30g.cert"
def bounds_N30g : List (ℚ × ℚ) := [((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N30g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30g ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 632) (6269 / 10) 627 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
