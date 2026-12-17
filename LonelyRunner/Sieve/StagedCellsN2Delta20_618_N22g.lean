import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22g=1579da8b9aa1455e

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22g : String := include_str "CertData20_618/N22g.cert"
def bounds_N22g : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N22g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22g ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 619) (15452 / 25) (61809 / 100) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
