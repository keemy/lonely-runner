import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11h=3d66455cbc34f188

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11h : String := include_str "CertData20_624/N11h.cert"
def bounds_N11h : List (ℚ × ℚ) := [((22 / 25), (183 / 200))]

theorem chunk_N11h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
