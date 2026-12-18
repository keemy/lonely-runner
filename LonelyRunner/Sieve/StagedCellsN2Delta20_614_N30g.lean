import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30g=0eed98097ae22d61

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30g : String := include_str "CertData20_614/N30g.cert"
def bounds_N30g : List (ℚ × ℚ) := [((22 / 25), (183 / 200))]

theorem chunk_N30g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30g ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 615) (30747 / 50) (12299 / 20) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
