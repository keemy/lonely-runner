import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30p=69e3aa9fb407b92a

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30p : String := include_str "CertData20_614/N30p.cert"
def bounds_N30p : List (ℚ × ℚ) := [((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N30p_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30p ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 615) (30747 / 50) (12299 / 20) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30p) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
