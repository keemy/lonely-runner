import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30l=78f309006ffa599f

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30l : String := include_str "CertData20_614/N30l.cert"
def bounds_N30l : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N30l_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30l ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 615) (30747 / 50) (12299 / 20) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30l) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
