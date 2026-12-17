import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14c=3bdbe788f3f44367

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14c : String := include_str "CertData20_624/N14c.cert"
def bounds_N14c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N14c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 626) (31237 / 50) (2499 / 4) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
