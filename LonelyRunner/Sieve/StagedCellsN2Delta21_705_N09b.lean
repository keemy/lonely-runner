import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09b=65adf247ff50d36d

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09b : String := include_str "CertData21_705/N09b.cert"
def bounds_N09b : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N09b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some (3881 / 5)) (3862 / 5) (1545 / 2) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
