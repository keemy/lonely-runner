import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10b=6ee3ade8e84a749a

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10b : String := include_str "CertData21_705/N10b.cert"
def bounds_N10b : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N10b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some (1545 / 2)) (3843 / 5) (7687 / 10) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
