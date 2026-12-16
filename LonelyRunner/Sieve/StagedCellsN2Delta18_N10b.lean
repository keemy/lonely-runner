import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10b=5481c1fa70fdd39b

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10b : String := include_str "CertData18/N10b.cert"
def bounds_N10b : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N10b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10b ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 486) (48199 / 100) 482 pddCtx_n2_17 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
