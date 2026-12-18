import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25b=a0c562dcffc87d55

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25b : String := include_str "CertData20_611/N25b.cert"
def bounds_N25b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N25b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 656) (6519 / 10) 652 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
