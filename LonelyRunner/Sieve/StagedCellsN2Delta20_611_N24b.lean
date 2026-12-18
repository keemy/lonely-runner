import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N24b=ecd3020297c9ff20

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N24b : String := include_str "CertData20_611/N24b.cert"
def bounds_N24b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N24b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N24b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 660) (6559 / 10) 656 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N24b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
