import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N05b=ff8e7235f523d9fe

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N05b : String := include_str "CertData20_621/N05b.cert"
def bounds_N05b : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N05b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N05b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 680) (6749 / 10) 675 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N05b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
