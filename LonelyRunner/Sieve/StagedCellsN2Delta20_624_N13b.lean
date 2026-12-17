import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13b=1dc80d2c120eb5c1

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13b : String := include_str "CertData20_624/N13b.cert"
def bounds_N13b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N13b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 628) (62599 / 100) 626 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
