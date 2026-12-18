import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22c=49a73765069f679d

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22c : String := include_str "CertData20_614/N22c.cert"
def bounds_N22c : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N22c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 644) (6389 / 10) 639 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
