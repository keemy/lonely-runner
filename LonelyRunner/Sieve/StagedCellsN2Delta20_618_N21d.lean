import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N21d=3888827c66fd452b

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21d : String := include_str "CertData20_618/N21d.cert"
def bounds_N21d : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N21d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 620) (6189 / 10) 619 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N21d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
