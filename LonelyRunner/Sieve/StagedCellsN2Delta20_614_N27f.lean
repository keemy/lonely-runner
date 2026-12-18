import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N27f=b13fcf3ca2407daf

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N27f : String := include_str "CertData20_614/N27f.cert"
def bounds_N27f : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N27f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N27f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 621) (6179 / 10) 618 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N27f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
