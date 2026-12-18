import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N27h=05c35aa76090d2a2

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N27h : String := include_str "CertData20_614/N27h.cert"
def bounds_N27h : List (ℚ × ℚ) := [((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N27h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N27h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 621) (6179 / 10) 618 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N27h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
