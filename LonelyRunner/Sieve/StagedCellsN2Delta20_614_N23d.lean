import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23d=003703252b9e3195

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23d : String := include_str "CertData20_614/N23d.cert"
def bounds_N23d : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N23d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 639) (6339 / 10) 634 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
