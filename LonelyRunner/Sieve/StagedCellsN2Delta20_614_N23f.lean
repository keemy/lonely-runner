import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23f=837334870bb3eb77

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23f : String := include_str "CertData20_614/N23f.cert"
def bounds_N23f : List (ℚ × ℚ) := [((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N23f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 639) (6339 / 10) 634 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
