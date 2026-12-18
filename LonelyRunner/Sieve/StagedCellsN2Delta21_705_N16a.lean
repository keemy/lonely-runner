import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16a=09c7a891dbde2820

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16a : String := include_str "CertData21_705/N16a.cert"
def bounds_N16a : List (ℚ × ℚ) := [((1 / 2), (5 / 8)), ((5 / 8), (3 / 4)), ((3 / 4), (22 / 25)), ((22 / 25), 1)]

theorem chunk_N16a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 743) (7369 / 10) 737 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
