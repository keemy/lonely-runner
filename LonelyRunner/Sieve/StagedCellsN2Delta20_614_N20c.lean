import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20c=eda163a7b5c84a74

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20c : String := include_str "CertData20_614/N20c.cert"
def bounds_N20c : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10))]

theorem chunk_N20c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 654) (6489 / 10) 649 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
