import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16e=6356a770bc587b7e

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16e : String := include_str "CertData20_618/N16e.cert"
def bounds_N16e : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N16e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 642) (6349 / 10) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
