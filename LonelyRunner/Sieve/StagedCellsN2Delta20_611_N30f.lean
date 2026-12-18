import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30f=b30ae3cbc0c04be3

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30f : String := include_str "CertData20_611/N30f.cert"
def bounds_N30f : List (ℚ × ℚ) := [((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5))]

theorem chunk_N30f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 632) (6269 / 10) 627 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
