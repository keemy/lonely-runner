import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N32f=3d6b1971ce36a879

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32f : String := include_str "CertData19_532_d512/N32f.cert"
def bounds_N32f : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N32f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32f ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 552) (5459 / 10) 546 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N32f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
