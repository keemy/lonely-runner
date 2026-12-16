import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09a=380c66581555b7e6

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09a : String := include_str "CertData19/N09a.cert"
def bounds_N09a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N09a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09a ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 563) (55499 / 100) 555 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
