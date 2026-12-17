import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15a=a94f379e4e276a9d

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15a : String := include_str "CertData19_535/N15a.cert"
def bounds_N15a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40))]

theorem chunk_N15a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15a ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 546) (5419 / 10) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
