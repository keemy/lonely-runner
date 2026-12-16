import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11d=4a643c9da0151f1c

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11d : String := include_str "CertData19/N11d.cert"
def bounds_N11d : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N11d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
