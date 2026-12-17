import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12a=7c774e00856b2985

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12a : String := include_str "CertData20_625/N12a.cert"
def bounds_N12a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N12a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 628) (62559 / 100) (3128 / 5) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
