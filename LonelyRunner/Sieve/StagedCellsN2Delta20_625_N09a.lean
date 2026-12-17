import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09a=3997d1f8e628ecfa

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09a : String := include_str "CertData20_625/N09a.cert"
def bounds_N09a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100))]

theorem chunk_N09a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 660) (65099 / 100) 651 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
