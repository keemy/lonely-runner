import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15b=0c333526fa050a28

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15b : String := include_str "CertData19_535/N15b.cert"
def bounds_N15b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N15b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 546) (5419 / 10) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
