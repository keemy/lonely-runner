import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15d=583089a701d4d2fc

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15d : String := include_str "CertData21_708/N15d.cert"
def bounds_N15d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20))]

theorem chunk_N15d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (7249 / 10) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
