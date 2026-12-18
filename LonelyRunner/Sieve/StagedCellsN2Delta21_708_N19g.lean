import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N19g=ea080fe50c667f76

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N19g : String := include_str "CertData21_708/N19g.cert"
def bounds_N19g : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20))]

theorem chunk_N19g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N19g ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7099 / 10) 710 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N19g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
