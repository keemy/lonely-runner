import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N19k=5c67dd66a2d5ec95

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N19k : String := include_str "CertData21_708/N19k.cert"
def bounds_N19k : List (ℚ × ℚ) := [((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N19k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N19k ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7099 / 10) 710 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N19k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
