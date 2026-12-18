import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16h=fc7bc9d63e433048

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16h : String := include_str "CertData21_708/N16h.cert"
def bounds_N16h : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N16h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (7199 / 10) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
