import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N18i=9c28ffed090c52d3

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N18i : String := include_str "CertData21_708/N18i.cert"
def bounds_N18i : List (ℚ × ℚ) := [((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10))]

theorem chunk_N18i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N18i ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 715) (7109 / 10) 711 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N18i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
