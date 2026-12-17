import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16s=f3f852cf9cf8848b

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16s : String := include_str "CertData21_718/N16s.cert"
def bounds_N16s : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N16s_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16s ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (71999 / 100) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16s) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
