import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16s=7cbbeaa75be5c4b5

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16s : String := include_str "CertData21_720/N16s.cert"
def bounds_N16s : List (ℚ × ℚ) := [((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N16s_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16s ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (71999 / 100) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16s) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
