import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16p=8f7e36f1460e664e

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16p : String := include_str "CertData21_718/N16p.cert"
def bounds_N16p : List (ℚ × ℚ) := [((11 / 10), (23 / 20))]

theorem chunk_N16p_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16p ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (71999 / 100) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16p) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
