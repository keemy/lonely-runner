import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16e=a27e156fd13f3e81

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16e : String := include_str "CertData21_715/N16e.cert"
def bounds_N16e : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N16e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16e ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (7199 / 10) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
