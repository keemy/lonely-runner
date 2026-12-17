import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17j=4e2e87d93dd6aa24

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17j : String := include_str "CertData21_715/N17j.cert"
def bounds_N17j : List (ℚ × ℚ) := [((183 / 200), (19 / 20))]

theorem chunk_N17j_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17j ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (7169 / 10) 717 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17j) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
