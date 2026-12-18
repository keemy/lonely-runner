import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20d=562bca519e4db70b

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20d : String := include_str "CertData21_705/N20d.cert"
def bounds_N20d : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N20d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (7149 / 10) 715 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
