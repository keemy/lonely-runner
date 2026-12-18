import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20f=5f6a7f103732c3e2

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20f : String := include_str "CertData21_708/N20f.cert"
def bounds_N20f : List (ℚ × ℚ) := [((183 / 200), (19 / 20))]

theorem chunk_N20f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20f ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 710) (7089 / 10) 709 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
