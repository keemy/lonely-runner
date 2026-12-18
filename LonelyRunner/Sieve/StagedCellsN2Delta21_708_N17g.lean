import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17g=c41a7e33a964cdaf

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17g : String := include_str "CertData21_708/N17g.cert"
def bounds_N17g : List (ℚ × ℚ) := [((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10))]

theorem chunk_N17g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17g ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (7149 / 10) 715 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
