import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22a=04dcdbd996506d0a

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22a : String := include_str "CertData21_705/N22a.cert"
def bounds_N22a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100))]

theorem chunk_N22a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7079 / 10) 708 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
