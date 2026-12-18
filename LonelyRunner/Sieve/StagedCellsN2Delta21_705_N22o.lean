import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22o=ea7e570e75a48c05

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22o : String := include_str "CertData21_705/N22o.cert"
def bounds_N22o : List (ℚ × ℚ) := [((11 / 10), (23 / 20))]

theorem chunk_N22o_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22o ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7079 / 10) 708 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22o) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
