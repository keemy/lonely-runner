import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22k=40b06b298f510193

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22k : String := include_str "CertData21_705/N22k.cert"
def bounds_N22k : List (ℚ × ℚ) := [((39 / 40), 1)]

theorem chunk_N22k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22k ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7079 / 10) 708 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
