import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N21c=2b7a131e3dda08d4

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21c : String := include_str "CertData21_705/N21c.cert"
def bounds_N21c : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N21c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 715) (7109 / 10) 711 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N21c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
