import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N29m=60a3733340686444

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N29m : String := include_str "CertData20_614/N29m.cert"
def bounds_N29m : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N29m_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N29m ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 616) (6149 / 10) 615 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N29m) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
