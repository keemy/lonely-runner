import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11e=e4c43cc37301fa99

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11e : String := include_str "CertData20_624/N11e.cert"
def bounds_N11e : List (ℚ × ℚ) := [((29 / 40), (4 / 5))]

theorem chunk_N11e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
