import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12d=a98af2c32cd9e800

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12d : String := include_str "CertData21_715/N12d.cert"
def bounds_N12d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N12d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 749) (7429 / 10) 743 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
