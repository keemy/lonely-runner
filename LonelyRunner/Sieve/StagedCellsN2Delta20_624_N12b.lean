import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12b=89d20da2c0901fc5

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12b : String := include_str "CertData20_624/N12b.cert"
def bounds_N12b : List (ℚ × ℚ) := [((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N12b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 635) (62799 / 100) 628 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
