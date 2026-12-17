import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13a=0a44160823d31d47

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13a : String := include_str "CertData20_624/N13a.cert"
def bounds_N13a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N13a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 628) (62599 / 100) 626 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
