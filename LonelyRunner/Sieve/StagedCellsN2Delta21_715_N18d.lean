import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N18d=afd78ef3173170c8

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N18d : String := include_str "CertData21_715/N18d.cert"
def bounds_N18d : List (ℚ × ℚ) := [((31 / 50), (13 / 20))]

theorem chunk_N18d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N18d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 717) (71549 / 100) (1431 / 2) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N18d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
