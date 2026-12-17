import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10d=295ffa6e4d0933b1

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10d : String := include_str "CertData21_715/N10d.cert"
def bounds_N10d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N10d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 760) (7549 / 10) 755 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
