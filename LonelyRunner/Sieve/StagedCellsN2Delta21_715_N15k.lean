import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15k=a01e8861a33e5d9b

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15k : String := include_str "CertData21_715/N15k.cert"
def bounds_N15k : List (ℚ × ℚ) := [((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N15k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15k ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (7249 / 10) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
