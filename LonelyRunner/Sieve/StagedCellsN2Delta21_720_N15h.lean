import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15h=df8d6f5ed8163207

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15h : String := include_str "CertData21_720/N15h.cert"
def bounds_N15h : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N15h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (72499 / 100) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
