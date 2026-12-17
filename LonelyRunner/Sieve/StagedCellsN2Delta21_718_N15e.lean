import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15e=89a222d95f92da7f

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15e : String := include_str "CertData21_718/N15e.cert"
def bounds_N15e : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N15e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15e ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (72499 / 100) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
