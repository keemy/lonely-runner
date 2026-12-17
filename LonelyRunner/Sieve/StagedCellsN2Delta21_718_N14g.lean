import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14g=784f2eaf63257997

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14g : String := include_str "CertData21_718/N14g.cert"
def bounds_N14g : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N14g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14g ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 737) (73099 / 100) 731 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
