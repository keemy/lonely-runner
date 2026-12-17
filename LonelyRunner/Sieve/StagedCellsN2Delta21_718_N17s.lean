import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17s=7c3b5558e4bb12a2

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17s : String := include_str "CertData21_718/N17s.cert"
def bounds_N17s : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N17s_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17s ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (35937 / 50) (2875 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17s) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
