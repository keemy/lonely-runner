import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14h=f2053d74be246d7a

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14h : String := include_str "CertData21_715/N14h.cert"
def bounds_N14h : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N14h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 737) (7309 / 10) 731 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
