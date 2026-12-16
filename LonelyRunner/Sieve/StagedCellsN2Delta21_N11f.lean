import LonelyRunner.Sieve.StagedCellsN2Delta21_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11f=674056dc1ffeb867

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11f : String := include_str "CertData21/N11f.cert"
def bounds_N11f : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N11f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11f ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (72499 / 100) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21
