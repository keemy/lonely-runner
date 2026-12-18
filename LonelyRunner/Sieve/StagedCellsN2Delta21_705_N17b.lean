import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17b=cce2618cb7567116

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17b : String := include_str "CertData21_705/N17b.cert"
def bounds_N17b : List (ℚ × ℚ) := [((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20))]

theorem chunk_N17b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 737) (7309 / 10) 731 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
