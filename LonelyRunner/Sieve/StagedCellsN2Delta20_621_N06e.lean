import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N06e=c43cf2c69f378769

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N06e : String := include_str "CertData20_621/N06e.cert"
def bounds_N06e : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N06e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N06e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 675) (6679 / 10) 668 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N06e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
