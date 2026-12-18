import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22r=795cb6283392eca6

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22r : String := include_str "CertData21_705/N22r.cert"
def bounds_N22r : List (ℚ × ℚ) := [((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20))]

theorem chunk_N22r_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22r ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7079 / 10) 708 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22r) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
