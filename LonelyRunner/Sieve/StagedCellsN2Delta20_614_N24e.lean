import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N24e=8c87a0a3908dae51

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N24e : String := include_str "CertData20_614/N24e.cert"
def bounds_N24e : List (ℚ × ℚ) := [((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10))]

theorem chunk_N24e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N24e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 634) (6289 / 10) 629 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N24e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
