import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N26c=6f7a9771a0ae4588

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N26c : String := include_str "CertData20_614/N26c.cert"
def bounds_N26c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N26c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N26c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 625) (6209 / 10) 621 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N26c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
