import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20c=b1acbe32347682f0

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20c : String := include_str "CertData21_705/N20c.cert"
def bounds_N20c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N20c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (7149 / 10) 715 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
