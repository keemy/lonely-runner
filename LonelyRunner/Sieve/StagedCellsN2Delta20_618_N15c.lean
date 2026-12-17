import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15c=56be4fb8cb4615c7

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15c : String := include_str "CertData20_618/N15c.cert"
def bounds_N15c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N15c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (6419 / 10) 642 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
