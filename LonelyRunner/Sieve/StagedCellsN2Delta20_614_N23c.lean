import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23c=9dc467360f1f369a

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23c : String := include_str "CertData20_614/N23c.cert"
def bounds_N23c : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N23c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 639) (6339 / 10) 634 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
