import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23m=3d4853c25b548cab

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23m : String := include_str "CertData21_705/N23m.cert"
def bounds_N23m : List (ℚ × ℚ) := [(1, (41 / 40))]

theorem chunk_N23m_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23m ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 708) (7059 / 10) 706 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23m) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
