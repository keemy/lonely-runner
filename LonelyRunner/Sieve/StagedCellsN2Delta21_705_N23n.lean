import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23n=1ba06e4d5750a61c

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23n : String := include_str "CertData21_705/N23n.cert"
def bounds_N23n : List (ℚ × ℚ) := [((41 / 40), (21 / 20))]

theorem chunk_N23n_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23n ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 708) (7059 / 10) 706 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23n) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
