import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12i=f93ac9671f21befb

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12i : String := include_str "CertData20_621/N12i.cert"
def bounds_N12i : List (ℚ × ℚ) := [((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N12i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12i ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 635) (6289 / 10) 629 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
