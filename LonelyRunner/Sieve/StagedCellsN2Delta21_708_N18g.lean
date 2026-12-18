import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N18g=83d7a9baa2c8d9ab

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N18g : String := include_str "CertData21_708/N18g.cert"
def bounds_N18g : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N18g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N18g ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 715) (7109 / 10) 711 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N18g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
