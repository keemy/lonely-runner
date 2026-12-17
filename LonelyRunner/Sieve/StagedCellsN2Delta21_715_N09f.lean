import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09f=4a37c2db5189ae5b

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09f : String := include_str "CertData21_715/N09f.cert"
def bounds_N09f : List (ℚ × ℚ) := [((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N09f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09f ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 765) (7599 / 10) 760 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
