import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10h=67f4a080404027ec

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10h : String := include_str "CertData21_715/N10h.cert"
def bounds_N10h : List (ℚ × ℚ) := [((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N10h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 760) (7549 / 10) 755 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
