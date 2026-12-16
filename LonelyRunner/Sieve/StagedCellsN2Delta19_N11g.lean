import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11g=8644a2d96f24f05b

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11g : String := include_str "CertData19/N11g.cert"
def bounds_N11g : List (ℚ × ℚ) := [((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N11g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11g ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 548) (54199 / 100) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
