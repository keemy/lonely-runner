import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10d=fc68128dd9b102ed

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10d : String := include_str "CertData21_720/N10d.cert"
def bounds_N10d : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_N10d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 760) (75499 / 100) 755 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
