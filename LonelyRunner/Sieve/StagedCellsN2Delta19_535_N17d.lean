import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17d=33b28eb79995d640

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17d : String := include_str "CertData19_535/N17d.cert"
def bounds_N17d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N17d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 539) (5369 / 10) 537 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
