import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17d=f9ae9869d1b182fd

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17d : String := include_str "CertData21_718/N17d.cert"
def bounds_N17d : List (ℚ × ℚ) := [((31 / 50), (13 / 20))]

theorem chunk_N17d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (35937 / 50) (2875 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
