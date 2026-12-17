import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17f=61fd066f959f06a5

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17f : String := include_str "CertData21_718/N17f.cert"
def bounds_N17f : List (ℚ × ℚ) := [((29 / 40), (4 / 5))]

theorem chunk_N17f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17f ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (35937 / 50) (2875 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
