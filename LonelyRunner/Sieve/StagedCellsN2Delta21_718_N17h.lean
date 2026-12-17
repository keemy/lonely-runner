import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17h=6bb3548924c17315

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17h : String := include_str "CertData21_718/N17h.cert"
def bounds_N17h : List (ℚ × ℚ) := [((21 / 25), (22 / 25))]

theorem chunk_N17h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (35937 / 50) (2875 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
