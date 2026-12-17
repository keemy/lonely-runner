import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13d=d6b9d7f38d01f62b

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13d : String := include_str "CertData21_720/N13d.cert"
def bounds_N13d : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N13d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 743) (73699 / 100) 737 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
