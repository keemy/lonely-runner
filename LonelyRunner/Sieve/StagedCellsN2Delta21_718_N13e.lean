import LonelyRunner.Sieve.StagedCellsN2Delta21_718_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13e=408cc0fa4e4cd7d4

namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13e : String := include_str "CertData21_718/N13e.cert"
def bounds_N13e : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N13e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13e ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 743) (73699 / 100) 737 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_718
