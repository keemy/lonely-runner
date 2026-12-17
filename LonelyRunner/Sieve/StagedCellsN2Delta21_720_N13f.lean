import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13f=c72fcdc33fe58f6a

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13f : String := include_str "CertData21_720/N13f.cert"
def bounds_N13f : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20))]

theorem chunk_N13f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13f ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 743) (73699 / 100) 737 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
