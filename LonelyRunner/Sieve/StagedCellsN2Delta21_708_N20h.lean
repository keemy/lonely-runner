import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20h=643bb009d41e6c92

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20h : String := include_str "CertData21_708/N20h.cert"
def bounds_N20h : List (ℚ × ℚ) := [((39 / 40), 1)]

theorem chunk_N20h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20h ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 710) (7089 / 10) 709 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
