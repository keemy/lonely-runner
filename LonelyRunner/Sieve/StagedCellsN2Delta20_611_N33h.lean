import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N33h=d9f5e979a4816e58

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33h : String := include_str "CertData20_611/N33h.cert"
def bounds_N33h : List (ℚ × ℚ) := [((39 / 40), 1)]

theorem chunk_N33h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 619) (6159 / 10) 616 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N33h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
