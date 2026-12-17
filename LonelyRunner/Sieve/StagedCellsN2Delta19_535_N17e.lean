import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17e=1dd666a545ac2f8e

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17e : String := include_str "CertData19_535/N17e.cert"
def bounds_N17e : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N17e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17e ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 539) (5369 / 10) 537 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
