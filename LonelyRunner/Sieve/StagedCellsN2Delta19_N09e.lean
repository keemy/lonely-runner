import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09e=7491b51d23b1d8a8

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09e : String := include_str "CertData19/N09e.cert"
def bounds_N09e : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N09e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09e ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 563) (55499 / 100) 555 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
