import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N26d=d86456e7ad21f788

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N26d : String := include_str "CertData19_532/N26d.cert"
def bounds_N26d : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N26d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N26d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 535) (2669 / 5) (5339 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N26d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
