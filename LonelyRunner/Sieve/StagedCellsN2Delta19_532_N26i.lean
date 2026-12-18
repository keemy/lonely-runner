import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N26i=a32534089c32762a

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N26i : String := include_str "CertData19_532/N26i.cert"
def bounds_N26i : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10))]

theorem chunk_N26i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N26i ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 535) (2669 / 5) (5339 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N26i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
