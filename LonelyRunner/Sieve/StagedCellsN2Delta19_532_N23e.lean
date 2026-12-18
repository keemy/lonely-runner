import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N23e=af55d3b7121b57bd

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N23e : String := include_str "CertData19_532/N23e.cert"
def bounds_N23e : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N23e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N23e ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 542) (5389 / 10) 539 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N23e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
