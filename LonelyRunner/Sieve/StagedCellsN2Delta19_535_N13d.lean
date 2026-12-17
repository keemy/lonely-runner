import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13d=9a71bebda3c484bd

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13d : String := include_str "CertData19_535/N13d.cert"
def bounds_N13d : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N13d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 558) (5519 / 10) 552 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_535
