import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10e=38bbc3841b684a08

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10e : String := include_str "CertData20/N10e.cert"
def bounds_N10e : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10))]

theorem chunk_N10e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 635) (62799 / 100) 628 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20
