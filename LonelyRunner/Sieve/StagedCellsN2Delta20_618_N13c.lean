import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13c=d076ea88297b08a5

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13c : String := include_str "CertData20_618/N13c.cert"
def bounds_N13c : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N13c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 664) (6599 / 10) 660 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
