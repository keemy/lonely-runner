import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N27b=3c92a30daf894c84

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N27b : String := include_str "CertDataN3_20_n3_611/N27b.cert"
def bounds_N27b : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N27b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N27b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 647) (6419 / 10) 642 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N27b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
