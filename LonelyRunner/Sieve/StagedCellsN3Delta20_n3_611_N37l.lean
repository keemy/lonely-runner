import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N37l=0d0985ff20a816a3

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N37l : String := include_str "CertDataN3_20_n3_611/N37l.cert"
def bounds_N37l : List (ℚ × ℚ) := [((8 / 5), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5))]

theorem chunk_N37l_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N37l ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some (1223 / 2)) (61099 / 100) 611 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N37l) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
