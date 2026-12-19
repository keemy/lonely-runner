import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N34e=3e42da3d7d5ff517

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N34e : String := include_str "CertDataN3_20_n3_611/N34e.cert"
def bounds_N34e : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N34e_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N34e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 616) (6139 / 10) 614 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N34e) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
