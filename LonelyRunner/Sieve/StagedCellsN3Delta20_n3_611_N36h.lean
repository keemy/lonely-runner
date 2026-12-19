import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N36h=f6648df91637e710

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36h : String := include_str "CertDataN3_20_n3_611/N36h.cert"
def bounds_N36h : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N36h_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 612) (3057 / 5) (1223 / 2) pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N36h) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
