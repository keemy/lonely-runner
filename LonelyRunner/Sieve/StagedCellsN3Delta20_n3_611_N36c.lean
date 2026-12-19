import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N36c=bd5968d28326c9cf

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36c : String := include_str "CertDataN3_20_n3_611/N36c.cert"
def bounds_N36c : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N36c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 612) (3057 / 5) (1223 / 2) pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N36c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
