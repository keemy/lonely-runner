import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N35g=fa3b3232f4a9d04a

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N35g : String := include_str "CertDataN3_20_n3_611/N35g.cert"
def bounds_N35g : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N35g_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N35g ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 614) (6119 / 10) 612 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N35g) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
