import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N29c=205fad34d8b54896

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N29c : String := include_str "CertDataN3_20_n3_611/N29c.cert"
def bounds_N29c : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N29c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N29c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 637) (6319 / 10) 632 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N29c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
