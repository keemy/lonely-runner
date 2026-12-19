import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N30b=01d58a530d2a4f44

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30b : String := include_str "CertDataN3_20_n3_611/N30b.cert"
def bounds_N30b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N30b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 632) (6269 / 10) 627 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N30b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
