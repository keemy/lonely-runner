import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25c=85aedb777a21c6e0

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25c : String := include_str "CertData20_611/N25c.cert"
def bounds_N25c : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N25c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 656) (6519 / 10) 652 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
