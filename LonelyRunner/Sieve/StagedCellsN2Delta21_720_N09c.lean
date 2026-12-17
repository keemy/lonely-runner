import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N09c=577af562c19156e4

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N09c : String := include_str "CertData21_720/N09c.cert"
def bounds_N09c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20))]

theorem chunk_N09c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N09c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 765) (75999 / 100) 760 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N09c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
