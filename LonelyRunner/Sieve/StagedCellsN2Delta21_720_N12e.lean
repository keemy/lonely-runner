import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12e=51021d1e7b8aebc9

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12e : String := include_str "CertData21_720/N12e.cert"
def bounds_N12e : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N12e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12e ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 749) (74299 / 100) 743 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
