module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib emptiness shard for `k = 11` (`n = 10`): `p = 31`,
`[2,2,2,2,11]` (`ell = 176`).
-/

namespace LonelyRunner

theorem fastCover_ten_31 :
    fastCoverChainSearch 10 31
      [(2, true), (2, true), (2, true), (2, true), (11, false)] = true := by
  native_decide

end LonelyRunner
