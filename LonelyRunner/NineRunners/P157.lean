module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 9` (`n = 8`): `p = 157`, `[3, 3]` (`ell = 9`).
-/

namespace LonelyRunner

theorem fastCover_eight_157 : fastCoverChainSearch 8 157 [(3, true), (3, true)] = true := by
  native_decide

end LonelyRunner
