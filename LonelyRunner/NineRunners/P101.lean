module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 9` (`n = 8`): `p = 101`, `[3, 3]` (`ell = 9`).
-/

namespace LonelyRunner

theorem fastCover_eight_101 : fastCoverChainSearch 8 101 [(3, true), (3, true)] = true := by
  native_decide

end LonelyRunner
