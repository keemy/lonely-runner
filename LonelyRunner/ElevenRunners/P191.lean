module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 11` (`n = 10`): `p = 191`,
`stepsTen = [(2, true)×4]`.
-/

namespace LonelyRunner

theorem fastOrbit_ten_191 : fastTightOrbitChainSearch 10 191 stepsTen = true := by
  native_decide

end LonelyRunner
