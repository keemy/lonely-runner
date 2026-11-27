module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 11` (`n = 10`): `p = 197`,
`stepsTen = [(2, true)×4]`.
-/

namespace LonelyRunner

theorem fastOrbit_ten_197 : fastTightOrbitChainSearch 10 197 stepsTen = true := by
  native_decide

end LonelyRunner
