module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 11` (`n = 10`): `p = 223`,
`stepsTen = [(2, true)×4]`.
-/

namespace LonelyRunner

theorem fastOrbit_ten_223 : fastTightOrbitChainSearch 10 223 stepsTen = true := by
  native_decide

end LonelyRunner
