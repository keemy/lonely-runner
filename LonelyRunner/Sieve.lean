module

public import LonelyRunner.Sieve.Basic
public import LonelyRunner.Sieve.GcdShift
public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.PrimeGate
public import LonelyRunner.Sieve.Lifting
public import LonelyRunner.Sieve.Symmetry
public import LonelyRunner.Sieve.CoverChecker
public import LonelyRunner.Sieve.ProductBound
public import LonelyRunner.Sieve.ProductBoundExt
public import LonelyRunner.Sieve.ProductBoundExtHigh
public import LonelyRunner.Sieve.Assembly
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.LinPatterns
public import LonelyRunner.Sieve.LinPatternsBound
public import LonelyRunner.Sieve.LinPatternsNineteen
public import LonelyRunner.Sieve.TightOrbit
public import LonelyRunner.Sieve.TightOrbitAssembly
public import LonelyRunner.Sieve.LiftPrune
public import LonelyRunner.Sieve.DualCap
public import LonelyRunner.Sieve.Multiplicity
public import LonelyRunner.Sieve.PrimePowerGate
public import LonelyRunner.Sieve.CertChecker
public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ExtAssemblyHigh
public import LonelyRunner.Sieve.FastCertChecker

/-!
# Sieve engine re-export

Rosenfeld / Trakulthongchai modular sieve, Euclidean-flag and speed-adapted-ellipsoid
product bounds through `k = 19`, extra prime-power gates, and FastSieve soundness.

Headline assembly for `k ≤ 9` lives in `LonelyRunner.Sieve.Assembly`; emptiness of
`I(n, ell, p)` is certified by `coverChainSearch` in `CoverChecker`. For `k ≥ 10`,
use `ExtAssembly` / `ExtAssemblyHigh` (`posInt_of_primeDivs`) and `FastCertChecker`.
`H₀` for `k = 15..19` is in `ProductBoundExtHigh`. Extra first powers are in
`PrimePowerGate`. Idea L lift-subtree prune soundness is `LiftPrune`. Idea B
assembly splice is `TightOrbitAssembly`; stage-1 orbit certificates are
`fastTightOrbitChainSearch` in `FastCertChecker`. Idea D (`t_d ≤ 1/3`) is `DualCap`
(not spliced into `ProductBound`).

This module `public meta import`s FastSieve via `FastCertChecker`; build with
`lake build FastSieve +FastSieve:dynlib LonelyRunner.Sieve`.
-/
