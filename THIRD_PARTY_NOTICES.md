# Third-Party Notices and Attribution

This repository is licensed under the MIT License (see `LICENSE`), and incorporates or adapts portions of the following third-party open-source works. Their original license notices and attributions are preserved below.

---

## 1. David H. Silver — `lonely-runner` (MIT License)

Portions of the Lean 4 sieve foundations and auxiliary Rust bound/enumeration tools in this repository were ported or adapted from David H. Silver's MIT-licensed Lonely Runner repository:

- Source repository: `https://github.com/silverdavi/lonely-runner`
- Zenodo archives:
  - `doi:10.5281/zenodo.24662550` (*Unconditional computer-assisted proofs and Lean 4 verification of the lonely runner conjecture up to 18 runners*, 2026)
  - `doi:10.5281/zenodo.24822932` (*The lonely runner conjecture for 19 runners and unconditional Lean 4 companion theorems*, 2026)
  - `doi:10.5281/zenodo.25305947` (*Subproblems, machinery, barriers, and new bounds across the lonely runner conjecture*, `v2.0.0`, 2026)

### Adapted Files

- **Lean 4 modules (`LonelyRunner/Sieve/`):**
  - Core geometry, rounding, and $W$-sliced foundations: `FlagGeometry.lean`, `WeightedRounding.lean`, `StagedClosure.lean`, `TorusRppClosure.lean`, `RppWSlice.lean`, `SchurShapeW.lean`, `PddWaste.lean`, `WeightedGain.lean`, `RelationCapsCore.lean`, `GenumCaps.lean`, `GenumCapsLow.lean`, `ForcedPrimePowers.lean`, `WeightedShiftC2Gen.lean`, `CompositeTightOrbit.lean`, `CompositeTightLow.lean`, `DyadicHorn.lean`, `HybridRoute.lean` (Theorem H framework), `LaneFarkasVM.lean` (adapted from `LRC89/LaneFarkasVM.lean`, `v2.0.0`).
  - Legacy/baseline certificate tables: `BudgetTablesExt.lean`, `BudgetTablesLow.lean`, `BudgetTablesW*.lean`, `SchurShapeWCerts*.lean`, `StagedCells.lean`, `StagedCellsLow.lean`, `StagedCellsW*.lean`.
- **Auxiliary Rust tools:**
  - `tools/genum/src/main.rs` (relation-lattice enumerator and Theorem K refutation framework, extended with Putinar degree-2/3 SOS and Woodbury block-Schur `thmk_deg2`/`thmk_deg3`).
  - `tools/wbounds/src/{rpp_w,sc_caps,schur_w,staged_w}.rs` ($W$-sliced bound and spectral-cone generators, extended to our quartic/HKZ-3/Voronoi2D/Wave N2 stack).

### Original MIT License Notice

```text
MIT License

Copyright (c) 2026 David H. Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

---

## 2. Mathematical Foundations & Other Dependencies

- **William Toner (2026),** *Seventeen lonely runners, assuming sixteen*, Zenodo `doi:10.5281/zenodo.23552885`: weighted-shift Lemma C.3 and dyadic tight-orbit lift Proposition C.2 (referenced in `WeightedShiftC2Gen.lean` and `CompositeTightLow.lean`).
- **Jaan Allikvere (2026),** `arXiv:2609.02604` / Zenodo `doi:10.5281/zenodo.22066772`, `22667683`, `23304361`: KZ speed-weighted ellipsoid flag bound and Schur-complement Gram–energy coupling.
- **Lean 4** (`leanprover/lean4:v4.37.0-rc1`) and **Mathlib** (`leanprover-community/mathlib4`): Apache-2.0 License.

All original contributions in this repository—including `QuarticSharpCore.lean`, `ColoopLambdaShift.lean`, `Hkz3Pooling.lean`, `Voronoi2DPooling.lean`, `QuarticFlagDispatch*.lean`, `QuarticIgnitionBridge.lean`, `QuarticN2Kernel.lean`, `RelationCapsSpecConeV5.lean` (and `SpecConeV5Shards/*`), `PrimePowerGateHigh.lean`, `CompositeTightConcreteQ.lean`, `ConcreteQCertsK*.lean`, `StagedCellsW17Sound*.lean`, `StagedCellsN2Delta*.lean`, `RustTrustV2.lean`, `StandardW17.lean`, `FrontierW17Template.lean`, `tools/solver/` (Rust/SIMD/CUDA/Metal engines), `tools/fleet/`, and `paper/`—are original works under the root `LICENSE`.
