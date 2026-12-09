# Orderly.lean progress log (Lean O)

Files:
- `LonelyRunner/Sieve/Orderly.lean` (~425 lines): mathematical core (`foldP`, `modInvP`, `copyAt`, `KeyMinimal`, `exists_orderly_canonical_*`, `orderly_O1`/`O3`/`O4`, `leafCanonical_iff_keyMinimal`).
- `FastSieveOrderly.lean` (~285 lines): additive precompiled native `lean_lib` (`precompileModules = true` in `lakefile.toml`, importing `FastSieve` without modifying it so all cached `Nine`/`Ten`/`ElevenRunners` `.olean`s are preserved). Implements `O3` forbid propagation (`forbPropTable`), `O4` second-level `(ρ, σ)` tie-break (`o4CutCheck`), exact `LEAF` dedupe (`leafIsCanonical`), `orderlyCoverChainSearch`, and `orderlyTightOrbitChainSearch` (all with `fix0` OFF).
- `LonelyRunner/Sieve/OrderlySieve.lean` (~965 lines): DFS invariants (`allCandsIdxForb_sound`, `rhoK_eq_of_root_branch`, `sigmaK_eq_of_depth2_branch`), permutation invariance (`keyMinimal_comp_perm`), and O3/O4/LEAF soundness bridges (`forbPropTable_sound`, `allCandsForbO3_sound`, `o4CutCheck_eq_false`, `leafIsCanonical_eq_true`).
- `LonelyRunner/Sieve/OrderlyCertChecker.lean` (~970 lines): end-to-end soundness (`orderlyCoverSearchU64_sound`, `orderlyCoverSearchTop_sound`, `no_extImproper_of_orderlyCoverSearch_empty`, `orderlyTightOrbitChainSearch_sound`, `orderlyCoverChainSearch_sound_nine`, `dvd_speedProd_of_orderlyCoverSearch`, `orderlyTightOrbitChainSearch_sound_ten`, `dvd_speedProd_eleven_of_orderlyTightOrbit`).

Spec: `ideas/LISTS_k14_k19.md` §5, `ideas/O_orderly_root_rule.md`.

## Status: DONE (end-to-end precompiled Lean O3+O4+LEAF engine + soundness), 2026-12-09

Build verification:
- `~/.elan/bin/lake build FastSieveOrderly LonelyRunner.Sieve.OrderlySieve LonelyRunner.Sieve.OrderlyCertChecker`: **PASS** (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide` on soundness theorems).
- `#print axioms` on all 6 exported soundness theorems (`no_extImproper_of_orderlyCoverSearch_empty`, `orderlyTightOrbitChainSearch_sound`, `orderlyCoverChainSearch_sound_nine`, `dvd_speedProd_of_orderlyCoverSearch`, `orderlyTightOrbitChainSearch_sound_ten`, `dvd_speedProd_eleven_of_orderlyTightOrbit`): strictly `[propext, Classical.choice, Quot.sound]`.
- `FastSieve.lean` is completely untouched (`git diff FastSieve.lean` is empty).

### Phase 1 (2026-12-03, math level — `Orderly.lean`)
- `foldP` (rust `fold_mod`), `modInvP` (rust `inv`), `copyAt` (rust `ratio`), `KeyMinimal`.
- `copyAt_copyAt` (orbit closure) and `copyAt_self`.
- `exists_orderly_canonical_of_invariant`, `exists_orderly_canonical_{extImproper,improper}`, `no_{ext,}Improper_of_canonical_empty`.
- Rust key `orderlyKey = (rhoK, sigmaK, tail)`, `orderly_O1`, `orderly_O3`, `orderly_O4`, `leafCanonical_iff_keyMinimal`.

### Phase 2 (2026-12-09, DFS invariants + precompiled Lean replay — `FastSieveOrderly.lean`, `OrderlySieve.lean`, `OrderlyCertChecker.lean`)
- **DFS invariants formalized (`OrderlySieve.lean`):**
  - Sibling-forbid completeness: `allCandsIdxForb_sound` (returns the *first* hit `L[idx]` in candidate order, excludes all earlier `L[j]` for remaining coordinates, and preserves `hforb`).
  - Root-rank invariant: `rhoK_eq_of_root_branch` (`ρ(a) = rootRank(acc[1])` using `1 ∉ covTable[t0]` and `coverersTable_nodup`).
  - Depth-2 rank invariant: `sigmaK_eq_of_depth2_branch` (`σ(a) = rank1 ρ (acc[2])` using `1, r_ρ ∉ covTable[t1]` and `coverersTable_nodup`).
  - Permutation invariance of `orderlyKey` and `KeyMinimal` (`keyMinimal_comp_perm`) for `sortedTail a = (List.ofFn a).mergeSort (· ≤ ·)`.
- **Precompiled native engine (`FastSieveOrderly.lean`):**
  - `invTable`, flat `ratioTable`, per-root `mulRTable`, `forbPropTable` (O3), `buildTau1Tables` (`τ₁(ρ)` + `rank1(ρ)`), `o4CutCheck` (O4), `leafIsCanonical` (exact LEAF dedupe), `orderlyCoverSearchU64` (O3 + O4 + capacity cut + MRV + LEAF), `orderlyCoverChainSearch` (emptiness), `orderlyTightOrbitChainSearch` (stage-1 tight orbit).
  - Enforces `fix0` OFF (`validFixSteps 1 1 steps`) on all lifting steps, matching the round-8 soundness requirement.
- **End-to-end soundness (`OrderlyCertChecker.lean`):**
  - `no_extImproper_of_orderlyCoverSearch_empty` & `dvd_speedProd_of_orderlyCoverSearch` (emptiness + prime gate).
  - `orderlyTightOrbitChainSearch_sound` & `dvd_speedProd_eleven_of_orderlyTightOrbit` (stage-1 tight orbit + `k = 11` prime gate).

## Benchmarks: Precompiled Lean `FastSieve` vs `FastSieveOrderly` (O3+O4+LEAF)

Measured on the same machine with precompiled native `-O3` shared libraries (`libLonelyRunner_FastSieve.dylib` + `libLonelyRunner_FastSieveOrderly.dylib`), single-threaded:

### Pure search wall-clock (`IO.monoMsNow`, excluding Lean startup)

| Config | Prime `p` | Baseline `FastSieve` (`fix0` ON) | `FastSieveOrderly` (`O3+O4+LEAF`, `fix0` OFF) | Speedup | Verdict match |
|---|---|---|---|---|---|
| `k = 10` (`n = 9`, `ℓ = 10`, emptiness) | `137` | `25,787 ms` (`[(5,true),(2,false)]`) | `9,733 ms` (`[(5,false),(2,false)]`) | **2.65×** | `true = true` |
| `k = 10` (`n = 9`, `ℓ = 10`, emptiness) | `149` | `27,001 ms` (`[(5,true),(2,false)]`) | `6,996 ms` (`[(5,false),(2,false)]`) | **3.86×** | `true = true` |
| `k = 10` (`n = 9`, `ℓ = 10`, emptiness) | `157` | `39,298 ms` (`[(5,true),(2,false)]`) | `9,253 ms` (`[(5,false),(2,false)]`) | **4.25×** | `true = true` |
| `k = 11` (`n = 10`, `ℓ = 16`, tight-orbit) | `127` | `35,698 ms` (`[(2,true)×4]`) | `5,700 ms` (`[(2,false)×4]`) | **6.26×** | `true = true` |
| `k = 11` (`n = 10`, `ℓ = 16`, tight-orbit) | `131` | `66,616 ms` (`[(2,true)×4]`) | `7,995 ms` (`[(2,false)×4]`) | **8.33×** | `true = true` |

### End-to-end Lean `native_decide` wall-clock (including Lean startup + `.olean` load)

- `k = 10, p = 137` (`fastCoverChainSearch 9 137 stepsNine` vs `orderlyCoverChainSearch 9 137 stepsNineOrderly`):
  - Baseline `FastSieve`: `29.465 s` wall (`28.32 s` user)
  - `FastSieveOrderly`: `11.451 s` wall (`10.69 s` user) → **2.57×** end-to-end wall speedup
- `k = 11, p = 127` (`orderlyTightOrbitChainSearch_sound_ten` + `native_decide` full theorem check):
  - `7.028 s` wall (`5.89 s` user), axioms `[propext, Classical.choice, Quot.sound, ...native_decide...]`

## Remaining / Optional Future Work
- Optional LRC1 `OP_ORDERLY_CUT` streaming bytecode opcode if Rust-generated orderly certificates are ever needed (not required for standalone precompiled Lean `FastSieveOrderly` shards).
