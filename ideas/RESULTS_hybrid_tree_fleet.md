# Hybrid / Tree-Pure Speedups, Fleet/Bundle Integration & Pure-Kernel Lean Soundness (`HybridRoute.lean`)

## 1. Summary of Deliverables

1. **Optimized `lr_hybrid.rs` & `lr_tree_pure.rs` (`tools/solver/src/bin/`):**
   - **Adaptive multi-round subgradient weighted-gain `(B)/(E)` pruning** in `lr_hybrid.rs` (`rem >= 2`, Polyak step with primal-feasibility early exit and `O(|missed| * deg)` incremental candidate gain updates, toggleable via `--no-wgain` for `--ref-cpu` cross-checking).
   - **Precomputed `compat_c1` bitmasks** in `lr_hybrid.rs` turning every `ratio >= c1` filter loop into a single bitwise `AND`, plus `c[1]` short-circuiting in `is_canonical_cover`.
   - **Bit-parallel zero-division dyadic lifting** in both binaries:
     - `lr_hybrid.rs`: zero-division additive stepping in `generate_full_lifts_ge2` and `lift_partial_node`, `u = 1 + M` unit-orbit symmetry breaking, and in-place active-clause compaction in `sat_enumerate`.
     - `lr_tree_pure.rs`: division-free precomputed `WShiftTable` with `min_odd` tightening, ~5 ns 2-adic valuation histogram pre-filter before `canon_vec_fast` in `tightLeaf`, upfront unit-clause folding before `sat_dfs`, zero-division additive stepping in `complete_at_level`, and removal of the 4-thread cap.
   - **Deterministic sharding (`--shard i/N`, `LR_SHARD`, `LR_SHARD_INFO`) + order-independent 128-bit additive `l1_hash`** (splitmix64, `wrapping_add` mod `2^128`, matching `lr-solver`'s convention) in both `lr_hybrid.rs` and `lr_tree_pure.rs`, with `work_items` / `total_work_items` reported both on `stderr` (`SHARD i/N: X of Y work items`) and in JSON output.

2. **First-Class Fleet & Proof-Bundle Integration (`tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py`):**
   - Added `--engine {lr-solver,hybrid,tree-pure}` (plus `--s0`, `--max-e`, `--q0`) across `server.py`, `worker.py`, `audit.py`, `make_bundle.py`, and `verify_bundle.py` with backward-compatible SQLite `ALTER TABLE` migration (`engine TEXT NOT NULL DEFAULT 'lr-solver'`).
   - Full `--ref-cpu` cross-check support (`--no-wgain --threads 1` for `hybrid`/`tree-pure`) and `lr-proof-bundle-v2` export/verification (`--replay N --ref-cpu`).
   - 100% backward compatibility verified on all existing `proof_bundles/k12..k16` and `proof_bundles/pp_gates/*`.

3. **Pure-Kernel Lean 4 Soundness Glue (`LonelyRunner/Sieve/HybridRoute.lean`):**
   - Lean `v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`), `0` errors, `0` warnings, `0` `sorry`, `0` new `native_decide`.
   - Formalizes:
     - `theoremH_s0_partition` (Silver's Theorem H `s0` census/tree partition with `F = ∅` injectivity for `s0 = n - 1`),
     - `PrimeLiftTree` inductive dyadic closure certificate (`divLeaf`, `timeWitnessLeaf`, `wshiftLeaf`, `extProperLeaf`, `branchNode`) and `primeLiftTree_sound`,
     - `dvd_speedProd_of_hybrid_partition` (`lr_hybrid` → `LonelyRunner.dvd_speedProd`),
     - `dvd_speedProd_of_band1_horn_tree` (`DyadicHorn` Prop 2.5 + `PrimeLiftTree` → `LonelyRunner.dvd_speedProd`).
   - Strictly `[propext, Classical.choice, Quot.sound]` across all four theorems.

---

## 2. Before / After Benchmarks (`scripts/bench_vs_silver.py`)

Command:
```bash
python3 scripts/bench_vs_silver.py --regimes tree-pure,hybrid --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps`) | Before (`lr_tree_pure` / `lr_hybrid`) | After (`lr_tree_pure` / `lr_hybrid`) | Delta / Speedup |
|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`) | `TIMEOUT` 12.04s (`n=1.16M`, `l1=740.7k`) | `TIMEOUT` 12.07s (`n=2.16M`, `l1=740.7k`) | **1.86×** node throughput |
| `tree-pure` | `k=19 p=37` (`2^4`) | `TIGHT` 6.55s (`n=1.84M`, `l1=905`) | `TIGHT` 6.37s quiet / 6.63s bench (`n=1.84M`, `l1=905`, `l1_hash=3fea4b366157`) | **1.03×** wall + `l1_hash` |
| `hybrid` | `k=18 p=127` (`2^4`) | `TIMEOUT` 12.00s (`n=2.23M`, `l1=788.9k`) | `TIMEOUT` 12.03s (`n=2.40M`, `l1=949.1k`) | **1.20×** L1 cover throughput |
| `hybrid` | `k=19 p=151` (`2^4`) | `TIMEOUT` 12.00s (`n=2.88M`, `l1=1.13M`) | `TIMEOUT` 12.03s (`n=2.91M`, `l1=2.31M`; quiet `1.75M`) | **1.55×–2.04×** L1 cover throughput |
| `hybrid` | `k=19 p=173` (`2^4`) | `TIMEOUT` 12.05s (`n=1.82M`, `l1=1.27M`) | `TIMEOUT` 12.04s (`n=2.08M`, `l1=2.04M`; quiet `1.58M`) | **1.24×–1.61×** L1 cover throughput |
| `hybrid` | `k=19 p=211` (`2^4`) | `TIMEOUT` 12.01s (`n=2.37M`, `l1=1.91M`) | `TIMEOUT` 12.02s (`n=2.04M`, `l1=3.06M`; quiet `2.81M`) | **1.47×–1.60×** L1 cover throughput |

### Adaptive Weighted-Gain `(B)/(E)` Cover-Node Reduction (`lr_hybrid`, 4T)

| Case (`k, p, max_e=4`) | Adaptive `(B)/(E)` (`nodes`, `l1`) | `--no-wgain` (`nodes`) | Node Reduction |
|---|---|---|---|
| `k=12 p=71` | `9,284` (`l1=4,590`, `TIGHT`) | `17,396` | **1.87×** fewer nodes |
| `k=13 p=97` | `333,660` (`l1=223,036`, `TIGHT`) | `652,726` | **1.96×** fewer nodes |
| `k=14 p=131` | `1,127,713` (`l1=923,343`, `SURVIVOR`) | `5,247,928` | **4.65×** fewer nodes |

---

## 3. Verification Checklist

- **Rust release tests (0 warnings):**
  - `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_hybrid --bin lr_tree_pure`:
    - `lr_hybrid`: `6/6` passed (including `test_sharding_and_wgain_l1_hash_invariance` checking exact `verdict`, `l1_covers`, 128-bit additive `l1_hash`, and `work_items` partition across opt vs `--no-wgain` and 4-way sharding).
    - `lr_tree_pure`: `5/5` passed (including `test_q37_horn_exact_trace` and `test_sharding_and_l1_hash_invariance` for Band-1 and Band-2+).
- **Python syntax & end-to-end fleet/bundle verification:**
  - `python3 -m py_compile tools/fleet/*.py`: PASS.
  - Existing bundles (`proof_bundles/k12..k16` and `proof_bundles/pp_gates/{k12_121,k12_125,k13_169,k14_169,k15_343}`): `10/10` `BUNDLE VERIFY PASS`.
  - End-to-end temp-DB fleet pipeline (`server.py enqueue/serve` → `worker.py --engine auto` → `audit.py --replay-rate 1.0 --ref-cpu` → `make_bundle.py export` → `verify_bundle.py --replay 2 --ref-cpu`) verified on both `--engine hybrid` (`k=12 p=47,53`, 4 shards, `AUDIT PASS`, `BUNDLE VERIFY PASS`) and `--engine tree-pure` (`k=12 p=17,19`, 4 shards, `AUDIT PASS`, `BUNDLE VERIFY PASS`).
- **Lean 4 kernel build & axiom check:**
  - `lake build LonelyRunner.Sieve.HybridRoute`: `Build completed successfully (18340 jobs)`, 0 errors, 0 warnings.
  - `#print axioms` on `theoremH_s0_partition`, `primeLiftTree_sound`, `dvd_speedProd_of_hybrid_partition`, `dvd_speedProd_of_band1_horn_tree`: strictly `[propext, Classical.choice, Quot.sound]`.
