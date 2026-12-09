# Silver `tree-pure` (`lr_tree_pure`) Turbo Optimization Report

**Date:** 2026-12-10  
**Host:** Apple M5 Max (`aarch64-apple-darwin`, macOS arm64; cross-checked `x86_64-apple-darwin`)  
**Strictly Owned Files:** [`tools/solver/src/bin/lr_tree_pure.rs`](../tools/solver/src/bin/lr_tree_pure.rs), [`ideas/RESULTS_tree_pure_turbo.md`](RESULTS_tree_pure_turbo.md) (zero edits to `solver.rs`, `lr_hybrid.rs`, `cert.rs`, `Cargo.toml`, or any Lean file).

---

## 1. Optimization Summary (GO / NO-GO Table)

All candidates were benchmarked against the untouched baseline binary (`HEAD` prior to this commit) at `--threads 4` with strict bit-for-bit `l1_hash`, orbit count, and closure parity checks.

| # | Optimization | Target Hot Path | Measured Impact | Decision |
|---|---|---|---|---|
| 1a | **Barrett zero-division fast-mod (`InvTables::fast_mod` / `fast_fold_mod`) + fixed stack arrays + max-multiplicity filter + two-smallest `(s1, s2)` early-abort in `canon_vec_fast` + inline `sort_small_u32`** | Burnside `G_M` canonicalization (`mctree_h` hot loop) | Eliminates hardware divisions and skips ~85–95% of sorts inside `canon_vec_fast`; `k=19 q=37`: `2.01s → 1.60s` (`1.25×`), `k=21 q=41`: `21.99s → 16.42s` (`1.34×`) before `LiftLevelMasks` | **GO (KEPT)** |
| 1b | **Zero-allocation lifting dedup + deferred leaf sort + duplicate-value merging in `build_odd_clauses` + stack propagation queues in `band1_dyadic_horn`** | `lift_full_mod_2m`, `lift_partial_mod_2m`, `band1_dyadic_horn` | Eliminates millions of per-node `HashSet<SmallVec>` and `Vec` heap allocations across `4q, 8q, 16q` | **GO (KEPT)** |
| 1c | **Precomputed L1/L2-resident `LiftLevelMasks` (`Mask256` bit-parallel UNSAT detection & fixed-point unit propagation)** | `lift_full_mod_2m` (`M <= 512`, i.e., `2q, 4q, 8q`) | Replaces 3,280-iteration `build_odd_clauses` with ~20–60ns bit-parallel `Mask256` UNSAT/unit propagation; **`3.4×–5.0×`** total speedup on full Band-1 closures (`k=19 q=37`: `2.39s → 0.61s`, `k=21 q=41`: `24.89s → 5.23s`) | **GO (KEPT)** |
| 2 | **Thread-local counters + multi-level dynamic work-stealing (`WorkPool` across `q, 2q, 4q, 8q, ...`) + parallel Band-1 `d > 0` Horn orbit generation** | `explore_full`, `explore_partial`, `band1_dyadic_horn` | Eliminates global atomic cache-line bouncing and single-orbit tail stragglers; `k=19 p=31` (`12s`): `8.47M → 26.70M` nodes (**`3.15×`**), `k=20 p=37` (`12s`): `9.80M → 25.65M` nodes (**`2.62×`** peak) | **GO (KEPT)** |
| 3a | **Band-2+ `O4`/`O5` orderly pruning + internal inclusion-minimality pruning + adaptive `(B)/(E)` inverse-degree `wgain` lower bound** | `enumerate_minimal_covers` (`q > 2N`) | Exact bit-for-bit `l1_covers` & `l1_hash` parity verified on `p ∈ {53, 71, 73}` (`60`, `15,839`, `20,755` covers) | **GO (KEPT)** |
| 3b | **Zero-alloc bitmask `CompleteLevelMasks` (`complete_at_level_fast`, stack `[u64; 8]` forbidden bitset, `d_rem == 1` instant leaf check) + descending-`s` root order + 64-shard bounded per-level `ShardedOrbitDedup` + verified Toner Prop `C.2` tight-orbit closure** | Band-2+ `complete_at_level`, `explore_partial`, `TreeContext::new` | Unblocks `k=19 p ∈ {53, 71, 73}` from 4-cover stalls: `p=53` `4q` orbits **`11.3×–12.6×`**, `p=71` level-`q` covers **`645×–761×`** (`4 → 2,579..3,045`) and `2q` orbits `0 → 5.42M..6.42M`, `p=73` level-`q` covers **`301×–1,158×`** (`4 → 1,205..4,634`) and `4q` orbits **`396×–1,381×`** (`13.8k → 5.48M..19.12M`) | **GO (KEPT)** |

---

## 2. Before vs. After Benchmark Tables (`--threads 4`)

### 2A. Full Closures (Interleaved Head-to-Head A/B, Wall + User CPU Time)

Exact parity verified: identical `verdict`, `nodes`, `horn_words`, `l1_covers`, `tight_hits`, and `l1_hash` on every closure.

| Case (`k (n), p, Q0`) | Verdict & Tight Closure | Before Wall / User CPU | After Wall / User CPU | Speedup (Wall / CPU) | Exact `l1_hash` Parity |
|---|---|---|---|---|---|
| **`k=17 (16) p=31`** (`Q0=257`) | `TIGHT` `[1..16]` at `16*31=496` (`6,842,471` nodes) | `5.52s` (solo) / `14.80s` (A/B) / `23.94s` user | **`1.85s` wall / `7.06s` user** (`1.62s` solo) | **`2.98×–8.00×` wall / `3.39×` CPU** | `3e856cd7d66c73dcf2c22813e2382b64` (**EXACT**) |
| **`k=19 (18) p=37`** (`Q0=325`) | `TIGHT` `[1..18]` at `16*37=592` (`16,156w / 905orb`, `1,836,236` nodes) | `2.39s` wall / `9.14s` user | **`0.61s` wall / `2.32s` user** (`0.52s` solo) | **`3.90×` wall / `3.94×` CPU** | `3fea4b3661574d3970d00a15b1a2a761` (**EXACT**) |
| **`k=21 (20) p=41`** (`Q0=421`) | `TIGHT` `[1..20]` at `16*41=656` (`45,167w / 2,272orb`, `14,735,420` nodes) | `24.89s` wall / `90.05s` user | **`5.23s` wall / `20.15s` user** (`4.40s` solo) | **`4.76×` wall / `4.47×` CPU** | `0c1f647fd64f93ee5d4880f5cdc38923` (**EXACT**) |

### 2B. 12-Second Throughput Probes (`k=19 p ∈ {31, 53, 71, 73}`, `k=20 p=37`, `--threads 4 --timeout-ms 12000`)

| Case (`k (n), p`) | Regime | Before (`12s` 4T) | After (`12s` 4T) | Throughput Gain | Exact `l1_hash` Parity |
|---|---|---|---|---|---|
| `k=19 (18) p=31` | Band-1 (`d=3`, `753,111w / 740,681orb`) | `8.47M` nodes (`6,206` at `2q`, `1.09M` at `4q`, `7.36M` at `8q`) | **`26.70M` nodes** (`14,710` at `2q`, `3.11M` at `4q`, `23.41M` at `8q`) | **`3.15×` nodes** (`2.37×` `2q` orbits) | `cca93d63639882841d6ec6ba7816ff03` (**EXACT**) |
| `k=20 (19) p=37` | Band-1 (`d=1`, `29,437w / 29,436orb`) | `9.80M` nodes (`4,025` at `2q`, `7.66M` at `4q`, `2.13M` at `8q`) | **`25.65M` nodes** (`8,961` at `2q`, `20.96M` at `4q`, `4.68M` at `8q`, low-load) | **`2.62×` nodes** (`2.23×` `2q` orbits) | `5bd921cc353398720e783bf92407f29d` (**EXACT**) |
| `k=19 (18) p=53` | Band-2+ (`60` covers) | `4` at `q`, `166` at `2q`, `36,370` at `4q`, `2,961` at `8q` | **`4` at `q`, `1,598` at `2q`, `458,035` at `4q`, `22,714` at `8q`, `2,072` at `16q`** | **`9.6×` `2q` / `12.6×` `4q` / `7.7×` `8q` orbits** | `832a627df1dd90e6ea0f3aefa1abddda` (**EXACT**) |
| `k=19 (18) p=71` | Band-2+ (`15,839` covers) | `4` at `q`, `0` at `2q`, `0` at `4q`, `0` at `8q` (stalled in `complete_at_level`) | **`3,045` at `q`, `6.42M` at `2q`, `5.18M` at `4q`, `16,404` at `8q`, `64` at `16q`** | **`761×` covers; unblocked `2q/4q/8q` (`0 → 11.6M` orbits)** | `1eae35ffcffcbe0d356c6b462de2f504` (**EXACT**) |
| `k=19 (18) p=73` | Band-2+ (`20,755` covers) | `4` at `q`, `1,744` at `2q`, `13,845` at `4q`, `158` at `8q` | **`4,634` at `q`, `5.59M` at `2q`, `19.12M` at `4q`, `20,987` at `8q`** | **`1,158×` covers / `1,381×` `4q` / `133×` `8q` orbits** | `559d47e46c02222407595280fcebbbc5` (**EXACT**) |

---

## 3. Verification Summary

- **`cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure`:** **6/6 PASS** (`0` warnings, `0.78s`, down from `1.97s`), including:
  - `test_q37_horn_exact_trace` (`16,156` words, `905` orbits, `closed_tight = 1`, `[1..18]` at `16*37 = 592`, exact `l1_hash = 3fea4b3661574d3970d00a15b1a2a761`).
  - `test_band2_o4_o5_wgain_exact_l1_hash` (`k=19 p=53`: `60` covers, exact `l1_hash = 832a627df1dd90e6ea0f3aefa1abddda`).
  - `test_sharding_and_l1_hash_invariance`, `test_canon_vec_invariance`, `test_band1_small_primes`, `test_band2_small_primes`.
- **`cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`:** **PASS** (`0` errors, `0` compiler warnings).
- **Full Closure Verification:** `k=19 q=37` (`0.61s`), `k=17 p=31` (`1.85s`), and `k=21 p=41` (`5.23s`) all close to `TIGHT` with `0` survivors and exact `l1_hash` parity.
