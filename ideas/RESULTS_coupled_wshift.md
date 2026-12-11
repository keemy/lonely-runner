# Exact Coupled Multi-Divisor Dyadic `WShift` Landing (`lr_tree_pure.rs`)

**Worker:** `cherry-coupled-wshift`  
**Strictly Owned Files:**
- `tools/solver/src/bin/lr_tree_pure.rs`
- `ideas/RESULTS_coupled_wshift.md`

---

## 1. Summary

Landed **Exact Coupled Multi-Divisor Dyadic `WShift`** in `tools/solver/src/bin/lr_tree_pure.rs`, implementing the discovery from `ideas/RESULTS_adaptive_lift_probe.md` (`37ba7ca`) with zero Lean changes and zero overhead on `e <= 2` or `free_other == 0`.

Previously, `WShiftTable::closes` and the `complete_at_level_fast` 2-adic `tz` pre-filter checked each dyadic divisor `d = 2^a` (`1 <= a <= e`) independently, granting every free coordinate `max_cost[a]` at every `a` simultaneously. Partial tuples with `d_rem >= 2` (such as `[1, r_2] ∪ 2^e · C` on `k = 18, 19, p = 53`) survived past `m = 4096` and produced `2^e` unpruned survivors.

With exact coupled multi-divisor valuation search across all `d = 2^a` (`1 <= a <= e`) simultaneously:
- Both `k = 18, p = 53` (`shard 20/128`, `max_e = 7`) and `k = 19, p = 53` (`shard 0/512`, `max_e = 7`) close **`EMPTY` (`0` survivors)**.
- All existing Lean proof obligations remain 100% unchanged (`divLeaf 2` and `WeightedShiftC2.hasLR_of_weightedShift` at dyadic `d = 2^a`).

---

## 2. Implementation Details (`tools/solver/src/bin/lr_tree_pure.rs`)

1. **`WShiftTable::max_cost_from` + `exists_valid_valuations`:**
   - Precomputes `max_cost_from[a][min_b] = max_{min_b <= t < a} cost[a][t]` in `WShiftTable::new`.
   - `exists_valid_valuations(max_a, rem, min_b, cur_bad)` searches nondecreasing capped 2-adic valuation tuples `(b_1 <= ... <= b_rem)` in `{min_b..=max_a}^rem` simultaneously against all `2 <= a <= max_a`, branching on `b in min_b..first_active` (where `first_active` is the smallest `a >= 2` with `cur_bad[a] < 2^a`) and pruning whenever `cur_bad[a] + rem * max_cost_from[a][min_b] < 2^a`.
   - `WShiftTable::closes` retains the exact baseline short-circuiting loop when `max_a < 3 || free_other == 0` (**zero overhead** on `e <= 2` and all full tuples `d_rem == 0`), and invokes `exists_valid_valuations` only when `max_a >= 3 && free_other >= 1` after passing the independent upper-bound check.
2. **Coupled `tz` filter in `complete_at_level_fast`:**
   - For each candidate valuation class `tz in 0..=max_a`, after the independent per-`a` bound passes, runs `exists_valid_valuations(max_a, free_other1, 0, &cur_bad)` whenever `max_a >= 3 && free_other1 >= 1` to prune valuation classes that leave `d_rem - 1` free slots closed by coupled `WShift`.
3. **Unit tests (`test_coupled_wshift_soundness_and_partial_closure`):**
   - Exhaustive brute-force equivalence check against all `(b_1, ..., b_{d_rem}) in {0..=e}^{d_rem}` across `n in {2, 6, 14, 17, 18}`, `e in 1..=5`, `d_rem in 0..=3`, and 7 valuation profiles.
   - Explicit verification that dumped `d_rem = 2` partial tuples from `k = 18, p = 53` and `k = 19, p = 53` (Family A & B) survive `e <= 3` and close at `e = 4`, and `d_rem = 3` closes at `e = 5`.
   - Soundness check that genuine full-tuple (`d_rem = 0`) dyadic survivors on `k = 18, p = 37, 41` (`e = 6`) are NOT closed.

---

## 3. Local Verification Results (Threads Capped `<= 4`)

### 3.1 Unit Tests
- Command: `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure -- --test-threads=2`
- Result: **`11 passed; 0 failed`** (`0` errors, `0` warnings, `22.72s`).

### 3.2 Bit-Exact `1T --no-wgain` Parity

| Case | CLI | Verdict | `nodes` | `l1_covers` | `l1_hash` | `closed_tight` | `survivors` | Wall (`1T`) | Parity |
|---|---|---|---:|---:|---|---:|---:|---:|:---:|
| `k = 15, p = 43` | `14 43 --q0 172 --max-e 7 --threads 1 --no-wgain` | `TIGHT` | `29,943,325` | `112,617` | `bf5b699f26cc5979b133ba579c0222f4` | `1` | `0` | `27.90s` | **EXACT** |
| `k = 19, p = 31` (`0/1024`) | `18 31 --q0 325 --max-e 7 --shard 0/1024 --threads 1 --no-wgain` | `EMPTY` | `12,113,963` | `724` | `08aeced672d9aff35b86506e7ea0f200` | `0` | `0` | `33.99s` | **EXACT** |

### 3.3 Cherry Spot-Checks (`--threads 4`, `0` Survivors)

| Case | CLI | Verdict | `survivors` | `nodes` | `closed_wshift` | `l1_hash` | Wall (`4T`) |
|---|---|---|---:|---:|---:|---|---:|
| `k = 18, p = 53` (`20/128`) | `17 53 --q0 848 --max-e 7 --shard 20/128 --threads 4` | **`EMPTY`** | **`0`** | `41,601,596` | `812,167` | `2db0681bebcf63fd71092e320426442c` | **`4.78s`** |
| `k = 19, p = 53` (`0/512`) | `18 53 --q0 325 --max-e 7 --shard 0/512 --threads 4` | **`EMPTY`** | **`0`** | `2,904,546,202` | `13,798,594` | `666f2c5d96a49d1e5d6cb1c236990400` | **`235.04s`** |

*(Timings measured concurrently with local Wave D4 Lean builds on the same machine.)*
