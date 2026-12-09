# Solver Prime-Power Gate Support & Fixes — Results Report (2026-12-09)

**Host:** Apple M5 Max (18 CPU cores, 40-core Metal GPU, macOS arm64).
**Build:** Full LTO release (`~/.cargo/bin/cargo build --release --manifest-path tools/solver/Cargo.toml`, 0 warnings).
**Scope:** `tools/solver/src/{math,solver,main,knuth}.rs` (`cert.rs` and all Lean files untouched), `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` (minimal `--inb-prod` and composite `LR_ORDERLY` support), `proof_bundles/pp_gates/{README.md,k15_343/}`.

---

## Summary of Implemented Upgrades

| # | Upgrade / Fix | Implementation | Verified Result |
|---|---|---|---|
| **1a** | Product-nondivisible `inBProd` (`--inb-prod` / `LR_INB_PROD=1`) | `math.rs::prime_power_decomp`, `ChainContext::{inb_prod, val_q, pp_e}`, `inb_prod_exceeded` in all 4 CPU DFS entry points + `check_level1_tuple_ex` (exact parity across CPU, GPU, `--ref-cpu`; bypassed in `generate_cert`). | Rejects all `∑ v_q ≥ e` tuples matching `PrimePowerGate.isExtPrimePowImproper`. Unblocked **`k=15, p=7^3=343 [3,5]` → `EMPTY`** (`proof_bundles/pp_gates/k15_343/`). |
| **1b** | Composite Prime-Power `LR_ORDERLY` (`(ℤ/q^eℤ)^×` unit-group orbits) | `math.rs::{is_odd_prime_power, mod_inv}` (and `compute_fix0_schedule` composite `p % q == 0` fix); extended `orderly_cut`, `ensure_of`, `o4_cut`, `o5_cut`, `collect_o4_forb_words`, `collect_o5_forb_words`, `leaf_is_canonical`, `knuth.rs::Ord`, and GPU leaf fallback (`check_gpu_leaves_slice`) to skip non-units (`inv[s] == 0`). | **2.20×** wall / **9.94×** L1 reduction on `k=12 p=121`; **5.43×** wall / **10.98×** L1 reduction on `k=13 p=169`; **6.9×** Knuth node reduction on `k=14 p=169` (`1.2e9→1.74e8`); **8.0×** on `k=17 p=289` (`4.51e11→5.62e10`). Bit-for-bit `--ref-cpu` parity verified. |
| **2** | `LR_SAT_JOINT=1` escalation heuristic fix | In `solver.rs::lift_step_search`: (a) require `odd_steps >= 2 || (pow2_part <= 4 && rem_steps.len() >= 3)` in auto mode so chains with a single odd prime step and `2^3+` prefix (e.g. `[2,2,2,2,7]`) stay in `dom_dfs_prime_lift`; (b) cap auto-mode `run_sat_joint_lift` conflict budget at `60,000` (vs `1,000,000`) to prevent multi-second Stage 2 stalls. | **`k=14 p=139 [2,2,2,2,7]`**: `TIMEOUT (4.02s, half tree)` → **`EMPTY` in `1.52s`** (1.00× vs `SJ=0`, eliminating regression completely). **`k=20 p=113 [2,2,5,7]`**: `l1: 1→5` (**5×**, stall broken). Keeps **`9.67×`** on `k=20 p=97` (`l1: 3→29`), **`6.0–13.6×`** on `k=20 p=211`, and **`3.68×`** on `k=21 p=233` (`SJ=2`). |
| **3** | `--timeout-ms` partial-tree reporting fix | Added `ChainContext::timed_out_hit: AtomicBool` set at every deadline-triggered abort; removed `survivors.is_empty() &&` from `timed_out` in `solve_prime_with_full_opts` and `solve_orbit_lift`; `main.rs` checks `st.timed_out` before `st.empty` and never prints `SURVIVOR` / `tight_only=true` on a timed-out partial traversal. | Partial timed-out runs always print `TIMEOUT` + `partial survivors collected before timeout: N (search incomplete)`. |

---

## Detailed Benchmarks

### 1. Composite Prime-Power `LR_ORDERLY` + `--inb-prod` (`k=12..17`)

| Gate & Chain | Mode | Wall Time (8T CPU / 16T GPU) | Cover Nodes | `l1_covers` | `l1_hash` (128-bit) | Verdict |
|---|---|---:|---:|---:|---|---|
| `k=12 p=121 (11^2) [2,2,3]` | `ord=0` (baseline) | `733.6 ms` | `10,141,820` | `5,411,860` | `70bbd62acd827f4ec622d1e44869ee8e` | `EMPTY` |
| `k=12 p=121 (11^2) [2,2,3]` | `ord=4, leaf=1` | **`334.0 ms` (`2.20×`)** | `1,673,121` (`6.06×`) | `544,186` (`9.94×`) | `d35d4270470014bb6a8195d604d3b2a3` | `EMPTY` |
| `k=12 p=121 (11^2) [2,2,3]` | `ord=4, leaf=1, --inb-prod` | **`312.2 ms` (`2.35×`)** | `1,673,121` | `536,686` | `4b118413c7e956296109f7e713f76b69` | `EMPTY` |
| `k=13 p=169 (13^2) [2,2]` | `ord=0` (baseline) | `4,196.9 ms` | `63,943,950` | `2,606,076` | `d2b4594430178cdedfd3ba344b2ad45c` | `EMPTY` |
| `k=13 p=169 (13^2) [2,2]` | `ord=4, leaf=1` | **`772.3 ms` (`5.43×`)** | `9,780,327` (`6.54×`) | `237,402` (`10.98×`) | `64bea9ed276f60825dbbfa52661f8230` | `EMPTY` |
| `k=15 p=343 (7^3) [3,5]` | `ord=5, leaf=1, --inb-prod, GPU` | **`49.71 s` (16T+GPU)** | `502,498,134` | `73,311` | `f5987fc71d99e5dea72cb2633db01484` | **`EMPTY` (NEW BUNDLE)** |

**Empirical cube-gate finding (`5^3 = 125`, `7^3 = 343`):**
With `--inb-prod` rejecting all `∑ v_q ≥ 3` tuples, `lr-solver` discovered genuine `∑ v_q = 2 < 3` absorbed survivors on `k=12 p=125` (all tested `ell ∈ {7,12,14,21,24,28,36,42}`), `k=12 p=343` (`ell ∈ {5,10,12,15,20,24,30,36}`), `k=13,14 p=343` (`ell=4,12`), `k=15 p=125` (`ell=12`), and `k=16 p=125` (`ell=16`). In each case, one coordinate is `q^2 * ell * m` (`v_q = 2 < 3`) and the remaining coordinates cover `ℤ/q^2ℤ \ {0}`. By contrast, **`k=15 p=343 [3,5]`** has no such survivor and closes **`EMPTY`** cleanly.

### 2. `LR_SAT_JOINT=1` Escalation Heuristic (4T, 4s timeout, `LR_ORDERLY=4/5 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 LR_GPU=0`)

| Target & Chain | `SJ=0` (base) | `SJ=1` (before fix) | `SJ=1` (after fix) | Notes |
|---|---:|---:|---:|---|
| `k=14 p=139 [2,2,2,2,7]` | `EMPTY` `1.60s` | `TIMEOUT` (`4.02s`, 46% tree) | **`EMPTY` `1.52s` (`1.05×`)** | Regression 100% eliminated (`odd_steps=1, pow2_part=16`) |
| `k=20 p=113 [2,2,5,7] 0/20` | `l1=8` | `l1=1` (Stage 2 stall) | **`l1=5`** (`5×` vs before) | `60k` conflict cap breaks Stage 2 stall cleanly |
| `k=20 p=97 [2,2,5,7] 0/10` | `l1=3` | `l1=38` | **`l1=29` (`9.67×`)** | Retains ~10× speedup |
| `k=20 p=211 [2,2,5,7] 0/200` | `l1=939` | `l1=9,788` | **`l1=5,659` (`6.03×`)** | Retains large gain (and `pow2_part <= 4` keeps `--cascade` `[2,2,5]` escalation active) |

---

## Verification & Proof Bundles

1. **Release Unit & Parity Tests:**
   - Full `cargo test --release --manifest-path tools/solver/Cargo.toml`: **73 passed, 0 failed, 3 ignored** (70 pre-existing + 3 new regression tests: `test_inb_prod_and_composite_orderly_parity`, `test_sat_joint_auto_heuristic_parity`, `test_timeout_reports_timeout_with_partial_survivors`).
   - All 3 Lean `LRC1` certificate tests (`test_cert_roundtrip_3_7`, `test_cert_tight_orbit_3_11_and_521`, `test_cert_hybrid_6_41`) pass unchanged (`cert.rs` untouched).
2. **Newly Packaged Proof Bundle (`proof_bundles/pp_gates/k15_343/`):**
   - `k = 15 (n = 14)`, `p = 7^3 = 343`, `steps = [3, 5]`, `ell = 15`, `--inb-prod`, `LR_ORDERLY=5`, `LR_ORDERLY_LEAF=1`, `32` shards, `l1_covers = 73,311`, `total_l1_hash = f5987fc71d99e5dea72cb2633db01484`, extra factor `×49` (`+3.891820` nats, `ln D = 16.686679`), `audit_verdict = NO GAP`.
   - Passed `(cd proof_bundles/pp_gates/k15_343 && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)` and `python3 tools/fleet/verify_bundle.py proof_bundles/pp_gates/k15_343 --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver` (`3/3` MATCH).
3. **Existing Bundles Re-Verified:**
   - Both `proof_bundles/pp_gates/k12_121/` and `proof_bundles/pp_gates/k13_169/` pass `shasum -a 256 -c SHA256SUMS`, `repro/verify_bundle.py`, and `--replay 3 --ref-cpu` (`3/3` MATCH each).
