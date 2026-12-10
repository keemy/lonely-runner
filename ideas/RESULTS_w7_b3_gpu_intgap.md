# RESULTS — Wave 7 Breakthrough B3 (GPU Frontier Integer-Gap Star Refutation) & `Q₀`/Concrete-`Q` Wiring in `lr-solver`

**Worker:** `w7-b3-gpu-intgap` (`workspace: share`). **Base commit:** `4681ed6`. **Host:** Apple M5 Max (40-core Metal GPU).
**Blueprint:** [`BREAKTHROUGH_RESEARCH_CODE.md`](BREAKTHROUGH_RESEARCH_CODE.md) §2 (B3) & [`RESULTS_bt1_concrete_q0.md`](RESULTS_bt1_concrete_q0.md) / [`RESULTS_tight_q0.md`](RESULTS_tight_q0.md).

---

## 1. Executive Summary & Verdicts

| Deliverable | Verdict | Summary |
|---|---|---|
| **1. `Q₀` & Concrete-`Q` wiring in `tools/solver/src/solver.rs`** | **GO — LANDED** | Wired exact verified thresholds matching `lr_tree_pure.rs` / `lr_hybrid.rs` (`#230`): `k = 19` (`Q₀ = 325`), `k = 20` concrete-`Q` table (`k20_concrete_q0` pure-dyadic for all 283 primes in `[23, 1901]` + `ConcreteQCertsK20` `3 \| L` moduli `{552, 696, 372, 492, 516}` + independent `u19Base` gate `743 \| q \|\| q ≥ 2081`), and `k = 21` (`Q₀ = 2311`). Strictly opt-in (`LR_Q0=auto\|<Q>` or `SolverOpts { tight_kill, tight_q0 }`); **zero change** to default `lr-solver` or `cert.rs` behavior. |
| **2. Breakthrough B3 — GPU Frontier Integer-Gap MRV-Star Refutation (`LR_GPU_INTGAP`)** | **NO-GO (`< 1.05×` gate) — cleanly reverted** | Warp-cooperative exact-integer `O3` + child `(E)` + MRV `D = 2` 2-Star refutation inside `cover_dfs_fast_impl` (`LogCDFS`) cuts GPU DFS nodes by **`1.37×–3.99×`** (`k=20 p=937`: `127.3M → 31.9M`, `-75.0%` nodes!) with **100% bit-exact `l1_hash` parity** across all prime & composite cases. However, unloaded paired Metal GPU wall-time lands at **`0.834×–1.018×`** (`k=18 p=661`: `1.015×`; `k=19 p=811`: `0.938×`; `k=20 p=887`: `0.992×–1.009×`; `k=20 p=937`: `1.018×`; `k=21 p=1049`: `0.834×`), failing the mandatory `≥ 1.05×` GO gate on `k = 19..21`. Per Phase B protocol, Metal kernel edits were cleanly reverted and not mirrored to CUDA. |

---

## 2. Deliverable 1: `Q₀` & Concrete-`Q` Wiring (`tools/solver/src/solver.rs`)

Added clean, self-contained tight-orbit closing APIs and opt-in pruning hooks in `tools/solver/src/solver.rs`:

- `default_tight_q0(n: usize) -> u32`:
  - `n = 17` (`k = 18`): `336` (Silver `Tight_17(336)`).
  - `n = 18` (`k = 19`): **`325`** (`18² + 1`, sharp, `CompositeTightQ0.hypTightH_18_ge325`).
  - `n = 19` (`k = 20`): **`1901`** (asymptotic sharp for std `[1..19]`).
  - `n = 20` (`k = 21`): **`2311`** (sharp, `CompositeTightQ0.hypTightH_20_of_d7_ge2311`, `3.09×` below `7141`).
  - General fallback: `n² + 1` for prime `n + 1`, `n(n + 1) + 1` for composite `n + 1`.
- `k20_concrete_q0(q: u32) -> u32` & `k20_concrete_q_non_dyadic(p: u32) -> Option<u32>`:
  - Exact mirror of `#230` (`lr_tree_pure.rs` / `lr_hybrid.rs`): all primes `q ≥ 337` close at `L = 1` (`Q = q`); the 59 floor/transition primes `q ∈ [23, 331]` use the verified pure-dyadic `2^e · q` thresholds (`23→736, 29→464, 31→248, 41→656, 43→688`, `v₂(L) ≤ 3` on `54/59` primes), plus divisibility-lifting closure on the 5 `ConcreteQCertsK20` `3 | L` moduli (`552, 696, 372, 492, 516`) for non-dyadic `lr-solver` step chains.
- `is_tight_orbit_closed_mod_q(n, p, q, q0_override)` & `is_u19_tight_closed_mod_q(q, q0_override)`:
  - Standard tight orbits close via `q ≥ default_tight_q0(n)` or (`n == 19`) `isTightLift_of_dvd` (`Q₁ | q`).
  - `k = 20` `u19Base` stays independently gated at `743 | q || q ≥ 2081`.
- Opt-in activation: `TIGHT_Q0: AtomicUsize` (default `0`), `LR_Q0=auto|1|<Q>`, and `SolverOpts { tight_kill, tight_q0 }`. Hooks fire across `check_level1_empty_steps`, `lift_step_search` (at `q = p`), `coord_rec`, `dom_dfs_prime_lift`, `run_sat_final_lift`, and `run_sat_joint_lift`. `generate_cert` hardcodes `tight_kill: Some(false), tight_q0: None`, leaving `cert.rs` behavior 100% unchanged.
- Unit test `solver::tests::test_tight_q0_and_k20_concrete_q_tables` verifies all thresholds, divisibility-lifting rules, `u19Base` gating, and exact `l1_hash` invariance + tight-orbit elimination on `k = 12 p = 163 [2]`.

---

## 3. Phase A: Metal GPU B3 Prototype Design & Optimization Trajectory

Inside `cover_dfs_fast_impl<NW, MAX_H, SGS_PER_TG, LOGC>` (`tools/solver/metal/cover_dfs.metal`, compiled cleanly behind `LR_GPU_INTGAP` macros with zero SMEM growth and zero register/occupancy impact when `LR_GPU_INTGAP=0`), we prototyped warp-cooperative exact-integer MRV-star refutation directly inside the `use_b1_delta` loop where `sg.g[]` already holds the exact residual gains `g(x; U \ A_{sv})`:

1. **v1 (Baseline Prototype):** Full register `O3(sv)` + child `(E)`-fixing (`c_alive_na < c_rem` prune) + full `NW²` `refresh_min_deg_alive` (`min_deg_2 == 0` prune) + `D = 2` MRV 2-Star refutation (`m2` candidates sorted descending by `g'(sv2)` with `c_sib_slack -= drop2` early kill and inverse `sparse_add_coverers_soa<false>` restore).
   - Ablations on `k = 18 p = 661` (`nw12`, `sd=4 50000/1000000`):
     - `M2` (`O3` + `(E)` + `deg0` only, no `D = 2`): `-27.9%` nodes (`39.48M → 28.48M`), **`0.92×`** GPU time (`3,190 ms → 3,473 ms`).
     - `M3` (forced-unit `D = 2`, `min_deg_2 == 1`): `-37.2%` nodes (`39.48M → 24.79M`).
     - `M1` (full `D = 2`, `g = 64, d = 16`): **`2.87×` node cut** (`39.48M → 13.76M`), **`0.94×`** GPU time (`3,190 ms → 3,376 ms`, faster than `M2`!).
     - `M1` (`g = 32, d = 16`): **`1.97×` node cut** (`39.48M → 20.09M`), **`1.00×`** GPU time (`3,207 ms → 3,193 ms`).
2. **v2 (12×–20× Faster MRV + Zero Undo Scatter):**
   - Replaced `NW²` `refresh_min_deg_alive` with **`fast_mrv_high_weight_alive`**: each lane selects its highest-weight uncovered time `t ∈ c_uc` across `NW` byte loads, then all 32 lanes compute `deg(t; c_alive)` in **one single `NW`-word pass** (`12–20×` fewer window loads).
   - Replaced the inverse `sparse_add_coverers_soa<false>` undo scatter with a `NW`-register snapshot `g_child[NW]` (`12–20` plain SMEM stores, zero atomics; completely skipped on `m2 == 1` or survivor exit when `si > 0`).
   - Added **forward `si` ordering (`M5`)** so high-`drop_sv` siblings execute first, plus kill-shot ablations **`M6`** (`drop_sv > 0`) and **`M7`** (`drop_sv > sib_slack_local`), and pure forward-`si` control **`M8`**.
3. **v3 (Lean Boolean `D = 2` Evaluator `extract_top_rem_check_only`):**
   - Replaced `extract_top_rem_sparse` inside `D = 2` with a dedicated boolean `Top_{c_rem - 1}(g'', c_alive) >= c2_sum_w` kernel skipping `write_top_v`, `min_g`, `g_next`, raw tie-break loads, and last-iteration `used_k`/`need_refill`, with immediate `tot_g >= sum_w` early exit.

### Ablation Summary (Modes `M1..M8` on `k = 18 p = 661`, `nw12`, `sd=4 50000/1000000`)

| Mode | Description | GPU Nodes | Node Cut | Key Finding |
|---|---|---:|---:|---|
| `BASE (ig=0)` | Production `LogCDFS` (`use_b1_delta` `D = 1`) | `39.48M` | `1.00×` | Reference (`3,238 ms` unloaded) |
| `M8` | Forward `si` only (no B3) | `39.47M` | `1.00×` | Neutral time (`~1.00×`), `child0_inh` loss `< 0.5%` |
| `M7` | Kill-shot only (`drop_sv > sib_slack_local`) | `39.47M` | `1.00×` | Fires on **`< 0.03%`** of nodes (`0.92×` time) |
| `M6` | `drop_sv > 0` only (`g=64 d12`) | `37.28M` | `1.06×` | Only `-5.6%` nodes (`0.94×` time) |
| `M2` | Tier-1 only (`O3` + `(E)` + `deg0`) | `28.48M` | `1.39×` | Overhead exceeds `-28%` node cut (`0.92×` time) |
| `M3` | Tier-1 + forced-unit `D = 2` (`min_deg_2 == 1`) | `24.79M` | `1.59×` | Intermediate cut |
| `M5v3` | Forward `si` + 1-pass MRV + `g_child` + lean `D = 2` (`g=48 d8`) | **`16.46M`** | **`2.40×`** | Best speed/pruning point (**`1.015×`** unloaded) |
| `M1v1` | Full `D = 2` (`g=0 d24`, ungated) | **`13.15M`** | **`3.00×`** | Max pruning, slower wall time (`~0.87×`) |

---

## 4. Definitive Phase A Paired Metal A/B Measurements (Unloaded M5 Max)

Protocol: single-slot Metal GPU (`LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 LR_GPU=1 LR_GPU_DEBUG=1 LR_GPU_CPU_STEAL=0 LR_GPU_DBUF_PACE=0 --threads 4 --gpu-pct 99 --max-survivors 100000`, steps `2,2`), interleaved `A / B / A / B` on an idle GPU with warm Metal binary-archive cache. `B = M5v3` (`LR_GPU_INTGAP=5`, `r=6..9`, `d=8`, `g=32` or `g=48`).

| Instance (kernel) | Shard | A (`LR_GPU_INTGAP=0`) `gpu_ms` / rate | B (`LR_GPU_INTGAP=5`) `gpu_ms` / rate | **Speedup (A / B)** | GPU Nodes A → B (**Node Cut**) | Prunes A vs B |
|---|---|---:|---:|---:|---|---|
| **`k = 18 p = 661`** (`nw12`) | `sd=4 50000/1000000` | `3,241.5 / 3,233.6 ms` (mean `3,237.5 ms`) | `3,195.3 / 3,185.5 ms` (`g48`, mean `3,190.4 ms`) | **`1.015×`** | `39.48M → 16.46M` (**`2.40×`**) | `49.70M` vs `49.81M` |
| **`k = 19 p = 811`** (`nw14`) | `sd=5 1000/10000000` | `3,242.4 / 3,488.0 ms` (mean `3,365.2 ms`) | `3,587.2 ms` (`g32`) / `3,590.4 ms` (`g48`) | **`0.938×`** | `29.26M → 16.99M` (**`1.72×`**) | `39.06M` vs `39.37M` |
| **`k = 20 p = 887`** (`nw14`) | `sd=6 100000/10000000` | `5,633.3 / 5,610.6 ms` (mean `5,622.0 ms`) | `5,573.6 ms` (`g32`) / `5,668.2 ms` (`g48`) | **`0.992×–1.009×`** | `58.83M → 22.02M` (**`2.67×`**) | `76.04M` vs `76.72M` |
| **`k = 20 p = 937`** (`nw16`) | `sd=5 1000/10000000` | `14,367.0 / 15,492.6 ms` (mean `14,929.8 ms`) | `14,484.7 / 14,858.2 ms` (`g48`, mean `14,671.4 ms`) | **`1.018×`** | `127.3M → 31.88M` (**`3.99×`**) | `223.5M` vs `224.3M` |
| **`k = 21 p = 1049`** (`nw20`, warm) | `sd=5 10000/100000000`, `LR_GPU_REM=10`, `15s` | `2,155.5k / 11.848s` & `2,193.9k / 12.058s` (**`181.9k` items/GPU-s**) | `1,847.6k / 12.168s` & `1,846.5k / 12.173s` (**`151.8k` items/GPU-s**) | **`0.834×`** | `42.8 → 31.3` nodes/item (**`1.37×`**) | `49.5` vs `49.3` prunes/item |

*(Prototype bit-exact `l1_hash` parity was verified across all active modes `M1, M2, M4, M5, M6, M7, M8` with aggressive `MIN_REM=3, GAP=0, MAX_D2=32` on `k=12 p=163`, `k=12 p=191`, `k=14 p=139`, and composite `k=12 p=121` — 100% identical `l1_covers` and `l1_hash`.)*

---

## 5. Pruning-vs-Cost Root-Cause Analysis (Why B3 Is NO-GO on Frozen `sg.w`)

The data exposes an exact **per-child cost-floor conservation law** that explains why cutting `75%` of GPU DFS nodes yields only `1.018×` wall-time on `k = 20 p = 937` and regresses to `0.834×` on `k = 21 p = 1049`:

1. **`prunes` conservation proves child-by-child refutation, not parent kills:**
   On `k = 20 p = 937`, `M5v3` eliminates **`95.4M` DFS nodes (`127.3M → 31.88M`, `3.99×` cut)**, yet total `prunes` is **invariant** (`223.5M` vs `224.3M`), and on `k = 21 p = 1049` `prunes/item` is likewise invariant (`49.5` vs `49.3`). Directly confirming this, mode `M7` (`drop_sv > sib_slack_local` 1-shot parent kill) fired on `< 0.03%` of nodes (`39.48M → 39.47M`). Thus frozen-weight `D = 2` refutes each frontier child `sv` individually inside the parent's `si` loop rather than collapsing the parent subtree in one shot.
2. **1:1 cost parity with warm-started `LogCDFS` frontier-child evaluation:**
   - Baseline `LogCDFS` already evaluates a frontier child `sv` (`use_warm_first` + `child0_inh` + zero-traffic Hankel scatter) in `~2–3` adaptive subgradient rounds (`~117 ns/node` on `k=20 p=937 nw16`), adapting `sg.w[]` directly to `U \ A_{sv}`.
   - Inside `intgap_refute_child`, refuting that same child `sv` using the **parent's frozen `sg.w[]`** executes `O3(sv)` + child `(E)` + 1-pass MRV + `C(t2)` gather/sort + `1..8` `D = 2` iterations (each doing a `sparse_add_coverers_soa<true>` + `extract_top_rem_check_only` + `g_child` restore). On `k = 20 p = 937`, saving `95.4M` children frees `~11.1 s`, while the `D = 2` checks killing them consume `~10.9 s` (`1.018×` net).
3. **Wider LP deficit at `k = 21` degrades frozen-weight `D = 2`:**
   On `k = 21 p = 1049` (`nw20`), `sg.w[]` at `rem = 8..9` leaves a wider dual gap (`0.10–0.27`, matching `RESULTS_second_order_direct.md` §1.2), so `D = 2` cuts only `1.37×` nodes/item while paying `nw20` (`|L| = 49`) scatter overhead on surviving probes (`0.834×`).
4. **What would be required for a future B3 GO:**
   Breaking the 1:1 per-child conservation law requires either (a) a **parent-level** integer cut at `rem = r_f + 2` that kills the parent without enumerating children (which `RESULTS_second_order_direct.md` Table 4.2 showed needs a strictly interior `y > 0` log-barrier dual rather than `sg.w[]`), or (b) **B4** sibling-batched binary `mma` (`m16n8k256.b1.and.popc`) evaluating all `m` siblings in parallel in one tensor-core pass.

---

## 6. Final Verification & Parity Log

- **Owned files modified/created:** `tools/solver/src/solver.rs`, `ideas/RESULTS_w7_b3_gpu_intgap.md` (`cover_dfs.metal`, `metal_bridge.m` cleanly reverted to `4681ed6`; `metal_gpu.rs`, `cover_dfs.cu`, `cuda_bridge.cu`, `tools/fleet/fleet.db`, and all unowned/frozen files untouched).
- **`cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr-solver`:** **77 passed, 0 failed, 4 ignored, 0 warnings** (`203.41s`; includes `solver::tests::test_tight_q0_and_k20_concrete_q_tables`).
- **`RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`:** **0 errors, 0 warnings** (`0.18s`).
- **`clang++ -std=c++17 -fsyntax-only -Wall -Wextra`** on `cover_dfs.cu` (host + device `FAST_NW12` & `FAST_NW20`) and `cuda_bridge.cu` (`LR_CUDA_SIB_IN_SMEM=0` & `1`): **0 errors, 0 warnings**.
- **Bit-exact `l1_hash` parity (`Scalar Ref` `LR_GPU=0 LR_WGAIN=0` vs `GPU LogCDFS`):** **5 / 5 exact**:
  - `k = 12 p = 163`: `l1_covers = 54,232`, `l1_hash = 02c0f7e121258ab1dfe925c61095ef88` (Scalar Ref == GPU LogCDFS)
  - `k = 12 p = 191`: `l1_covers = 8,747`, `l1_hash = 00e24278191910a51d69effbdc9f0311` (Scalar Ref == GPU LogCDFS)
  - `k = 14 p = 139`: `l1_covers = 868,648`, `l1_hash = 9411589df7ef3351fd7cee2c3b79ae70` (Scalar Ref == GPU LogCDFS)
  - `k = 19 p = 373 sd=4 1000/1000000`: `l1_covers = 20,214`, `l1_hash = 486fc91026f7818e3e872ddd14b00b14` (CPU WG4 == GPU LogCDFS == Scalar Ref)
  - `k = 12 p = 121` (composite → legacy fast kernel): `l1_covers = 544,186`, `l1_hash = 9abf629ee1a95a27aee4f328dc5d6029` (Scalar Ref == GPU legacy)
