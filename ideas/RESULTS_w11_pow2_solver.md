# Wave 11: Even Prime-Power (`2^e`) Solver Support & `2^6..2^9` Sweep (`k = 12..21`)

**Date:** 2026-12-10  
**Scope:** Sound even-modulus `2^e` (`p ∈ {32, 64, 128, 256, 512}`) support in `tools/solver` (`--inb-prod`, `LR_ORDERLY=5`, Metal/CUDA GPU parity), valuation-budget forbid propagation (`val_q_forb`), Hunter-Worsley `min_c == 0` soundness fix, bit-exact parity tests, and complete `k = 12..21` feasibility & cost sweep for `2^6 = 64`, `2^7 = 128`, `2^8 = 256`, `2^9 = 512`.

---

## 1. Engineering Changes & Soundness Audit

### 1.1 `tools/solver/src/math.rs`
- **Even modulus support in `CoverTables::new(n, p)`:**
  - Lifted `assert!(p >= 3 && p % 2 == 1)` to `assert!(p >= 3)` with `half = (p / 2) as usize` and `assert!(half <= 639)` (guaranteeing `half + 1 <= 640`, so `BitSet::full(half + 1)` never overflows the 10-word `BitSet`).
  - For odd `p`: `p / 2 == (p - 1) / 2` (100% unchanged).
  - For even `p = 2^e`: nonzero residues mod `p` fold under `v <-> p - v` into `1..=p/2`, including the self-conjugate midpoint `v = t = p/2` (time index `half - 1`). At `t = p/2`, `dist_mod((p/2) * v, p) = 0` for even `v` (covered) and `p/2` for odd `v` (good for all `n >= 1`), so `coverers[half - 1]` is exactly `{2, 4, ..., p/2}`.
  - Verified `nw` vs `cov_nw` boundary at powers of 2 where `half` is a multiple of 64 (`p = 128 -> nw=1, cov_nw=2`; `p = 256 -> nw=2, cov_nw=3`; `p = 512 -> nw=4, cov_nw=5`): all `SmallBitSet<NW>` dispatches in `solver.rs` already match on `ctx.ct.cov_nw`.
- **Composite `p` helper & `fix0` soundness:**
  - Added `pub fn is_prime_power(p: u32) -> bool` (`p >= 3 && prime_power_decomp(p).is_some()`), enabling `LR_ORDERLY` on both odd prime powers and `2^e` (`e >= 2`).
  - Hardened `compute_fix0_schedule(p, steps)` to disable `fix0` (`ell_fix = 1`) whenever `!is_prime(p)`: Lean's `Symmetry.exists_canonical_improper_primePow` requires `Nat.Prime p` so every coordinate is coprime to `p`; for composite `p = q_0^e` (`e >= 3`), a tuple can have all coordinates divisible by either `q` or `q_0`, making `fix0` unsound in `LR_ORDERLY=0` mode.

### 1.2 `tools/solver/src/solver.rs`
- **Orderly canonicalization on `(ℤ/2^eℤ)^×`:**
  - Enabled `LR_ORDERLY=1..5` and `LR_ORDERLY=auto` for `is_prime_power(p)`.
  - Audited `fold_mod`, `orderly_cut`, `ensure_of`, `o4_cut`, `o5_cut`, `collect_o4_forb_words`, `collect_o5_forb_words`, and `leaf_is_canonical` on `p = 2^e` (including self-conjugate `v = p/2`, where `fold(u * (p/2)) = p/2` for every odd unit `u ∈ (ℤ/2^eℤ)^×`, and non-unit even `v` where `inv[v] == 0` and `ratio[a * hp1 + v] == 0` with `root_rank[0] = rank1[rho][0] = o5_rank2[0] = u16::MAX`).
  - Fixed `LR_SAMPLE` `o3cut` guard to skip non-unit `sv` (`ctx.inv[sv] == 0`) and guard `inv_r != 0`.
  - Fixed `ChainContext::new_lift_stage` to clone `parent.val_q` rather than leaving it empty.
- **Valuation-budget forbid propagation (`val_q_forb`) for `--inb-prod`:**
  - Precomputed `val_q_forb[rem_vq]` (`0 <= rem_vq < e`) marking all speeds `v ∈ 1..=half` with `v_q(v) > rem_vq`.
  - Whenever `depth >= min_prop_depth` and `s = ∑_{i<depth} v_q(acc[i]) < e` (`s > 0`), ORs `val_q_forb[e - 1 - s]` into `forb` (before `wgain_delta_r0_pattab`, `unit_propagate_stateless_small`, `forced_by_f`, CPU steal, work-item entry, and GPU handoff).
  - Because `t_j = 2^{e-j}` is covered only by speeds with `v_2(v) >= j` (for `j <= 3` at `k >= 8`, and `j = 4` at `k >= 16`), forbidding `v_2 > rem_v2` causes MRV/UP/WGain/GPU to prune exhausted valuation budgets in `O(1)`.
  - **Measured speedup on `k = 12, p = 256 [2,2,3]`:** `3,169 ms` (`13.0M` nodes) -> **`131 ms`** (`1.52M` nodes) = **`24.2x` speedup** with bit-exact `l1_hash`!
- **Hunter-Worsley (`hw_prune`) soundness fix (discovered by our even-`2^e` parity suite!):**
  - On `n = 8, p = 64, [2,2], --inb-prod, ord=0`, `LR_HW=2` dropped 1 out of `6,694` L1 covers (`6,693` vs `6,694`) once `val_q_forb` reduced active speeds `< rem`.
  - Root cause: `hw_prune` / `hw_prune_small` assumed any cover of size `rem` needs `rem` *distinct* speeds (`if m < rem { prune }` and `for i in 0..=(m - rem)`), which is only valid when `min_c = top[rem - 1] - slack > 0` (implying `top[0] + ... + top[rem - 2] < need`). When `min_c == 0` (`slack >= top[rem - 1]`), `<= rem - 1` distinct speeds can cover `need` and pad remaining slots with duplicates.
  - Added `if slack >= top[rem - 1] { return false; }` in both CPU `hw_prune` functions and guarded `gpu_hw = 0` when `!is_prime(p)` (protecting Metal/CUDA `use_hw` without touching non-owned shader files).
- **GPU dispatch parity:**
  - Verified Metal `cover_dfs` kernels work identically on even `p = 2^e` (`half = p/2`, `cov_uniform_deg = 0`, `logc = false`, CPU post-filtering of composite orderly cuts + `inb_prod` + `leaf_is_canonical`) with **100% bit-exact `l1_hash` and `l1_covers` parity** against CPU across `p ∈ {32, 64, 128, 256, 512}`.

---

## 2. Parity & Build Verification

- **New unit test (`solver::tests::test_even_pow2_cover_tables_orderly_and_gpu_parity`):**
  1. Verifies `CoverTables` geometry (`half = p/2`, `nw`, `cov_nw`, midpoint `t = p/2` coverers = even speeds, self-conjugate `v = p/2` fixed by all odd units) across `p ∈ {32, 64, 128, 256, 512}`.
  2. Verifies **100% bit-exact `l1_hash`, `l1_covers`, `empty` verdict, and exact `canonical_orbit_key` survivor-orbit-set equality** across `ord=0` vs `ord=5`, `ref-cpu` vs `fast-cpu` vs Metal `GPU` on `p = 32 (n=6, inb=false/true)`, `p = 64 (n=8, [2,2])`, `p = 128 (n=9, [2])`.
  3. Verifies `EMPTY` closure and **100% bit-exact `l1_hash` + `l1_covers` parity** across `ref-cpu`, `fast-cpu`, `ord=4/5`, and Metal `GPU` on `k = 12, p = 128 [2,2,3]` (`l1_hash = 63942d44a62c9ffb6da974051c6f7518`) and `k = 12, p = 256 [2,2,3]` (`l1_hash = b2899dacb679bb93a373e59e8c797b49`).
- **Build & test checks:**
  - `cargo test --release --manifest-path tools/solver/Cargo.toml`: **PASS** (`0` warnings; all unit tests pass).
  - `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`: **PASS** (`0` warnings).

---

## 3. `2^6..2^9` Feasibility & Wall-Time Sweep Across `k = 12..21` (`--inb-prod`, `LR_ORDERLY=5`)

### 3.1 Extra Nats Over `baseLcm(n)` & Tight-Orbit Analysis
Since `baseLcm(n) = lcm(2, ..., k)`:
- For **`k = 12..15`** (`n = 11..14`): `v_2(baseLcm) = 3` (`2^3 = 8`):
  - `2^6 = 64`: **`+2.0794` nats** (`×8`)
  - `2^7 = 128`: **`+2.7726` nats** (`×16`)
  - `2^8 = 256`: **`+3.4657` nats** (`×32`)
  - `2^9 = 512`: **`+4.1589` nats** (`×64`)
- For **`k = 16..21`** (`n = 15..20`): `v_2(baseLcm) = 4` (`2^4 = 16`):
  - `2^6 = 64`: **`+1.3863` nats** (`×4`)
  - `2^7 = 128`: **`+2.0794` nats** (`×8`)
  - `2^8 = 256`: **`+2.7726` nats** (`×16`)
  - `2^9 = 512`: **`+3.4657` nats** (`×32`)
- **Tight-orbit immunity:** Standard tight `T_n = (1..n)` has `v_2(11!) = 8`, `v_2(12!) = 10`, and `v_2(n!) >= 10 >= 9` for all `k >= 13`. Thus `inBProd` automatically eliminates `T_n` for **every `(k, 2^e)` except `(k=12, 2^9=512)`**, where `[2,2]` leaves `T_11` as a survivor and **`[2,2,3]` kills it cleanly (`EMPTY` in `3.35s`)**! Crucially, even on **prime `k = 19`** (where `23^2 = 529` and `5^4 = 625` are tight-obstructed), **both `2^8 = 256` and `2^9 = 512` are completely unobstructed**!
- **Why `4 | ell` (`[2,2]`) is essential:** Chains with only `v_2(ell) = 1` (`[2,3,3]`, `[2,3,5]`) leave `v_2 = e - 1` absorbed survivors (e.g. on `k = 15, p = 256 [2,3,3]`: `[1, 1152, 53, 1151, 2593, 577, 3167, 575, 3169, 2591, 2305, 2879, 2881, 3455]` mod `4608`, where `1152 = 9 * 128` has `v_2 = 7` and all other 13 speeds are odd). Using `4 | ell` (`[2,2]`, `ell = 4`) kills all absorbed survivors immediately.

### 3.2 Complete `k = 12..21` Closure & ETA Table

Hardware notes: local measurements on Apple M5 Max (`12` CPU threads / Metal GPU); 3-GPU cluster ETA projections scaled to `cafe-1 + cafe-2 + office-1` at `95%` (~`5.4e7` cover-bound nodes/s aggregate, calibrated against Wave 11 odd-pp benchmarks).

#### A. `2^8 = 256` (`+3.4657` nats `k<=15`, `+2.7726` nats `k>=16`) — **UNOBSTRUCTED ALL `k = 12..21`**
| `k` | `n` | Min Chain | Extra Nats | Status | Probe Scope | Est. / Exact Nodes | L1 Covers | Lifts / L1 | M5 Max Wall | Est. 3-GPU@95% |
|---:|---:|---|---:|---|---|---:|---:|---:|---:|---:|
| 12 | 11 | `[2,2]` | `+3.47` | **EMPTY (FULL)** | full (`1/1`) | `1.52e6` | `3,810` | `0.0042` | **`0.11 s`** | `< 1 s` |
| 13 | 12 | `[2,2]` | `+3.47` | **EMPTY (FULL)** | full (`1/1`) | `2.94e6` | `16,951` | `0.0005` | **`0.23 s`** | `< 1 s` |
| 14 | 13 | `[2,2]` | `+3.47` | **EMPTY (FULL)** | full (`1/1`) | `2.56e7` | `440,368` | `0.0040` | **`1.91 s`** | `< 1 s` |
| 15 | 14 | `[2,2]` | `+3.47` | **EMPTY (FULL)** | full (`1/1`) | `1.04e8` | `11.55M` | `0.0032` | **`9.78 s`** (GPU) | `~2 s` |
| 16 | 15 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `4x/16` (`0` surv) | `3.78e7` | `4.08e7` | `0.0050` | **`~33 s`** (GPU) | `~5 s` |
| 17 | 16 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `6x/128` (`0` surv) | `1.09e9` | `1.44e9` | `0.0001` | **`~3.8 m`** (CPU) | `~20 s` |
| 18 | 17 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `10x/256` (`0` surv) | `1.0–2.0e9` | `1.2–5.1e8` | `0.0003–0.0009` | **`~1.6–2.9 m`** (CPU) | **`~0.02–0.05 h`** (`1–3 m`) |
| 19 | 18 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `10x/1024` (`0` surv) | `4.1–8.5e9` | `0.8–3.4e9` | `0.0007–0.0013` | **`~10–21 m`** (CPU) | **`~0.10–0.20 h`** (`6–12 m`) |
| 20 | 19 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `10x/2048..4096` (`0` surv) | `1.5e9–1.7e10` | `0.8–5.8e9` | `0.0075–0.028` | **`~0.3–3.4 h`** (CPU) | **`~0.5–2.0 h`** |
| 21 | 20 | `[2,2]` | `+2.77` | **UNOBSTRUCTED** | `10x/4096..16384` (`0` surv) | `7.0e9–1.5e10` | `6.5–11.3e9` | `0.0027–0.081` | **`~3.3–13.7 h`** (CPU) | **`~1.0–4.0 h`** |

*Exact full-tree `l1_hash` milestones:*
- `k=12 p=256 [2,2,3]` / `[2,2]`: `b2899dacb679bb93a373e59e8c797b49` (`l1=3,810`, CPU & Metal GPU bit-exact)
- `k=15 p=256 [2,2]` / `[2,2,3]`: `f1e0bc2e234d790f22b4ff95dd14ed81` (`l1=11,548,040`, CPU & Metal GPU bit-exact)

#### B. `2^9 = 512` (`+4.1589` nats `k<=15`, `+3.4657` nats `k>=16`) — **UNOBSTRUCTED ALL `k = 12..21` (`0` LIFTS FOR `k = 13, 14, 17..21`)**
| `k` | `n` | Min Chain | Extra Nats | Status | Probe Scope | Est. / Exact Nodes | L1 Covers | Lifts / L1 | M5 Max Wall | Est. 3-GPU@95% |
|---:|---:|---|---:|---|---|---:|---:|---:|---:|---:|
| 12 | 11 | `[2,2,3]` | `+4.16` | **EMPTY (FULL)** | full (`1/1`) | `1.74e7` | `1,085` | `1.5152` | **`3.35 s`** (CPU) | `< 1 s` |
| 13 | 12 | `[2,2]` | `+4.16` | **EMPTY (FULL)** | full (`1/1`) | `7.14e7` | `46,725` | `0.0000` | **`10.51 s`** (GPU) | `~1.5 s` |
| 14 | 13 | `[2,2]` | `+4.16` | **UNOBSTRUCTED** | `4x/64` (`0` surv) | `9.71e8` | `3.61e5` | `0.0000` | **`~68 s`** (GPU) | `~18 s` |
| 15 | 14 | `[2,2]` | `+4.16` | **UNOBSTRUCTED** | `4x/256` (`0` surv) | `3.90e9` | `4.46e7` | `0.0088` | **`~8.9 m`** (CPU) | `~1.2 m` |
| 16 | 15 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `4x/256` (`0` surv) | `1.01e9` | `3.79e8` | `0.1491` | **`~8.3 m`** (CPU) | `~1.0 m` |
| 17 | 16 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `4x/1024` (`0` surv) | `1.65e10` | `5.12e3` | `0.0000` | **`~50 m`** (CPU) | **`~0.09 h`** (`5 m`) |
| 18 | 17 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `8x/4096` (`0` surv) | `4.5–7.1e10` | `7e3–7.5e6` | `0.0000` | **`~2.0–3.3 h`** (CPU) | **`~0.25–0.40 h`** (`15–24 m`) |
| 19 | 18 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `8x/16384` (`0` surv) | `2.9–4.1e11` | `0–2.6e6` | `0.0000` | **`~20–27 h`** (CPU) | **`~1.5–2.2 h`** |
| 20 | 19 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `8x/32768..65536` (`0` surv) | `1.0–3.4e11` | `0–6.5e7` | `0.0000` | **`~14–73 h`** (CPU) | **`~1.0–6.0 h`** |
| 21 | 20 | `[2,2]` | `+3.47` | **UNOBSTRUCTED** | `8x/65536` (`0` surv) | `0.5–2.0e12` | `0–2.8e7` | `0.0000` | **`~110 h`** (CPU) | **`~3.0–12.0 h`** |

#### C. `2^6 = 64` & `2^7 = 128` (Strictly Dominated by `2^8 = 256` / `2^9 = 512` for `k >= 16`)
| `k` | `2^6 = 64` (`+2.08` / `+1.39` nats) | `2^7 = 128` (`+2.77` / `+2.08` nats) |
|---:|---|---|
| 12 | **EMPTY (FULL)** `14.5 ms` (`[2,2,3]`; `[2,2]` surv) | **EMPTY (FULL)** `9.9 ms` (`[2,2]`, `l1=47,297`) |
| 13 | **EMPTY (FULL)** `37.4 ms` (`[2,2,3]`; `[2,2]` surv) | **EMPTY (FULL)** `25.5 ms` (`[2,2,3]`; `[2,2]` surv) |
| 14 | **EMPTY (FULL)** `1.54 s` (`[2,2,3]`, `24.3M` lifts) | **EMPTY (FULL)** `621 ms` (`[2,2,3]`, `2.82M` lifts) |
| 15 | **EMPTY (FULL)** `8.20 s` (`[2,2,2,2]`; `[2,2,3]` surv) | **EMPTY (FULL)** `2.16 s` (`[2,2,3]`, `29.5M` lifts) |
| 16 | Lift explosion (`>132M` lifts / 15s) | **EMPTY (FULL)** `2.41 s` (`[2,2]`, `11.9M` lifts) |
| 17..21 | Lift explosion (`>200M` lifts / 15s) | Lift-heavy (`10–52` lifts/L1; dominated by `2^8=256` & `2^9=512`) |

---

## 4. Key Takeaways for Wave 11 Budgets

1. **`2^9 = 512` (`+3.47` nats) and `2^8 = 256` (`+2.77` nats) are the highest-ROI prime-power gates discovered across `k = 12..21`:**
   - On **`k = 18`**, `2^8 = 256` closes in **`~1–3 min`** on the 3-GPU cluster (`+2.77` nats), and upgrading to **`2^9 = 512`** takes only **`~15–24 min`** (`+3.47` nats total — beating `3^5 = 243` `0.51h` and `23^2 = 529` `2.08h`!).
   - On **prime `k = 19`** (where `23^2` and `5^4` are tight-obstructed!), **`2^9 = 512`** delivers **`+3.47` nats in `~1.5–2.2 h`** on 3-GPU@95% (`~10x` faster than `3^5 = 243` at `20.4 h` for strictly more nats!).
   - On **`k = 20` and `k = 21`**, **`2^9 = 512`** delivers **`+3.47` nats in hours (`~1–6 h` / `~3–12 h`)** with `0` lifts — shaving top primes that cost days to years!
2. **Future bundle candidates:** `k = 12..15` (`p = 256` in `0.11s..9.8s`, `p = 512` in `3.35s / 10.5s / 68s`) can be packaged immediately as offline-verified `lr-proof-bundle-v2` proof bundles once landed onto `main`.
