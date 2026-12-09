# Local Prime-Power Gate Compute & Obstruction Report (`k = 12..16`)

**Date:** 2026-12-09
**Host:** Apple M5 Max (18 CPU cores, 40-core Metal GPU, macOS arm64), strict `< 30 min` local compute budget (~23 min total wall including release build).
**Solver:** `tools/solver/target/release/lr-solver` built from commit `db127d4` (includes Wave 3 `24909e6`: `--inb-prod` / `LR_INB_PROD=1`, composite unit-group `LR_ORDERLY=5` + `LR_ORDERLY_LEAF=1`, `LR_SAT_JOINT=1` heuristic fix, `--timeout-ms` fix).

---

## 1. Newly Verified Proof Bundles (`proof_bundles/pp_gates/`)

Both bundles were generated with `tools/fleet/make_bundle.py run --pp-gate-bundle --inb-prod`, audited with `3/3` minimal scalar CPU reference replays (`--ref-cpu`, exact 128-bit `l1_hash` match), and independently verified via:
- `(cd <dir> && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)`
- `python3 tools/fleet/verify_bundle.py <dir> --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver`

| Bundle | `k` (`n`) | Modulus `q^e` | Lift Chain (`ell`) | Shards | Verdict | `l1_covers` | Additive 128-bit `total_l1_hash` | `--ref-cpu` Replays | Extra Factor (`+nats`) | Lean Theorem |
|---|---:|---|---|---:|---|---:|---|---|---:|---|
| [`proof_bundles/pp_gates/k14_169/`](../proof_bundles/pp_gates/k14_169/) | 14 (13) | `13^2 = 169` | `2,2,2,2,7` (`112`, `--inb-prod`, `O5`) | 32 | `EMPTY` (`NO GAP`) | `41,320,645` | `93378d4aa2d95be0d435dda400c941a8` | `3/3` MATCH (`7.79s`, `2.81s`, `3.67s`) | `×13` (`+2.564949`) | `LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper` |
| [`proof_bundles/pp_gates/k12_125/`](../proof_bundles/pp_gates/k12_125/) | 12 (11) | `5^3 = 125` | `2,2,3,5` (`60`, `5\|ell`, `--inb-prod`, `O5`) | 16 | `EMPTY` (`NO GAP`) | `446,980` | `a4a9f2d4a2c5fde79ddb0aa6ca9fde97` | `3/3` MATCH (`1.22s`, `0.11s`, `6.23s`) | `×25` (`+3.218875`) | `LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper` |

### Key Algorithmic Insights Behind Both Closures

1. **`k14_169` (`2`-prefix before `c = 7`):**
   - At `k = 14`, `{1, 2, ..., 13}` is a valid `v_13 = 1 < 2` tuple surviving every `ell` not divisible by `14` (e.g. `2,2`, `2,3`, `2,2,2`, `2,2,3`, `2,2,2,2`, `2,2,5`, `2,2,2,3`, `2,2,2,2,2`).
   - Using `steps = [2, 7]` (`ell = 14`) directly stalls (`> 90s`, only `5,031` L1 covers processed) because step `2` passes too many candidates into `c = 7`.
   - Switching to `steps = [2, 2, 2, 2, 7]` (`ell = 112`) lets bit-parallel `c = 2` lift pruning eliminate `2.39e9` lifts (`> 99.99%` of covers) before `c = 7` kills `{1..13}`, closing the full tree **`EMPTY` in `33.96s`** (single-process 16T+GPU) and `~85s` across 32 sharded runs + `14.3s` for 3 `--ref-cpu` replays.
   - Note: `steps = [2, 2, 2, 7]` (`ell = 56`) also closes `EMPTY` (`58.52s`) with identical `l1_covers` and `l1_hash`.

2. **`k12_125` (`q | ell` eliminates `v_q = 2` absorbed survivors on cube gates):**
   - Previous probes on `k = 12, p = 5^3 = 125` only tested `ell` coprime to `5` (`ell ∈ {7, 12, 14, 21, 24, 28, 36, 42}`), all of which admit `v_5 = 2 < 3` absorbed survivors (`w_0 = 25 * ell`).
   - Crucially, `LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper` (`LonelyRunner/Sieve/PrimePowerGate.lean:301`) only requires `0 < ell` and `0 < q` — it does **not** require `gcd(ell, q) = 1`.
   - Choosing `5 | ell` (`steps = [2, 2, 3, 5]`, `ell = 60`, divisible by both `k = 12` and `q = 5`) forces `v_5(25 * ell) >= 3`, rejecting the absorbed survivor under `--inb-prod` and closing **`k12_125` `EMPTY` in `5.44s`** (`l1_covers = 446,980`, `3/3` `--ref-cpu` MATCH).

---

## 2. Universal Constructive Obstruction for `q^2` Gates at Coprime `ell`

We proved and verified (both in Python and empirically with `lr-solver --inb-prod`) a universal obstruction theorem for square prime-power gates `p = q^2`:

> **Theorem (`q^2` Coprime-`ell` Absorbed-Survivor Obstruction):**
> Whenever `q + 2 <= k <= 2q - 1` (equivalently `n = k - 1 >= q + 1` and `1/(2q) < 1/k`) and `gcd(ell, q) = 1`, the `n`-tuple
> ```text
> w = (q*ell, 1, q*ell + 1, 2*q*ell + 1, ..., (q-1)*q*ell + 1, [repeats of 1])
> ```
> satisfies `inBProd ell (q^2) w` (`v_q(w_0) = 1`, `v_q(w_j) = 0` for `j >= 1`, so `∑ v_q(w_i) = 1 < 2`) and has **no witness** `t = a / (ell * q^2)`:
> - If `q | a`, then `w_0 * t = (q * ell) * a / (ell * q^2) = a / q ∈ ℤ` (distance `0 < 1/k`).
> - If `q ∤ a`, then `w_j * t = j*a/q + a/(ell*q^2)` as `j` ranges over `0..q-1` covers all `q`-th grid points shifted by `a/(ell*q^2)`, so `min_j ‖w_j * t‖ <= 1/(2q) < 1/k`.

### Exact Consequences Across `k = 12..21`

| Gate `q^2` | Unobstructed `k` (`k <= q + 1`) | Obstructed `k` at all coprime `ell` (`q + 2 <= k <= 2q - 1`) | Notes |
|---|---|---|---|
| `11^2 = 121` | `k = 12` (**VERIFIED** `k12_121/`) | **`k = 13..21`** | Probed `k=14,15,16` across 16 chains (`ell=15..336`); `q \| ell` (`c=11`) hits `11^{12}` lift blowup (`2.5e10` lifts in 10s). |
| `13^2 = 169` | `k = 13, 14` (**VERIFIED** `k13_169/`, `k14_169/`) | **`k = 15..21`** | Probed `k=15 [2,2,3,5]` (`3.3s` survivor) and `k=16 [2,2,2,2]` (`2.5s` survivor). |
| `17^2 = 289` | `k = 17, 18` (fleet-tractable) | **`k = 19..21`** | `k = 17` is **not** obstructed (`17 < 19`). |
| `19^2 = 361` | `k = 19, 20` | **`k = 21`** | Verified in Python for `k = 21, ell = 21`. |

**Fleet impact:** Immediately notified `@cafe-k17-runner` (#114), who removed `k17_pp_121` and `k17_pp_169` from `fleet.db` before any shards ran and compensated with `p = 661` (`+6.4938` nats, margin `+1.6080`).

---

## 3. Knuth Node Estimates & Probe Matrix (`LR_ORDERLY=5, LR_ORDERLY_LEAF=1`)

| Target `k, p` | Knuth Nodes (`O5`, 20k probes) | Est. `l1_covers` | Probe Result (`--inb-prod`) | Verdict / Recommendation |
|---|---:|---:|---|---|
| `k=14, p=121` | `7.29e6` (`rel_se=0.039`) | `5.83e6` | `SURVIVOR` (`0.49s–3.40s` across `ell ∈ {105,112,168,240,280,336}`) | `v11=1_obstructed` (coprime `ell`); `c=11` lift intractable (`2.5e10` lifts/10s) |
| `k=14, p=125` | — | — | `SURVIVOR` (`0.43s` @ `[2,2,2,2,7]`, `0.56s` @ `[2,2,2,5]`) | `v5=2_surv` at coprime `ell`; `{1..13}` / `v5` survivor at `ell=40` |
| `k=14, p=169` | `1.74e8` | `4.13e7` | **`EMPTY` in `33.96s`** (`[2,2,2,2,7]`, `ell=112`) | **VERIFIED** (`proof_bundles/pp_gates/k14_169/`) |
| `k=15, p=121` | `5.17e7` (`rel_se=0.045`) | `2.73e8` | `SURVIVOR` (`0.65s–2.88s` across `ell ∈ {15,60,84,120,240}`) | `v11=1_obstructed` (all coprime `ell`) |
| `k=15, p=125` | — | — | `TIMEOUT` 15s @ `[2,2,2,3,5]` (`ell=120`, `5\|ell`, `3.46M` L1, 0 surv) | Potentially closable on fleet with `5 \| ell` |
| `k=15, p=169` | `3.17e8` (`rel_se=0.052`) | `3.68e7` | `SURVIVOR` (`3.29s` @ `[2,2,3,5]`) | `v13=1_obstructed` (all coprime `ell`) |
| `k=16, p=121` | `5.48e7` (`rel_se=0.049`) | `2.52e8` | `SURVIVOR` (`2.09s–2.82s` across `ell ∈ {16,32,48,80,112}`) | `v11=1_obstructed` (all coprime `ell`) |
| `k=16, p=125` | — | — | `TIMEOUT` 15s @ `[2,2,2,2,5]` (`ell=80`, `5\|ell`, `3.40M` L1, 0 surv) | Potentially closable on fleet with `5 \| ell` |
| `k=16, p=169` | `9.36e8` (`rel_se=0.067`) | `3.91e8` | `SURVIVOR` (`2.46s` @ `[2,2,2,2]`) | `v13=1_obstructed` (all coprime `ell`) |
| `k=16, p=343` | `1.48e11` (`rel_se=0.057`) | `8.61e8` | `~300×` larger than `k15_343` (`5.0e8` nodes) | `budget` (fleet-only) |
