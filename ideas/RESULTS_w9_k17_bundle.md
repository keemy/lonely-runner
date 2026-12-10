# Wave 9 Report: `k = 17` (`n = 16`) Proof Bundles, Independent Audits & `LonelyRunner/SeventeenRunnersW.lean`

**Date:** 2026-12-10  
**Base Commit:** `7f3e893`  
**Strictly Owned Files:**
- [`proof_bundles/k17/`](../proof_bundles/k17/) (`lr-proof-bundle-v2`, `k17_w_track_g`, `NO GAP`)
- [`proof_bundles/pp_gates/k17_289/`](../proof_bundles/pp_gates/k17_289/) (`lr-proof-bundle-v2`, `pp_gate_k17_289`, `NO GAP`)
- [`proof_bundles/pp_gates/README.md`](../proof_bundles/pp_gates/README.md) (updated with `k17_289/`)
- [`LonelyRunner/SeventeenRunnersW.lean`](../LonelyRunner/SeventeenRunnersW.lean) (Lean `v4.37.0-rc1`)
- [`ideas/RESULTS_w9_k17_bundle.md`](RESULTS_w9_k17_bundle.md)

*(Zero frozen files touched; live `tools/fleet/fleet.db` accessed strictly read-only and never staged/committed; zero personal usernames anywhere.)*

---

## 1. Executive Summary

Both fleet runs for `k = 17` (`n = 16`) — **`k17_g_v2`** (`71/71` primes `[31, 211..643, 659, 661]`, `3,537/3,537` shards, `0` failures, `0` non-tight survivors) and **`k17_pp_289`** (`17^2 = 289`, `32/32` shards, `EMPTY`, `78.12s` fleet wall) — have been independently audited, packaged into tamper-evident `lr-proof-bundle-v2` proof bundles, offline- and live-replay verified, and wired into pure-kernel Lean 4 (`LonelyRunner/SeventeenRunnersW.lean`).

- **Effective base modulus:** `baseLcm 16 = 12,252,240` boosted by `PrimePowerGate 289` (`17^2 = 289`, `×17`, `+2.833213` nats) to `D_0 = lcm(12252240, 289) = 208,288,080 = 2^4 · 3^2 · 5 · 7 · 11 · 13 · 17^2`.
- **90-digit logarithmic threshold (`NO GAP`):**
  $$\ln\left(208{,}288{,}080 \cdot \prod_{p \in Q_{71}} p\right) = 442.1549136899\ldots \ge B_{\text{target}} = 441.1670 \quad (\text{margin } +0.987914\text{ nats}).$$
- **Critical `p = 31` Closure Upgrade (Mathematical Soundness Catch):**
  In `fleet.db`, `k17_g_v2` ran `p = 31` at `chain = "1"` (`ell = 1`, `Q = 31`), which only proves `I_ext(16, 1, 31) ⊆ inTightOrbit 17 31` (`Q = 31 < 257 = 16^2 + 1` and `linPatterns 31 17 = false`, and `half = 15 < 16` fails `in_tight_orbit_mod_p`). During bundle assembly, `p = 31` was upgraded to the full **`lr_tree_pure 16 31 --q0 257`** Band-1 `DyadicHorn` + `PrimeLiftTree` closure at **`2^4 · 31 = 496 ≥ 257`** (`5,230` `2q` orbits, `6,842,471` nodes, `closed_wshift = 1`, `closed_tight = 1` at `[1..16] mod 496`, `survivors = 0`, `l1_hash = 3e856cd7d66c73dcf2c22813e2382b64`), independently verified bit-exact under minimal scalar CPU (`--threads 1 --no-wgain`, `6.48s`). All `71/71` primes in `proof_bundles/k17/` now close at `Q = 16 · p ≥ 496 ≥ 257 = Q_0`, where pure-kernel `CompositeTightQ0.hypTightH_prime_of_sq_lt` applies unconditionally.

---

## 2. Independent Audits & Bit-Exact `l1_hash` Verification

All production shards ran on the 3-GPU Windows CUDA cluster (`cafe-1`, `cafe-2`, `office-1`); all independent replays ran locally on Apple M5 Max (macOS `arm64`).

### 2.1 `k17_pp_289` (`17^2 = 289`, `chain = 2,2`, `--inb-prod`, `32/32` shards `EMPTY`)

Audited via `tools/fleet/audit.py --ref-cpu --replay-count 3 --seed 20261210` (minimal scalar CPU: `LR_GPU=0`, `LR_WGAIN=0`, `LR_HW=0`, `LR_CLIQUE=0`, `LR_BRANCH=0`, `LR_DUALINH=0`, `LR_IRRED=0`, `LR_NOGOOD=0`, `LR_DOM3=0`, `LR_SAT_JOINT=0`):

| Shard | Fleet Worker (`wall_s`) | `--ref-cpu` (`wall_s`) | Verdict | `l1_covers` | `l1_hash` (128-bit) | Result |
|---|---:|---:|---|---:|---|---|
| `15/32` | `cafe-1` (`1.87s`) | `247.18s` | `EMPTY` | `542,077` | bit-exact match | **MATCH** |
| `19/32` | `cafe-1` (`2.14s`) | `462.69s` | `EMPTY` | `402,607` | bit-exact match | **MATCH** |
| `30/32` | `cafe-1` (`2.11s`) | `249.42s` | `EMPTY` | `383,868` | bit-exact match | **MATCH** |

- **Totals:** `32/32` shards done, `17,758,160` L1 covers, `3,265,588` lifts, `78.12s` fleet wall, additive `total_l1_hash = 3a1dd35bdff092e069ab72ca6f2738be`, **`3/3` `--ref-cpu` MATCH**.

### 2.2 `k17_g_v2` (`71` primes `[31, 211..643, 659, 661]`, `3,537/3,537` shards, `TIGHT`)

At `n = 16` (`k = 17`), disabling all cover-tree pruning (`--ref-cpu`: `LR_WGAIN=0, LR_BRANCH=0, LR_DOM3=0`) expands `lr-solver` trees by `~100×` (`> 5m` even on `5.6s` GPU shards), whereas pure ARM64 CPU (`--replay-cpu`, `LR_GPU=0`, zero GPU code) runs at `~4×` RTX 5060 Ti wall time and independent macOS ARM64 Metal GPU runs at `~2.2×`. We verified **15 recorded independent replays** in `proof_bundles/k17/replays.json` (plus `8/8` survivor-collection replays and `3/3` live `verify_bundle.py --replay 3` replays):

| Prime `p` | Shard | Replay Mode | Fleet (`wall_s`) | Local (`wall_s`) | Verdict | `l1_covers` | `l1_hash` (128-bit) | Result |
|---:|---|---|---:|---:|---|---:|---|---|
| `31` | `0/1` | **`ref_cpu`** (`lr_tree_pure 1T --no-wgain`) | `0.71s` | `6.48s` | `TIGHT` | `5,230` | `3e856cd7d66c73dcf2c22813e2382b64` | **MATCH** |
| `269` | `2/4` | `replay_metal_gpu` (`audit.py`) | `9.09s` | `28.71s` | `EMPTY` | `13,519,240` | `fd6512d579dd7e06e97026de13f54670` | **MATCH** |
| `271` | `0/4` | `replay_metal_gpu` (`audit.py`) | `6.50s` | `20.60s` | `SURVIVOR` | `8,882,373` | `473fb2ed01a22ed23d1ef1a93dc6d39f` | **MATCH** |
| `271` | `3/4` | **`replay_cpu`** (`LR_GPU=0`, ARM64 CPU) | `5.61s` | `22.59s` | `EMPTY` | `6,487,765` | `7bddc883d1731fa025672502f21dd118` | **MATCH** |
| `353` | `1/16` | `replay_metal_gpu` (`audit.py`) | `14.71s` | `26.38s` | `EMPTY` | `215,741` | `baa1d6f94276f4f748fdb2d0a8ac3370` | **MATCH** |
| `353` | `7/16` | `replay_metal_gpu` (`audit.py`) | `11.56s` | `24.13s` | `EMPTY` | `193,535` | `256a0b0a248794faa4aa0fd76e7846af` | **MATCH** |
| `353` | `13/16` | `replay_metal_gpu` (`audit.py`) | `9.38s` | `19.08s` | `EMPTY` | `94,143` | `e61f3db5942c07847d7e4e030a6a7116` | **MATCH** |
| `353` | `14/16` | **`replay_cpu`** (`LR_GPU=0`, ARM64 CPU) | `8.96s` | `36.24s` | `EMPTY` | `95,333` | `9786ac83b5b327ea2f9edc1553b34305` | **MATCH** |
| `389` | `6/16` | `replay_metal_gpu` (`audit.py`) | `17.94s` | `37.58s` | `EMPTY` | `23,786` | `c95654d2267c0bb488dddd0e3e11c9b9` | **MATCH** |
| `389` | `12/16` | `replay_metal_gpu` (`audit.py`) | `16.29s` | `34.00s` | `EMPTY` | `17,306` | `1adbce9bb43d979145a9a55fcffa210b` | **MATCH** |
| `509` | `14/64` | `replay_metal_gpu` (`audit.py`) | `17.45s` | `42.04s` | `EMPTY` | `1` | `ff344f646744c06feab806bb37452897` | **MATCH** |
| `509` | `46/64` | `replay_metal_gpu` (`audit.py`) | `18.44s` | `46.89s` | `EMPTY` | `0` | `00000000000000000000000000000000` | **MATCH** |
| `509` | `52/64` | `replay_metal_gpu` (`audit.py`) | `17.78s` | `45.33s` | `EMPTY` | `0` | `00000000000000000000000000000000` | **MATCH** |
| `509` | `55/64` | **`replay_cpu`** (`LR_GPU=0`, ARM64 CPU) | `16.01s` | `67.15s` | `EMPTY` | `1` | `2afb04461088a875393c4a627d9378f5` | **MATCH** |
| `659` | `238/256` | `replay_metal_gpu` (top band `p ≥ 600`) | `33.78s` | `57.88s` | `EMPTY` | `0` | `00000000000000000000000000000000` | **MATCH** |

- **Survivor Collection (`survivors.jsonl`):** Freshly dumped via `LR_DUMP_SURV` (with bit-exact `l1_covers` and `l1_hash` parity against `fleet.db`) for 8 representative primes spanning small/mid/large (`251, 269, 271, 283, 353, 373, 389, 509`), yielding **64 verified tight survivor tuples** (`8` per prime), all passing `verify_bundle.py`'s pure-Python `in_tight_orbit_mod_p(16, p, v)` check. All `70/70` `p ≥ 211` `SURVIVOR` shards in `shards.jsonl` additionally record `tight_only=true, non_tight=0, tight_lift_only=true, non_tight_lift=0` from `lr-solver`.

---

## 3. Proof Bundle Exports & Offline / Live Verification

| Bundle | `bundle_id` | Moduli | Shards | `ln D` vs `B_target` | `total_l1_covers` | Additive `total_l1_hash` | Offline `SHA256SUMS` + `verify_bundle.py` | Live `--replay` |
|---|---|---|---:|---|---:|---|---|---|
| [`proof_bundles/pp_gates/k17_289/`](../proof_bundles/pp_gates/k17_289/) | `pp_gate_k17_289` | `17^2 = 289` | `32` | `19.154433 ≥ 16.3212` (`+2.833233`) | `17,758,160` | `3a1dd35bdff092e069ab72ca6f2738be` | **PASS** (`NO GAP`, `9` Lean files) | `3/3` `--ref-cpu` (`audit.py`) + live `verify_bundle.py --replay 1 --ref-cpu` (`shard 10/32`, `l1=562,406`, `hash=45281fad1f49a855d3ef51362e9320e1`, `226.67s`) **PASS** |
| [`proof_bundles/k17/`](../proof_bundles/k17/) | `k17_w_track_g` | `71p [31..661]` + `pp_gates=[289]` | `3,537` | `442.154914 ≥ 441.1670` (`+0.987914`) | `20,112,280,216` | `5a193b7cdaa3efa8f6e0edbef6875fb3` | **PASS** (`NO GAP`, `130` Lean files, `64` surv, `15/15` replays) | live `verify_bundle.py --replay 3 --seed 4009` (`p=31` `tree-pure`, `p=353`, `p=593`) **3/3 MATCH PASS** |

---

## 4. Lean 4 End-to-End Wiring (`LonelyRunner/SeventeenRunnersW.lean`)

- **Build:** `lake build LonelyRunner.SeventeenRunnersW` — **PASS (`18554` jobs, `0` errors, `0` warnings)**.
- **Contents:**
  - **§1 Pure-Kernel `k = 17` Tight-Lift (`Q₀ = 257`) & `PrimePowerGate 289` Bridges:**
    `fact_prime_seventeen`, `hypTightH_16_ge257`, `hasLR_tightLift16_ge257` (from `CompositeTightQ0.hypTightH_prime_of_sq_lt`), `dvd_speedProd_seventeen_of_rustTightLift`, `dvd_speedProd_seventeen_of_rustTight`, `lcm_289_baseLcm_16` (`Nat.lcm 289 (baseLcm 16) = 208288080`), and `dvd_208288080_of_ce_and_pp289`.
  - **§2 Unconditional Multi-Rank `W`-Sliced Endpoints (`SeventeenWCerts`, matching `SixteenRunnersW.lean`):**
    `primesSixteenW_P` (`87` primes), `primesSixteenW_G` (`85` primes), `log_speedProd_lt_sixteen_multirank_W`, `posInt_sixteen_multirank_W_{P,G}_of_primeDivs`, `lonelyRunnerConjecture_seventeen_W_{P,G}_of_prev_and_primeDivs`, and `lonelyRunnerConjecture_seventeen_W_{P,G}_of_rustLog`.
  - **§3 Audited `71`-Prime `k17_g_v2` + `PrimePowerGate 289` Track `G` Endpoint (`StagedCellsW17`):**
    `primesSixteenW_G_v2` (`71` primes `[31, 211..643, 659, 661]`), `primesSixteenW_G_v2_prod_eq` (`decide +kernel`), `primesSixteenW_G_v2_primeCert_ok` (`checkPrimeCert 208288080 B_target_16_G_baseLcm ... 442 0 0 1 ... = true` via `decide +kernel`), `log_mul_prod_gt_sixteen_W_G_v2`, `posInt_sixteen_W_G_v2_of_pp289_and_primeDivs`, `lonelyRunnerConjecture_seventeen_W_G_v2_of_prev_pp289_and_primeDivs`, and `lonelyRunnerConjecture_seventeen_W_G_v2_of_rustLog`.
- **Axiom Audit (`#print axioms`):**
  - **All 13 core theorems** (`hypTightH_16_ge257`, `hasLR_tightLift16_ge257`, `lcm_289_baseLcm_16`, `dvd_208288080_of_ce_and_pp289`, `log_speedProd_lt_sixteen_multirank_W`, `posInt_sixteen_multirank_W_{P,G}_of_primeDivs`, `lonelyRunnerConjecture_seventeen_W_{P,G}_of_prev_and_primeDivs`, `primesSixteenW_G_v2_primeCert_ok`, `log_mul_prod_gt_sixteen_W_G_v2`, `posInt_sixteen_W_G_v2_of_pp289_and_primeDivs`, `lonelyRunnerConjecture_seventeen_W_G_v2_of_prev_pp289_and_primeDivs`): strictly **`[propext, Classical.choice, Quot.sound]`** (`0` `sorry`, `0` `native_decide`).
  - **All 3 Rust-log bridges** (`lonelyRunnerConjecture_seventeen_W_{G_v2,P,G}_of_rustLog`): strictly **`[propext, Classical.choice, LonelyRunner.rustEmptyLog_sound, LonelyRunner.rustTightLiftLog_sound, LonelyRunner.rustTightLog_sound, Quot.sound]`**.
