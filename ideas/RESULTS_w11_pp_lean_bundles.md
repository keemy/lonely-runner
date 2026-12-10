# Wave 11 Results: High Prime-Power Lean Glue & Verified `3^4`/`3^5` Proof Bundles (`w11-pp-lean-bundles`)

## Summary

Wave 11 worker `w11-pp-lean-bundles` delivered two synchronized milestones:

1. **Pure-Kernel Lean 4 Glue (`LonelyRunner/Sieve/PrimePowerGateHigh.lean`):**
   - Extends `LonelyRunner/Sieve/PrimePowerGate.lean` (imported read-only) with exact `lcm` and `Real.log` divisibility assembly theorems for all Wave 11 high prime-power gates: **`2^6=64`, `2^7=128`, `2^8=256`, `2^9=512`, `3^4=81`, `3^5=243`, `3^6=729`, `5^4=625`, and `23^2=529`**.
   - Provides composable individual add-on lemmas on top of any proven divisor `D ∣ speedProd v` (including incremental upgrades `5^3 → 5^4` and `23 → 23^2`), standalone `baseLcm n` theorems for `3^4 = 81` (`k = 12`) and `3^5 = 243` (`k = 12..21`), full combined suites `log_speedProd_k{12..21}_of_ppGates_high`, and Wave 11 high-power-only suites `log_speedProd_k{18..21}_of_ppGates_w11`.
   - Verified with `lake build LonelyRunner.Sieve.PrimePowerGateHigh` (**`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`**) and `#print axioms` strictly **`[propext, Classical.choice, Quot.sound]`**.

2. **Five New Offline-Verified & `--ref-cpu`-Audited `3^4`/`3^5` Proof Bundles (`lr-proof-bundle-v2`):**
   - Executed, audited (`3/3` bit-exact 128-bit `l1_hash` `--ref-cpu` MATCH per bundle, `15/15` total), and packaged into `proof_bundles/pp_gates/`:
     - **`k12_81`** (`3^4 = 81`, `chain = 2,2,3,3`, `+2.1972` nats, `8` shards, `1.38s`)
     - **`k12_243`** (`3^5 = 243`, `chain = 2,2,3`, `+3.2958` nats, `8` shards, `0.96s`)
     - **`k13_243`** (`3^5 = 243`, `chain = 2,3`, `+3.2958` nats, `16` shards, `6.25s`) — **zero tight obstruction** because `v_3(12!) = 5 >= 5`!
     - **`k14_243`** (`3^5 = 243`, `chain = 3,3`, `+3.2958` nats, `32` shards, `53.14s`)
     - **`k15_243`** (`3^5 = 243`, `chain = 3,3`, `+3.2958` nats, `64` shards, `427.91s`, `15,721,437` L1 covers)
   - **`k16_243`** (`k = 16, n = 15, p = 243`) probed on shard `0/64` across chains `2,3`, `3,3`, `2,2,3` (`>20-30s` per shard → `>30m` projected on single M5 Max, exceeding the 5-minute local budget) and classified as a **distributed fleet target**.

---

## 1. Pure-Kernel Lean Glue (`LonelyRunner/Sieve/PrimePowerGateHigh.lean`)

### Architecture & Theorem Catalog

- **Public `baseLcm n` evaluations (`n = 11..20`):** `highBaseLcm_11` .. `highBaseLcm_20` (reusing `ppBaseLcm_nineteen` and `ppBaseLcm_twenty`).
- **Generic composable chaining helpers:**
  - `gcd_pow_mul_left_of_coprime`: `Nat.Coprime q C → Nat.gcd (q ^ e) (C * B) = Nat.gcd (q ^ e) B`
  - `log_speedProd_add_primePow_mul`: lifts `D ∣ speedProd v` to `q^(e - e0) * D ∣ speedProd v` and `log D + (e - e0) * log q ≤ log (speedProd v)`
  - `log_speedProd_chain_primePow`: propagates any pre-existing lower bound `L ≤ log D`
  - `log_speedProd_of_foldl_pp_high`: public `foldl Nat.lcm` assembly wrapper
- **Individual high prime-power add-on lemmas:**
  - Powers of `2`: `log_speedProd_add_pp{64,128,256,512}_v2_3` (`k = 12..15`, `v_2(baseLcm) = 3`) and `log_speedProd_add_pp{64,128,256,512}_v2_4` (`k = 16..21`, `v_2(baseLcm) = 4`)
  - Powers of `3`: `log_speedProd_add_pp{81,243,729}_v3_2` (all `k = 12..21`, `v_3(baseLcm) = 2`)
  - Fourth power of `5`: `log_speedProd_add_pp625_v5_1` (`×125`, `+3 ln 5` over `v_5 = 1`) and `log_speedProd_add_pp625_over_pp125` (`×5`, `+ln 5` upgrading `5^3 = 125`)
  - Square of `23`: `log_speedProd_add_pp529_coprime` (`×529`, `+2 ln 23` over coprime `D`) and `log_speedProd_add_pp529_over_p23` (`×23`, `+ln 23` upgrading prime `23`)
- **Standalone `3^4` / `3^5` over `baseLcm n` theorems:** `log_speedProd_k12_of_pp81`, `log_speedProd_k{12..21}_of_pp243`.
- **Combined `k = 12..21` high suites (`log_speedProd_k{12..21}_of_ppGates_high` & `log_speedProd_k{18..21}_of_ppGates_w11`):**

| Theorem | `k` (`n`) | Prime-Power Suite | Exact Extra Factor `C` over `baseLcm n` | Exact `Real.log` Gain (`+nats`) |
|---|---:|---|---:|---:|
| `log_speedProd_k12_of_ppGates_high` | 12 (11) | `[128, 243, 125, 343, 121]` | `5,821,200` | `4 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11` (`+15.5770`) |
| `log_speedProd_k13_of_ppGates_high` | 13 (12) | `[256, 243, 125, 343, 121, 169]` | `151,351,200` | `5 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11 + ln 13` (`+18.8351`) |
| `log_speedProd_k14_of_ppGates_high` | 14 (13) | `[256, 243, 125, 343, 121, 169]` | `151,351,200` | `5 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11 + ln 13` (`+18.8351`) |
| `log_speedProd_k15_of_ppGates_high` | 15 (14) | `[256, 243, 125, 343, 121, 169]` | `151,351,200` | `5 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11 + ln 13` (`+18.8351`) |
| `log_speedProd_k16_of_ppGates_high` | 16 (15) | `[256, 243, 125, 343, 121, 169]` | `75,675,600` | `4 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11 + ln 13` (`+18.1420`) |
| `log_speedProd_k17_of_ppGates_high` | 17 (16) | `[256, 243, 125, 343, 121, 169, 289]` | `1,286,485,200` | `4 ln 2 + 3 ln 3 + 2 ln 5 + 2 ln 7 + ln 11 + ln 13 + ln 17` (`+20.9752`) |
| `log_speedProd_k18_of_ppGates_high` | 18 (17) | `[256, 243, 625, 343, 121, 169, 289, 529]` | `3,402,753,354,000` | `4 ln 2 + 3 ln 3 + 3 ln 5 + 2 ln 7 + ln 11 + ln 13 + ln 17 + 2 ln 23` (`+28.8556`) |
| `log_speedProd_k19_of_ppGates_high` | 19 (18) | `[512, 729, 625, 343, 121, 169, 289, 361, 529]` | `387,913,882,356,000` | `5 ln 2 + 4 ln 3 + 3 ln 5 + 2 ln 7 + ln 11..19 + 2 ln 23` (`+33.5918`) |
| `log_speedProd_k20_of_ppGates_high` | 20 (19) | `[512, 729, 625, 343, 121, 169, 289, 361, 529]` | `387,913,882,356,000` | `5 ln 2 + 4 ln 3 + 3 ln 5 + 2 ln 7 + ln 11..19 + 2 ln 23` (`+33.5918`) |
| `log_speedProd_k21_of_ppGates_high` | 21 (20) | `[512, 729, 625, 343, 121, 169, 289, 361, 529]` | `387,913,882,356,000` | `5 ln 2 + 4 ln 3 + 3 ln 5 + 2 ln 7 + ln 11..19 + 2 ln 23` (`+33.5918`) |
| `log_speedProd_k18_of_ppGates_w11` | 18 (17) | `[256, 243, 625, 529]` | `28,566,000` | `4 ln 2 + 3 ln 3 + 3 ln 5 + 2 ln 23` (`+17.1677`) |
| `log_speedProd_k{19..21}_of_ppGates_w11` | 19–21 | `[512, 729, 625, 529]` | `171,396,000` | `5 ln 2 + 4 ln 3 + 3 ln 5 + 2 ln 23` (`+18.9595`) |

### Lean Build & Axiom Verification

- `lake build LonelyRunner.Sieve.PrimePowerGateHigh`: **PASS** (`Build completed successfully (4024 jobs)`, `0` errors, `0` warnings).
- `#print axioms` on 22 representative theorems (`add_pp*`, `k12_of_pp81`, `k{12,15,16}_of_pp243`, `k{12,15,18,19,20,21}_of_ppGates_high`, `k{18,21}_of_ppGates_w11`): strictly `[propext, Classical.choice, Quot.sound]`.
- `0` `sorry`, `0` `native_decide`, `0` custom axioms.

---

## 2. Verified `3^4 = 81` & `3^5 = 243` Proof Bundles (`proof_bundles/pp_gates/`)

All five bundles were executed with `tools/fleet/make_bundle.py run --pp-gate-bundle --inb-prod --orderly 5 --orderly-leaf 1 --gpu 1 --split-depth 3 --ref-replays 3 --worker-id local-m5max` and verified independently via both `(cd <dir> && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)` and `python3 tools/fleet/verify_bundle.py <dir> --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver`.

| Bundle | `k` (`n`) | `q^e` | Chain (`ell`) | Shards | `l1_covers` | Additive `l1_hash` (128-bit) | Total Lifts | Wall (`s`) | `baseLcm` → `D_eff` (`+nats`) | `--ref-cpu` | Offline Verify |
|---|---:|---:|---|---:|---:|---|---:|---:|---|---:|---|
| `k12_81` | 12 (11) | `81` | `2,2,3,3` (`36`) | 8 | `33,682` | `ffcece83c2a06dbef5055dec4a3bba03` | `548,120` | `1.38` | `27,720` → `249,480` (`+2.1972`) | `3/3` MATCH | `13/13 OK`, `NO GAP` |
| `k12_243` | 12 (11) | `243` | `2,2,3` (`12`) | 8 | `10,630` | `dcddc21f3aa98c44c857e8f224c1c1a6` | `7,031` | `0.96` | `27,720` → `748,440` (`+3.2958`) | `3/3` MATCH | `13/13 OK`, `NO GAP` |
| `k13_243` | 13 (12) | `243` | `2,3` (`6`) | 16 | `72,523` | `1bd111b8e7035c8165ba1fec6ff168bf` | `71,084` | `6.25` | `360,360` → `9,729,720` (`+3.2958`) | `3/3` MATCH | `13/13 OK`, `NO GAP` |
| `k14_243` | 14 (13) | `243` | `3,3` (`9`) | 32 | `1,073,740` | `ef33187ec5a2a8d2e79d9ba8fe838597` | `18,477` | `53.14` | `360,360` → `9,729,720` (`+3.2958`) | `3/3` MATCH | `13/13 OK`, `NO GAP` |
| `k15_243` | 15 (14) | `243` | `3,3` (`9`) | 64 | `15,721,437` | `acd796e33290311f8d40e9dc638a4094` | `29,646` | `427.91` | `360,360` → `9,729,720` (`+3.2958`) | `3/3` MATCH | `13/13 OK`, `NO GAP` |

### Chain Selection & `k = 16` Fleet Boundary Probes

- **`k = 13, p = 243`:** `steps=[3]` leaves non-tight survivors (`[1, 9, 13, 6, 4, 17, 16, 10, 7, 23, 11, 19] mod 729`); `steps=[2,3]` closes `EMPTY` in `2.43s` unsharded (`2.4x` faster than `steps=[2,2,3]` at `5.80s`). Because `v_3(12!) = 5 >= 5`, `inBProd` automatically eliminates the tight orbit `(1..12)`!
- **`k = 14, p = 243`:** `steps=[2,3]` hits lift overhead (`TIMEOUT` at `30s`, `2.53M` lifts), whereas `steps=[3,3]` (`ell = 9`) slashes lifts by `>100x` (`18,477` total lifts) and closes `EMPTY` in `22.8s` unsharded (`53.1s` across `32` shards).
- **`k = 15, p = 243`:** `steps=[3,3]` (`ell = 9`) retains the same dramatic lift collapse (`29,646` total lifts across `15,721,437` L1 covers — `<0.002` lifts per L1 cover!) and closes `EMPTY` across `64/64` shards in `427.9s` (`~7.1m` total, dominated by shards `38/64` at `107.1s` and `40/64` at `180.8s`).
- **`k = 16, p = 243` (Fleet Target):** Shard `0/64` timed out at `20-30s` across all tested `3 | ell` chains (`2,3` `30s` / `2.10M` covers, `3,3` `20s` / `1.48M` covers / `10.5k` lifts, `2,2,3` `20s` / `1.03M` covers), indicating `>30m` on a single M5 Max (>5m local budget). `k16_243` (with `chain = 3,3`) is therefore designated as a distributed 3-GPU fleet target.
