# Prime-Power Gate Proof Bundles (`proof_bundles/pp_gates/`)

Self-contained, tamper-evident `lr-proof-bundle-v2` certificates (`bundle_kind = "prime_power_gate"`) for `PrimePowerGate` divisibility moduli `q^e` (`q` prime, `e >= 2`) formalizing `q^e ∣ speedProd v` in [`LonelyRunner/Sieve/PrimePowerGate.lean`](../../LonelyRunner/Sieve/PrimePowerGate.lean).

## Verified Certificates (`NO GAP`)

| Bundle | `k` (`n`) | Modulus `q^e` | Lift Chain (`ell`) | Shards | Verdict | `l1_covers` | Additive `l1_hash` (128-bit) | `--ref-cpu` Replays | Extra Factor (`+nats`) | Lean Theorem (`PrimePowerGate.lean`) |
|---|---:|---|---|---:|---|---:|---|---|---:|---|
| [`k12_121/`](k12_121/) | 12 (11) | `11^2 = 121` | `2,2,3` (`12`) | 4 | `EMPTY` | `5,411,860` | `70bbd62acd827f4ec622d1e44869ee8e` | `4/4` MATCH | `×11` (`+2.3979`) | `log_lcm_extraPrimePowersK12_no7_base` + `dvd_speedProd_of_no_extImproper_prime_pow` |
| [`k13_169/`](k13_169/) | 13 (12) | `13^2 = 169` | `2,2` (`4`) | 4 | `EMPTY` | `2,606,076` | `d2b4594430178cdedfd3ba344b2ad45c` | `4/4` MATCH | `×13` (`+2.5649`) | `dvd_speedProd_of_no_extImproper_prime_pow` |
| [`k15_343/`](k15_343/) | 15 (14) | `7^3 = 343` | `3,5` (`15`, `--inb-prod`, `O5`) | 32 | `EMPTY` | `73,311` | `f5987fc71d99e5dea72cb2633db01484` | `3/3` MATCH | `×49` (`+3.8918`) | `dvd_speedProd_of_no_extPrimePowImproper` |

### Independent Verification Commands

For each verified bundle directory `<dir>` (`proof_bundles/pp_gates/k12_121`, `proof_bundles/pp_gates/k13_169`, `proof_bundles/pp_gates/k15_343`):

```bash
(cd <dir> && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
python3 tools/fleet/verify_bundle.py <dir> --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver
```

## Complete `k = 12..21` Prime-Power Gate Execution Status (`q2_7c` / `5c_7c`)

Every gate below is schedulable, auditable, and bundlable via `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` (`--pp-suite {no7,q2_7c,5c_7c}` or `--pp-gates ...`). Current local execution status with prebuilt `lr-solver`:

| `k` (`n`) | `5^3 = 125` | `7^3 = 343` | `11^2 = 121` | `13^2 = 169` | `17^2 = 289` | `19^2 = 361` |
|---:|---|---|---|---|---|---|
| **12** (11) | `v5=2_surv` (`ell=7..42`) | `v7=2_surv` (`ell=5..36`) | **VERIFIED** (`k12_121/`, `2,2,3`) | — | — | — |
| **13** (12) | `budget` (`ell=13`, `c=13` lift) | `v7=2_surv` (`ell=4,12`) | `budget` (`ell=13`; `v11=1` @ `12,20`) | **VERIFIED** (`k13_169/`, `2,2`) | — | — |
| **14** (13) | `budget` (`ell=14`, `2,7`) | `v7=2_surv` (`ell=12`) | `v11=1_surv` (`ell=14`) | `budget` (`ell=14`, `1.7e8` O4 nodes) | — | — |
| **15** (14) | `v5=2_surv` (`ell=12`) | **VERIFIED** (`k15_343/`, `3,5`, `--inb-prod`, `O5`) | `recheck_ell` (`v_11=1` @ `ell=14,15,30`) | `budget` (`ell=14`, `2,7`) | — | — |
| **16** (15) | `v5=2_surv` (`ell=16`) | `budget` (`ell=16`, `1.4e11` O4 nodes) | `recheck_ell` (`v_11=1` @ `ell=16`) | `recheck_ell` (`v_13=1` @ `ell=16,60`) | — | — |
| **17** (16) | `budget` (`ell=17`, fleet) | `budget` (`ell=17`, fleet) | `budget` (`ell=17`, fleet) | `budget` (`ell=17`, fleet) | `budget` (`ell=4`, `5.6e10` O4 nodes) | — |
| **18** (17) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=18`, no composite O4) | `budget` (`ell=18`, no composite O4) | `budget` (`ell=18`, no composite O4) | — |
| **19** (18) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=19`, no composite O4) | `budget` (`ell=19`, no composite O4) | `budget` (`ell=19`, no composite O4) | `budget` (`ell=4`, `6.0e13` nodes) |
| **20** (19) | *(obstructed)* | `needs_inBProd` | `budget` (`ell=140`, fleet) | `budget` (`ell=28`, fleet) | `budget` (`ell=20`, fleet) | `budget` (`ell=20`, fleet) |
| **21** (20) | *(obstructed)* | `needs_inBProd` | `budget` (`ell=63`, fleet) | `budget` (`ell=21`, fleet) | `budget` (`ell=21`, fleet) | `budget` (`ell=21`, fleet) |

### Status Legend & Exact Empirical Findings

1. **`VERIFIED`**: Executed end-to-end with `lr-solver`, audited with `--ref-cpu` replay (`l1_hash` bit-for-bit match), and packaged as `lr-proof-bundle-v2`. `k12_121` and `k13_169` close `EMPTY` under coordinatewise `isExtImproper` (`¬ q^e ∣ w_i`); `k15_343` closes `EMPTY` under product-nondivisible `isExtPrimePowImproper` (`--inb-prod` / `LR_INB_PROD=1`, `∑ v_7 < 3`) with composite unit-group `LR_ORDERLY=5` + `LR_ORDERLY_LEAF=1`.
2. **`v_q=2_surv` / `v_q=1_surv`**: With `--inb-prod` (`LR_INB_PROD=1`) now rejecting all `∑ v_q ≥ e` tuples, `lr-solver` discovered genuine `∑ v_q = 2 < 3` absorbed survivors on `5^3 = 125` (at `k=12` for all tested `ell ∈ {7,12,14,21,24,28,36,42}`, `k=15` `ell=12`, `k=16` `ell=16`) and `7^3 = 343` (at `k=12` for all tested `ell ∈ {5,10,12,15,20,24,30,36}`, `k=13` `ell=4,12`, `k=14` `ell=12`), where a single coordinate is `q^2 * ell * m` (`v_q = 2 < 3`) and the remaining coordinates cover `ℤ/q^2ℤ \ {0}` (e.g., `{±1, ±4}` mod `25` at `k=12`).
3. **`recheck_ell`**: At `k=15` (`121, 169`, `ell=15, 30`) and `k=16` (`121, 169`, `ell=16, 60`), `lr-solver` discovered genuine `v_q = 1 < 2` survivors requiring a higher/coprime level `ell`.
4. **`budget`**: Exceeds local single-machine compute budget even with composite unit-group `LR_ORDERLY=4/5` (which cuts Knuth nodes `6.9×` on `k=14 p=169` (`1.2e9 → 1.74e8`) and `8.0×` on `k=17 p=289` (`4.51e11 → 5.62e10`)); schedule on the distributed fleet (`tools/fleet/server.py --pp-suite q2_7c --inb-prod`).
