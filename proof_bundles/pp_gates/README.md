# Prime-Power Gate Proof Bundles (`proof_bundles/pp_gates/`)

Self-contained, tamper-evident `lr-proof-bundle-v2` certificates (`bundle_kind = "prime_power_gate"`) for `PrimePowerGate` divisibility moduli `q^e` (`q` prime, `e >= 2`) formalizing `q^e ∣ speedProd v` in [`LonelyRunner/Sieve/PrimePowerGate.lean`](../../LonelyRunner/Sieve/PrimePowerGate.lean).

## Verified Certificates (`NO GAP`)

| Bundle | `k` (`n`) | Modulus `q^e` | Lift Chain (`ell`) | Shards | Verdict | `l1_covers` | Additive `l1_hash` (128-bit) | `--ref-cpu` Replays | Extra Factor (`+nats`) | Lean Theorem (`PrimePowerGate.lean`) |
|---|---:|---|---|---:|---|---:|---|---|---:|---|
| [`k12_121/`](k12_121/) | 12 (11) | `11^2 = 121` | `2,2,3` (`12`) | 4 | `EMPTY` | `5,411,860` | `70bbd62acd827f4ec622d1e44869ee8e` | `4/4` MATCH | `×11` (`+2.3979`) | `log_lcm_extraPrimePowersK12_no7_base` + `dvd_speedProd_of_no_extImproper_prime_pow` |
| [`k12_125/`](k12_125/) | 12 (11) | `5^3 = 125` | `2,2,3,5` (`60`, `5\|ell`, `--inb-prod`, `O5`) | 16 | `EMPTY` | `446,980` | `a4a9f2d4a2c5fde79ddb0aa6ca9fde97` | `3/3` MATCH | `×25` (`+3.2189`) | `dvd_speedProd_of_no_extPrimePowImproper` |
| [`k13_169/`](k13_169/) | 13 (12) | `13^2 = 169` | `2,2` (`4`) | 4 | `EMPTY` | `2,606,076` | `d2b4594430178cdedfd3ba344b2ad45c` | `4/4` MATCH | `×13` (`+2.5649`) | `dvd_speedProd_of_no_extImproper_prime_pow` |
| [`k14_169/`](k14_169/) | 14 (13) | `13^2 = 169` | `2,2,2,2,7` (`112`, `--inb-prod`, `O5`) | 32 | `EMPTY` | `41,320,645` | `93378d4aa2d95be0d435dda400c941a8` | `3/3` MATCH | `×13` (`+2.5649`) | `dvd_speedProd_of_no_extPrimePowImproper` |
| [`k15_343/`](k15_343/) | 15 (14) | `7^3 = 343` | `3,5` (`15`, `--inb-prod`, `O5`) | 32 | `EMPTY` | `73,311` | `f5987fc71d99e5dea72cb2633db01484` | `3/3` MATCH | `×49` (`+3.8918`) | `dvd_speedProd_of_no_extPrimePowImproper` |

### Independent Verification Commands

For each verified bundle directory `<dir>` (`proof_bundles/pp_gates/k12_121`, `proof_bundles/pp_gates/k12_125`, `proof_bundles/pp_gates/k13_169`, `proof_bundles/pp_gates/k14_169`, `proof_bundles/pp_gates/k15_343`):

```bash
(cd <dir> && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
python3 tools/fleet/verify_bundle.py <dir> --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver
```

## Complete `k = 12..21` Prime-Power Gate Execution Status (`q2_7c` / `5c_7c`)

Every gate below is schedulable, auditable, and bundlable via `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` (`--pp-suite {no7,q2_7c,5c_7c}` or `--pp-gates ...`). Current local execution status with prebuilt `lr-solver`:

| `k` (`n`) | `5^3 = 125` | `7^3 = 343` | `11^2 = 121` | `13^2 = 169` | `17^2 = 289` | `19^2 = 361` |
|---:|---|---|---|---|---|---|
| **12** (11) | **VERIFIED** (`k12_125/`, `2,2,3,5`, `5\|ell`, `--inb-prod`, `O5`) | `v7=2_surv` (coprime `ell`); `budget` (`7\|ell`, `2,2,3,7`) | **VERIFIED** (`k12_121/`, `2,2,3`) | — | — | — |
| **13** (12) | `v5=2_surv` (coprime `ell`); `budget` (`5\|ell`, `3,5`) | `v7=2_surv` (coprime `ell`); `budget` (`7\|ell`, `2,2,2,7`) | `v11=1_obstructed` (all coprime `ell`) | **VERIFIED** (`k13_169/`, `2,2`) | — | — |
| **14** (13) | `v5=2_surv` (`ell=40,112`) | `v7=2_surv` (coprime `ell`); `budget` (`7\|ell`, `2,2,2,2,7`) | `v11=1_obstructed` (all coprime `ell`) | **VERIFIED** (`k14_169/`, `2,2,2,2,7`, `--inb-prod`, `O5`) | — | — |
| **15** (14) | `v5=2_surv` (coprime `ell`); `budget` (`5\|ell`, `2,2,2,3,5`) | **VERIFIED** (`k15_343/`, `3,5`, `--inb-prod`, `O5`) | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | — | — |
| **16** (15) | `v5=2_surv` (coprime `ell`); `budget` (`5\|ell`, `2,2,2,2,5`) | `budget` (`1.48e11` O5 nodes, fleet) | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | — | — |
| **17** (16) | `budget` (`ell=17`, fleet) | `budget` (`ell=17`, fleet) | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | `budget` (`ell=4`, `5.6e10` O4 nodes) | — |
| **18** (17) | `needs_inBProd` | `needs_inBProd` | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | `budget` (`ell=18`, fleet) | — |
| **19** (18) | `needs_inBProd` | `needs_inBProd` | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | `v17=1_obstructed` (all coprime `ell`) | `budget` (`ell=4`, `6.0e13` nodes) |
| **20** (19) | *(obstructed)* | `needs_inBProd` | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | `v17=1_obstructed` (all coprime `ell`) | `budget` (`ell=20`, fleet) |
| **21** (20) | *(obstructed)* | `needs_inBProd` | `v11=1_obstructed` (all coprime `ell`) | `v13=1_obstructed` (all coprime `ell`) | `v17=1_obstructed` (all coprime `ell`) | `v19=1_obstructed` (all coprime `ell`) |

### Status Legend & Exact Empirical Findings

1. **`VERIFIED`**: Executed end-to-end with `lr-solver`, audited with `--ref-cpu` replay (`l1_hash` bit-for-bit match), and packaged as `lr-proof-bundle-v2`. `k12_121` and `k13_169` close `EMPTY` under coordinatewise `isExtImproper` (`¬ q^e ∣ w_i`); `k12_125`, `k14_169`, and `k15_343` close `EMPTY` under product-nondivisible `isExtPrimePowImproper` (`--inb-prod` / `LR_INB_PROD=1`, `∑ v_q < e`) with composite unit-group `LR_ORDERLY=5` + `LR_ORDERLY_LEAF=1`.
2. **`v_q=1_obstructed` (Universal `q^2` Coprime-`ell` Obstruction)**: Whenever `q + 2 <= k <= 2q - 1` and `gcd(ell, q) = 1`, the `n`-tuple `w = (q*ell, 1, q*ell+1, 2*q*ell+1, ..., (q-1)*q*ell+1, [1s])` satisfies `inBProd ell (q^2) w` (`∑ v_q = 1 < 2`) and has no witness `a / (ell * q^2)` (if `q | a` then `w_0 * t ∈ ℤ`; if `q ∤ a` then `{j*a/q + a/(ell*q^2)}` hits within `1/(2q) < 1/k` of `ℤ`). Thus `11^2=121` (`k=13..21`), `13^2=169` (`k=15..21`), `17^2=289` (`k=19..21`), and `19^2=361` (`k=21`) cannot close `EMPTY` at any coprime `ell` (requiring `q | ell`, which is currently infeasible for `c = q >= 11`).
3. **`v_q=2_surv` and `q | ell` Cube-Gate Unblock (`5^3 = 125`, `7^3 = 343`)**: At coprime `ell`, `5^3 = 125` and `7^3 = 343` admit `∑ v_q = 2 < 3` absorbed survivors (`w_0 = q^2 * ell`). Because `dvd_speedProd_of_no_extPrimePowImproper` does **not** require `gcd(ell, q) = 1`, choosing `q | ell` makes `v_q(q^2 * ell) >= 3`, rejecting the absorbed survivor under `--inb-prod`. This directly closed **`k12_125/`** (`steps=[2,2,3,5]`, `ell=60`, `5.44s` full run) and eliminated survivors in 15s probes on `k=15 p=125` (`[2,2,2,3,5]`) and `k=16 p=125` (`[2,2,2,2,5]`).
4. **`budget`**: Exceeds local single-machine compute budget even with composite unit-group `LR_ORDERLY=4/5` (e.g., `k=16 p=343` is `1.48e11` O5 Knuth nodes, `~300×` larger than `k15_343`); schedule on the distributed fleet (`tools/fleet/server.py --pp-suite q2_7c --inb-prod`).
