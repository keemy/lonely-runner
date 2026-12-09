# Prime-Power Gate Proof Bundles (`proof_bundles/pp_gates/`)

Self-contained, tamper-evident `lr-proof-bundle-v2` certificates (`bundle_kind = "prime_power_gate"`) for `PrimePowerGate` divisibility moduli `q^e` (`q` prime, `e >= 2`) formalizing `q^e ∣ speedProd v` in [`LonelyRunner/Sieve/PrimePowerGate.lean`](../../LonelyRunner/Sieve/PrimePowerGate.lean).

## Verified Certificates (`NO GAP`)

| Bundle | `k` (`n`) | Modulus `q^e` | Lift Chain (`ell`) | Shards | Verdict | `l1_covers` | Additive `l1_hash` (128-bit) | `--ref-cpu` Replays | Extra Factor (`+nats`) | Lean Theorem (`PrimePowerGate.lean`) |
|---|---:|---|---|---:|---|---:|---|---|---:|---|
| [`k12_121/`](k12_121/) | 12 (11) | `11^2 = 121` | `2,2,3` (`12`) | 4 | `EMPTY` | `5,411,860` | `70bbd62acd827f4ec622d1e44869ee8e` | `4/4` MATCH | `×11` (`+2.3979`) | `log_lcm_extraPrimePowersK12_no7_base` + `dvd_speedProd_of_no_extImproper_prime_pow` |
| [`k13_169/`](k13_169/) | 13 (12) | `13^2 = 169` | `2,2` (`4`) | 4 | `EMPTY` | `2,606,076` | `d2b4594430178cdedfd3ba344b2ad45c` | `4/4` MATCH | `×13` (`+2.5649`) | `dvd_speedProd_of_no_extImproper_prime_pow` |

### Independent Verification Commands

For each verified bundle directory `<dir>` (`proof_bundles/pp_gates/k12_121`, `proof_bundles/pp_gates/k13_169`):

```bash
(cd <dir> && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
python3 tools/fleet/verify_bundle.py <dir> --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver
```

## Complete `k = 12..21` Prime-Power Gate Execution Status (`q2_7c` / `5c_7c`)

Every gate below is schedulable, auditable, and bundlable via `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` (`--pp-suite {no7,q2_7c,5c_7c}` or `--pp-gates ...`). Current local execution status with prebuilt `lr-solver`:

| `k` (`n`) | `5^3 = 125` | `7^3 = 343` | `11^2 = 121` | `13^2 = 169` | `17^2 = 289` | `19^2 = 361` |
|---:|---|---|---|---|---|---|
| **12** (11) | `needs_inBProd` | `needs_inBProd` | **VERIFIED** (`k12_121/`, `2,2,3`) | — | — | — |
| **13** (12) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=13`, `c=13` lift) | **VERIFIED** (`k13_169/`, `2,2`) | — | — |
| **14** (13) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=14`, `c=7` lift) | `budget` (`ell=14`, `1.2e9` nodes) | — | — |
| **15** (14) | `needs_inBProd` | `needs_inBProd` | `recheck_ell` (`v_11=1` @ `ell=15,30`) | `recheck_ell` (`v_13=1` @ `ell=15,30`) | — | — |
| **16** (15) | `needs_inBProd` | `needs_inBProd` | `recheck_ell` (`v_11=1` @ `ell=16`) | `recheck_ell` (`v_13=1` @ `ell=16,60`) | — | — |
| **17** (16) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=17`, no composite O4) | `budget` (`ell=17`, no composite O4) | `budget` (`ell=4`, `4.5e11` nodes) | — |
| **18** (17) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=18`, no composite O4) | `budget` (`ell=18`, no composite O4) | `budget` (`ell=18`, no composite O4) | — |
| **19** (18) | `needs_inBProd` | `needs_inBProd` | `budget` (`ell=19`, no composite O4) | `budget` (`ell=19`, no composite O4) | `budget` (`ell=19`, no composite O4) | `budget` (`ell=4`, `6.0e13` nodes) |
| **20** (19) | *(obstructed)* | `needs_inBProd` | `budget` (`ell=140`, fleet) | `budget` (`ell=28`, fleet) | `budget` (`ell=20`, fleet) | `budget` (`ell=20`, fleet) |
| **21** (20) | *(obstructed)* | `needs_inBProd` | `budget` (`ell=63`, fleet) | `budget` (`ell=21`, fleet) | `budget` (`ell=21`, fleet) | `budget` (`ell=21`, fleet) |

### Status Legend & Exact Empirical Findings

1. **`VERIFIED`**: Executed end-to-end with `lr-solver`, audited with `100%` `--ref-cpu` replay (`l1_hash` bit-for-bit match), and packaged as `lr-proof-bundle-v2`. Both `k12_121` and `k13_169` close `EMPTY` even under coordinatewise `isExtImproper` (`¬ q^e ∣ w_i`), which strictly implies `¬ isExtPrimePowImproper` (`¬ q^e ∣ speedProd w`).
2. **`needs_inBProd`**: Current `lr-solver` enforces coordinatewise `¬ q^e ∣ w_i`, not product-nondivisible `inBProd` (`¬ q^e ∣ speedProd w`). For cube gates `5^3 = 125` and `7^3 = 343`, `q`-block tuples with `∑ v_q ≥ 3` (which already satisfy `q^3 ∣ speedProd v`) survive coordinatewise search (e.g., at `k=12, p=125, ell=12`: `[1, 11, 663, 630, 7, 1263, 1137, 537, 795, 900, 1437]` has `v_5 = 4 ≥ 3`; at `k=12, p=343, ell=12`: `v_7 = 3 ≥ 3`). Adding `inBProd` (`∑ v_q < e`) filtering to `tools/solver/` unblocks all cube gates.
3. **`recheck_ell`**: At `k=15` (`121, 169`, `ell=15, 30`) and `k=16` (`121, 169`, `ell=16, 60`), `lr-solver` discovered genuine `v_q = 1 < 2` survivors (simultaneous `±1 mod (ell * q)` covers not ruled out by the `v_i ≡ 0 mod ell` absorption MILP in `ideas/RESULTS_pp_gates_k12_k21.md`), e.g. `k=15, p=121, ell=15`: `[1, 495, 659, 494, 661, 164, 166, 1752, 533, 1484, 1488, 989, 991, 1486]` (`v_11 = 1`, `0` grid witnesses mod `1815`). These gates require a higher/coprime level `ell`.
4. **`budget`**: Exceeds local single-machine compute budget with current `lr-solver` because `LR_ORDERLY >= 1` panics on composite moduli (`assert!(is_prime(p))`), forcing `LR_ORDERLY=0` (e.g., Knuth estimates `4.51e11` nodes for `k=17, p=289` and `5.99e13` nodes for `k=19, p=361`). Adding composite unit-orbit orderly generation to `tools/solver/` or running on the distributed fleet (`tools/fleet/server.py --pp-suite q2_7c`) handles these cleanly.
