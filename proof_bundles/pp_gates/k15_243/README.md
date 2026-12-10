# Lonely Runner Proof Bundle — `pp_gate_k15_243` (`k = 15`, `n = 14`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 15`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.log_speedProd_k15_of_pp243` (`LonelyRunner.Sieve.PrimePowerGateHigh`, `10` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `P`, `log B = 12.794859`
- **Divisor product:** `D = 2^3 * 3^5 * 5 * 7 * 11 * 13 * prod(0 primes)`, `ln D = 16.090696` (margin `+3.295837` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[3,3]` (`ell = 9`), `expect = EMPTY`
- **Shards completed:** `64` across `0` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `15,721,437` | **Additive 128-bit `total_l1_hash`:** `acd796e33290311f8d40e9dc638a4094`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `3/3` PASS (`replays.json`)
- **Non-sieve proof dependencies (`inputs/`):** `inputs/genum_caps.json`, `inputs/lean_manifest.json`, `inputs/prime_power_gates.json`, `inputs/relation_caps.json`, `inputs/wbounds_scenario.json`

## Independent Offline Verification

1. **Verify cryptographic integrity of every file in this bundle:**
   ```bash
   shasum -a 256 -c SHA256SUMS
   ```
2. **Run the bundled zero-dependency 90-digit offline verifier (no external repo needed):**
   ```bash
   python3 repro/verify_bundle.py
   ```
3. **Optionally live-replay random shards on minimal scalar CPU (`--ref-cpu`):**
   ```bash
   python3 repro/verify_bundle.py --replay 5 --ref-cpu --solver ../../tools/solver/target/release/lr-solver
   ```
4. **Verify the Lean 4 bound & assembly module:**
   ```bash
   lake build LonelyRunner.Sieve.PrimePowerGateHigh
   ```
