# Lonely Runner Proof Bundle — `k18_merged` (`k = 18`, `n = 17`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 18`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_18_N2` (`LonelyRunner.EighteenRunnersN2`, `623` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 466.5`
- **Divisor product:** `D = 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17 * 23^2 * prod(76 primes)`, `ln D = 469.644381` (margin `+3.144381` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,3,3]` (`ell = 18`), `expect = TIGHT`
- **Shards completed:** `2650` across `76` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `53,013,489,039` | **Additive 128-bit `total_l1_hash`:** `5357268ed2d910891f87410cb676306f`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `0/0` PASS (`replays.json`)
- **Non-sieve proof dependencies (`inputs/`):** `inputs/genum_caps.json`, `inputs/genum_thmk_certs.json`, `inputs/lean_manifest.json`, `inputs/prime_power_gates.json`, `inputs/relation_caps.json`, `inputs/wbounds_scenario.json`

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
   lake build LonelyRunner.EighteenRunnersN2
   ```
