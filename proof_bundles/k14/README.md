# Lonely Runner Proof Bundle — `k14_wsqrt_track_g_deg2` (`k = 14`, `n = 13`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 14`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsWSqrt14.tables_13_G_deg2_baseLcm_all_ok` (`LonelyRunner.Sieve.StagedCellsWSqrt14`, `48` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G_deg2`, `log B = 263.9565`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * 13 * prod(46 primes)`, `ln D = 265.686529` (margin `+1.730029` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,2,2,7]` (`ell = 112`), `expect = EMPTY`
- **Shards completed:** `91` across `46` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `79,954,572` | **Additive 128-bit `total_l1_hash`:** `518b037f730b22a61413ab1f51d10efc`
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
   lake build LonelyRunner.Sieve.StagedCellsWSqrt14
   ```
