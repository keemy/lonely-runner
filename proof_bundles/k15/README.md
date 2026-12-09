# Lonely Runner Proof Bundle — `k15_w_track_g` (`k = 15`, `n = 14`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 15`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsWLowG.tables_14_G_baseLcm_all_ok` (`LonelyRunner.Sieve.StagedCellsWLowG`, `232` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 314.3662`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * 13 * prod(52 primes)`, `ln D = 314.412314` (margin `+0.046114` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,3,5]` (`ell = 30`), `expect = EMPTY`
- **Shards completed:** `203` across `52` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `316,317,243` | **Additive 128-bit `total_l1_hash`:** `99241221d6e97902657cbaf8313fa8e7`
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
   lake build LonelyRunner.Sieve.StagedCellsWLowG
   ```
