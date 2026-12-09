# Lonely Runner Proof Bundle — `k16_w_track_g` (`k = 16`, `n = 15`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 16`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsW16.tables_15_G_baseLcm_all_ok` (`LonelyRunner.Sieve.StagedCellsW16`, `232` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 375.3193`
- **Divisor product:** `D = 2^4 * 3^2 * 5 * 7 * 11 * 13 * prod(62 primes)`, `ln D = 377.150489` (margin `+1.831189` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,2,2]` (`ell = 16`), `expect = EMPTY`
- **Shards completed:** `436` across `62` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `5,564,767,062` | **Additive 128-bit `total_l1_hash`:** `ca783a6cb57b8ae713d2f0dc4f6c65d4`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `5/5` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW16
   ```
