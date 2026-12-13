# Lonely Runner Proof Bundle — `k15_w17sound_fullstack_track_g` (`k = 15`, `n = 14`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 15`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_15_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound15`, `223` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 301.68`
- **Divisor product:** `D = 2^8 * 3^2 * 5 * 7^3 * 11 * 13 * prod(52 primes)`, `ln D = 306.280904` (margin `+4.600904` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2]` (`ell = 4`), `expect = TIGHT`
- **Shards completed:** `89` across `52` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `237,624,038` | **Additive 128-bit `total_l1_hash`:** `da916b78e98700881c0d92c58f3798af`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `8/8` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound15
   ```
