# Lonely Runner Proof Bundle — `k14_w17sound_fullstack_track_g` (`k = 14`, `n = 13`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 14`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_14_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound14`, `223` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 251.62`
- **Divisor product:** `D = 2^8 * 3^2 * 5 * 7 * 11 * 13 * prod(44 primes)`, `ln D = 253.203813` (margin `+1.583813` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2]` (`ell = 4`), `expect = TIGHT`
- **Shards completed:** `53` across `44` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `51,255,658` | **Additive 128-bit `total_l1_hash`:** `24e0f8401216688bc565a2bba85adf1e`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `5/5` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound14
   ```
