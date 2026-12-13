# Lonely Runner Proof Bundle — `k16_w17sound_fullstack_track_g` (`k = 16`, `n = 15`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 16`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_16_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound16`, `223` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 356.83`
- **Divisor product:** `D = 2^8 * 3^2 * 5 * 7 * 11 * 13 * prod(61 primes)`, `ln D = 359.970938` (margin `+3.140938` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2]` (`ell = 4`), `expect = TIGHT`
- **Shards completed:** `221` across `61` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `3,541,177,549` | **Additive 128-bit `total_l1_hash`:** `51df00f6004bfd95368ecd8039a0f2b0`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `8/8` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound16
   ```
