# Lonely Runner Proof Bundle — `k13_wsqrt_track_g` (`k = 13`, `n = 12`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 13`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsWSqrt13.lonelyRunnerPosInt_WSqrtHkz_12_G_baseLcm_B157` (`LonelyRunner.Sieve.StagedCellsWSqrt13`, `51` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 216.5542`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * 13 * prod(37 primes)`, `ln D = 217.221825` (margin `+0.667625` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,2,2]` (`ell = 16`), `expect = TIGHT`
- **Shards completed:** `46` across `37` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `12,591,950` | **Additive 128-bit `total_l1_hash`:** `0c2969401c87c874c0822b0cb1659cc9`
- **Survivors collected:** `296` (`survivors.jsonl`)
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
   lake build LonelyRunner.Sieve.StagedCellsWSqrt13
   ```
