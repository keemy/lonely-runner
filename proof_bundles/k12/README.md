# Lonely Runner Proof Bundle — `k12_w17sound_fullstack_track_p` (`k = 12`, `n = 11`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 12`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_12_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound12`, `223` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `P`, `log B = 169.6`
- **Divisor product:** `D = 2^8 * 3^5 * 5 * 7 * 11^2 * prod(31 primes)`, `ln D = 173.557133` (margin `+3.957133` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,3]` (`ell = 12`), `expect = TIGHT`
- **Shards completed:** `34` across `31` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `2,928,557` | **Additive 128-bit `total_l1_hash`:** `e09fe4ac28b0b45cae6f8b72204896c3`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `6/6` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound12
   ```
