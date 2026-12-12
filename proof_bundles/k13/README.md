# Lonely Runner Proof Bundle — `k13_w17sound_hybrid_track_g` (`k = 13`, `n = 12`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 13`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_13_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound13`, `229` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 205.42`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * 13 * prod(37 primes)`, `ln D = 206.684411` (margin `+1.264411` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2]` (`ell = 2`), `expect = TIGHT`
- **Shards completed:** `37` across `37` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `18,201,410` | **Additive 128-bit `total_l1_hash`:** `57aca7bde12fe3f35b8aa80ddb565c7c`
- **Survivors collected:** `216` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `4/4` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound13
   ```
