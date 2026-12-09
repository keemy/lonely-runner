# Lonely Runner Proof Bundle — `k12_w_track_g` (`k = 12`, `n = 11`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 12`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsWLowG.tables_11_G_baseLcm_all_ok` (`LonelyRunner.Sieve.StagedCellsWLowG`, `174` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 173.7268`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * prod(33 primes)`, `ln D = 174.020968` (margin `+0.294168` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,3]` (`ell = 12`), `expect = EMPTY`
- **Shards completed:** `33` across `33` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `4,346,747` | **Additive 128-bit `total_l1_hash`:** `f55790b16720d8868d5cb49de8080a80`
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
