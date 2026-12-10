# Lonely Runner Proof Bundle — `k12_wsqrt_track_p` (`k = 12`, `n = 11`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 12`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.StagedCellsWSqrt12.tables_11_P_baseLcm_all_ok` (`LonelyRunner.Sieve.StagedCellsWSqrt12`, `39` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `P`, `log B = 176.8471`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7 * 11 * prod(34 primes)`, `ln D = 177.871116` (margin `+1.024016` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,3]` (`ell = 12`), `expect = EMPTY`
- **Shards completed:** `34` across `34` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `4,347,852` | **Additive 128-bit `total_l1_hash`:** `ee6456af94f16be15aca0f47b083a4dd`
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
   lake build LonelyRunner.Sieve.StagedCellsWSqrt12
   ```
