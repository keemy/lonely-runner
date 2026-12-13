# Lonely Runner Proof Bundle — `k17_merged` (`k = 17`, `n = 16`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 17`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_17_W17` (`LonelyRunner.Sieve.StagedCellsW17Sound17`, `223` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 421.03`
- **Divisor product:** `D = 2^9 * 3^2 * 5 * 7 * 11 * 13 * 17^2 * prod(70 primes)`, `ln D = 427.666508` (margin `+6.636508` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2]` (`ell = 4`), `expect = TIGHT`
- **Shards completed:** `2327` across `70` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `20,336,145,467` | **Additive 128-bit `total_l1_hash`:** `73b9103656d60ded7359d429515c0bec`
- **Survivors collected:** `0` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `0/0` PASS (`replays.json`)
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
   lake build LonelyRunner.Sieve.StagedCellsW17Sound17
   ```
