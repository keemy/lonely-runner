# Lonely Runner Proof Bundle — `pp_gate_k15_343` (`k = 15`, `n = 14`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 15`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper` (`LonelyRunner.Sieve.PrimePowerGate`, `9` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `P`, `log B = 12.794859`
- **Divisor product:** `D = 2^3 * 3^2 * 5 * 7^3 * 11 * 13 * prod(0 primes)`, `ln D = 16.686679` (margin `+3.891820` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[3,5]` (`ell = 15`), `expect = EMPTY`
- **Shards completed:** `32` across `0` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `73,311` | **Additive 128-bit `total_l1_hash`:** `f5987fc71d99e5dea72cb2633db01484`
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
   lake build LonelyRunner.Sieve.PrimePowerGate
   ```
