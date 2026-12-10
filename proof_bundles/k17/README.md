# Lonely Runner Proof Bundle — `k17_w_track_g` (`k = 17`, `n = 16`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture 17`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `NO GAP`
- **Lean theorem / module:** `LonelyRunner.lonelyRunnerConjecture_seventeen_W_G_v2_of_prev_pp289_and_primeDivs` (`LonelyRunner.SeventeenRunnersW`, `130` Lean files, `leanprover/lean4:v4.37.0-rc1`)
- **Geometry track & bound:** Track `G`, `log B = 441.167`
- **Divisor product:** `D = 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17^2 * prod(71 primes)`, `ln D = 442.154914` (margin `+0.987914` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[2,2,2,2]` (`ell = 16`), `expect = TIGHT`
- **Shards completed:** `3537` across `71` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `20,112,280,216` | **Additive 128-bit `total_l1_hash`:** `5a193b7cdaa3efa8f6e0edbef6875fb3`
- **Survivors collected:** `64` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `15/15` PASS (`replays.json`)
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
   lake build LonelyRunner.SeventeenRunnersW
   ```
