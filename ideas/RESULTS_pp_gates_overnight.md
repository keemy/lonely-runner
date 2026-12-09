# Prime-Power Gates Overnight Run (`pp-gates-overnight`, Wave 5 Metal GPU)

- **Solver binary:** `tools/solver/target/release/lr-solver` (built at `cecc69d`, Wave 5 Metal GPU + `O5` composite unit-group orderly pruning + `--inb-prod`).
- **Resource cap:** `--threads 4`, `LR_GPU=1` (Apple M5 Max 40-core Metal GPU), zero edits to `tools/fleet/fleet.db`, `tools/fleet/*.py`, `tools/solver/*`, or Lean files.

## 1. Newly Verified & Bundled Certificate (`NO GAP`)

| Bundle | `k` (`n`) | Modulus `q^e` | Lift Chain (`ell`) | Shards | Wall Time | `l1_covers` | Additive `l1_hash` (128-bit) | `--ref-cpu` Replays | Extra Factor (`+nats`) |
|---|---:|---|---|---:|---:|---:|---|---|---:|
| [`proof_bundles/pp_gates/k16_125/`](../proof_bundles/pp_gates/k16_125/) | 16 (15) | `5^3 = 125` | `2,2,2,2,5` (`80`, `5\|ell`, `--inb-prod`, `O5`) | 64 | `8m 20s` | `46,926,138` | `5d79f47d9b44d59028ae05e36da4da3f` | `3/3` MATCH | `×25` (`+3.2189`) |

Independent verification commands (both passed):
```bash
(cd proof_bundles/pp_gates/k16_125 && shasum -a 256 -c SHA256SUMS && python3 repro/verify_bundle.py)
python3 tools/fleet/verify_bundle.py proof_bundles/pp_gates/k16_125 --replay 3 --ref-cpu --solver tools/solver/target/release/lr-solver
```
- Offline check: `BUNDLE VERIFY PASS (lr-proof-bundle-v2): pp_gate_k16_125 (k=16, track=P, 1 pp_gates [125], 64 shards, lnD=16.706882 >= 13.488006, margin=+3.218876, l1=46,926,138, total_l1_hash=5d79f47d9b44d59028ae05e36da4da3f, survivors=0, replays=3/3, lean_files=9, genum_req=False)`
- Live `--ref-cpu` replays: shards `4/64` (`l1=1470323`, `25.51s`), `21/64` (`l1=6139`, `0.34s`), `46/64` (`l1=0`, `0.15s`) — `3/3 MATCH`.

## 2. Status of Remaining `k = 12..16` Cube-Gate Targets

| Gate | `k` (`n`) | Modulus | Chain (`ell`) | O5 Knuth Nodes | O5 Knuth `l1` | Empirical Result & Exact Bottleneck / ETA (M5 Max, `--threads 4`) |
|---|---:|---|---|---:|---:|---|
| `k12_343` | 12 (11) | `7^3 = 343` | `2,2,3,7` (`84`) | `1.56e8` (`rel_se=0.028`) | rare (`~10^3–10^4`) | **Skipped (`> 30m`, lift-bound):** shard `0/128` timed out at `25s` with `25.49B` lifts on just 4 L1 covers (`> 1h` total; `c=7` lift under `--inb-prod` hits `7^10` combinatorics). Shorter chains (`2,7`, `3,7`, `2,3,7`) all return `SURVIVOR` since `12 ∤ ell`. |
| `k13_125` | 13 (12) | `5^3 = 125` | `3,5` (`15`) | `3.30e6` (`rel_se=0.041`) | `4.55e6` | **Mathematically obstructed from `EMPTY` (`tight_obstructed`):** `k=13` is prime and `v_5(12!)=2 < 3`, so the tight orbit `w = (1..12)` satisfies `inBProd 15 125 w` and has unique lonely times `m/13`. Confirmed empirically (`SURVIVOR ... [1,12,8,6,11,3,4,7,9,5,2,10]`, `tight_only=true, non_tight=0` in `2.64s`). Requires `13 \| ell` or a composite `TIGHT` theorem. |
| `k13_343` | 13 (12) | `7^3 = 343` | `2,2,2,7` (`56`) | `4.64e8` (`rel_se=0.033`) | `2.81e5` | **Mathematically obstructed from `EMPTY` (`tight_obstructed`):** same prime-`k` theorem (`v_7(12!)=1 < 3`, `13 ∤ 56 * 343`), so `w = (1..12)` is an unavoidable `tight_only` survivor. Also `c=7` lift-bound (`4.9B` lifts in `5s` on 4 L1 covers). |
| `k14_343` | 14 (13) | `7^3 = 343` | `2,2,2,2,7` (`112`) | `3.02e9` (`rel_se=0.036`) | `4.60e6` | **Skipped (`> 30m`, L1 + `c=7` lift):** `8.18M cover_nodes` / `30.2M gpu_nodes` in `8.05s` -> `~50m+` L1 search alone plus `4.60e6` `c=7` lifts (`klift` hung `>98s` on a single leaf). Fleet-scale. |
| `k15_125` | 15 (14) | `5^3 = 125` | `2,2,2,3,5` (`120`) | `5.73e7` (`rel_se=0.050`) | `3.05e8` | **Skipped (`> 30m`, early-shard lift-bound):** tail shards `25,35,45,55/64` closed `EMPTY` in `0.38s–4.08s`, but shard `0/64` alone ran `> 20m` (`17.2B` lift prunes in `45s` on `0/32`, `8.5B` in `25s` on `5/64` and `15/64`), putting total runtime at `> 1–2h` on 4 threads. Ready for distributed fleet (`64–128` shards). |
| **`k16_125`** | **16 (15)** | **`5^3 = 125`** | **`2,2,2,2,5` (`80`)** | **`6.94e7`** (`rel_se=0.149`) | **`2.73e8` (actual `4.69e7`)** | **VERIFIED & BUNDLED (`8m 20s`, 64 shards, `EMPTY`, `NO GAP`).** |

## 3. Wave 5 Metal GPU Probes: `k = 16 p = 343` and `k = 18..20` `{125, 343, 289, 361}`

All probes run with `LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_INB_PROD=1 LR_GPU=1 LR_WSHIFT=1 LR_BRANCH=4 LR_WGAIN=4 LR_HW=2 LR_CLIQUE=2`, `--threads 4` (`k17_pp_{125,289,343}` intentionally skipped as already queued on `cafe-1`/`cafe-2`).

| `k` (`n`) | Modulus `q^e` | Chain (`ell`) | O5 Knuth Nodes (`rel_se`) | O5 Knuth `l1` | 10s Metal GPU Throughput (`gpu_nodes/s`) | Estimated M5 Max Metal GPU ETA | Status / Notes |
|---:|---|---|---:|---:|---:|---|---|
| 16 (15) | `7^3 = 343` | `2,2,2,2` (`16`) | `1.49e11` (`0.075`) | `5.44e0` | `7.81M/s` (`78.4M` in `10.03s`) | **`~5.3 hours`** | `budget` (fleet-feasible: ~0.5–1h on RTX 5090; `2,2,2,2,7` gives `6.64M/s`, `~6.2h` L1) |
| 18 (17) | `5^3 = 125` | `2,3,3,5` (`90`) | `4.09e8` (`0.168`) | `4.58e9` | `1.58M/s` (`20.2M` in `12.78s`) | **`> 24 hours` (lift-bound)** | `budget` (`2.77B` lift prunes in `12.8s` for `30k` cover nodes) |
| 18 (17) | `7^3 = 343` | `2,3,3` (`18`) | `3.54e12` (`0.271`) | `0` (rare) | `5.12M/s` (`68.9M` in `13.44s`) | **`~8.0 days`** | `budget` (fleet-only) |
| 18 (17) | `17^2 = 289` | `2,3,3` (`18`) | `1.19e12` (`0.091`) | `4.81e9` | `6.36M/s` (`102.2M` in `16.06s`) | **`~2.2 days`** | `budget` (best `k=18` fleet target: ~hours on multi-5090 fleet) |
| 19 (18) | `5^3 = 125` | `2,2,5` (`20`) | `5.53e9` (`0.223`) | `8.81e10` | `1.73M/s` (`57.5M` in `33.30s`) | **`> weeks` (lift-bound)** | `budget` (note: `v_5(18!)=3 >= 3` kills tight orbit `(1..18)` automatically under `--inb-prod`) |
| 19 (18) | `7^3 = 343` | `2,2,7` (`28`) | `3.55e13` (`0.248`) | `4.41e12` | `5.33M/s` (`70.3M` in `13.19s`) | **`~77 days`** | `tight_obstructed` (`19 ∤ ell`, `v_7(18!)=2 < 3`) + `budget` |
| 19 (18) | `19^2 = 361` | `2,2` (`4`) | **`5.62e12`** (`0.085`) | `0` (rare) | `7.77M/s` (`93.5M` in `12.04s`) | **`~8.4 days`** | `budget` (**`10.7×` smaller** than pre-O5 `6.0e13` estimate; feasible on multi-5090 fleet!) |
| 20 (19) | `5^3 = 125` | `2,2,5` (`20`) | `9.46e10` (`0.256`) | `1.01e12` | `2.27M/s` (`71.3M` in `31.37s`) | **`> months` (lift-bound)** | `budget` (`3.83B` lift prunes in `31.4s` for `267k` cover nodes) |
| 20 (19) | `7^3 = 343` | `2,2,5` (`20`) | `9.05e13` (`0.198`) | `0` (rare) | `4.67M/s` (`66.1M` in `14.16s`) | **`~224 days`** | `budget` |
| 20 (19) | `19^2 = 361` | `2,2,5` (`20`) | `1.56e14` (`0.103`) | `0` (rare) | `5.09M/s` (`91.0M` in `17.89s`) | **`~355 days`** | `budget` |
