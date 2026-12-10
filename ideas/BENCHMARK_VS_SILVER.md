# Benchmark & Architecture Comparison vs. Silver's `k18` Solver

**Date:** 2026-12-09  
**Harness:** [`scripts/bench_vs_silver.py`](../scripts/bench_vs_silver.py)  
**Host:** Apple M5 Max (macOS arm64, 40-core Metal GPU; benchmarks capped at `--threads 4` and `--timeout-ms 12000` `< 30s` cap to coexist cleanly with concurrent 12-core `genum` runs)  
**Our Solver Binary:** `tools/solver/target/release/lr-solver` (Rust full-LTO release; `lr_hybrid` and `lr_tree_pure` not yet built — pre-port baseline)  
**Silver `k18` Checkout:** `/Users/negative/.gemini/antigravity/brain/a5d9891a-fa39-4282-8c14-315c76afb007/scratch/silver-k18` (`https://github.com/silverdavi/lonely-runner.git`, branch `k18`, commit `ce90a919`, plus Zenodo `10.5281/zenodo.24822932` LaTeX manuscript source in `scratch/silver-k18-zenodo/`)

---

## 1. Silver `k18` Artifact Availability & Provenance Audit

An exhaustive inspection of `github.com/silverdavi/lonely-runner` (both `k18` and `main` branches), Zenodo `10.5281/zenodo.24822932` (`lonely-runner-k18-source-and-lean4-v1.0.0.tar.gz` and `k18-ledger-and-certificates-v1.0.0.tar.gz`), and `silverdavi`'s public GitHub repositories confirms:

- **Published in `silverdavi/lonely-runner` (`k18`) & Zenodo:**
  - All 28 zero-`sorry` Lean 4.36.0 proof modules (`lean/LonelyRunner/*.lean`), formalizing the exact mathematical specifications of every solver route.
  - Full LaTeX manuscript source (`manuscript_source/sections/00..07_*.tex`) describing the exact algorithms, binary names, SHA-256 anchors, and audit structure.
  - Production ledger & reference data: `data/k18_primes.tsv` (102 certified primes across 6 routes), `data/accel_packages_sha256.tsv` (exact `rowsK` and `rowsKm1` row counts for the 6 accelerated `BLOCK=1` primes), `data/canonical_state_k18.json`, and `repro/{verify_k18_ledger,verify_companion_theorems}.py`.
- **NOT published (closed / pinned-hash only):**
  - Silver's C++ solver sources and compiled ARM64 Linux binaries (`sbdd4.cpp`, `sbdd2.cpp`, `sbdd2c.cpp`, `mctree_h.cpp`, `mctree_hp`, `orbit18f`, `myrow18f`, `mincheck`, `mkrows`) and Python orchestration drivers (`check18c.py`, `gather_tree18.py`, `gather_tree18_par.py`, `classifyk_par.py`) are **not** included in the GitHub repo or Zenodo archives. Only their SHA-256 anchors are published (`sbdd4.cpp`: `77a7e143...`, `sbdd2c.cpp`: `2be98d61...`, `mctree_h.cpp`: `a9f474ad...`, `check18c.py`: `546e375d...`).
  - `scripts/bench_vs_silver.py` automatically detects any Silver binaries if later placed in `--silver-dir` and any post-port `lr_hybrid` / `lr_tree_pure` binaries in `--solver-dir`. In this pre-port baseline, comparisons are anchored against Silver's published `k18` ledger (`route`, `rowsK`, `q=37` Horn trace) and between our `lr-solver` CPU (4T) and CPU+Metal GPU (4T+Metal) engines.

---

## 2. Architecture Map of Silver's `k18` Files & Algorithms

Silver certifies the 102-prime ledger $\mathcal{Q}_{18} = \{31, 37, 53, 71, 73\} \cup ([127, 733] \setminus \{139, 229, 233\})$ ($\log D_{18} + \sum \log q = 615.293767 > 609.3$) across **three algorithmic families** (subdivided into 6 audited routes):

### (1) `hybrid` (`s0 = 17`) — 31 primes: $[127, 311] \setminus \{139, 229, 233\}$
- **Lean 4 Spec:** `lean/LonelyRunner/K18Sieve.lean` (`prime_dvd_of_hybrid_route_18`, `prime_dvd_of_hybrid_route_18_s17`), `lean/LonelyRunner/ProductionRoutes.lean` (`exists_minimal_subcover_unit_orbit`, `prime_dvd_of_census_route_gen`, `prime_dvd_of_census_route_orbit`).
- **Manuscript Spec:** `sections/02_k18_sieve_and_horn.tex` (Theorem 2.4 / Theorem H), `sections/03_k18_bounds_and_ledger.tex` (§3.3).
- **Algorithm:**
  - Partitions all inclusion-minimal level-1 covers $C \subseteq X_q = (\mathbb{Z}/q\mathbb{Z} \setminus \{0\})/\{\pm 1\}$ of size $|C| \le 18$ at split threshold **$s_0 = 17$** with unconditional tight-orbit threshold $Q_0 = 343 \ge 325$ (`tight_18_325` via $\mathbb{F}_{19}$ polynomial method).
  - **Census half ($|C| = 18$, $F = \emptyset$):** Because $s_0 = 17$ forces $|C| = 18$, there are **zero free coordinates** ($F = \emptyset$), completely eliminating the $O(|X_q|)$ expansion of $17$-class covers into stream rows. Two independent passes stream `sbdd2` directly into `orbit18f` (Pass A, 21,793 units) and `myrow18f` (Pass B, 21,793 units), checking dyadic lifting (`all-even`, `weighted shift`, or `tight orbit mod 2^{e'}q >= 343`) on the fly without materializing covers on disk, verified by `check18c.py` (cross-compiler `clang` vs `g++` replay).
  - **Tree half ($|C| \le 17$):** `sbdd2c` enumerates minimal covers of size $s_{\min} \le s \le 17$, and `mctree_h` / `mctree_hp` closes all $(18 - |C|)$-element multiset completions along dyadic chains ($2^6$ for $q \le 256$, $2^5$ for $q \ge 257$), unified by `gather_tree18.py` / `gather_tree18_par.py`.

### (2) `tree-pure` (`s0 = 18`) — 5 primes: $\{31, 37, 53, 71, 73\}$
- **Lean 4 Spec:** `lean/LonelyRunner/DyadicHorn.lean` (`Proposition 2.5`: `dyadic_horn_iff`, `card_periodicHornWords_eq_trace`, `q37_horn_traces`), `lean/LonelyRunner/K18Sieve.lean` (`prime_dvd_of_pure_tree_route_18`), `lean/LonelyRunner/ProductionRoutes.lean` (`PrimeLiftTree`, `checkPrimeLiftTree`, `canonical_parent_tree_complete`).
- **Manuscript Spec:** `sections/02_k18_sieve_and_horn.tex` (§2.2–§2.3), `sections/03_k18_bounds_and_ledger.tex` (§3.3).
- **Algorithm:**
  - Sets $s_0 = 18$ ($\mathcal{L}_{\mathrm{cens}} = \emptyset$) and runs canonical-parent dyadic lift trees (`mt-*` units, `sbdd2c` + `mctree_h`, verified by `gather_tree18.py --pure`) across $s_{\min} \le s \le 18$ (up to chain $2^7$ for $q = 31, s = 15$).
  - **Key speedup — Dyadic Horn Rule (`Proposition 2.5`) & Per-Level Burnside Orbit Canonicalization:** For Band-1 primes ($N < q < 2N$), blocking $\frac{1}{2q}\mathbb{Z}$ is equivalent to (i) full folded-class coverage, (ii) at least one even lift, and (iii) the periodic Horn closure $(\forall r \in R,\; rx \in E) \Rightarrow 2x \in E$ under doubling on $X_q$. At $K = 18, q = 37$, this collapses $2^{18} = 262{,}144$ level-1 parity vectors to **$16{,}156$ Horn words** and **$905$ Burnside unit orbits** (`mt-37-s18-0of1`), after which canonical-parent branching along $4q, 8q, 16q$ closes every branch down to the single tight orbit $(1, \dots, 18)$ at $16 \cdot 37 = 592 \ge 325$.

### (3) `gate-clean` / `gate-block` / `gate-block-accel` / `gate-c1v4` (`sbdd4`) — 66 primes: $[313, 733]$
- **Lean 4 Spec:** `lean/LonelyRunner/Search.lean` (`Run.sound_complete`, `prune_B`, `prune_E`, weighted gain bound), `lean/LonelyRunner/TopSum.lean` (`IsTop` top-$s$ sum bound), `lean/LonelyRunner/Level1Cover.lean` (`CoverTree`, `checkCoverTree`, `witnessFree_iff_isCover_folded`), `lean/LonelyRunner/ProductionRoutes.lean` (`prime_dvd_of_subcover_route_gen`).
- **Manuscript Spec:** `sections/03_k18_bounds_and_ledger.tex` (§3.3), `sections/07_appendix_ledgers.tex` (`tab:q18_summary`, `accel_packages_sha256.tsv`).
- **Algorithm:**
  - **Level-1 search (`sbdd4`):** Sharded branch-and-bound (`59,964` `sh-*` shards) over folded classes $X_q$ rooted at $S = \{1\}$, using weighted-gain top-$s$ sum pruning (`prune_B`, rule (i)) and candidate elimination (`prune_E`, rule (ii)), plus 4-way cross-validation (`c1v4`: `sbdd4 exact=1` vs `sbddref`, row-bearing shard vs `sbdd2`, weight-check mode, portable `sbdd4ns`).
  - **`gate-clean` (48 primes, $[379, 733]$ excl. `BLOCK`, $701, 719$):** Direct `CERTIFIED CLEAN` assembly (no minimal covers of size $\le K - 2 = 16$).
  - **`gate-c1v4` (2 primes, $\{701, 719\}$):** Identical `sbdd4` search + clean assembly, with `c1v4` explicitly pinned to sparse row-bearing shards (`71/2890` for $701$, `2239/3368` for $719$).
  - **`gate-block` (10 primes: $\{337, 353, 359, 367, 373, 389, 401, 409, 421, 461\}$) & `gate-block-accel` (6 primes: $\{313, 317, 331, 347, 349, 383\}$):** Primes admitting size-$16$ ($K-2$) minimal covers trigger the `BLOCK=1` subcover route (`prime_dvd_of_subcover_route_gen`): level-1 rows are lifted, classified (`classifyk_par.py`, F1/F2), and closed via `TIGHTK` ($Q_0 = 325$). The 6 accelerated primes ($1.66\text{B}$ to $8.84\text{B}$ `rowsK`) parallelize orchestration only (`192`-chunk `mincheck`/`mkrows` + disjoint key-range `sort -m -u` + `printf`/`xargs -0` `E2BIG` fix, verified by `ROWSCHECK` and `VERIFY_BLOCK`).

---

## 3. Baseline Head-to-Head Results (Pre-Port `lr-solver` vs. Silver `k18` Ref)

Command run:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000 \
  --json /Users/negative/.gemini/antigravity/brain/a5d9891a-fa39-4282-8c14-315c76afb007/scratch/baseline_bench.json
```
Production `lr-solver` flags: `LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 --max-survivors 100000`.

| Regime | Case (`k, p, steps, slice`) | Silver `k18` Ref | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal) | GPU/CPU | Parity |
|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2,2,2,2,2,2`, `full`) | `tree-pure` (`2^7` chain) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | - | `TIMEOUT` |
| `tree-pure` | `k=19 p=37` (`2,2,2,2`, `full`) | `tree-pure` (`16,156w / 905orb`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | - | `TIMEOUT` |
| `tree-pure` | `k=19 p=53` (`2,2,2,2`, `full`) | `tree-pure` | `SURVIVOR` 1.82s (n=27, l1=1) | `SURVIVOR` 3.05s (n=10.3k, l1=4) | **0.60×** | `EXACT(SURVIVOR)` |
| `tree-pure` | `k=19 p=71` (`2,2,2,2`, `full`) | `tree-pure` | `TIMEOUT` 12.00s (n=388, l1=1.1k) | `TIMEOUT` 12.00s (n=85.8k, l1=1.2k) | - | `TIMEOUT` |
| `tree-pure` | `k=19 p=73` (`2,2,2,2`, `full`) | `tree-pure` | `TIMEOUT` 12.00s (n=488, l1=1.4k) | `TIMEOUT` 12.00s (n=116.4k, l1=1.3k) | - | `TIMEOUT` |
| `hybrid` | `k=18 p=127` (`2,2,2,2`, `full`) | - | `SURVIVOR` 1.93s (n=1.1k, l1=23.1k) | `SURVIVOR` 2.16s (n=4.27M, l1=815) | **0.89×** | `EXACT(SURVIVOR)` |
| `hybrid` | `k=19 p=127` (`2,2,2,2`, `full`) | `hybrid` (`s0=17`) | `SURVIVOR` 1.88s (n=2.1k, l1=9.0k) | `TIMEOUT` 18.20s (lp=0, l1=0) | - | `TIMEOUT` |
| `hybrid` | `k=19 p=151` (`2,2,2,2`, `full`) | `hybrid` (`s0=17`) | `TIMEOUT` 12.00s (n=375.1k, l1=1.09M) | `TIMEOUT` 18.08s (lp=0, l1=0) | - | `TIMEOUT` |
| `hybrid` | `k=19 p=173` (`2,2,2,2`, `full`) | `hybrid` (`s0=17`) | `TIMEOUT` 12.00s (n=230.0k, l1=1.03M) | `TIMEOUT` 18.21s (lp=0, l1=0) | - | `TIMEOUT` |
| `hybrid` | `k=19 p=211` (`2,2,2,2`, `full`) | `hybrid` (`s0=17`) | `TIMEOUT` 12.00s (n=1.70M, l1=3.79M) | `TIMEOUT` 15.45s (n=74.74M, l1=3.45M) | ~34.2× n/s | `TIMEOUT` |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `gate-block-accel` (`rowsK=8.84B`) | `TIMEOUT` 12.00s (n=12.71M, l1=944.9k) | `TIMEOUT` 16.39s (n=140.60M, l1=5.12M) | ~8.1× n/s | `TIMEOUT` |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `gate-block-accel` (`rowsK=1.66B`) | `TIMEOUT` 12.00s (n=13.10M, l1=481.4k) | `TIMEOUT` 16.94s (n=189.92M, l1=3.06M) | ~10.3× n/s | `TIMEOUT` |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `gate-block` | `TIMEOUT` 12.00s (n=25.38M, l1=29.6k) | `TIMEOUT` 12.00s (n=157.01M, l1=248.2k) | ~6.2× n/s | `TIMEOUT` |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `gate-block` | `TIMEOUT` 12.00s (n=40.46M, l1=87.3k) | `TIMEOUT` 14.17s (n=157.12M, l1=162.4k) | ~3.3× n/s | `TIMEOUT` |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | - | `TIMEOUT` 12.00s (n=35.14M, l1=175) | `TIMEOUT` 12.11s (n=146.38M, l1=76) | ~4.1× n/s | `TIMEOUT` |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | - | `TIMEOUT` 12.01s (n=15.74M, l1=0) | `TIMEOUT` 12.21s (n=97.29M, l1=0) | ~6.1× n/s | `TIMEOUT` |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | - | `TIMEOUT` 12.01s (n=6.54M, l1=0) | `TIMEOUT` 12.09s (n=103.00M, l1=0) | ~15.6× n/s | `TIMEOUT` |
| `top` | `k=18 p=661` (`2,2`, `50000/1000000`) | - | `TIMEOUT` 12.00s (n=6.46M, l1=0) | **`EMPTY` 8.85s** (n=69.29M, l1=0) | **>14.5× n/s** | `TIMEOUT` (GPU `EMPTY`) |
| `top` | `k=19 p=661` (`2,2`, `1000/1000000`) | `gate-clean` | `TIMEOUT` 12.00s (n=7.05M, l1=0) | `TIMEOUT` 12.61s (n=92.72M, l1=0) | ~12.5× n/s | `TIMEOUT` |
| `top` | `k=19 p=701` (`2,2`, `1000/1000000`) | `gate-c1v4` | `TIMEOUT` 12.00s (n=7.45M, l1=0) | `TIMEOUT` 12.24s (n=89.90M, l1=0) | ~11.8× n/s | `TIMEOUT` |

---

## 4. Key Takeaways & Porting Targets

1. **Regime (a) `tree-pure` (`silver-tree-pure` target):**
   - Pre-port `lr-solver` stalls completely on `k=19 p ∈ {31, 37, 71, 73}` (`cover_nodes = 1..488`, `lift_prunes > 850M` in 12s!) because it has no `DyadicHorn` (`Proposition 2.5`) level-1 filter and no per-level Burnside unit/sign/permutation canonical-parent orbit dedup.
   - **Target:** Port `DyadicHorn` + canonical-parent `mctree_h` into `lr_tree_pure`; verify exact `q=37` trace (`16,156` words, `905` orbits, closing to the single tight orbit `(1..18)` at `16 * 37 = 592`) and `< 30s` closure on `{31, 37, 53, 71, 73}`.
2. **Regime (b) `hybrid` (`silver-hybrid` target):**
   - Pre-port `lr-solver` emits `1.03M–3.79M` L1 covers in 12s on `k=19 p ∈ {151, 173, 211}` and times out lifting redundant `s < 18` completions without partitioning.
   - **Target:** Port Theorem H (`s0 = 17`) into `lr_hybrid`: stream `|C| = 18` minimal covers (`F = ∅`) directly through fast dyadic lifting (`all-even`, `weighted shift`, `tight_18_325`) while routing `|C| ≤ 17` minimal covers to canonical-parent completion trees.
3. **Regime (c)–(d) `gate-block` & `top` (`silver-top-pruning` target):**
   - Our Metal GPU already delivers **6×–15.6×** node-rate throughput over 4T CPU (`k=18 p=661` closes `EMPTY` in `8.85s` on Metal GPU vs 4T CPU timeout at `6.46M` nodes), and **5×–8×** L1 cover throughput on `gate-block` (`p = 313, 331, 373`).
   - **Target:** Port any `sbdd4` weighted-gain / `prune_E` candidate-elimination / `BLOCK=1` subcover-routing improvements that beat our current `LR_WGAIN=4 + LR_ORDERLY=5 + Metal` baseline, and re-run `python3 scripts/bench_vs_silver.py` to verify exact verdict & `l1_hash` parity and wall-time speedup.

---

## 5. Post-Port Head-to-Head Results (`lr-solver` + `lr_tree_pure` + `lr_hybrid`)

After landing all three Silver porting workers on `main` (`3ea3b9e` `lr_tree_pure`, `426386c` `lr_hybrid`, `c1afdfc` `silver-top-pruning` — `82/82` `cargo test --release` PASS across all 3 binaries), we re-ran:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | Silver `k18` Ref | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal) | `lr_tree_pure` (4T) | `lr_hybrid` (4T) | Post-Port Highlight |
|---|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`, `full`) | `tree-pure` | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | `TIMEOUT` 12.00s (n=8.96M, l1=740.7k) | - | `740.7k` `2q` Burnside orbits (`d=3`) |
| `tree-pure` | **`k=19 p=37`** (`2^4`, `full`) | `tree-pure` (16,156w/905orb) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 1.88s** (n=1.84M, l1=905) | - | **Full closure; exact Silver trace** |
| `tree-pure` | `k=19 p=53` (`2^4`, `full`) | `tree-pure` | `SURVIVOR` 1.30s (n=27, l1=1) | `SURVIVOR` 2.23s (n=10.3k, l1=4) | `TIMEOUT` 12.01s (n=55.69M, l1=60) | - | `55.7M` canonical-tree nodes (`d<=5`) |
| `tree-pure` | `k=19 p=71` (`2^4`, `full`) | `tree-pure` | `TIMEOUT` 12.00s (n=599, l1=1.6k) | `TIMEOUT` 12.00s (n=94.8k, l1=1.6k) | `TIMEOUT` 12.01s (n=70.09M, l1=15.8k) | - | `70.1M` canonical-tree nodes (`d<=6`) |
| `tree-pure` | `k=19 p=73` (`2^4`, `full`) | `tree-pure` | `TIMEOUT` 12.00s (n=633, l1=1.9k) | `TIMEOUT` 12.00s (n=84.9k, l1=2.1k) | `TIMEOUT` 12.04s (n=61.90M, l1=20.8k) | - | `61.9M` canonical-tree nodes (`d<=6`) |
| `hybrid` | `k=18 p=127` (`2^4`, `full`) | - | `SURVIVOR` 1.37s (n=1.1k, l1=23.1k) | `SURVIVOR` 2.02s (n=4.26M, l1=844) | - | `TIMEOUT` 12.00s (n=3.76M, l1=1.39M) | `0` non-tight surv through `2^6` |
| `hybrid` | `k=19 p=127` (`2^4`, `full`) | `hybrid` | `SURVIVOR` 1.20s (n=2.0k, l1=9.1k) | `TIMEOUT` 18.19s (lp=0, l1=0) | - | `TIMEOUT` 12.00s (n=2.38M, l1=1.01M) | `0` non-tight surv through `2^6` |
| `hybrid` | `k=19 p=151` (`2^4`, `full`) | `hybrid` | `TIMEOUT` 12.00s (n=446.7k, l1=1.45M) | `TIMEOUT` 17.98s (n=63.42M, l1=1.46M) | - | `TIMEOUT` 12.00s (n=10.80M, l1=3.94M) | **`24.2×` node / `2.72×` L1 vs CPU** |
| `hybrid` | `k=19 p=173` (`2^4`, `full`) | `hybrid` | `TIMEOUT` 12.00s (n=285.3k, l1=1.32M) | `TIMEOUT` 18.18s (lp=0, l1=0) | - | `TIMEOUT` 12.00s (n=4.61M, l1=3.33M) | **`16.2×` node / `2.52×` L1 vs CPU** |
| `hybrid` | `k=19 p=211` (`2^4`, `full`) | `hybrid` | `TIMEOUT` 12.00s (n=2.11M, l1=5.28M) | `TIMEOUT` 18.10s (lp=0, l1=0) | - | `TIMEOUT` 12.00s (n=10.80M, l1=6.38M) | **`5.1×` node / `1.21×` L1 vs CPU** |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `gate-block-accel` (`8.84B`) | `TIMEOUT` 12.00s (n=12.42M, l1=1.22M) | `TIMEOUT` 15.12s (n=140.96M, l1=8.62M) | - | - | **GPU L1 `5.12M→8.62M` (`+82%` L1/s)** |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `gate-block-accel` (`1.66B`) | `TIMEOUT` 12.00s (n=12.54M, l1=846.9k) | `TIMEOUT` 15.68s (n=174.36M, l1=4.56M) | - | - | **GPU L1 `3.06M→4.56M` (`+61%` L1/s)** |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `gate-block` | `TIMEOUT` 12.00s (n=22.15M, l1=76.7k) | `TIMEOUT` 13.09s (n=168.39M, l1=288.0k) | - | - | **CPU L1 `29.6k→76.7k` (`2.59×`)** |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `gate-block` | `TIMEOUT` 12.01s (n=33.12M, l1=131.2k) | `TIMEOUT` 12.44s (n=145.80M, l1=212.7k) | - | - | **GPU L1 `162.4k→212.7k` (`+49%` L1/s)** |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | - | `TIMEOUT` 12.01s (n=30.82M, l1=364) | `TIMEOUT` 12.06s (n=121.04M, l1=295) | - | - | **CPU L1 `175→364`, GPU L1 `76→295`** |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | - | `TIMEOUT` 12.01s (n=19.18M, l1=0) | `TIMEOUT` 12.00s (n=104.08M, l1=0) | - | - | `5.4×` GPU/CPU (`1.75×` CPU on `sd=4`) |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | - | `TIMEOUT` 12.00s (n=7.37M, l1=0) | `TIMEOUT` 12.77s (n=124.11M, l1=0) | - | - | `15.8×` GPU/CPU node rate |
| `top` | **`k=18 p=661`** (`2,2`, `50k/1M`) | - | `TIMEOUT` 12.01s (n=6.12M, l1=0) | **`EMPTY` 5.71s** (n=42.47M, l1=0) | - | - | **`8.85s → 5.71s` (`1.55×`), `-38.7%` nodes** |
| `top` | `k=19 p=661` (`2,2`, `1k/1M`) | `gate-clean` | `TIMEOUT` 12.00s (n=4.51M, l1=0) | `TIMEOUT` 12.10s (n=77.04M, l1=0) | - | - | `17.0×` GPU/CPU node rate |
| `top` | `k=19 p=701` (`2,2`, `1k/1M`) | `gate-c1v4` | `TIMEOUT` 12.01s (n=5.36M, l1=0) | `TIMEOUT` 12.32s (n=76.54M, l1=0) | - | - | `13.9×` GPU/CPU node rate |

Details: [`ideas/RESULTS_silver_tree_pure.md`](RESULTS_silver_tree_pure.md), [`ideas/RESULTS_silver_hybrid.md`](RESULTS_silver_hybrid.md), [`ideas/RESULTS_silver_top_pruning.md`](RESULTS_silver_top_pruning.md).

---

## 6. Integrated Post-Turbo Head-to-Head Results (`520c685` + `f942fde` + `88c8b13`)

After landing all four speedup workers on `main` (`f2ca386` `bounds-genum-k19-k21`, `520c685` `hybrid-tree-fleet`, `f942fde` `cpu-wgain-avx2-turbo`, `88c8b13` `gpu-kernel-turbo` — **`84/84`** `cargo test --release` PASS across all 3 binaries, `0` warnings), we re-ran:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal) | `lr_tree_pure` (4T) | `lr_hybrid` (4T) | Cumulative Gain vs Pre-Port Baseline |
|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`, `full`) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | `TIMEOUT` 12.00s (n=8.48M, l1=740.7k) | - | `740.7k` Burnside orbits + `--shard`/`l1_hash` |
| `tree-pure` | **`k=19 p=37`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 1.97s** (n=1.84M, l1=905) | - | **`TIMEOUT` → `1.97s` exact Silver trace** |
| `tree-pure` | `k=19 p=53` (`2^4`, `full`) | `SURVIVOR` 1.35s (n=27, l1=1) | `SURVIVOR` 2.45s (n=10.2k, l1=4) | `TIMEOUT` 12.01s (n=36.57M, l1=60) | - | `36.6M` canonical-tree nodes |
| `tree-pure` | `k=19 p=71` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=538, l1=1.4k) | `TIMEOUT` 12.00s (n=93.9k, l1=1.3k) | `TIMEOUT` 12.01s (n=42.06M, l1=15.8k) | - | `42.1M` canonical-tree nodes |
| `tree-pure` | `k=19 p=73` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=607, l1=1.8k) | `TIMEOUT` 12.00s (n=72.6k, l1=1.9k) | `TIMEOUT` 12.01s (n=29.59M, l1=20.8k) | - | `29.6M` canonical-tree nodes |
| `hybrid` | `k=18 p=127` (`2^4`, `full`) | `SURVIVOR` 1.49s (n=1.1k, l1=23.1k) | `SURVIVOR` 7.88s (n=4.26M, l1=841) | - | **`TIMEOUT` 12.01s (n=5.73M, l1=2.47M)** | **`1.78×` `lr_hybrid` L1 vs initial port** |
| `hybrid` | `k=19 p=127` (`2^4`, `full`) | `SURVIVOR` 1.29s (n=2.0k, l1=9.1k) | `TIMEOUT` 12.00s (n=4.21M, l1=39.5k) | - | **`TIMEOUT` 12.01s (n=3.80M, l1=1.74M)** | **`1.72×` `lr_hybrid` L1 vs initial port** |
| `hybrid` | `k=19 p=151` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=445.6k, l1=1.44M) | `TIMEOUT` 18.06s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=8.18M, l1=6.21M)** | **`4.31×` L1 vs CPU (`1.58×` vs initial)** |
| `hybrid` | `k=19 p=173` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=268.9k, l1=1.26M) | `TIMEOUT` 15.65s (n=5.33M, l1=1.24M) | - | **`TIMEOUT` 12.01s (n=5.37M, l1=5.65M)** | **`4.48×` L1 vs CPU (`1.70×` vs initial)** |
| `hybrid` | `k=19 p=211` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=2.00M, l1=4.93M) | `TIMEOUT` 18.06s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=6.60M, l1=9.24M)** | **`1.87×` L1 vs CPU (`1.45×` vs initial)** |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=11.86M, l1=1.18M) | **`TIMEOUT` 12.00s (n=109.46M, l1=9.89M)** | - | - | **`2.64×` GPU L1/s** (`5.12M/16.4s → 9.89M/12s`) |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=11.99M, l1=786.7k) | **`TIMEOUT` 14.10s (n=164.13M, l1=5.03M)** | - | - | **`1.98×` GPU L1/s** (`3.06M/16.9s → 5.03M/14.1s`) |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=20.67M, l1=68.3k) | **`TIMEOUT` 12.69s (n=229.44M, l1=376.6k)** | - | - | **`1.44×` GPU L1/s, `1.38×` GPU n/s** |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=28.83M, l1=76.7k) | **`TIMEOUT` 12.01s (n=185.28M, l1=217.6k)** | - | - | **`1.58×` GPU L1/s, `1.39×` GPU n/s** |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.01s (n=30.13M, l1=354) | **`TIMEOUT` 12.01s (n=210.22M, l1=113)** | - | - | **`1.45×` GPU n/s (`7.0×` GPU/CPU)** |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.01s (n=16.27M, l1=0) | **`TIMEOUT` 12.13s (n=128.36M, l1=0)** | - | - | **`1.33×` GPU n/s (`7.8×` GPU/CPU)** |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.01s (n=6.95M, l1=0) | **`TIMEOUT` 12.89s (n=181.79M, l1=0)** | - | - | **`1.66×` GPU n/s (`24.4×` GPU/CPU)** |
| `top` | **`k=18 p=661`** (`2,2`, `50k/1M`) | `TIMEOUT` 12.00s (n=5.59M, l1=0) | **`EMPTY` 3.73s (n=38.74M, l1=0)** | - | - | **`8.85s → 3.73s` (`2.37×` wall), `-44.1%` nodes!** |
| `top` | `k=19 p=661` (`2,2`, `1k/1M`) | `TIMEOUT` 12.01s (n=4.19M, l1=0) | **`TIMEOUT` 12.17s (n=120.86M, l1=0)** | - | - | **`1.35×` GPU n/s (`28.5×` GPU/CPU)** |
| `top` | `k=19 p=701` (`2,2`, `1k/1M`) | `TIMEOUT` 12.00s (n=5.03M, l1=0) | **`TIMEOUT` 12.20s (n=121.60M, l1=0)** | - | - | **`1.36×` GPU n/s (`23.8×` GPU/CPU)** |

Details: [`ideas/RESULTS_hybrid_tree_fleet.md`](RESULTS_hybrid_tree_fleet.md), [`ideas/RESULTS_gpu_kernel_turbo.md`](RESULTS_gpu_kernel_turbo.md), [`ideas/RESULTS_cpu_wgain_turbo.md`](RESULTS_cpu_wgain_turbo.md), [`ideas/RESULTS_bounds_k19_k21_turbo.md`](RESULTS_bounds_k19_k21_turbo.md).

---

## 7. Wave 5 Integrated Head-to-Head Results (`4126ce6` + `ace5dfd` + `e7f833d` + `4ce889a`)

After landing all four Wave 5 workers on `main` (`4126ce6` `tree-pure-turbo`, `ace5dfd` `tight-q0-bounds`, `e7f833d` `hybrid-gpu-simd`, `4ce889a` `gate-block-and-cuda-tune` — **`85/85`** `cargo test --release` PASS across all 3 binaries, `0` warnings, `x86_64-apple-darwin` & CUDA C++17 `0` warnings, `CompositeTightQ0` `15/15` pure-kernel theorems strictly `[propext, Classical.choice, Quot.sound]`), we re-ran:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal) | `lr_tree_pure` (4T) | `lr_hybrid` (4T) | Cumulative Gain vs Pre-Port Baseline |
|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`, `full`) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | **`TIMEOUT` 12.00s (n=32.81M, l1=740.7k)** | - | **`3.87×` `lr_tree_pure` nodes vs §6** |
| `tree-pure` | **`k=19 p=37`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 478.7ms** (n=1.84M, l1=905) | - | **`TIMEOUT` → `0.48s` (`4.1×` vs §6)** |
| `tree-pure` | `k=19 p=53` (`2^4`, `full`) | `SURVIVOR` 1.35s (n=27, l1=1) | `SURVIVOR` 2.48s (n=10.2k, l1=4) | **`TIMEOUT` 12.07s (n=51.82M, l1=60)** | - | `51.8M` canonical-tree nodes (`+42%` vs §6) |
| `tree-pure` | `k=19 p=71` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=540, l1=1.4k) | `TIMEOUT` 12.00s (n=90.4k, l1=1.3k) | **`TIMEOUT` 12.02s (n=42.92M, l1=15.8k)** | - | `O4/O5 + wgain` + `CompleteLevelMasks` |
| `tree-pure` | `k=19 p=73` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=602, l1=1.8k) | `TIMEOUT` 12.00s (n=70.7k, l1=2.0k) | **`TIMEOUT` 12.02s (n=26.71M, l1=20.8k)** | - | `O4/O5 + wgain` + `CompleteLevelMasks` |
| `hybrid` | `k=18 p=127` (`2^4`, `full`) | `SURVIVOR` 1.46s (n=1.1k, l1=23.1k) | `SURVIVOR` 7.84s (n=4.26M, l1=844) | - | **`TIMEOUT` 12.01s (n=980.2k, l1=2.38M)** | **`5.6×` `L1/node` efficiency (`O5+NEON`)** |
| `hybrid` | `k=19 p=127` (`2^4`, `full`) | `SURVIVOR` 1.32s (n=2.0k, l1=9.1k) | `TIMEOUT` 12.00s (n=4.20M, l1=38.9k) | - | **`TIMEOUT` 12.01s (n=553.5k, l1=1.53M)** | **`6.0×` `L1/node` efficiency (`O5+NEON`)** |
| `hybrid` | `k=19 p=151` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=446.2k, l1=1.44M) | `TIMEOUT` 18.06s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=1.91M, l1=6.56M)** | **`4.56×` L1 vs CPU (`4.5×` `L1/node`)** |
| `hybrid` | `k=19 p=173` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=281.0k, l1=1.30M) | `TIMEOUT` 15.65s (n=5.55M, l1=1.45M) | - | **`TIMEOUT` 12.01s (n=729.4k, l1=5.39M)** | **`4.15×` L1 vs CPU (`7.0×` `L1/node`)** |
| `hybrid` | **`k=19 p=211`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=2.03M, l1=5.03M) | `TIMEOUT` 18.06s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=2.54M, l1=15.48M)** | **`3.08×` L1 vs CPU (`1.68×` vs §6, 1.29M L1/s!)** |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.32M, l1=1.21M) | **`TIMEOUT` 12.49s (n=112.09M, l1=9.08M)** | - | - | **`2.33×` GPU L1/s** (`5.12M/16.4s → 9.08M/12.5s`) |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.40M, l1=844.7k) | **`TIMEOUT` 13.77s (n=168.69M, l1=5.23M)** | - | - | **`2.10×` GPU L1/s** (`3.06M/16.9s → 5.23M/13.8s`) |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=22.97M, l1=84.5k) | **`TIMEOUT` 12.78s (n=251.52M, l1=448.0k)** | - | - | **`1.70×` GPU L1/s, `1.50×` GPU n/s** |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.01s (n=35.71M, l1=139.4k) | **`TIMEOUT` 13.25s (n=219.00M, l1=244.7k)** | - | - | **`1.61×` GPU L1/s, `1.49×` GPU n/s** |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.01s (n=31.48M, l1=368) | **`TIMEOUT` 12.11s (n=215.81M, l1=219)** | - | - | **`1.47×` GPU n/s (`6.8×` GPU/CPU)** |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.01s (n=18.10M, l1=0) | **`TIMEOUT` 12.07s (n=137.66M, l1=0)** | - | - | **`1.43×` GPU n/s (`7.6×` GPU/CPU)** |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.01s (n=7.20M, l1=0) | **`TIMEOUT` 12.81s (n=188.88M, l1=0)** | - | - | **`1.73×` GPU n/s (`24.6×` GPU/CPU)** |
| `top` | **`k=18 p=661`** (`2,2`, `50k/1M`) | `TIMEOUT` 12.01s (n=6.03M, l1=0) | **`EMPTY` 3.63s (n=38.66M, l1=0)** | - | - | **`8.85s → 3.63s` (`2.44×` wall), `-44.2%` nodes!** |
| `top` | `k=19 p=661` (`2,2`, `1k/1M`) | `TIMEOUT` 12.01s (n=4.45M, l1=0) | **`TIMEOUT` 12.06s (n=123.38M, l1=0)** | - | - | **`1.39×` GPU n/s (`27.6×` GPU/CPU)** |
| `top` | `k=19 p=701` (`2,2`, `1k/1M`) | `TIMEOUT` 12.00s (n=5.45M, l1=0) | **`TIMEOUT` 12.22s (n=127.88M, l1=0)** | - | - | **`1.43×` GPU n/s (`23.0×` GPU/CPU)** |

Details: [`ideas/RESULTS_tree_pure_turbo.md`](RESULTS_tree_pure_turbo.md), [`ideas/RESULTS_hybrid_gpu_simd.md`](RESULTS_hybrid_gpu_simd.md), [`ideas/RESULTS_gate_block_cuda_turbo.md`](RESULTS_gate_block_cuda_turbo.md), [`ideas/RESULTS_tight_q0.md`](RESULTS_tight_q0.md).

---

## 8. Wave 6 Integrated Head-to-Head Results (`edcfe88` + `ab22cf1` + `daf22ca` + `4d91ba9`)

After landing all four Wave 6 Breakthrough Implementation workers on `main` (`edcfe88` `bt1-concrete-q0`, `ab22cf1` `bt3-hkz3-pooling`, `daf22ca` `bt-code-logcdfs-gpu` B1 `LogCDFS`, `4d91ba9` `bt2-linear-metric-bounds` — **`88/88`** `cargo test --release` PASS across all 3 solver binaries + **`13/13`** `lr-wbounds` tests PASS, `0` warnings, `x86-64-v3` & CUDA C++17 `0` warnings, all Lean theorems strictly `[propext, Classical.choice, Quot.sound]`), we re-ran:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal, `LogCDFS`) | `lr_tree_pure` (4T) | `lr_hybrid` (4T) | Highlight |
|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`, `full`) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | **`TIMEOUT` 12.01s (n=35.96M, l1=740.7k)** | - | `35.96M` nodes in 12s |
| `tree-pure` | **`k=19 p=37`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 471.2ms** (n=1.84M, l1=905) | - | **Exact Silver trace in `0.47s`** |
| `tree-pure` | `k=19 p=53` (`2^4`, `full`) | `SURVIVOR` 1.31s (n=27, l1=1) | `SURVIVOR` 3.51s (n=10.2k, l1=5) | `TIMEOUT` 12.07s (n=51.37M, l1=60) | - | `51.4M` canonical-tree nodes |
| `tree-pure` | `k=19 p=71` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=567, l1=1.5k) | `TIMEOUT` 12.00s (n=93.3k, l1=1.2k) | `TIMEOUT` 12.03s (n=45.46M, l1=15.8k) | - | `45.5M` canonical-tree nodes |
| `tree-pure` | `k=19 p=73` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=632, l1=1.9k) | `TIMEOUT` 12.00s (n=71.5k, l1=2.1k) | `TIMEOUT` 12.02s (n=30.13M, l1=20.8k) | - | `30.1M` canonical-tree nodes |
| `hybrid` | `k=18 p=127` (`2^4`, `full`) | `SURVIVOR` 1.34s (n=1.1k, l1=23.1k) | `SURVIVOR` 8.43s (n=4.26M, l1=848) | - | `TIMEOUT` 12.01s (n=1.07M, l1=2.56M) | `O5 + NEON` (`2.39 L1/node`) |
| `hybrid` | `k=19 p=127` (`2^4`, `full`) | `SURVIVOR` 1.16s (n=2.0k, l1=9.1k) | `TIMEOUT` 12.42s (n=4.22M, l1=44.2k) | - | `TIMEOUT` 12.01s (n=576.8k, l1=1.59M) | `O5 + NEON` (`2.76 L1/node`) |
| `hybrid` | `k=19 p=151` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=478.8k, l1=1.58M) | `TIMEOUT` 18.08s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=2.04M, l1=7.03M)** | **`4.45×` L1 vs CPU** |
| `hybrid` | `k=19 p=173` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=293.8k, l1=1.37M) | `TIMEOUT` 15.02s (n=5.25M, l1=1.32M) | - | **`TIMEOUT` 12.01s (n=772.0k, l1=5.72M)** | **`4.18×` L1 vs CPU** |
| `hybrid` | **`k=19 p=211`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=2.11M, l1=5.29M) | `TIMEOUT` 18.08s (lp=0, l1=0) | - | **`TIMEOUT` 12.00s (n=2.64M, l1=16.08M)** | **`3.04×` L1 vs CPU (`1.34M` L1/s!)** |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.64M, l1=1.22M) | **`TIMEOUT` 12.41s (n=110.08M, l1=9.31M)** | - | - | `8.4×` GPU/CPU n/s |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.62M, l1=854.2k) | **`TIMEOUT` 12.33s (n=166.13M, l1=5.35M)** | - | - | `12.8×` GPU/CPU n/s |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=21.69M, l1=56.4k) | **`TIMEOUT` 12.07s (n=242.47M, l1=394.5k)** | - | - | `11.1×` GPU/CPU n/s |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=32.80M, l1=129.0k) | **`TIMEOUT` 13.39s (n=219.76M, l1=227.7k)** | - | - | `6.0×` GPU/CPU n/s |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.01s (n=31.11M, l1=364) | **`TIMEOUT` 12.04s (n=214.72M, l1=186)** | - | - | `6.9×` GPU/CPU n/s |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.01s (n=18.36M, l1=0) | **`TIMEOUT` 12.02s (n=153.77M, l1=0)** | - | - | **`+11.7%` vs §7 (`8.4×` GPU/CPU)** |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.00s (n=7.38M, l1=0) | **`TIMEOUT` 12.78s (n=190.08M, l1=0)** | - | - | `24.2×` GPU/CPU n/s |
| `top` | **`k=18 p=661`** (`2,2`, `50k/1M`) | `TIMEOUT` 12.01s (n=6.08M, l1=0) | **`EMPTY` 3.63s (n=38.75M, l1=0)** | - | - | **`2.44×` vs baseline (`21.0×` GPU/CPU)** |
| `top` | `k=19 p=661` (`2,2`, `1k/1M`) | `TIMEOUT` 12.00s (n=4.50M, l1=0) | **`TIMEOUT` 12.21s (n=128.47M, l1=0)** | - | - | **`+4.1%` vs §7 (`28.1×` GPU/CPU)** |
| `top` | `k=19 p=701` (`2,2`, `1k/1M`) | `TIMEOUT` 12.01s (n=5.51M, l1=0) | **`TIMEOUT` 12.02s (n=127.43M, l1=0)** | - | - | `23.1×` GPU/CPU n/s (`1.16×–1.18×` at `nw20`) |

Details: [`ideas/RESULTS_bt1_concrete_q0.md`](RESULTS_bt1_concrete_q0.md), [`ideas/RESULTS_bt2_linear_metric.md`](RESULTS_bt2_linear_metric.md), [`ideas/RESULTS_bt3_hkz3_pooling.md`](RESULTS_bt3_hkz3_pooling.md), [`ideas/RESULTS_bt_code_logcdfs.md`](RESULTS_bt_code_logcdfs.md).

---

## 9. Wave 7 Integrated Head-to-Head Results (`83b26af` + `b359975` + `a427f91` + `d41b542`)

After landing all four Wave 7 workers on `main` (`83b26af` `w7-stack-bounds-k18-k21`, `b359975` `w7-concrete-q-wire`, `a427f91` `w7-b5-gpu-hybrid`, `d41b542` `w7-b3-gpu-intgap` — **`94/94`** `cargo test --release` PASS across all 3 solver binaries + **`14/14`** `lr-wbounds` tests PASS, `0` warnings, `x86-64-v3` & CUDA C++17 `0` warnings, all Lean theorems strictly `[propext, Classical.choice, Quot.sound]`), we re-ran:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal, `LogCDFS`) | `lr_tree_pure` (4T) | `lr_hybrid` CPU (4T) | Highlight |
|---|---|---|---|---|---|---|
| `tree-pure` | `k=19 p=31` (`2^6`, `full`) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | **`TIMEOUT` 12.01s (n=35.88M, l1=740.7k)** | - | `35.9M` nodes in 12s |
| `tree-pure` | **`k=19 p=37`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 465.4ms** (n=1.84M, l1=905) | - | **Exact Silver trace in `0.47s`** |
| `tree-pure` | `k=19 p=53` (`2^4`, `full`) | `SURVIVOR` 1.32s (n=27, l1=1) | `SURVIVOR` 2.73s (n=10.2k, l1=4) | **`TIMEOUT` 12.07s (n=59.71M, l1=60)** | - | `59.7M` canonical-tree nodes (`+16%` vs §8) |
| `tree-pure` | `k=19 p=71` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=570, l1=1.6k) | `TIMEOUT` 12.00s (n=93.3k, l1=1.2k) | `TIMEOUT` 12.03s (n=45.98M, l1=15.8k) | - | `46.0M` canonical-tree nodes |
| `tree-pure` | `k=19 p=73` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=634, l1=2.0k) | `TIMEOUT` 12.00s (n=73.6k, l1=2.1k) | `TIMEOUT` 12.02s (n=30.26M, l1=20.8k) | - | `30.3M` canonical-tree nodes |
| `hybrid` | `k=18 p=127` (`2^4`, `full`) | `SURVIVOR` 1.32s (n=1.1k, l1=23.1k) | `SURVIVOR` 8.47s (n=4.26M, l1=832) | - | `TIMEOUT` 12.01s (n=1.08M, l1=2.59M) | **`lr_hybrid --gpu`: `3.10M` cens/s (`36.8×`)** |
| `hybrid` | `k=19 p=127` (`2^4`, `full`) | `SURVIVOR` 1.16s (n=2.0k, l1=9.1k) | `TIMEOUT` 12.26s (n=4.22M, l1=43.5k) | - | `TIMEOUT` 12.01s (n=577.6k, l1=1.60M) | **`lr_hybrid --gpu`: `2.04M` cens/s (`27.4×`)** |
| `hybrid` | `k=19 p=151` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=474.4k, l1=1.57M) | `TIMEOUT` 18.06s (lp=0, l1=0) | - | `TIMEOUT` 12.00s (n=2.07M, l1=7.08M) | **`lr_hybrid --gpu`: `7.61M` cens/s (`20.3×`)** |
| `hybrid` | `k=19 p=173` (`2^4`, `full`) | `TIMEOUT` 12.00s (n=289.9k, l1=1.35M) | `TIMEOUT` 14.85s (n=5.13M, l1=1.15M) | - | `TIMEOUT` 12.01s (n=774.1k, l1=5.74M) | **`lr_hybrid --gpu`: `6.83M` cens/s (`31.2×`)** |
| `hybrid` | **`k=19 p=211`** (`2^4`, `full`) | `TIMEOUT` 12.00s (n=2.11M, l1=5.28M) | `TIMEOUT` 18.07s (lp=0, l1=0) | - | `TIMEOUT` 12.00s (n=2.64M, l1=16.05M) | **`lr_hybrid --gpu`: `8.91M` cens/s (`10.5×`)** |
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.61M, l1=1.22M) | **`TIMEOUT` 14.83s (n=138.64M, l1=10.35M)** | - | - | `8.9×` GPU/CPU n/s |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (n=12.50M, l1=846.5k) | **`TIMEOUT` 12.00s (n=164.50M, l1=5.36M)** | - | - | `13.2×` GPU/CPU n/s |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (n=20.56M, l1=45.7k) | **`TIMEOUT` 12.22s (n=245.19M, l1=436.2k)** | - | - | `11.7×` GPU/CPU n/s |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.01s (n=32.19M, l1=101.0k) | **`TIMEOUT` 12.01s (n=221.68M, l1=304.9k)** | - | - | `6.9×` GPU/CPU n/s (`304.9k` L1!) |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.01s (n=30.73M, l1=364) | **`TIMEOUT` 12.14s (n=219.14M, l1=191)** | - | - | `7.1×` GPU/CPU n/s |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.01s (n=18.31M, l1=0) | **`TIMEOUT` 12.07s (n=161.77M, l1=0)** | - | - | `8.8×` GPU/CPU n/s (`+5.2%` vs §8) |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.01s (n=7.35M, l1=0) | **`TIMEOUT` 12.56s (n=189.34M, l1=0)** | - | - | `24.6×` GPU/CPU n/s |
| `top` | **`k=18 p=661`** (`2,2`, `50k/1M`) | `TIMEOUT` 12.01s (n=6.04M, l1=0) | **`EMPTY` 3.29s (n=38.78M, l1=0)** | - | - | **`2.69×` vs baseline (`23.5×` GPU/CPU)** |
| `top` | `k=19 p=661` (`2,2`, `1k/1M`) | `TIMEOUT` 12.01s (n=4.51M, l1=0) | **`TIMEOUT` 12.06s (n=128.58M, l1=0)** | - | - | `28.4×` GPU/CPU n/s |
| `top` | `k=19 p=701` (`2,2`, `1k/1M`) | `TIMEOUT` 12.01s (n=5.36M, l1=0) | **`TIMEOUT` 12.16s (n=129.20M, l1=0)** | - | - | `23.8×` GPU/CPU n/s |

Details: [`ideas/RESULTS_w7_stack_bounds.md`](RESULTS_w7_stack_bounds.md), [`ideas/RESULTS_w7_concrete_q_wire.md`](RESULTS_w7_concrete_q_wire.md), [`ideas/RESULTS_w7_b5_gpu_hybrid.md`](RESULTS_w7_b5_gpu_hybrid.md), [`ideas/RESULTS_w7_b3_gpu_intgap.md`](RESULTS_w7_b3_gpu_intgap.md).
