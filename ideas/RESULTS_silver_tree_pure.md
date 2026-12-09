# Silver `tree-pure` (`s0 = n`) Port & Evaluation (`lr_tree_pure`)

**Date:** 2026-12-09  
**Binary:** [`tools/solver/src/bin/lr_tree_pure.rs`](../tools/solver/src/bin/lr_tree_pure.rs) (standalone Rust binary, zero edits to `main.rs`, `solver.rs`, `cert.rs`, or `Cargo.toml`)  
**Host:** Apple M5 Max (macOS arm64, capped at `--threads 4`)  
**Unit Tests:** `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure` — **4/4 PASS** (`0` warnings, `4.97s`)

---

## 1. Architecture Summary

`lr_tree_pure` ports David H. Silver's `tree-pure` (`s0 = n`) small-prime lifting engine from `DyadicHorn.lean`, `K18Sieve.lean`, and `ProductionRoutes.lean`:

1. **Proposition 2.5 `DyadicHorn` Level-1 Filter (`N < q < 2N`, Band-1):**
   - For any odd prime `q` in the Band-1 window `N < q < 2N` (`N = n + 1`, `h = (q - 1)/2 <= n`), computes `R = {r ∈ {1, 3} : r * N < 2q}` and enumerates all Horn-closed parity assignments `(M, E)` on `X_q` via unit-propagating backtracking, enforcing `(∀ r ∈ R, rx ∈ E) ⇒ 2x ∈ E` on pure classes, `M ∪ E ≠ ∅`, and primitivity (`M ≠ ∅ ∨ E ≠ X_q`).
   - Deduplicates all primitive level-`2q` survivors into exact Burnside unit orbits under `G_{2q} = (Z/2qZ)^× ⋉ ({±1}^n ⋊ S_n)`.
2. **Inclusion-Minimal Level-1 Cover Enumerator (`q > 2N`, Band-2+):**
   - Enumerates unit-orbit representatives of inclusion-minimal covers `C ⊆ X_q` with `1 ∈ C` and `|C| <= n` (`s0 = n`) via MRV branching over 256-bit masks (`Mask256`).
3. **Canonical-Parent Dyadic Lift Tree (`PrimeLiftTree`, adaptive `2^j` lifting):**
   - **Universal `O(n^2 log n)` Canonicalizer:** Exploits the `G_M`-invariance of the minimum 2-adic valuation `a_min = min_i v_2(w_i)` with precomputed modular-inverse tables `InvTables`, independent of `M = 2^e q`.
   - **Zero-Division Bitmask SAT-Enum Lifter (`M → 2M`):** Uses the exact odd-time identity `dist_mod(t(v + m), 2m) = m - dist_mod(tv, 2m)` with additive stepping (zero divisions, zero multiplications), `u = 1 + M` symmetry breaking (`δ_{first_odd} = 0`), duplicate-value symmetry (`δ_i <= δ_{i+1}`), in-place swap-remove active-clause unit propagation, and single-child canonicalization skipping.
   - **Closure Rules:** `divLeaf 2` (all-even), `closedLeaf d` (weighted shift `W` across all `d | 2^e`), and `tightLeaf` (`Tight K Q0` / `HypTightH`, plus secondary sporadic bases `U13*`, `U19*`).
   - **Lock-free Parallelism:** Because `G_{2M}` projects surjectively onto `G_M`, distinct canonical orbits at level `M` have disjoint child orbit sets at level `2M`, enabling lock-free parallel DFS across top-level orbits (`<= 4` threads).

---

## 2. Exact Reproduction of Silver's `k = 19, q = 37` Trace

Command:
```bash
./tools/solver/target/release/lr_tree_pure 18 37 --threads 4 --timeout-ms 12000 --trace
```

| Stage | Silver `k18` (`DyadicHorn.lean` / `mt-37-s18-0of1`) | `lr_tree_pure` (4T) | Match |
|---|---|---|---|
| Band-1 Horn words (`E ≠ ∅`) | `16,156` (of `2^18 = 262,144`) | `16,156` | **EXACT** |
| Primitive Burnside unit orbits at `2q = 74` | `905` | `905` | **EXACT** |
| Canonical orbits at `4q = 148` | — | `871,850` | — |
| Canonical orbits at `8q = 296` | — | `963,406` | — |
| Canonical orbits at `16q = 592 >= 325` | closes to single tight orbit `(1..18)` | `75` orbits → **1 tight orbit `[1..18]`** | **EXACT** |
| Non-tight survivors | `0` | `0` (`tightLeaf = 1`) | **EXACT** |
| Verdict & Wall Time | `TREE CLOSED; PRIME CERTIFIED` | **`TIGHT` in `2.85s`** (vs `lr-solver` CPU+GPU `TIMEOUT` 12.00s) | **CLOSED** |

---

## 3. Parity Cross-Check vs. `lr-solver` (`k = 12..16`)

All runs at `--threads 4 --timeout-ms 12000`; `lr-solver` uses production flags (`LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1`, chain `2,2,2,2`).

| Case | `lr_tree_pure` (4T) | `lr_tree_pure` Details | `lr-solver` CPU (4T) | Speedup / Notes |
|---|---|---|---|---|
| `k=12 (n=11) p=23` | **`TIGHT` 2.48ms** | `331w / 30orb`, tight `[1..11]` at `8*23=184` | `SURVIVOR` 38.25ms (tight `[1..11]`) | **15.4× faster** |
| `k=12 (n=11) p=19` | **`TIGHT` 138.66ms** | `2,037w / 2,032orb`, `wshift=19`, tight at `8*19=152` | `SURVIVOR` 112.34ms (needs `2^5`) | Closes `2^5` survivors |
| `k=13 (n=12) p=23` | **`TIGHT` 81.78ms** | `631w / 630orb`, `wshift=1`, tight at `8*23=184` | `SURVIVOR` 321.75ms (needs `2^6`) | **3.9× faster**, closes `2^6` |
| `k=14 (n=13) p=23` | **`TIGHT` 1.61s** | `6,719w / 6,713orb`, `wshift=23`, tight `(1..13)` & `U13*` | `SURVIVOR` 1.05s (needs `2^5`) | Closes both tight orbits + `2^5` |
| `k=15 (n=14) p=29` | **`TIGHT` 34.81ms** | `2,019w / 148orb`, tight `[1..14]` at `8*29=232` | `SURVIVOR` 2.39s (tight `[1..14]`) | **68.6× faster** |
| `k=16 (n=15) p=29` | **`EMPTY` 2.59s** | `3,638w / 3,637orb`, `wshift=1`, `0` survivors | `SURVIVOR` 3.23s (needs `2^5`) | Closes `2^5` cleanly |
| `k=16 (n=15) p=31` | **`TIGHT` 86.35ms** | `2,747w / 186orb`, tight `[1..15]` at `8*31=248` | `EMPTY` 7.28s (at `16*31=496`) | **84.3× faster** (exact parity: `16 \| 496`) |

---

## 4. Head-to-Head `scripts/bench_vs_silver.py` (`tree-pure` Regime, `k = 19`)

Command:
```bash
python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 12000 --regimes tree-pure \
  --solver-dir tools/solver/target/release
```

| Case (`k, p, steps, slice`) | Silver `k18` Ref | `lr-solver` CPU (4T) | `lr-solver` GPU (4T+Metal) | `lr_tree_pure` (4T) | Notes |
|---|---|---|---|---|---|
| `k=19 p=31` (`2^6`, `full`) | `tree-pure` (`2^7` fleet) | `TIMEOUT` 12.00s (n=3, l1=1) | `TIMEOUT` 12.00s (n=151, l1=1) | `TIMEOUT` 12.00s (n=6.33M, l1=740.7k) | `d=3` (`753,111w / 740,681orb` at `2q`, fleet-scale) |
| **`k=19 p=37`** (`2^4`, `full`) | `tree-pure` (`16,156w/905orb`) | `TIMEOUT` 12.00s (n=1, l1=1) | `TIMEOUT` 12.00s (n=1, l1=1) | **`TIGHT` 2.85s** (n=1.84M, l1=905) | **Full closure; exact Silver trace** |
| `k=19 p=53` (`2^4`, `full`) | `tree-pure` (fleet) | `SURVIVOR` 1.84s (n=27, l1=1) | `SURVIVOR` 3.24s (n=10.3k, l1=4) | `TIMEOUT` 12.01s (n=36.62M, l1=60) | `60` minimal covers (`s=13..18`, `d<=5`) |
| `k=19 p=71` (`2^4`, `full`) | `tree-pure` (fleet) | `TIMEOUT` 12.00s (n=312, l1=876) | `SURVIVOR` 10.34s (n=100.2k, l1=623) | `TIMEOUT` 12.02s (n=42.83M, l1=15.8k) | `15,839` minimal covers (`s=12..18`, `d<=6`) |
| `k=19 p=73` (`2^4`, `full`) | `tree-pure` (fleet) | `TIMEOUT` 12.00s (n=475, l1=1.3k) | `TIMEOUT` 12.00s (n=84.8k, l1=1.4k) | `TIMEOUT` 12.02s (n=30.87M, l1=20.8k) | `20,755` minimal covers (`s=12..18`, `d<=6`) |

*Note on `p ∈ {31, 53, 71, 73}`:* Consistent with Silver's `k18` ledger (`03_k18_bounds_and_ledger.tex`), `q = 37` is the unique `d = 0` single-unit (`mt-37-s18-0of1`) Band-1 prime at `k = 19` and closes in `2.85s`, whereas `{31, 53, 71, 73}` have free-coordinate deficits `d = 3..6` (`740,681` level-`2q` orbits for `q = 31`; `60 / 15,839 / 20,755` minimal covers with `d <= 5..6` for `{53, 71, 73}`) and required multi-unit fleet runs in Silver's proof.

---

## 5. Band-1 Probes Across `k = 17, 18, 19, 20, 21` & Nat Savings

Probing Band-1 top primes (`N < q < 2N`, small deficit `d = n - (q - 1)/2`) at `--threads 4`:

| `k` (`n`) | Prime `q` | Deficit `d` | `Q0` | Horn Words | `2q` Orbits | Verdict / Progress | Wall Time | Tight Orbit | Nat Value `ln(q)` |
|---|---|---|---|---|---|---|---|---|---|
| `k=17` (`16`) | **`31`** | `1` | `257` | `5,231` | `5,230` | **`TIGHT` (CLOSED)** | **7.64s** | `[1..16]` at `16*31=496` | **`+3.4340` nats** |
| `k=17` (`16`) | `29` | `2` | `257` | `50,528` | `47,281` | `96.2%` (`45,490/47,281`, `0` surv) | 25.00s (~26s est.) | `[1..16]` at `16*29=464` | `+3.3673` nats |
| `k=18` (`17`) | `31` | `2` | `336` | `75,553` | `75,545` | `28.4%` (`21,453/75,545`, `0` surv) | 12.00s (~42s est.) | — | `+3.4340` nats |
| **`k=19` (`18`)** | **`37`** | **`0`** | **`325`** | **`16,156`** | **`905`** | **`TIGHT` (CLOSED)** | **2.85s** | **`[1..18]` at `16*37=592`** | **`+3.6109` nats** |
| `k=20` (`19`) | `37` | `1` | `381` | `29,437` | `29,436` | `8.7%` (`2,569/29,436`, `0` surv) | 12.00s (~2.3m est.) | — | `+3.6109` nats |
| **`k=21` (`20`)** | **`41`** | **`0`** | **`421`** | **`45,167`** | **`2,272`** | **`TIGHT` (CLOSED)** | **34.24s** | **`[1..20]` at `16*41=656`** | **`+3.7136` nats** |

### Key `k = 19..21` Nat Savings & Frontier Impact
- **`k = 19` (`q = 37`):** Closes cleanly in **2.85s** on 4 CPU threads (**`+3.6109` nats**), replacing a complete `TIMEOUT` in baseline `lr-solver` (CPU + Metal GPU).
- **`k = 20` (`q = 37`, `d = 1`):** Only `29,436` Burnside orbits at `2*37 = 74` (`~2.3` minutes on 4T, or `~30s` on 16T) for **`+3.6109` nats** — directly harvestable at `k = 20` where every nat at the top of the sieve costs orders of magnitude more.
- **`k = 21` (`q = 41`, `d = 0`):** **First full `k = 21` Band-1 closure!** Closes all `45,167` Horn words / `2,272` Burnside orbits (`5.04M` at `4q`, `9.70M` at `8q`, `122` at `16q`) to the single tight orbit `[1..20]` at `16 * 41 = 656` in **34.24s** on 4 threads (**`+3.7136` nats**)!
