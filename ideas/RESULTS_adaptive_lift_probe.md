# Adaptive Mixed-Prime Leaf Lifting & Exact Coupled Multi-Divisor `WShift` Probe (`k = 18, 19` Cherries: `p = 53, 71`)

**Worker:** `cherry-adaptive-lift`  
**Strictly Owned Deliverables:**
- [`ideas/RESULTS_adaptive_lift_probe.md`](RESULTS_adaptive_lift_probe.md)
- [`scripts/probe_adaptive_lift.py`](../scripts/probe_adaptive_lift.py)

*(Zero edits to repo `tools/solver/**`, Lean files, or `tools/fleet/fleet.db`. All solver prototyping ran out-of-tree in `/tmp/adaptive_lift_probe` capped to `--threads 4`.)*

---

## 1. Executive Summary & Clear GO / NO-GO Decision

### Headline Breakthrough: Why `k = 18, 19` (`p = 53`) Had `2^e` Survivors & Why `k = 19` (`p = 71`) Stalled

Dumping the exact surviving tuples revealed that **ALL** non-tight `e = 6, 7` survivors on `k = 18, p = 53` (`shard 20/128`: `17 → 32 → 64`) and `k = 19, p = 53` (`shard 0/512`: `1,600 → 128`) are **NOT** genuine full-tuple `2`-adic obstructions — they are **partial tuples (`len = 15` for `k = 18`, `len = 16` for `k = 19`, `d_rem = 2`)** of the exact form
$$w = \{1, r_2\} \cup 2^e \cdot C \quad (\text{or } \{1, r_2\} \cup 2^{e-1} \cdot C'),$$
where `C ⊂ (Z/53Z)^×` (`|C| = 13`, `13 × 4 = 52`) **already covers 100% of `Z/53Z`** at threshold `⌊52/k⌋ = 2`, so `2^e · C` automatically covers **every** time `t mod (2^e · 53)` (`2 · 2^e < 53 · 2^e / k`)!

They survived pure `×2` **solely because baseline `WShiftTable::closes` checked each dyadic divisor `d = 2^a` (`1 ≤ a ≤ e`) independently**, assigning every free coordinate `max_cost[a] = 2^{a-1} = d/2` at *every* `a` simultaneously (pretending a single free integer `u_j` had five different `2`-adic valuations `v_2(u_j) = 1, 2, 3, 4, 5` at the same time!). Whenever `d_rem ≥ 2` and `k_odd ≥ 2`, `free_other · max_cost[a] ≥ 2 · (d/2) = d`, making baseline `WShift` **100% blind** to all `d_rem ≥ 2` partial tuples! Those unpruned partial tuples then branched `×2` at every level (`r_2 → {r_2, r_2 + 2^e · 53}`) and fell off the `m ≤ 4096` `CompleteLevelMasks` fast-path cliff at `e = 7` (`2^7 · 53 = 6784 > 4096`) and `e = 6` (`2^6 · 71 = 4544 > 4096`), burning `10.8m–45m+` on `19T`!

### Two Tested Mechanisms & Final Verdict

1. **Exact Coupled Multi-Divisor Dyadic `WShift` (`LR_COUPLED_WSHIFT=1`, ~45 lines of Rust, `0` overhead on `e ≤ 2`):**
   - **STRONG GO — LAND IMMEDIATELY IN `lr_tree_pure.rs`!**
   - Quantifies over a **single consistent** capped 2-adic valuation tuple `(b_1 ≤ … ≤ b_{d_rem}) ∈ {0..e}^{d_rem}` simultaneously across all `d = 2^a` (`1 ≤ a ≤ e`), with coupled `tz` filtering in `complete_at_level_fast`.
   - **Closes `k = 18, p = 53` shard `20/128` (`max_e = 7`):** `64` survivors (`37s @ 19T`, `>120s @ 4T`) → **`EMPTY` (`0` survivors, `0` orbits at `e = 6, 7`) in `3.78s @ 4T` (`>30×` faster!)**. `6/6` stratified `/128` shards closed **`EMPTY`**.
   - **Closes `k = 19, p = 53` shard `0/512` (`max_e = 7`):** `128` survivors (`10.8m @ 19T`) → **`EMPTY` (`0` survivors, `0` orbits at `e = 6, 7`) in `135.1s @ 4T` (`~105s` pure lift ≈ `~32–40s @ 19T`, `>15×` faster!)**. `4/4` stratified `/512` shards (`0, 2, 128, 256`) closed **`EMPTY`** at `e ≤ 5` (explaining why Silver closed `p = 53` in `Q18` with pure `×2`!).
   - **Accelerates `k = 19, p = 71` hardest `s = 14` (`d_rem = 4`) cover by `20.8×`:** Baseline leaked `4` orbits to `e = 5` and `3` orbits to `e = 6` (`4544 > 4096`, `72.5` `2q`-orbits/s); Coupled `WShift` keeps **`0` orbits at `e = 5, 6`** (`1,460–1,507` `2q`-orbits/s, `20.8×` faster!), turning `k = 19, p = 71` from `>45m/shard TIMEOUT` into a **`~1.8–2.5h` 3-PC (`57T`) CPU-only slam-dunk!**
   - **100% existing Lean proof architecture:** Uses the exact same dyadic `WeightedShiftC2.hasLR_of_weightedShift` lemma at `d = 2^a` (`a ≤ e`), requiring zero mixed-prime Lean infrastructure!

2. **Adaptive Mixed-Prime Leaf Fallback (`×3`, `×5`, `×7` + composite `WShift` + `tightLeaf` on surviving full dyadic leaves):**
   - **DIAGNOSTIC GO / OPTIONAL SAFETY NET (`r = 3` only; `r = 5` slower; `r = 7` NO-GO):**
   - On **every** tested full-tuple (`len = n`) dyadic survivor — including `k = 18, p = 53` (`e = 5`, **`0.27 ms`**, `4` nodes), `k = 19, p = 53` (`e = 5`, **`0.34 ms`**, `66` nodes), and even genuine `S_64 = 64` full-tuple dyadic obstructions on `k = 18, p = 37` (**`2.22 ms`**, `6,531` nodes) and `k = 18, p = 41` (**`1.42 ms`**, `2,184` nodes) — **`×3` closes the leaf cleanly via 3-ary unit-propagation SAT + composite `WShift(3 · 2^a)`**!
   - **Why `×3` alone does NOT replace Coupled `WShift`:**
     - On the uncoupled `p = 53` partial leaves `[1, r_2] ∪ 2^e · C` (`len = 15/16, d_rem = 2`), `×3` **fails** because `3 · 2^e · C` still covers `Z/53Z` and `S_3 ≤ 2 + d_rem = 4 ≥ 3` (requiring `×5` for `d_rem = 2` or `×7` for `d_rem = 3`).
     - On `k = 18, p = 37` and `p = 41` (after Coupled `WShift`), `69M+` full-tuple dyadic leaves reach `e = 6` per `/2048` shard (`69M × 1.5–2.2 ms ≈ 30–42h` per single shard), so `p = 37, 41` remain **NO-GO** despite single-leaf `×3` closure.
   - **Bottom line:** For **`k = 18, p = 53`**, **`k = 19, p = 53`**, and **`k = 19, p = 71`**, **Coupled `WShift` alone achieves `0` survivors and `0` adaptive calls needed at `max_e = 6, 7`**! Keeping `r = 3` as an optional `max_e` full-leaf fallback (`LR_ADAPTIVE_PRIMES=3`) adds `0` runtime cost when `0` leaves reach `max_e`, while acting as a millisecond insurance policy against any rare deep full-tuple leaf.

### Summary GO / NO-GO Table (3-PC `57T` CPU-Only vs Wave 17 `p_max`)

| Target Cherry | `+nats` | Verdict | Dominant Fix | M5 `4T` Full ETA | **3-PC (`57T`) ETA** | **Wave 17 `p_max` Ref** | **ROI (CPU vs 3-GPU)** | Recommended Shards |
|---|---:|---|---|---:|---:|---|---:|---:|
| **`k = 18, p = 53`** (`Q₀=848`) | **`+3.97`** | **STRONG GO** | Coupled `WShift` | `~9–13 min` | **`~1.1–1.5 min`** (`0.018–0.025h`) | `p = 593` (`2.76h`, `0.432 h/nat`) | **`69×–95×`** (`0%` GPU!) | `--shards 64` or `128` |
| **`k = 19, p = 71`** (`Q₀=325`) | **`+4.26`** | **STRONG GO** | Coupled `WShift` (`20.8×` on `s=14`) + finer sharding | `~15.4h` | **`~1.8–2.5h`** | `p = 643` (`~26h`, `4.02 h/nat`) | **`6.9×–9.5×`** (`0%` GPU!) | `--shards 256` or `512` |
| **`k = 19, p = 53`** (`Q₀=325`, Silver `Q18`) | **`+3.97`** | **STRONG GO** | Coupled `WShift` (`>15×` on tail, `0` surv!) | `~16.6h` (`512` sh) / `~14.4h` (`256` sh) | **`~1.95–3.30h`** | `p = 643` (`~26h`, `4.02 h/nat`) | **`4.8×–8.2×`** (`0%` GPU!) | `--shards 256` or `512` |
| `k = 18, p = 37, 41` | `+3.61, +3.71` | **NO-GO** | `×3` closes single leaf (`1.4–2.2 ms`), but `69M` leaves/shard | `>> 10,000h` | `>> 1,000h` | `p = 593` (`2.76h`) | `<< 0.01×` | Excluded |

**Combined `k = 19` cherry harvest (`p = 53` + `p = 71`):** **`+8.23` nats** in **`~3.7–5.8 hours`** of 100% **CPU-only** cluster time (`0%` GPU contention), dropping `1–2` top `nw12` GPU primes (`p = 643` / `p = 641`, saving **`~45–55 hours`** of 3-GPU wall time)!

---

## 2. Exact Diagnosis of Dumped Surviving Tuples (`scripts/probe_adaptive_lift.py`)

### 2.1 `k = 18, p = 53` (`n = 17`, `Q₀ = 848`, shard `20/128`)

Baseline `lr_tree_pure` at `e = 5, 6, 7`:
- **`e = 5` (`2^5 · 53 = 1696`, `3.24s @ 4T`, `17` survivors):**
  - `1` full tuple (`len = 17`): `[1, 24, 184, 248, 264, 280, 312, 328, 512, 626, 627, 628, 632, 696, 720, 808, 816]` — closes cleanly at `e = 6` under `×2`, AND closes in **`0.266 ms`** (`4` nodes) under `×3`!
  - `16` partial tuples (`len = 15, d_rem = 2`): ALL of the exact form
    $$[1, r_2] \cup 32 \cdot [2, 3, 5, 8, 12, 14, 18, 19, 20, 21, 22, 23, 26] \quad (r_2 \in \{7, 15, 99, 121, 197, 227, 311, 325, 417, 439, 735, \dots\}).$$
- **`e = 6` (`2^6 · 53 = 3392`, `3.32s @ 4T`, `32` survivors):**
  - **ALL `32` survivors** are partial tuples (`len = 15, d_rem = 2`) of the exact form
    $$[1, r_2] \cup 64 \cdot [1, 4, 6, 7, 9, 10, 11, 13, 15, 16, 17, 24, 25].$$
  - The 13-element residue set `C = [1, 4, 6, 7, 9, 10, 11, 13, 15, 16, 17, 24, 25]` covers **100% of `(Z/53Z)^×`** (`13 × 4 = 52`), so `2^e · C` covers **every** `t mod (2^e · 53)`.
- **`e = 7` (`2^7 · 53 = 6784 > 4096`, `37s @ 19T`, `>120s @ 4T`, `64` survivors):**
  - Each of the 32 partial tuples branches `×2` on `r_2` (`32 → 64`), and because `6784 > 4096`, `complete_masks[7]` is `None`, forcing the slow unmasked fallback!

### 2.2 `k = 19, p = 53` (`n = 18`, `Q₀ = 325`, shard `0/512`)

Baseline `lr_tree_pure` at `e = 5, 6, 7`:
- **`e = 5` (`113.4s @ 4T`, `186,439` orbits):** Mixture of `len = 18` dyadic-ladder tuples (all dying at `e = 6`) and `len = 16` (`d_rem = 2`) partial tuples.
- **`e = 6` (`95.2s @ 4T`, `1,600` orbits, `1024+` capped survivors):** All sampled survivors are `len = 16` (`d_rem = 2`) partial tuples in two exact families:
  - **Family A:** `2` odd coords `[1, r_2]` + `14` multiples of `64` (`v_2 = {0: 2, 6: 14}`), e.g. `[1, 93, 128, 192, 256, 320, 448, 576, 704, 768, 896, 960, 1024, 1088, 1280, 1664]`.
  - **Family B:** `2` odd coords `[1, r_2]` + `14` multiples of `32` (`v_2 = {0: 2, 5: 8, 6: 6}`), e.g. `[1, 32, 93, 192, 704, 736, 768, 800, 1024, 1088, 1120, 1248, 1280, 1376, 1440, 1568]`.
  - In **both** families, the `2^5`-divisible subset covers **100% of `(Z/53Z)^×`**.
- **`e = 7` (`10.8m @ 19T`, `128 = 2^7` survivors):** Exact `×2` doubling of the `len = 16` partial family past `m = 4096`.

### 2.3 Why Coupled Multi-Divisor `WShift` Kills Both Families at `e = 4` (Soundness Proof)

Let `K = n + 1 ≥ 4` and let `w = (w_1, ..., w_s)` be a partial tuple mod `2^e q` with `d_rem = n - s` free coordinates `(u_1, ..., u_{d_rem})`. Any full primitive integer vector `v ∈ (Z \ {0})^n` extending `w` assigns each free coordinate `u_j` a **single** capped 2-adic valuation `b_j = min(v_2(u_j), e) ∈ {0, ..., e}` (sorted `b_1 ≤ … ≤ b_{d_rem}`). For every `a ∈ {1, ..., e}`, Toner's Lemma C.3 (`WeightedShiftC2.hasLR_of_weightedShift`) closes `v` whenever
$$S_{2^a}(v) = \underbrace{\sum_{i=1}^s c(a, \min(v_2(w_i), a))}_{\text{base\_bad}[a]} + \sum_{j=1}^{d_{\text{rem}}} c(a, b_j) < 2^a, \qquad c(a, t) = \begin{cases} 0 & t \ge a,\\ 2^t \lceil 2 \cdot 2^{a-t}/K \rceil & t < a. \end{cases}$$
Note that `S_{2^a}(v) < 2^a` automatically guarantees `D_{2^a} ≠ ∅` (since `D = ∅` implies `S_{2^a}(v) ≥ (K - 1)(2 · 2^a / K) = (2 - 2/K) 2^a ≥ 2^a`), and `E_{2^a} = ∅` contradicts primitivity (`divLeaf 2`). Hence:

> **Exact Coupled Dyadic `WShift` Closure:** If no nondecreasing `(b_1 ≤ … ≤ b_{d_rem}) ∈ {0..e}^{d_rem}` satisfies `base_bad[a] + ∑_j c(a, b_j) ≥ 2^a` for **all** `a ∈ {1..e}` simultaneously, then **every** full primitive extension `v` of `w` is closed by `divLeaf 2` or `closedLeaf (2^a)` for some `1 ≤ a ≤ e`.

**Explicit proof for `w = [1, r_2] ∪ 2^e · C` (`k = 18` or `19`, `d_rem = 2`, `e ≥ 4`):**
- `a = 1` (`d = 2`): 2 odds give `2 ≥ 2`.
- `a = 2` (`d = 4`): 2 odds give `2`; need `c(4, b_1) + c(4, b_2) ≥ 2` (`c(4,0)=1, c(4,1)=2, c(4,≥2)=0`).
- `a = 3` (`d = 8`): 2 odds give `2`; need `c(8, b_1) + c(8, b_2) ≥ 6` (`c(8,0)=1, c(8,1)=2, c(8,2)=4, c(8,≥3)=0`) ⇒ `{b_1, b_2}` MUST be `{1, 2}` (since `{2, 2}` gives `2 + 0 + 0 = 2 < 4` at `a = 2`).
- `a = 4` (`d = 16`): for `{b_1, b_2} = {1, 2}`, `S_{16} = 2 · 2 + 2 + 4 = 10 < 16` ⇒ **CLOSED AT `e = 4` (`16 · 53 = 848`)!**
- *(And for `d_rem = 3` at `k = 19`: `{b_1, b_2, b_3}` is forced to `{1, 2, 3}` at `a = 4`, giving `S_{32} = 2·4 + 4 + 4 + 8 = 24 < 32` ⇒ **CLOSED AT `e = 5`!**)*
- **Zero overhead on `e ≤ 2`:** For `e = 1, 2`, coupled `WShift` is mathematically identical to independent `WShift` (once `need_odd` handles `a = 1`), so gating `max_a >= 3` adds zero cost to shallow levels!

---

## 3. Experimental Results (`/tmp/adaptive_lift_probe`, `--threads 4`, Apple M5 Max)

### 3.1 `k = 18, p = 53` (`Q₀ = 848`, `1,034,818` `2q` work items): Baseline vs Coupled `WShift`

| Shard (`1/128`) | Mode | `max_e` | Verdict | Wall (`4T`) | `e=5` Orbits | `e=6` Orbits | Survivors | Adaptive Calls |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `20/128` | Baseline (uncoupled) | `5` | `SURVIVOR` | `3.24s` | `17` | — | `17` (`1` full + `16` part.) | `0` |
| `20/128` | Baseline (uncoupled) | `6` | `SURVIVOR` | `3.32s` | `17` | `32` | `32` (all `len=15`) | `0` |
| `20/128` | Baseline (uncoupled) | `7` | `SURVIVOR` | `>120s` (`37s @ 19T`) | `17` | `32` | `64` (all `len=15`) | `0` |
| **`20/128`** | **`LR_COUPLED_WSHIFT=1`** | `5` | `SURVIVOR` | `3.82s` | **`1`** | — | `1` (`len=17` full only) | `0` |
| **`20/128`** | **`LR_COUPLED_WSHIFT=1 LR_ADAPTIVE_PRIMES=3`** | **`5`** | **`EMPTY`** | **`4.51s`** | **`1`** | `0` | **`0`** | **`1`** (`×3`, `0.27 ms`) |
| **`20/128`** | **`LR_COUPLED_WSHIFT=1`** | **`6` / `7`** | **`EMPTY`** | **`3.92s` / `3.78s`** | **`1`** | **`0`** | **`0`** | **`0`** |
| `0/128` | `LR_COUPLED_WSHIFT=1` (+`×3`) | `7` | **`EMPTY`** | **`3.22s`** | — | `0` | **`0`** | `0` |
| `32/128` | `LR_COUPLED_WSHIFT=1` (+`×3`) | `7` | **`EMPTY`** | **`2.87s`** | — | `0` | **`0`** | `0` |
| `64/128` | `LR_COUPLED_WSHIFT=1` (+`×3`) | `7` | **`EMPTY`** | **`2.82s`** | — | `0` | **`0`** | `0` |
| `96/128` | `LR_COUPLED_WSHIFT=1` (+`×3`) | `7` | **`EMPTY`** | **`12.79s`** | — | `0` | **`0`** | `0` |
| `127/128` | `LR_COUPLED_WSHIFT=1` (+`×3`) | `7` | **`EMPTY`** | **`4.66s`** | — | `0` | **`0`** | `0` |

- **6/6 stratified `/128` shards** closed **`EMPTY` (`0` survivors)**; mean wall `5.02s @ 4T` (`~2.0s` startup + `3.02s` pure lift) → **`~9–13 min @ 4T` → `~1.1–1.5 min` on 3-PC (`57T`)**!

### 3.2 `k = 19, p = 53` (`Q₀ = 325`, `15,975,314` `2q` work items): Baseline vs Coupled `WShift`

| Shard (`1/512`) | Mode | `max_e` | Verdict | Wall | `e=5` Orbits | `e=6` Orbits | Survivors | Adaptive Calls |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `0/512` | Baseline (uncoupled) | `5` | `SURVIVOR` | `113.4s @ 4T` | `186,439` | — | `1024+` | `0` |
| `0/512` | Baseline (uncoupled) | `6` | `SURVIVOR` | `95.2s @ 4T` | `186,439` | `1,600` | `1024+` (`len=16`) | `0` |
| `0/512` | Baseline (uncoupled) | `7` | `SURVIVOR` | `10.8m @ 19T` | `186,439` | `1,600` | **`128`** (`2^7`) | `0` |
| **`0/512`** | **`LR_COUPLED_WSHIFT=1`** | **`7`** | **`EMPTY`** | **`135.09s @ 4T`** (`~105s` lift) | `181,859` | **`0`** | **`0`** | `0` |
| **`2/512`** | Baseline (`19T`) → **Coupled (`4T`)** | **`7`** | **`EMPTY`** | `6.3m @ 19T` → **`87.33s @ 4T`** (`~57s` lift) | `307,378` | **`0`** | **`0`** | `0` |
| **`128/512`** | **`LR_COUPLED_WSHIFT=1`** (+`×3`) | **`7`** | **`EMPTY`** | **`115.79s @ 4T`** (`~85s` lift) | `263,633` | **`0`** | **`0`** | `0` |
| **`256/512`** | **`LR_COUPLED_WSHIFT=1`** (+`×3`) | **`7`** | **`EMPTY`** | **`128.28s @ 4T`** (`~98s` lift) | `456,994` | **`0`** | **`0`** | `0` |

- **4/4 stratified `/512` shards** closed **`EMPTY`** with **`0` orbits even reaching `e = 6` or `e = 7`**!
- Mean wall @ `4T`: `116.62s` (`~30.6s` `q→2q` startup + `86.0s` pure lift) → `16.59h @ 4T` (`--shards 512`) or `14.4h @ 4T` (`--shards 256`) → **`~1.95–3.30h` on 3-PC (`57T`)** (`8.5×` standard / `5×` ultra-conservative)!

### 3.3 `k = 19, p = 71` (`Q₀ = 325`, `15,839` L1 covers): Root Cause of Slow Shards & `20.8×` Speedup

Exact L1 cover size histogram (`--l1-hist`):
`s = 14 (d_rem = 4): 10` · `s = 15 (d_rem = 3): 432` · `s = 16 (d_rem = 2): 3,834` · `s = 17 (d_rem = 1): 8,525` · `s = 18 (d_rem = 0): 3,038`.

Why `k = 19, p = 71` shards stalled at `>45m` on the fleet:
1. **Uncoupled `WShift` `e = 6` cliff (`20.8×` slowdown on `s = 14`):** On `idx = 0` (`s = 14`), baseline leaked `4` orbits to `e = 5` (`2272`) and `3` orbits to `e = 6` (`4544 > 4096`), collapsing throughput to **`72.5` `2q`-orbits/s** (`4,754,820` `2q` orbits → `~18.2h @ 4T` for a single cover!). With `LR_COUPLED_WSHIFT=1`, **`0` orbits reach `e = 5` or `6`**, raising throughput to **`1,460–1,507` `2q`-orbits/s (`20.8×` faster!)** (`~54 min @ 4T` ≈ `~15–20 min @ 19T` for an entire `s = 14` cover!).
2. **Coarse-shard cover-size skew:** `all_covers` is sorted ascending by `s`, so `idx % N` placed all `10` `s = 14` covers in shards `0..9` and all `432` `s = 15` covers in shards `0..441` (shards `512/1024` and `768/1024` finished `EMPTY` in `8.4–9.2s`!).

Per-cover-size measured breakdown (`LR_COUPLED_WSHIFT=1`, `max_e = 7`, `4T`, `0` survivors across all samples):

| Cover Size `s` (`d_rem`) | Count | Measured Samples (`4T`, pure lift) | Mean / Cover (`4T`) | Subtotal (`4T`) | **3-PC (`57T`) Subtotal** |
|---|---:|---|---:|---:|---:|
| `s = 14` (`d_rem = 4`) | `10` | `idx=0,1,5`: `4.71–4.80M` `2q` orb @ `1,460/s` (`0` at `e≥5`) | `~54.3 min` | `~9.05h` | **`~1.06h`** |
| `s = 15` (`d_rem = 3`) | `432` | `idx=10`: `48.9s`, `50`: `48.5s`, `200`: `10.5s`, `300`: `57.1s` (all `EMPTY`) | `~41.2s` | `~4.95h` | **`~0.58h`** |
| `s = 16` (`d_rem = 2`) | `3,834` | `idx=500`: `1.41s`, `idx=2000`: `0.91s` (all `EMPTY`) | `~1.16s` | `~1.24h` | **`~0.15h`** |
| `s = 17` (`d_rem = 1`) | `8,525` | `idx=5000`: `0.047s`, `idx=10000`: `0.040s` (all `EMPTY`) | `~0.043s` | `~0.10h` | **`~0.01h`** |
| `s = 18` (`d_rem = 0`) | `3,038` | `idx=14000`: `0.005s` (`EMPTY`) | `~0.005s` | `~0.004h` | **`~0.001h`** |
| **TOTAL** | **`15,839`** | **`0` survivors, `0` adaptive calls** | — | **`~15.35h`** | **`~1.80h` (`~1.8–2.5h` w/ tail)** |

- **Note on `--split-level 2` for `k = 19, p = 71`:** Full level-`2q` expansion across all `15,839` covers would generate `~100M+` `2q` orbits (too large for single-node RAM). Instead, keeping `--split-level 1` with **`--shards 256` or `512`** ensures each shard gets at most **1** `s = 14` cover (`~15–20 min @ 19T`, well inside `3600s`) and **1–2** `s = 15` covers!

### 3.4 Adaptive Mixed-Prime Leaf Fallback (`--probe-leaf`, `r ∈ {3, 5, 7}`) on Full-Tuple Survivors

| Surviving Full Leaf (`k, p, e, M`) | `r = 3` (`×3`) | `r = 5` (`×5`) | `r = 7` (`×7`) |
|---|---|---|---|
| `k = 18, p = 53, e = 5` (`M = 1696`, `len = 17`) | **`CLOSED` in `0.266 ms`** (`4` n, `1` wshift, `2` unsat) | **`CLOSED` in `25.07 ms`** (`878` n) | `BudgetExceeded` (`2M` n, `30.5s`) |
| `k = 19, p = 53, e = 5` (`M = 1696`, `len = 18`) | **`CLOSED` in `0.337 ms`** (`66` n, `40` wshift, `4` unsat) | **`CLOSED` in `50.77 ms`** (`2,058` n) | `BudgetExceeded` (`2M` n, `42.0s`) |
| `k = 18, p = 37, e = 6` (`M = 2368`, `S_64 = 64` full!) | **`CLOSED` in `2.224 ms`** (`6,531` n, `4,344` wshift) | **`CLOSED` in `123.63 ms`** (`186,696` n) | `BudgetExceeded` |
| `k = 18, p = 41, e = 6` (`M = 2624`, full ladder!) | **`CLOSED` in `1.424 ms`** (`2,184` n, `1,432` wshift) | **`CLOSED` in `190.97 ms`** (`37,469` n) | `BudgetExceeded` |

Also verified end-to-end on `k = 18, p = 53` shard `20/128` at `max_e = 4`: `LR_ADAPTIVE_PRIMES=3` closed **`78,252 / 78,252`** full `len = 17` leaves at `e = 4` (`~78 µs` / leaf average).

---

## 4. Soundness, Unit Tests & Bit-Exact `1T --no-wgain` Parity

- **Unit tests:** `LR_COUPLED_WSHIFT=1 LR_ADAPTIVE_PRIMES=3 cargo test --release --manifest-path /tmp/adaptive_lift_probe/Cargo.toml --bin lr_tree_pure` → **`10 / 10` PASS**.
- **Bit-exact `1T --no-wgain` Parity:**

| Case | Baseline (`1T --no-wgain`) | Coupled (`1T --no-wgain`) | Coupled + `×3` (`4T`) | Verdict / `closed_tight` | `l1_covers` & 128-bit `l1_hash` | Parity |
|---|---|---|---|---|---|:---:|
| `k = 15, p = 43` (full) | `10.27s`, `29,943,325` n | `10.09s`, `29,943,325` n | `2.84s`, `29,943,325` n | `TIGHT` (`1`) | `112,617` / `bf5b699f26cc5979b133ba579c0222f4` | **EXACT** |
| `k = 19, p = 31` (`0/1024`) | `15.20s`, `12,113,963` n | `15.81s`, `12,113,963` n | `5.10s`, `12,113,963` n | `EMPTY` (`0`) | `724` / `08aeced672d9aff35b86506e7ea0f200` | **EXACT** |

---

## 5. Recommended Next Steps (Landing & Fleet Enqueue)

1. **Land exact Coupled Multi-Divisor `WShift` (`~45` lines in `WShiftTable` + `~15` lines in `complete_at_level_fast`) into `tools/solver/src/bin/lr_tree_pure.rs`** (plus optional `--adaptive-x3` full-leaf fallback as a zero-overhead safety net), rebuild & deploy `lr_tree_pure.exe` to `cafe-1`, `cafe-2`, `office-1`.
2. **Re-enqueue all three high-ROI 100%-CPU cherries (`+12.20` total nats across `k = 18, 19`, zero GPU contention!):**
   - `k = 18, p = 53` (`+3.97` nats, `--max-e 7 --q0 848 --shards 128 --no-gpu`, **`~1.1–1.5 min`** 3-PC, **`69×–95×` ROI** vs `p = 593`)
   - `k = 19, p = 71` (`+4.26` nats, `--max-e 7 --q0 325 --shards 256 --no-gpu`, **`~1.8–2.5h`** 3-PC, **`6.9×–9.5×` ROI** vs `p = 643`)
   - `k = 19, p = 53` (`+3.97` nats, `--max-e 7 --q0 325 --shards 256 --no-gpu`, **`~1.95–3.30h`** 3-PC, **`4.8×–8.2×` ROI** vs `p = 643`)
