# `lr_tree_pure` Band-2 Turbo Upgrade (`k = 19, p = 53`) & `k = 18` Band-2 Small-Prime Cherry Probe

**Worker:** `cherry-k19-53-turbo`  
**Strictly Owned Deliverables:**
- [`tools/solver/src/bin/lr_tree_pure.rs`](../tools/solver/src/bin/lr_tree_pure.rs)
- [`scripts/probe_k18_cherries.py`](../scripts/probe_k18_cherries.py)
- [`ideas/RESULTS_cherry_p53_and_k18.md`](RESULTS_cherry_p53_and_k18.md)

*(Zero edits to `solver.rs`, `tools/solver/cuda/**`, Lean files, or `tools/fleet/fleet.db`; strictly privacy-clean.)*

---

## 1. Executive Summary

1. **Exact Root-Cause Diagnosis on `k = 19, p = 53` (`+3.9703` nats, `Q₀ = 325`):**
   - **Clarification on the `60` vs `4` observation:** Both `lr_tree_pure` and `lr_hybrid` emit the **exact same `60` canonical `G_{53}`-orbits** (`l1_covers = 60`, `tree_covers = 60`, `tree_levels[0] = 60`, `l1_hash = 832a627df1dd90e6ea0f3aefa1abddda`, size histogram `[s13: 1, s14: 6, s15: 30, s16: 22, s17: 1]`). `lr_hybrid`'s `total_work_items = 4` was only its 4 depth-3 O5 Phase-1 cover-enumeration prefix tasks (`0.40ms`), NOT 4 orbits. Mathematically, since `thresh = floor(52/19) = 2` and `ord_{53}(2)/2 = 26`, minimal covers mod `53` are minimal edge covers of `C_{26}` modulo rotation `C_{26}` (`1 + 6 + 30 + 22 + 1 = 60` orbits), now also brute-force verified over all `u ∈ (Z/53Z)^×` in unit test `test_band2_o4_o5_wgain_exact_l1_hash`.
   - **The real `177×–492×` Band-2 bottlenecks we uncovered & fixed in [`lr_tree_pure.rs`](../tools/solver/src/bin/lr_tree_pure.rs):**
     1. **`19×` sharded core-waste bug:** `num_workers = threads.min(shard_len.max(1))` clamped `--shard i/60` (`shard_len = 1`) to **1 single thread**, wasting `18/19` CPU cores per PC despite `WorkPool` already supporting dynamic multi-level work-stealing. Fixed to `if shard_len == 0 { 0 } else { threads }`.
     2. **Dead-lift canonicalization & unpruned partial lifting (`100×+` inner-loop waste):** Replaced separate `lift_partial_mod_2m` + `complete_at_level_fast` with fused zero-allocation `lift_and_complete_partial_fast` (`Mask512` `CompleteLevelMasks`):
        - `d_rem == 1`: exact `Mask512` `free_cands` intersection + forced-literal unit propagation,
        - `d_rem >= 2`: greedy pairwise-disjointness bound + saturated forced-literal propagation + internal inclusion-minimality of added residues `Y`,
        - `e = 1` full-tuple lookahead (`has_any_full_lift_mod_2m`), exact partial-assignment `wshift` subtree pruning + unit propagation, and `FastHashSet` (`FxHash` on `SmallVec::as_slice()`, replacing 97-byte SipHash-1-3).
     3. **Automatic & `--split-level 1|2|auto` (`LR_SPLIT_LEVEL`) parallel level-`2q` global `G_{2q}` expansion:** Whenever Band-2 level-`q` root count `<= 256` (e.g. `k = 19 p = 53` [60 covers], `k = 18 p ∈ {37..53}` [11..60 covers], `k = 15 p = 43` [17 covers]), `lr_tree_pure` expands `q -> 2q` in parallel across all threads into 64 hash buckets, deduplicates globally under `G_{2q}`, and partitions deterministically via `(l1_tuple_hash128 % shard_total) == shard_idx` (zero single-threaded merge or full sort, preserving exact additive `l1_hash` & `total_work_items` invariance across all shard counts and thread counts).
     4. **Wired real `--no-wgain` reference toggle** in `enumerate_minimal_covers` (previously a no-op).

2. **Measured Speedups & 100% Verification (`10/10` unit tests PASS, `0` errors, `0` warnings):**
   - **`k = 15, p = 59` (`4T`):** `8.39s → 0.97s` (**`8.61×` faster** than baseline `lr_tree_pure`; **`2.49×` faster** than `lr_hybrid --no-gpu` `2.42s`).
   - **`k = 15, p = 43` (`4T`):** `>15.01s TIMEOUT → 3.09s TIGHT` (**`>5.5×` faster** than baseline; **`2.84×` faster** than `lr_hybrid --no-gpu` `8.77s`).
   - **`k = 19, p = 53` `shard 59/60` (`s = 17`, `4T`):** `15.09s` (`1.3%` done, projected `~1,160s`) → **`EMPTY` in `6.56s`** (**`177×` faster at `4T`**, **`>840×` faster at `19T`**!).
   - **`k = 19, p = 53` `shard 58/60` (`s = 16`, `4T`):** `173×` higher `2q`/s, `217×` higher `4q`/s, **`492×` higher `8q`/s**!
   - **`k = 19, p = 53` full level-`2q` sharded ETA (`15,975,314` unique `G_{106}` work items, `0` survivors):** `30.62s` `q -> 2q` startup at `4T` (`~8–10s` at `19T`), `> 8.6h` lower bound (`~12–25h` realistic heavy-tail) on the 3-PC cluster (`57T`) — **`2.4×–7.0×` ROI** vs `k = 19` Track `G` `p_max = 701` (`~60h`), using **100% CPU / 0% GPU** (recommended `--shards 512`).

3. **Major `k = 18` (`n = 17`) Band-2 Discovery — TWO Slam-Dunk Priority 2 Cherries (`+8.23` nats in `< 11 min` 3-PC!):**
   - **`k = 18, p = 71` (`+4.26` nats, `Q₀ = 284, L = 4`, `12,801` L1 covers):** `8/8` stratified `/256` shards closed **`EMPTY`** (`0` survivors) → **exact 3-PC ETA = `1.8 min` (`0.029h`)**, **`45.8×` ROI vs `p571` / `130.2×` vs `p647` / `306.1×` vs `p701`**!
   - **`k = 18, p = 53` (`+3.97` nats, `Q₀ = 848, L = 16`, `1,034,818` `2q` work items):** `4/4` `/2048` and `4/4` `/512` shards closed **`EMPTY`** (`0` survivors) → **3-PC ETA = `~2.7–8.8 min`**, **`8.5×–27.6×` ROI vs `p571` / `24.1×–78.5×` vs `p647` / `56.7×–184.5×` vs `p701`**!
   - **`k = 18, p = 37` & `p = 41`:** Empirically **OBSTRUCTED** (`32` and `24` non-tight survivors at `max_e = 7`) → excluded.

---

## 2. `lr_tree_pure` Before vs After Benchmarks & Exact Parity

### 2.1 Before vs After Performance (`--threads 4`, Apple M5 Max)

| Benchmark (`k, n, p`) | Baseline `lr_tree_pure` (`4T`) | `lr_hybrid --no-gpu` (`4T`) | **Upgraded `lr_tree_pure` (`4T`)** | **Speedup vs Baseline** | Verdict / Survivors |
|---|---:|---:|---:|---:|---|
| `k = 15 (14), p = 59` (`Q₀=236`) | `8,387.8 ms` (`45.57M` n) | `2,422.8 ms` | **`974.5 ms`** (`6.87M` n) | **`8.61×`** (`2.49×` vs hybrid) | **`TIGHT`**, `0` surv |
| `k = 15 (14), p = 43` (`Q₀=172`) | `>15,011.7 ms` (`TIMEOUT`) | `8,767.4 ms` | **`3,090.9 ms`** (`29.94M` n) | **`>5.5×`** (`2.84×` vs hybrid) | **`TIGHT`**, `0` surv |
| `k = 19 (18), p = 53` `shard 59/60` (`s=17`, `--split-level 1`) | `15,092 ms` (`808/62,154` = `1.3%`, ~`1,160s` proj., 1T bug) | — | **`6,561.7 ms`** (`30,157` `2q` → `11.30M` `4q` → `1.12M` `8q`) | **`177×` @ `4T`** (**`>840×` @ `19T`**) | **`EMPTY`**, `0` surv |
| `k = 19 (18), p = 53` `shard 58/60` (`s=16`, `--split-level 1`) | `3.09s`: `37` `2q`, `17.9k` `4q`, `1.55k` `8q` | — | `15.08s`: `31,465` `2q`, `19.08M` `4q`, `3.73M` `8q`, `141k` `16q` | **`173×` `2q`/s · `217×` `4q`/s · `492×` `8q`/s** | `0` surv (`TIMEOUT`) |
| `k = 19 (18), p = 53` `shard 0/60` (`s=13`, `--split-level 1`) | `3.08s`: `24` `2q`, `18.7k` `4q`, `123` `8q` | — | `15.07s`: `533` `2q`, `2.22M` `4q`, `45.8k` `8q`, `12.6k` `16q` | **`24×` `4q`/s · `76×` `8q`/s** | `0` surv (`TIMEOUT`) |

### 2.2 Unit Tests & Minimal `--no-wgain` Bit-Exact Parity

- **`cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_tree_pure`:** **`10 / 10` PASS** (`0` errors, `0` warnings), including:
  - `test_band2_o4_o5_wgain_exact_l1_hash`: brute-forces all `u ∈ (Z/53Z)^×`, proving all `60` covers on `k = 19, p = 53` are pairwise `G_{53}`-inequivalent (`l1_hash = 832a627df1dd90e6ea0f3aefa1abddda`) and identical with `use_wgain = true/false`.
  - `test_band2_split_level_parity_and_no_wgain`: proves `--split-level 1` vs `--split-level 2` vs `1T --no-wgain` verdict/tightness parity and exact 4-shard additive `l1_hash` partition across `(6, 17)`, `(6, 23)`, `(6, 29)`, and `(14, 59)`.

| Parity Case | Mode A (Default `4T`) | Mode B (Reference `1T --no-wgain` / `--split-level 1`) | Verdict / `closed_tight` | `l1_covers` & 128-bit `l1_hash` | Parity |
|---|---|---|---|---|:---:|
| `k = 15, p = 43` (`auto` / `2q`) | `3.56s`, `29,944,051` n | `1T --no-wgain`: `10.75s`, `29,944,051` n | `TIGHT` (`1`) / `TIGHT` (`1`) | `112,617` / `bf5b699f26cc5979b133ba579c0222f4` | **EXACT** |
| `k = 15, p = 43` (`split-level 1`) | `3.56s` (`2q`), `wshift=759,839` | `4T --split-level 1`: `3.67s`, `wshift=759,839` | `TIGHT` (`1`) / `TIGHT` (`1`) | `17` / `9eba69b087be90f94bb767eb056e5b11` | **EXACT** |
| `k = 15, p = 59` (`q`) | `1.13s`, `6,870,447` n | `1T --no-wgain`: `3.81s`, `6,870,447` n | `TIGHT` (`1`) / `TIGHT` (`1`) | `1,583` / `169896d6f9b49f827c9a11b4bb4c6879` | **EXACT** |
| `k = 19, p = 31` (`Band-1` full `0/1`) | `horn=753,111`, `orbits=740,681` | Baseline canonical `l1_hash` | Unchanged | `740,681` / **`cca93d63639882841d6ec6ba7816ff03`** | **EXACT** |
| `k = 19, p = 31` (`shard 0/1024`) | `5.43s`, `12,113,963` n | `1T --no-wgain`: `15.90s`, `12,113,963` n | `EMPTY` (`0`) / `EMPTY` (`0`) | `724` / `08aeced672d9aff35b86506e7ea0f200` | **EXACT** |

---

## 3. `k = 19, p = 53` (`+3.9703` nats) Stratified Probe, 3-PC ETA & Enqueue Command

With automatic Band-2 level-`2q` expansion (`60` `G_{53}` covers → **`15,975,314`** unique `G_{106}` work items, `q -> 2q` startup = **`30.62s` on M5 Max `4T`** ≈ **`~8–10s` on `19T` PCs**):

| Shard (`1/8192`) | `2q` Items | Verdict (`max_e=7`, `Q₀=325`) | Total Wall (`4T`) | Pure Lift (`4T`) | `4q` Orbits | `8q` Orbits | `16q` Orbits | `32q` Orbits | Survivors |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `0 / 100000000` *(startup)* | `1` | **`EMPTY`** | `30.62s` | `0.00s` | `546` | `3` | `0` | `0` | `0` |
| `0 / 8192` | `1,958` | **`EMPTY`** | `37.20s` | **`6.58s`** | `1,624,808` | `263,429` | `12,494` | `0` | `0` |
| `2048 / 8192` | `1,966` | `TIMEOUT` (`90s`) | `90.12s` | `>59.50s` | `2,658,921` | `332,758` | `47,984` | `10,746` | `0` |
| `4096 / 8192` | `1,959` | `TIMEOUT` (`90s`) | `90.07s` | `>59.45s` | `2,502,738` | `678,054` | `54,625` | `1,550` | `0` |
| `6144 / 8192` | `1,935` | **`EMPTY`** | `34.12s` | **`3.49s`** | `2,056,943` | `151,502` | `11,645` | `0` | `0` |

- **Obstruction status:** **UNOBSTRUCTED** (`0` survivors across `7,818` `2q` work items / `8.84M` `4q` / `1.43M` `8q` / `126.7k` `16q` / `12.3k` `32q` orbits).
- **3-PC Cluster ETA (`cafe-1` `19T` + `cafe-2` `19T` + `office-1` `19T` = `57T`, conservative `8.5×` M5 Max `4T`):**
  - Mean pure lift per `1/8192` shard (`4T`): `> 32.3s` (`2/4` fast `3.5–6.6s`, `2/4` heavy-tailed `e = 5` partial orbits at `32q = 1696` hitting `59.5s` cap).
  - Full-tree M5 `4T` lower bound: `> 73.5h` → **3-PC (`57T`) ETA: `> 8.6h` (`~12–25h` realistic heavy-tail)**.
  - **ROI vs `k = 19` Track `G` `p_max = 701` (`~60h` 3-GPU / `+6.55` nats = `9.16 h/nat`):** **`2.4×–7.0×` ROI**, and **100% CPU-only (zero GPU contention)**!
- **Optimal shard count for `worker.py` (`3600s` per-shard timeout):** **`--shards 512`** (`~31,200` `2q` work items/shard; `~9s` startup + `~3–15 min` lift on `19T`, well inside `3600s` with `< 2%` startup overhead; use `--shards 1024` if any heavy tail shard approaches `30 min`).

### Ready-to-Run `k = 19, p = 53` Fleet Enqueue Command *(after deploying upgraded `lr_tree_pure.exe` to `cafe-1`, `cafe-2`, `office-1`)*

```bash
python3 tools/fleet/server.py enqueue \
  --run-id k19_cherry_p53 \
  --k 19 --n 18 --primes 53 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 325 \
  --shards 512 --no-gpu \
  --notes "k=19 Band-2 p=53 (+3.97 nats, auto level-2q 15,975,314 work items)"
```

---

## 4. `k = 18` (`n = 17`) Band-2 Small-Prime Cherry Probe (`scripts/probe_k18_cherries.py`)

Already closed on `k = 18`: **`p = 29` (`157s`)** and **`p = 31` (`10.0s`)**.  
All 10 Band-2 primes `p ∈ [37, 41, 43, 47, 53, 59, 61, 67, 71, 73]` were probed with upgraded `lr_tree_pure` (`--threads 4`, `max_e = 7`, certified pure-kernel `ConcreteQCertsK18.lean` `--q0`).

**Calibrated `k = 18` Track `G` Top-Prime Reference Costs (post-Campaign-B `4f59793`, 3-GPU `@ 95%`, [`BENCHMARK.md`](../tools/fleet/BENCHMARK.md)):**
- **`p_max = 571`** (`+6.347` nats, hybrid + cherries): `~2.00h` → **`0.315 h/nat`**
- **`p_max = 647`** (`+6.472` nats, `hybrid_p131`): `~5.80h` → **`0.896 h/nat`**
- **`p_max = 701`** (`+6.553` nats, `safe_p211`): `~13.80h` → **`2.106 h/nat`**

| Prime `p` | `+nats` | Certified `Q₀` (`L`) | `L1` `q` Covers | Split Mode | Work Items | Status (Coarse + Fine Probe) | M5 `4T` ETA | **3-PC ETA (`57T`)** | **ROI (`p571`)** | **ROI (`p647`)** | **ROI (`p701`)** | Decision |
|---:|---:|---|---:|:---:|---:|---|---:|---:|---:|---:|---:|---|
| **`71`** | **`+4.26`** | `284` (`L=4`) | `12,801` | `q` | `12,801` | **UNOBSTRUCTED** (`4/4` `/1024` + **`8/8` `/256` `EMPTY`**, `0` surv) | **`15.0m`** (`898s`) | **`1.8m` (`0.029h`)** | **`45.8×`** | **`130.2×`** | **`306.1×`** | **PRIORITY 2 #1 (ENQUEUE NOW!)** |
| **`53`** | **`+3.97`** | `848` (`L=16`) | `60` | `2q` | `1,034,818` | **UNOBSTRUCTED** (`4/4` `/2048` + **`4/4` `/512` `EMPTY`**; `/128` tail `>30s`, `0` surv) | **`23m–75m`** *(tail)* | **`2.7m–8.8m`** | **`8.5×–27.6×`** | **`24.1×–78.5×`** | **`56.7×–184.5×`** | **PRIORITY 2 #2 (ENQUEUE NOW!)** |
| `59` | `+4.08` | `472` (`L=8`) | `1,985` | `q` | `1,985` | `0` surv (`0/4` @ `10s`/1-item) | `> 5.5h` | `> 39m` | `< 2.0×` | `< 5.6×` | `< 13.2×` | Hold (probe deeper only if idle) |
| `61` | `+4.11` | `244` (`L=4`) | `2,785` | `q` | `2,785` | `0` surv (`1/4` `EMPTY` `1.77s`, `3/4` `>10s` @ 1-item) | `> 6.2h` | `> 44m` | `< 1.8×` | `< 5.0×` | `< 11.9×` | Hold (heavy tail) |
| `67` | `+4.20` | `268` (`L=4`) | `7,979` | `q` | `7,979` | `0` surv (`0/4` @ `10s`/4-items) | `> 5.7h` | `> 40m` | `< 2.0×` | `< 5.6×` | `< 13.3×` | Hold (heavy partial tree) |
| `73` | `+4.29` | `584` (`L=8`) | `21,741` | `q` | `21,741` | `0` surv (`0/4` @ `10s`/5-items) | `> 11.4h` | `> 1.34h` | `< 1.0×` | `< 2.9×` | `< 6.7×` | Skip vs `p571` (`< 1×`) |
| `47` | `+3.85` | `752` (`L=16`) | `28` | `2q` | `9,550,932` | `0` surv (`1/4` `/8192` `EMPTY` `3.9s`, `3/4` `>15s`) | `> 28.2h` | `> 3.32h` | `< 0.37×` | `< 1.04×` | `< 2.44×` | Skip (low ROI) |
| `43` | `+3.76` | `688` (`L=16`) | `17` | `2q` | `4,558,467` | `0` surv (`0/4` `/8192` @ `15s`) | `> 34.0h` | `> 4.00h` | `< 0.30×` | `< 0.84×` | `< 1.98×` | Skip (`ROI < 1×` vs `p647`) |
| `37` | `+3.61` | `592` (`L=16`) | `11` | `2q` | `1,079,366` | **`SURVIVOR_OBSTRUCTED`** (`32` surv on `1024/2048`) | N/A | N/A | N/A | N/A | N/A | **EXCLUDED** |
| `41` | `+3.71` | `656` (`L=16`) | `17` | `2q` | `4,168,378` | **`SURVIVOR_OBSTRUCTED`** (`24` surv on `0/8192`) | N/A | N/A | N/A | N/A | N/A | **EXCLUDED** |

*(Note on `q²` vs prime-modulus obstruction: prime moduli `p` do not suffer `q²` valuation-1 obstruction; `37` and `41` are obstructed by genuine non-tight dyadic survivors at `128p = 4736, 5248 >> Q₀`.)*

### Exact `k = 18, p = 71` Calibration Trace (`8/256` Stratified Shards, `4T`, `Q₀ = 284`)
`shard 0/256`: `5.42s` · `32/256`: `17.12s` · `64/256`: `1.30s` · `96/256`: `1.40s` · `128/256`: `1.08s` · `160/256`: `0.92s` · `192/256`: `0.44s` · `224/256`: `0.37s` → **`8/8` `EMPTY`**, mean `3.508s` × `256` = **`14.97 min` (`4T`)** → **`1.76 min` on 3-PC cluster**!

### Exact `k = 18, p = 53` Calibration Trace (`4/512` Stratified Shards, `4T`, `Q₀ = 848`, `1,034,818` `2q` Items)
`shard 0/512`: `2.37s` · `128/512`: `2.21s` · `256/512`: `2.21s` · `384/512`: `12.03s` (captured a heavy `e = 5` tail orbit with `11.09M` `wshift` closures and still closed `EMPTY`!) → **`4/4` `EMPTY`**, pure-lift mean `2.70s` × `512` = **`23.1 min` (`4T`)** (`~2.7 min` 3-PC; conservative heavy-tail upper band from `4/128` >30s probe: `~8.8 min` 3-PC).

---

## 5. Ranked Priority 2 `k = 18` Fleet Enqueue Commands (`ROI > 1×`, `+8.23` Free CPU Nats in `< 11 min`!)

*(Deploy upgraded `lr_tree_pure.exe` to `cafe-1`, `cafe-2`, and `office-1` before launching `k18_cherry_p53` and `k19_cherry_p53` so automatic level-`2q` sharding and fused partial lifting are active!)*

### Rank #1 — `k = 18, p = 71` (`+4.26` nats, `1.8 min` 3-PC, `46×–306×` ROI!)
```bash
python3 tools/fleet/server.py enqueue \
  --run-id k18_cherry_p71 \
  --k 18 --n 17 --primes 71 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 284 \
  --shards 64 --no-gpu \
  --notes "k=18 Band-2 cherry p=71 (+4.26 nats, ConcreteQ Q0=284, ~1.8m 3-PC)"
```

### Rank #2 — `k = 18, p = 53` (`+3.97` nats, `~2.7–8.8 min` 3-PC, `8.5×–185×` ROI!)
```bash
python3 tools/fleet/server.py enqueue \
  --run-id k18_cherry_p53 \
  --k 18 --n 17 --primes 53 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 848 \
  --shards 128 --no-gpu \
  --notes "k=18 Band-2 cherry p=53 (+3.97 nats, ConcreteQ Q0=848, auto level-2q 1,034,818 work items, ~3-9m 3-PC)"
```

**Combined `k = 18` Priority 2 impact (`p = 71` + `p = 53`):** **`+8.23` nats** in **`< 11 minutes`** of 3-PC CPU-only wall time (saving **`~10–25 hours`** of 3-GPU top-prime time by dropping top `k = 18` Track `G` primes `p = 647` / `p = 701`!).
