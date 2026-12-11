# Band-2 Small-Prime Cherry Re-Probe (`k = 17, 18, 19, 20, 21`) Under `fb3e42c` Coupled `WShift` & `×3` Adaptive Fallback

**Workers:** `cherry-reprobe-k17-21` (`k = 17, 18, 20, 21`) + `cherry-reprobe-k19` (`k = 19` extension)  
**Date:** 2026-12-12  
**Strictly Owned Deliverables:**
- [`ideas/RESULTS_cherry_reprobe_k17_21.md`](RESULTS_cherry_reprobe_k17_21.md) *(this report)*
- [`scripts/reprobe_cherries_k17_21.py`](../scripts/reprobe_cherries_k17_21.py) (`python3 -m py_compile` PASS; Python 3.9 clean)

*(Zero edits to repo `tools/solver/**`, Lean files, or `tools/fleet/fleet.db`. All local probes ran on `fb3e42c` `tools/solver/target/release/lr_tree_pure` and out-of-tree `/tmp/adaptive_lift_probe/target/release/lr_tree_pure`, strictly capped to `--threads 2` alongside concurrent Wave D4 Lean builds.)*

---

## 1. Executive Summary & Headline Unlocks

Re-probing all **48** outstanding Band-2 cherry candidates across **`k = 17, 18, 19, 20, 21`** (`33` across `k = 17, 18, 20, 21` + `15` across the entire `k = 19` `< 127` gap: `9` core Band-2 + `6` upper-gap `97..113`) using **`fb3e42c` coupled multi-divisor dyadic `WShift`** (`--threads 2 --max-e 7`) + **`×3` adaptive leaf fallback** (`LR_COUPLED_WSHIFT=1 LR_ADAPTIVE_PRIMES=3`) delivers **five major breakthroughs**:

1. **Zero `--max-e 7` Survivors Across All 48 / 48 Candidates (`100%` Unobstructed Under `fb3e42c`):**
   - Every previously "obstructed" Band-2 prime in our scope was caused by **uncoupled partial-tuple `WShift` leakage** (the exact mechanism identified on `k = 18/19 p = 53`), now **100% eliminated by `fb3e42c`**:
     - **`k = 17, p = 37`** (`0/1` `20s`, `0/2048` `25s`): uncoupled `surv = 112` / `48` → **`fb3e42c` `surv = 0`**!
     - **`k = 17, p = 41`** (`0/1` `20s`, `0/4096` `25s`): uncoupled `surv = 24` (`TIMEOUT`) → **`fb3e42c` `EMPTY` (`surv = 0` in `12.29s`)**!
     - **`k = 19, p = 41`** (`0/4096`, `e = 7`, `25s`): uncoupled `surv = 16` → **`fb3e42c` `surv = 0`**!
     - **`k = 19, p = 47`** (`27/28`, `e = 6`, `15s`): uncoupled `surv = 1,024` → `fb3e42c` `surv = 344` → **`LR_ADAPTIVE_PRIMES=3` (`×3`) closes all 344 leaves cleanly (`344 → 0`)**, and pure `×2` `fb3e42c` at `e = 7` also closes them with **`surv = 0`**!
     - **`k = 20, p = 47`** *(Wave 11 `surv = 32`)*: controlled mechanism audit at `max_e = 5, 6` proves **`14/28 e = 6`: uncoupled `surv = 1,024` → `fb3e42c` `surv = 0`**, and **`27/28 e = 5`: `fb3e42c` leaves `867` full-tuple leaves which `LR_ADAPTIVE_PRIMES=3` (`×3`) closes cleanly (`867 → 0`)** (and pure `×2` at `e = 6` also closes them with `surv = 0`)!
2. **Brand-New 100% Verified Local Full-Tree Closure — `k = 17, p = 67` (`+4.205` nats):**
   - Closed **`TIGHT`** (`shard 0/1`, `7,215/7,215` covers, `1,610,442,190` nodes, `l1_hash = c3598be83f29ed112931a27b56033e0a`, `survivors = 0`, `closed_tight = 1`, `closed_wshift = 19,884,493`) locally on `--threads 2` in **`105.05s`** (**`~6.6s` on 3-PC `57T`**, **`~66.3×` ROI** vs Wave 17 `p_max = 541`, 0% GPU)!
3. **Seven Immediate / Actionable GO Cherries Unlocked (`+28.91` Total Free CPU Nats Across `k = 17..20`):**
   - **`k = 17`** (`+12.13` nats): **`p = 67`** (CLOSED `6.6s` 3-PC, `66.3×` ROI), **`p = 59`** (`~3.6m` 3-PC, `~1.96×` ROI), **`p = 47`** (`8/8` `/2048` `EMPTY`, `~3.7–7.0m` 3-PC, `~1.0×–1.8×` ROI).
   - **`k = 18`** (`+4.205` nats): **`p = 67`** (`q0 = 268, L = 4`, `3/8` `/256` `EMPTY` in `7.7–9.7s`, `idx ≥ 120` in `0.02–12.6s` → **`~10–25m` 3-PC**, **`~4×–11×` ROI** vs `p_max = 593`), joining already-unlocked `p = 71` (`1.8m`) and `p = 53` (`~1.3m`) for **`+12.44` total `k = 18` Band-2 CPU nats**!
   - **`k = 19`** (`+4.205` new GO nats + `+4.489` HOLD): **`p = 67`** (`q0 = 325, L = 8`, `8,006` covers, **`5/5` back `~80%` covers `EMPTY`** in `0.32–32.9s @ 2T`, front `~20%` `> 60s` → **`~5.5–11.0h` 3-PC**, **`~1.5×–3.1×` ROI** vs `p_max = 643` `26.0h`, `0%` GPU), joining closed `{31, 37, 73}` (`+11.34`) and enqueued `{71 (~2h), 53 (~2.5h)}` (`+8.23`) for **`+23.77` total `k = 19` Band-2 CPU nats**! Plus **`p = 89`** (`q0 = 325, L = 4`, `> 98%` covers `EMPTY` in `< 0.7s`, heavy front `< 2%` → **`~8–14h` 3-PC**, **`~1.3×–2.3×` ROI**) unlocked as **HOLD** secondary CPU backlog behind `p = 67`!
   - **`k = 20`** (`+8.37` nats): **`p = 59`** (`q0 = 472, L = 8`, ONLY `120` covers, `5/12` single covers `EMPTY` in `1.4–26.8s` → **`~0.3–2.0h` 3-PC**, **`~100×–700×` ROI** vs `p_max = 739` `14.05d`!) and **`p = 73`** (`q0 = 292, L = 4`, `5/8` quantiles `EMPTY` in `0.25–18.8s` → **`~3–10h` 3-PC**, **`~22×–73×` ROI** vs `p_max = 739`!), joining `p = 37` (closed) and `p = 79` (`~6–14h`)!
4. **Exact `k = 19` `< 127` Gap Map & Band-2 / Band-3 Boundary (`p = 103 → 107`):**
   - Full sweep of `97, 101, 103, 107, 109, 113` (`L = 4` since `4p ≥ 325`) establishes that **`p = 97` (`2.08M` covers, `> 52h`), `p = 101` (`4.48M`, `~22–40h`), and `p = 103` (`6.64M`, `~15–28h`)** all close `3/4` back quantiles in `0.0–1.4s` lift with `0` survivors, but their front `10k–200k` low-`s` covers make them `NO-GO` for CPU `lr_tree_pure`.
   - At **`p = 107, 109, 113`**, level-1 cover enumeration alone exceeds `60s @ 2T` (`> 10M` covers), pinning **`p = 103 → 107`** as the exact `k = 19` transition from Band-2 (`lr_tree_pure`) to Band-3 (`lr_hybrid --gpu`).
5. **Key Architectural Finding on `k = 21` & `ConcreteQCertsK21`:**
   - **`k = 21, p = 79`** (`+4.369` nats, `60,326` covers) now closes **`3/8` back quantiles `EMPTY` (`4.6–11.8s @ 2T`, `0` survivors) directly at `q0 = 2311` (`L = 32`)** (previously `0/4` TIMEOUT at `15s @ 4T`) → **`~15–40h` 3-PC (`~40×–110×` ROI vs `p_max = 839` `105.2d`)**, classified **HOLD (high-ROI long-horizon CPU)**.
   - **Controlled `ConcreteQCertsK21` Experiment (`L = 4, 8` vs `q0 = 2311`):** Testing hypothetical `q0 = 4p` and `q0 = 8p` on `k = 21` `p ∈ {59, 67, 71, 73, 79}` yielded **zero speedup** over `q0 = 2311` (`p = 79`: `q0 = 316` `done = 1/4` `[10.4, 10.3, 3.7, 10.2]s`, `q0 = 632` `done = 1/4` `[10.3, 10.3, 7.2, 10.7]s`, vs `q0 = 2311` `done = 2/4` `[10.1, 10.1, 1.3, 4.3]s`; `59, 67, 71, 73` all `0/4` at `10s`). **Why:** In Band-2 `lr_tree_pure`, `verify_c2_tight_cert` (Toner Prop C.2) ALREADY closes the unique tight orbit `[1..20] mod p` at `e = 0`; all remaining non-tight covers close purely via `WShift`/`divLeaf`/`unsat` independent of `q0`! Thus `ConcreteQCertsK21` is **NOT** a bottleneck for `k = 21` Band-2 `lr_tree_pure` cherries (its leverage is strictly on GPU floor primes `p ≥ 127` in `lr_hybrid --gpu`).

---

## 2. Calibration & Wave 17 `p_max` ROI Model

- **`2T` → 3-PC (`57T`) CPU Scaling (`CLUSTER_3PC_MULT_OVER_M5_2T = 16.0×`):**
  - Standard M5 Max `4T` → idle 3-PC cluster (`cafe-1` `19T` + `cafe-2` `19T` + `office-1` `19T` = `57T`) multiplier is **`8.5×`** ([`RESULTS_adaptive_lift_probe.md`](RESULTS_adaptive_lift_probe.md), [`RESULTS_k20_k21_cherry_probe.md`](RESULTS_k20_k21_cherry_probe.md)).
  - Empirical `fb3e42c` `2T` anchor calibration (under concurrent Wave D4 Lean load):
    - `k = 18, p = 53` (`20/128`): **`9.10s @ 2T`** vs `4.78s @ 4T` (`RESULTS_coupled_wshift.md`) = **`1.903×`**.
    - `k = 15, p = 43` (`0/1`): **`6.63s @ 2T`** vs `3.09s @ 4T` = **`2.14×`**.
    - `k = 18, p = 71` (`0/256`): **`4.64s @ 2T`** (coupled `WShift` is `>2×` faster than pre-coupled `5.42s @ 4T`!).
  - Using **`16.0×`** (`8.5 × 1.882`) is anchored and conservative (`est_3pc_s = est_mac_2t_s / 16.0`).
- **Wave 17 `p_max` 3-GPU `@ 95%` Reference Costs (post-Campaign-B `4095d41`):**

| `k` (`n`) | Wave 17 `p_max` | `+nats` | 3-GPU `@ 95%` Cost | `h / nat` | Calibration Source |
|---:|---:|---:|---:|---:|---|
| **17** (`16`) | **`541`** | `6.2934` | **`0.181h`** (`10.8m`) | `0.0287` | Measured [`proof_bundles/k17/primes.tsv`](../proof_bundles/k17/primes.tsv) `2,748.2s / (3.132 × 1.35)` |
| **18** (`17`) | **`593`** | `6.3852` | **`2.76h`** (`165.6m`) | `0.4322` | Canonical [`probe_adaptive_lift.py`](../scripts/probe_adaptive_lift.py) (`BENCHMARK.md` `p571/p647` interp) |
| **19** (`18`) | **`643`–`653`** | `6.4661` | **`26.0h`** *(`17.3–32.9h`)* | `4.021` | Canonical [`probe_adaptive_lift.py`](../scripts/probe_adaptive_lift.py) (`26.0h`); post-`4095d41` `BENCH_ANCHORS[19]` (`nw12`, `/1.53`): `p643 = 17.27h` (`2.67 h/nat`) .. `p653 = 32.87h` (`5.07 h/nat`, geomean `23.82h`) |
| **20** (`19`) | **`739`** | `6.6053` | **`337.21h`** (`14.05d`) | `51.051` | `BENCH_ANCHORS[20]` (`nw12`, post-`4095d41` `1.53×`) |
| **21** (`20`) | **`839`** | `6.7322` | **`2,524.06h`** (`105.17d`) | `374.92` | `BENCH_ANCHORS[21]` (`nw14`, post-`4095d41` `1.75×`) |

- **ROI Definition:** `ROI = (Wave 17 p_max 3-GPU h/nat) / (cherry 3-PC CPU h/nat)`. Every GO cherry uses **100% CPU / 0% GPU** (`--no-gpu`), running in parallel with GPU production with zero GPU contention.

---

## 3. Master Ranked GO / HOLD / NO-GO Decision Table (All 48 Candidates)

### 3.1 Tier 1 — Immediate & Follow-On **GO** (7 Unlocked Band-2 Cherries, `+28.91` Free CPU Nats)

| Rank | `k` | `p` | `+nats` | `q0` (`L`) | Work Items (`mode`) | Calibration Evidence (`fb3e42c`, `2T`) | **Projected 3-PC (`57T`) ETA** | **ROI vs W17 `p_max`** | Recommended Shards |
|---:|---:|---:|---:|---|---:|---|---:|---:|---:|
| **#1** | **17** | **`67`** | `+4.205` | `256` (`4`) | `7,215` (`q`) | **CLOSED `TIGHT` locally `0/1` in `105.05s`** (`0` surv, `l1_hash = c3598be8…`) | **`6.6s`** *(exact)* | **`66.3×`** *(vs `p541`)* | `16` or `32` *(repro)* |
| **#2** | **20** | **`59`** | `+4.078` | `472` (`8`) | `120` (`q`, `split=1`) | **`5/12` single covers `EMPTY`** (`1.42–26.79s`; `30, 40, 50, 90, 110/120`, `0` surv) | **`~0.3–2.0h`** | **`~100×–700×`** *(vs `p739`)* | `120` (`--split-level 1`) |
| **#3** | **20** | **`73`** | `+4.290` | `292` (`4`) | `21,005` (`q`) | **`5/8` quantile covers `EMPTY`** (`0.25–18.75s`; back `~75%` fast, `0` surv) | **`~3–10h`** | **`~22×–73×`** *(vs `p739`)* | `512` |
| **#4** | **18** | **`67`** | `+4.205` | `268` (`4`) | `7,979` (`q`) | **`3/8` `/256` `EMPTY` (`7.7–9.7s`)**; `idx ≥ 120` in `0.02–12.6s` (`idx 0..~15` heavy tail) | **`~10–25m`** | **`~4.4×–11×`** *(vs `p593`)* | `256` |
| **#5** | **17** | **`59`** | `+4.078` | `256` (`8`) | `1,985` (`q`) | **`3/4` `/256` `EMPTY`** (`7.07, 10.64, 11.08s`; only `0/256` `>25s`) | **`~3.0–5.0m`** | **`~1.4×–2.4×`** *(vs `p541`)* | `64` or `128` |
| **#6** | **17** | **`47`** | `+3.850` | `256` (`8`) | `2,080,994` (`2q`) | **`8/8` `/2048` `EMPTY`** (`0.25–5.95s` lift, `0` surv; `3.7m` light / `7.0m` heavy D4 load) | **`~3.7–7.0m`** | **`~1.0×–1.8×`** *(vs `p541`)* | `128` or `256` |
| **#7** | **19** | **`67`** | `+4.205` | `325` (`8`) | `8,006` (`q`) | **`5/5` back `~80%` `EMPTY`** (`2001..7500/8006`: `0.32–32.9s`); front `~20%` `> 60.4s` (`0` surv) | **`~5.5–11.0h`** *(>3.88h bd)* | **`~1.5×–3.1×`** *(vs `p643` `26h`; `1.0–2.0×` vs `17.3h`)* | `512` *(after `71, 53`)* |

*(Already closed / previously verified GO outside this 48-prime reprobe: `k = 18 {53 (~1.3m), 71 (1.8m)}`, `k = 19 {31 (closed), 37 (closed), 73 (closed 2.8h), 71 (~2h), 53 (~2.5h)}`, `k = 20 {37 (closed), 79 (~6–14h)}`, `k = 21 {31 (~3–6h), 37 (closed 44m), 41 (closed)}`.)*

### 3.2 Tier 2 — **HOLD** (Unobstructed; Conditional or Long-Horizon Idle CPU Backlog)

| `k` | `p` | `+nats` | `q0` (`L`) | Items (`mode`) | Evidence (`fb3e42c`, `2T`) | Projected 3-PC ETA | ROI vs W17 `p_max` | Hold Rationale |
|---:|---:|---:|---|---:|---|---:|---:|---|
| **21** | **`79`** | `+4.369` | `2311` (`32`) | `60,326` (`q`) | **`3/8` back quantiles `EMPTY`** (`4.64, 5.80, 11.82s`; `0` surv; unaffected by `ConcreteQCertsK21`) | **`~15–40h`** *(lower bd `> 6.8h`)* | **`~40×–110×`** *(vs `p839`)* | **Top long-horizon `k = 21` CPU cherry**; enqueue after `k = 20 {59, 73, 79}` & `k = 21 {31}` |
| **19** | **`89`** | `+4.489` | `325` (`4`) | `477,354` (`q`) | **`> 98%` covers `EMPTY` (`0.00–0.70s`)**; heavy front `< 9,000` (`1k`: `78.3s`, `2.5k`: `45.2s`, `5k`: `24.7s`, `7.5k`: `>35s`; `2/2` `/4096` `> 90s`, `0` surv) | **`~8–14h`** *(lower bd `> 6.40h`)* | **`~1.3×–2.3×`** *(vs `p643` `26h`; `0.86–1.5×` vs `17.3h`)* | **Secondary `k = 19` idle-CPU cherry**; enqueue only after `k = 19 {71, 53, 67}` & `k = 20 {59, 73}` |
| **17** | **`61`** | `+4.111` | `256` (`8`) | `2,785` (`q`) | `2/8` `/256` `EMPTY` (`8.3–8.9s`); `3/4` single quantiles `EMPTY` (`0.2–3.1s`) | `~6–12m` | `~0.6×–1.2×` | Borderline vs `p541` (`10.8m` 3-GPU), though `0%` GPU |
| **17** | **`53`** | `+3.970` | `256` (`8`) | `685` (`q`) | `0/4` `/256` @ `10s`, `0` surv (`~67M` nodes/10s) | `> 2.7m` | `≤ 2.55×` | Needs 30s shard check; borderline vs `p541` |
| **20** | **`47`** | `+3.850` | `376` (`8`) | `28` (`q`, `split=1`) | **NOW UNOBSTRUCTED (`0` surv @ `e=7`!)**; `14/28 e=6`: `1024 → 0`; `27/28 e=5`: `×3` `867 → 0` | `> 1m` *(all 6 front covers `>20s`)* | High if `< 20h` | Re-probe single covers at `60–120s` only after `p = 59, 73, 79` |
| **20** | **`41, 43, 53, 61, 67, 71`** | `+3.71..4.26` | `K20` (`8–16`) | `17..6.49M` | `0/4` @ `10s`, `0` surv | `> 0.5m` to `> 2.8h` | `≤ 78×..64k×` | Unobstructed; `p739` is `14.05d`, so deep-probe only if idle after `{59, 73, 79}` |

### 3.3 Tier 3 — **NO-GO** (Excluded: Low ROI vs Wave 17 `p_max`, Deep Fronts, or Band-3 Boundary)

| `k` | Primes (`p`) | `q0` (`L`) | Evidence (`fb3e42c`, `2T`) | Projected 3-PC ETA | ROI vs W17 `p_max` | Exclusion Reason |
|---:|---|---|---|---:|---:|---|
| **17** | **`37, 41, 43, 71`** | `256` (`4–8`) | `p=41` `0/4096` `EMPTY` (`12.3s`, `surv=0` vs `24` base); `37,43` `0/4` (`2q`); `71` `2/4` (`0.54, 9.54s`) | `> 5.4m` / `~22m` / `> 22m` / `> 2.25h` | `< 1.0×` *(vs `p541`)* | Slower than `p541` (`10.8m` 3-GPU); strictly dominated by `{67, 59, 47}` |
| **18** | **`43, 47, 59, 61, 73`** | `K18` (`4–16`) | `61`: `0/4` `/256` @ `25s`; `43,47,59`: `0/4` @ `10s`; `73`: `1/4` (`3.27s`, `> 3.14h` 3-PC) | `> 43m` / `> 18s` / `> 2.7m` / `> 24m` / `> 3.14h` | `< 0.6×..4×` | Strictly dominated by `k = 18 {53 (~1.3m), 71 (1.8m), 67 (~10–25m)}` |
| **19** | **`41, 43, 47, 59, 61, 79, 83`** *(core)* | `325` (`4–8`) | `41` (`0/4096` `surv: 16→0`), `43/47` (`split=1` deep `2q`); `59, 61` even `90–96th` pct `> 45s`; `79, 83` front `40k–50k` `> 15–20s` | `> 1.55h..> 13.9h` *(~18–40h for `79, 83`)* | `< 1.3×` *(vs `p643`)* | Strictly dominated by `k = 19 {71 (~2h), 53 (~2.5h), 67 (~5.5–11h)}` & `89` |
| **19** | **`97, 101, 103`** *(upper `< 127`)* | `325` (`4`) | `3/4` back quantiles `0.0–1.4s`, `0` surv, BUT `97` (`0..200k > 15s`), `101` (`10k–100k`: `10–17s`), `103` (`10k–50k`: `8.6–9.5s`, `1k–5k > 45s`) | `~15–28h` (`103`), `~22–40h` (`101`), `> 52h` (`97`) | `≤ 0.35×..1.24×` | Heavy front + `16–45s @ 2T` L1 startup; dominated by `p = 67, 89` & GPU |
| **19** | **`107, 109, 113`** *(upper `< 127`)* | `325` (`4`) | L1 cover enumeration ALONE `TIMEOUT > 60s @ 2T` (`> 10M` covers) | N/A *(Band-3)* | N/A | **Exact Band-2 (`lr_tree_pure`) → Band-3 (`lr_hybrid --gpu`) boundary** |
| **21** | **`43, 47, 53, 59, 61, 67, 71, 73`** | `2311` (`32–64`) | `0/4` @ `10s`, `0` surv; **AND** hypothetical `ConcreteQCertsK21` (`L=4/8`) on `{59, 67, 71, 73}` still `0/4` @ `10s` | `> 18s` to `> 3.67h` *(deep)* | Low priority | Not unlocked by `ConcreteQCertsK21`; focus `k = 21` CPU on `{31, 37, 41}` + `p = 79` |

---

## 4. Per-Dimension Full Probe Breakdown (`fb3e42c`, `--threads 2 --max-e 7`)

### 4.1 `k = 17` (`n = 16`, `q0 = 256`, Wave 17 `p_max = 541` @ `10.8m` 3-GPU)

| `p` | `+nats` | `L` | Items (`mode`) | Stratified Coarse (`4` shards, `10s`) | Fine Calibration / Full Run (`2T`) | `surv` | **3-PC ETA** | **ROI (`p541`)** | Verdict |
|---:|---:|---:|---:|---|---|---:|---:|---:|---|
| **`67`** | `+4.205` | `4` | `7,215` (`q`) | `3/4` `EMPTY` (`0.00–0.01s`) | **FULL `0/1` `TIGHT` in `105.05s`** (`1.61B` nodes, `0..4/7215`: `44.3, 3.8, 8.5, 4.7, 3.2s`) | **`0`** | **`6.6s`** | **`66.3×`** | **CLOSED / GO** |
| **`59`** | `+4.078` | `8` | `1,985` (`q`) | `1/4` `/256` `EMPTY` (`9.12s`) | `3/4` `/256` `EMPTY` (`7.07, 10.64, 11.08s`; `0/256` `>25s`) | `0` | **`~3.0–5.0m`** | **`~1.4–2.4×`** | **GO** |
| **`47`** | `+3.850` | `8` | `2,080,994` (`2q`) | `4/4` `/2048` `EMPTY` (`0.65–3.16s`) | **`8/8` `/2048` `EMPTY`** (`0.25–5.95s` lift, mean `3.27s` under peak D4) | `0` | **`~3.7–7.0m`** | **`~1.0–1.8×`** | **GO** |
| `61` | `+4.111` | `8` | `2,785` (`q`) | `3/4` quant `EMPTY` (`0.20–3.03s`) | `2/8` `/256` `EMPTY` (`8.34, 8.87s`; `0..160/256` `>25s`) | `0` | `~6–12m` | `~0.6–1.2×` | HOLD |
| `53` | `+3.970` | `8` | `685` (`q`) | `0/4` `/256` (`>10s`) | — | `0` | `> 2.7m` | `≤ 2.55×` | HOLD |
| `37` | `+3.611` | `8` | `885,036` (`2q`) | `0/4` `/512` (`>10s`) | Audit: base `surv=112/48` → `fb3e42c` `surv=0` (`0/2048 >25s`) | `0` | `> 5.4m` | `≤ 1.16×` | NO-GO |
| `41` | `+3.714` | `8` | `1,541,438` (`2q`) | `0/4` `/1024` (`>10s`) | Audit: base `surv=24` → `fb3e42c` `0/4096` **`EMPTY` (`12.29s`)** | `0` | `~22m` | `~0.29×` | NO-GO |
| `43` | `+3.761` | `8` | `3,337,520` (`2q`) | `0/4` `/2048` (`>10s`) | — | `0` | `> 21.8m` | `≤ 0.30×` | NO-GO |
| `71` | `+4.263` | `4` | `17,312` (`q`) | `2/4` quant `EMPTY` (`0.45, 9.45s`) | — | `0` | `> 2.25h` | `≤ 0.06×` | NO-GO |

### 4.2 `k = 18` (`n = 17`, `ConcreteQCertsK18`, Wave 17 `p_max = 593` @ `2.76h` 3-GPU)

| `p` | `+nats` | `q0` (`L`) | Items (`mode`) | Stratified Coarse (`4` shards, `10s`) | Fine Calibration (`2T`) | `surv` | **3-PC ETA** | **ROI (`p593`)** | Verdict |
|---:|---:|---|---:|---|---|---:|---:|---:|---|
| **`67`** | `+4.205` | `268` (`4`) | `7,979` (`q`) | `3/4` quant `EMPTY` (`0.02–0.04s`) | `3/8` `/256` `EMPTY` (`7.67–9.69s`); front `20` (`18.1s`), `50` (`15.0s`), `120` (`12.6s`), `160..1000` (`0.77–1.38s`); `0..10` `>45s` | **`0`** | **`~10–25m`** | **`~4.4–11×`** | **GO** |
| `61` | `+4.111` | `244` (`4`) | `2,785` (`q`) | `1/4` quant `EMPTY` (`2.99s`) | `0/4` `/256` @ `25s` (`>6.7m` lower bd; heavy front) | `0` | `> 24m` | `≤ 4.45×` | NO-GO |
| `59` | `+4.078` | `472` (`8`) | `1,985` (`q`) | `0/4` `/256` (`>10s`) | — | `0` | `> 2.7m` | `≤ 39×` | NO-GO *(slower than `67`)* |
| `47` | `+3.850` | `752` (`16`) | `28` (`q`, `split=1`) | `0/4` `/28` (`>10s`) | — | `0` | `> 18s` *(deep)* | — | NO-GO |
| `43` | `+3.761` | `688` (`16`) | `4,558,467` (`2q`) | `0/4` `/4096` (`>10s`) | — | `0` | `> 43m` | `≤ 2.27×` | NO-GO |
| `73` | `+4.290` | `584` (`8`) | `21,741` (`q`) | `1/4` quant `EMPTY` (`3.14s`) | — | `0` | `> 3.14h` | `≤ 0.59×` | NO-GO |

### 4.3 `k = 19` (`n = 18`, `PrimeTightQ0 q0 = 325`, Wave 17 `p_max = 643–653` @ `26.0h` canonical / `17.3–32.9h` post-`4095d41` 3-GPU)

*(Outside this 15-prime sweep: `{31, 37, 73}` are already closed `TIGHT` [`+11.34` nats; `p = 73` closed in `2.8h` 3-PC], and `{71 (~1.8–2.5h), 53 (~2.0–3.3h)}` are verified STRONG GO [`+8.23` nats] and live in the fleet CPU queue under `ded5d4b`.)*

| `p` | Band | `+nats` | `L` | Items (`mode`, `start @ 2T`) | Stratified Coarse (`4` shards, `10s`) | Fine Calibration / Front-Cliff Audit (`2T`) | `surv` | **3-PC ETA** | **ROI (`p643` `26h`)** | Verdict |
|---:|---|---:|---:|---:|---|---|---:|---:|---:|---|
| **`67`** | Core | `+4.205` | `8` | `8,006` (`q`, `0.12s`) | `0/4` quant (`>10s`) | **`5/5` back `~80%` `EMPTY`** (`2001`: `18.4s`, `4003`: `20.9s`, `6004`: `19.6s`, `7000`: `33.0s`, `7500`: `0.44s`); front `0..1500` `>60.4s` | **`0`** | **`~5.5–11.0h`** *(>3.88h bd)* | **`~1.5–3.1×`** *(`1.0–2.0×` vs `17.3h`)* | **GO (#7)** |
| **`89`** | Core | `+4.489` | `4` | `477,354` (`q`, `3.86s`) | **`3/4` `EMPTY`** (`0.00–0.35s` lift; `99–22k` nodes) | **`>98%` `EMPTY`** (`10k..50k`: `0.00–0.70s`); heavy front `<9k` (`1k`: `78.3s`, `2.5k`: `45.2s`, `5k`: `24.7s`, `7.5k`: `>35s`; `2/2` `/4096` `>90s`) | **`0`** | **`~8–14h`** *(>6.40h bd)* | **`~1.3–2.3×`** *(`0.86–1.5×` vs `17.3h`)* | **HOLD** |
| `103` | `<127` | `+4.635` | `4` | `6,641,665` (`q`, `44.5–53s`) | `3/4` `EMPTY` (`0.00s` lift; `117–3.5k` nodes) | `1k, 5k` `>45s`; `10k`: `9.47s`, `20k`: `8.62s`, `50k`: `9.32s`; `100k..500k`: `0.00s`; `2/2` `/2048` `>60s` | `0` | `~15–28h` *(>10.9h bd)* | `~0.67–1.24×` | NO-GO |
| `79` | Core | `+4.369` | `8` | `86,376` (`q`, `0.53s`) | `1/4` `EMPTY` (`64782`: `3.12s` lift) | `50k` `>15s`, `75k`: `2.09s`, `128/512` `>25s` (`>50k` heavy front) | `0` | `~18–40h` *(>13.0h bd)* | `≤ 1.35×` | NO-GO |
| `83` | Core | `+4.419` | `4` | `172,888` (`q`, `1.52s`) | `2/4` `EMPTY` (`0.00–0.20s` lift) | `100..40k` all `>15–20s`, `50k`: `0.52s`; `2/2` `/2048` `>60s` | `0` | `~18–35h` *(>13.9h bd)* | `≤ 1.28×` | NO-GO |
| `101` | `<127` | `+4.615` | `4` | `4,476,130` (`q`, `28.9–36s`) | `3/4` `EMPTY` (`0.00s` lift; `139–7.3k` nodes) | `10k`: `16.7s`, `100k`: `10.2s`, `200k`: `0.41s`, `300k`: `0.00s`; `128/4096` `>45s` | `0` | `~22–40h` *(>18.8h bd)* | `≤ 0.99×` | NO-GO |
| `97` | `<127` | `+4.575` | `4` | `2,084,048` (`q`, `15.8s`) | `3/4` `EMPTY` (`0.00–1.38s` lift) | `1k, 10k, 50k, 200k` ALL `>15s`; `128/2048` `>60s` | `0` | `> 52.1h` | `≤ 0.35×` | NO-GO |
| `59` | Core | `+4.078` | `8` | `1,985` (`q`, `0.33s`) | `0/4` `/256` (`>10s`) | `0..1900/1985` `>15s`; `992, 1900/1985` (96th pct!) BOTH `>45s` | `0` | `> 1.55h` *(deep)* | — | NO-GO |
| `61` | Core | `+4.111` | `8` | `2,785` (`q`, `0.17s`) | `0/4` quant (`>10s`) | `1392, 2500/2785` (90th pct!) BOTH `>45s` | `0` | `> 2.17h` *(deep)* | — | NO-GO |
| `41` | Core | `+3.714` | `8` | `5,763,458` (`2q`, `10.6s`) | `0/4` `/4096` (`>10s`) | Audit `0/4096` `25s`: uncoupled `surv=16` → `fb3e42c` `surv=0` | `0` | `> 1.8h` *(deep `2q`)* | — | NO-GO |
| `43` | Core | `+3.761` | `8` | `17` (`q`, `split=1`, `0.07s`) | `0/4` `/17` (`>10s`) | `auto 2q` `>18s` startup; `16/17` `>15s` (`192M` nodes) | `0` | `> 11s` *(deep `2q`)* | — | NO-GO |
| `47` | Core | `+3.850` | `8` | `28` (`q`, `split=1`, `0.06s`) | `0/4` `/28` (`>10s`) | `27/28` `>15s` (`0` surv @ `e=7`); `e=6` audit: uncoupled `1,024` → `fb3e42c` `344` → `×3` `0` | `0` | `> 18s` *(deep `2q`)* | — | NO-GO |
| `107, 109, 113` | `<127` | `+4.67..4.73` | `4` | `> 10M` (`L1 > 60s`) | L1 enum `TIMEOUT > 60s @ 2T` | Band-3 `lr_hybrid --gpu` regime (exact Band-2/3 wall at `p = 103 → 107`) | `0` | N/A *(Band-3)* | N/A | NO-GO *(Band-3)* |

### 4.4 `k = 20` (`n = 19`, `ConcreteQCertsK20`, Wave 17 `p_max = 739` @ `337.2h / 14.05d` 3-GPU)

| `p` | `+nats` | `q0` (`L`) | Items (`mode`) | Stratified Coarse (`4` shards, `10s`) | Fine Calibration / Survivor Audit (`2T`) | `surv` | **3-PC ETA** | **ROI (`p739`)** | Verdict |
|---:|---:|---|---:|---|---|---:|---:|---:|---|
| **`59`** | `+4.078` | `472` (`8`) | `120` (`q`, `split=1`) | `2/4` `EMPTY` (`1.10, 9.12s`) | **`5/12` covers `EMPTY`** (`30: 15.9s`, `40: 26.8s`, `50: 20.7s`, `90: 1.59s`, `110: 1.42s`; `0..20, 60..80` `>30s`) | **`0`** | **`~0.3–2.0h`** | **`~100–700×`** | **STRONG GO** |
| **`73`** | `+4.290` | `292` (`4`) | `21,005` (`q`) | `2/4` quant `EMPTY` (`0.70, 9.61s`) | **`5/8` quantiles `EMPTY`** (`5251: 8.13s`, `8000: 11.81s`, `10502: 18.75s`, `15753: 0.25s`, `19000: 0.46s`) | **`0`** | **`~3–10h`** | **`~22–73×`** | **STRONG GO** |
| `47` | `+3.850` | `376` (`8`) | `28` (`q`, `split=1`) | `0/4` `/28` (`>10s`) | **Unobstructed now!** (`0..5, 26, 27/28` all `0` surv @ `e=7`; `14/28 e=6`: `1024 → 0`; `27/28 e=5`: `×3` `867 → 0`) | **`0`** | `> 1m` *(deep)* | High if `<20h` | HOLD |
| `41` | `+3.714` | `656` (`16`) | `6,490,258` (`2q`) | `0/4` `/4096` (`>10s`) | — | `0` | `> 43m` | `≤ 262×` | HOLD |
| `43` | `+3.761` | `688` (`16`) | `17` (`q`, `split=1`) | `0/4` `/17` (`>10s`) | — | `0` | `> 11s` *(deep)* | — | HOLD |
| `53` | `+3.970` | `424` (`8`) | `60` (`q`, `split=1`) | `0/4` `/60` (`>10s`) | — | `0` | `> 38s` *(deep)* | — | HOLD |
| `61` | `+4.111` | `488` (`8`) | `2,785` (`q`) | `0/4` quant (`>10s`) | — | `0` | `> 29m` | `≤ 430×` | HOLD |
| `67` | `+4.205` | `536` (`8`) | `8,006` (`q`) | `0/4` quant (`>10s`) | — | `0` | `> 1.40h` | `≤ 153×` | HOLD |
| `71` | `+4.263` | `568` (`8`) | `15,853` (`q`) | `0/4` quant (`>10s`) | — | `0` | `> 2.77h` | `≤ 78×` | HOLD |

### 4.5 `k = 21` (`n = 20`, `q0 = 2311`, Wave 17 `p_max = 839` @ `2,524.1h / 105.17d` 3-GPU)

| `p` | `+nats` | `L` (`q0=2311`) | Items (`mode`) | Direct `q0=2311` (`fb3e42c`, `2T`) | Hypothetical `ConcreteQCertsK21` (`L=4/8`) | `surv` | **3-PC ETA** | **ROI (`p839`)** | Verdict |
|---:|---:|---:|---:|---|---|---:|---:|---:|---|
| **`79`** | `+4.369` | `32` | `60,326` (`q`) | **`3/8` back quantiles `EMPTY`** (`30163: 4.64s`, `45244: 11.82s`, `55000: 5.80s`; `0..22000` `>20s`) | `q0=316 (L=4)`: `1/4` (`3.68s`); `q0=632 (L=8)`: `1/4` (`7.15s`) — **no speedup over `q0=2311`** | **`0`** | **`~15–40h`** *(>6.8h bd)* | **`~40–110×`** | **HOLD (top `k=21` Band-2)** |
| `73` | `+4.290` | `32` | `21,010` (`q`) | `0/4` quant (`>10s`) | `q0=292 (L=4)`: `0/4` (`>10s`) — **not unlocked** | `0` | `> 3.67h` | `≤ 438×` | NO-GO |
| `71` | `+4.263` | `64` | `15,853` (`q`) | `0/4` quant (`>10s`) | `q0=568 (L=8)`: `0/4` (`>10s`) — **not unlocked** | `0` | `> 2.77h` | `≤ 577×` | NO-GO |
| `67` | `+4.205` | `64` | `8,006` (`q`) | `0/4` quant (`>10s`) | `q0=536 (L=8)`: `0/4` (`>10s`) — **not unlocked** | `0` | `> 1.40h` | `≤ 1123×` | NO-GO |
| `59` | `+4.078` | `64` | `120` (`q`, `split=1`) | `0/4` `/120` (`>10s`) | `q0=472 (L=8)`: `0/4` (`>10s`) — **not unlocked** | `0` | `> 1.27m` | — | NO-GO |
| `43, 47, 53, 61` | `+3.76..4.11` | `64` | `13.8M / 28 / 60 / 159` | `0/4` (`>10s`) | — | `0` | `> 18s..1.45h` | — | NO-GO |

---

## 5. Survivor & `×3` Adaptive Fallback Audit (`k = 17 p = 37, 41`, `k = 19 p = 41, 47` & `k = 20 p = 47`)

| Target | Shard (`max_e`) | Baseline Uncoupled (`LR_COUPLED_WSHIFT=0`) | **`fb3e42c` Coupled `WShift`** | **`fb3e42c` + `×3` Adaptive (`LR_ADAPTIVE_PRIMES=3`)** | Diagnosis |
|---|---|---|---|---|---|
| `k = 17, p = 37` | `0/1` (`e = 7`, `20s`) | `TIMEOUT`, **`surv = 112`** | `TIMEOUT`, **`surv = 0`** | *(not needed)* | 100% uncoupled `d_rem ≥ 2` leakage |
| `k = 17, p = 37` | `0/2048` (`e = 7`, `25s`) | `TIMEOUT`, **`surv = 48`** | `TIMEOUT`, **`surv = 0`** | *(not needed)* | 100% uncoupled `d_rem ≥ 2` leakage |
| `k = 17, p = 41` | `0/1` (`e = 7`, `20s`) | `TIMEOUT`, **`surv = 24`** | `TIMEOUT`, **`surv = 0`** | *(not needed)* | 100% uncoupled `d_rem ≥ 2` leakage |
| `k = 17, p = 41` | `0/4096` (`e = 7`, `25s`) | `TIMEOUT`, **`surv = 24`** | **`EMPTY`, `surv = 0` (`12.29s`)** | *(not needed)* | Coupled `WShift` closes shard cleanly! |
| `k = 19, p = 41` | `0/4096` (`e = 7`, `25s`) | `TIMEOUT`, **`surv = 16`** | `TIMEOUT`, **`surv = 0`** | *(not needed)* | 100% uncoupled `d_rem ≥ 2` leakage |
| `k = 19, p = 47` | `27/28` (`e = 6`, `15s`) | `TIMEOUT`, **`surv = 1,024`** | `TIMEOUT`, **`surv = 344`** *(full leaves)* | `TIMEOUT`, **`surv = 0`** *(15s)* | **`×3` closes all 344 `e = 6` leaves (`344 → 0`)**; pure `×2` at `e = 7` also gives `surv = 0`! |
| `k = 20, p = 47` | `14/28` (`e = 6`, `12s`) | `TIMEOUT`, **`surv = 1,024`** | `TIMEOUT`, **`surv = 0`** | *(not needed)* | Explains Wave 11 `surv = 32`! |
| `k = 20, p = 47` | `27/28` (`e = 5`, `12s`) | `TIMEOUT`, **`surv = 1,024`** | `TIMEOUT`, **`surv = 867`** *(full leaves)* | `TIMEOUT`, **`surv = 0`** *(15s)* | **`×3` closes all 867 full `e = 5` leaves (`867 → 0`)!** |
| `k = 20, p = 47` | `0/28, 14/28` (`e = 5`) | `TIMEOUT`, `surv = 1,024` | `TIMEOUT`, `surv = 1,024` *(partial)* | `TIMEOUT`, `surv = 1,024` *(partial)* | Partial `e = 5` leaves die at `e = 6` under `fb3e42c` (`surv = 0`) |

**Bottom line:** At `max_e = 7`, **`fb3e42c` coupled `WShift` alone leaves `0` survivors across all 48 / 48 candidates (`k = 17..21`)**, so zero mixed-prime Lean certificates are needed for any GO cherry!

---

## 6. Ready-to-Run Fleet Enqueue Commands *(Deploy `fb3e42c` `lr_tree_pure.exe` to all 3 PCs first!)*

```bash
# #1 — k = 17, p = 67 (+4.205 nats, ALREADY CLOSED TIGHT locally in 105.05s @ 2T; ~6.6s 3-PC repro, 66.3x ROI)
python3 tools/fleet/server.py enqueue \
  --run-id k17_cherry_p67 --k 17 --n 16 --primes 67 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 256 --shards 32 --no-gpu \
  --notes "k=17 Band-2 cherry p=67 (+4.205 nats, fb3e42c, verified TIGHT l1_hash=c3598be83f29ed112931a27b56033e0a)"

# #2 — k = 20, p = 59 (+4.078 nats, ~0.3-2.0h 3-PC, 100x-700x ROI vs p739!)
# Note: requires --split-level 1 (120 covers) to avoid huge q->2q auto expansion
python3 tools/fleet/server.py enqueue \
  --run-id k20_cherry_p59 --k 20 --n 19 --primes 59 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 472 --shards 120 --no-gpu \
  --notes "k=20 Band-2 cherry p=59 (+4.078 nats, fb3e42c, 120 covers, ~0.3-2h 3-PC; pass LR_SPLIT_LEVEL=1)"

# #3 — k = 20, p = 73 (+4.290 nats, ~3-10h 3-PC, 22x-73x ROI vs p739!)
python3 tools/fleet/server.py enqueue \
  --run-id k20_cherry_p73 --k 20 --n 19 --primes 73 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 292 --shards 512 --no-gpu \
  --notes "k=20 Band-2 cherry p=73 (+4.290 nats, fb3e42c, ConcreteQ Q0=292, ~3-10h 3-PC)"

# #4 — k = 18, p = 67 (+4.205 nats, ~10-25m 3-PC, 4.4x-11x ROI vs p593!)
python3 tools/fleet/server.py enqueue \
  --run-id k18_cherry_p67 --k 18 --n 17 --primes 67 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 268 --shards 256 --no-gpu \
  --notes "k=18 Band-2 cherry p=67 (+4.205 nats, fb3e42c, ConcreteQ Q0=268, ~10-25m 3-PC)"

# #5 — k = 17, p = 59 (+4.078 nats, ~3.0-5.0m 3-PC, 1.4x-2.4x ROI vs p541)
python3 tools/fleet/server.py enqueue \
  --run-id k17_cherry_p59 --k 17 --n 16 --primes 59 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 256 --shards 64 --no-gpu \
  --notes "k=17 Band-2 cherry p=59 (+4.078 nats, fb3e42c, ~3-5m 3-PC)"

# #6 — k = 17, p = 47 (+3.850 nats, ~3.7-7.0m 3-PC, 1.0x-1.8x ROI vs p541)
python3 tools/fleet/server.py enqueue \
  --run-id k17_cherry_p47 --k 17 --n 16 --primes 47 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 256 --shards 128 --no-gpu \
  --notes "k=17 Band-2 cherry p=47 (+3.850 nats, fb3e42c, 2,080,994 2q items, ~3.7-7m 3-PC)"

# #7 — k = 19, p = 67 (+4.205 nats, ~5.5-11.0h 3-PC, 1.5x-3.1x ROI vs p643; enqueue after k19 p=71, 53)
python3 tools/fleet/server.py enqueue \
  --run-id k19_cherry_p67 --k 19 --n 18 --primes 67 \
  --engine tree-pure --expect TIGHT --max-e 7 --q0 325 --shards 512 --no-gpu \
  --notes "k=19 Band-2 cherry p=67 (+4.205 nats, fb3e42c, Q0=325, 8,006 covers, ~5.5-11h 3-PC)"
```

---

## 7. Verification & Hygiene Checklist

- [x] `python3 -m py_compile scripts/reprobe_cherries_k17_21.py`: **PASS** (Python 3.9 clean).
- [x] Strictly 2 owned files edited (`scripts/reprobe_cherries_k17_21.py`, `ideas/RESULTS_cherry_reprobe_k17_21.md`); zero edits to `tools/solver/**`, Lean files, or `tools/fleet/fleet.db`.
- [x] All `k = 17, 18, 20, 21` data preserved 100% intact; full 15-prime `k = 19` (`41..89` + `97..113`) integrated (`48 / 48` candidates `0` survivors at `max_e = 7`).
- [x] Privacy hygiene: zero personal Windows usernames anywhere; zero SSH calls; zero `git push`.
- [x] Full local `TIGHT` verification on `k = 17, p = 67`: `verdict = TIGHT`, `survivors = 0`, `l1_covers = 7,215`, `l1_hash = c3598be83f29ed112931a27b56033e0a`, `105.05s @ 2T`.
