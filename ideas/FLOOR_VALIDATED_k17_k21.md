# Sharded Full-Tree Floor Validation & Final Prime Lists (`k = 17..21`, `p ∈ [29..211]`)

Complete, zero-timeout sharded full-tree validation of all **38** candidate small floor primes `p ∈ [29..211]` across **`k = 17, 18, 19, 20, 21`** (`190` `(k, p)` pairs total), combined with Wave 1's `(M = 2048, Q = 256)` `baseLcm` bounds (`LonelyRunner/Sieve/StagedCellsW17..21.lean`) and `PrimePowerGate` (`none`, `q2_7c`, `5c_7c`) via `lr-wbounds pick-primes`.

**Owned artifacts:**
- Resumable validation harness: [`scripts/validate_floor_k17_k21.py`](../scripts/validate_floor_k17_k21.py)
- Machine-readable validation records & ready-to-run prime lists: [`ideas/lists/floor_validated_k17_k21.json`](lists/floor_validated_k17_k21.json)
- Summary report: [`ideas/FLOOR_VALIDATED_k17_k21.md`](FLOOR_VALIDATED_k17_k21.md)

---

## 1. Executive Summary & Soundness Guarantees

1. **Strict Zero-Timeout Full-Tree Soundness:**
   - **Critical `lr-solver --timeout-ms` behavior avoided:** During initial probing we observed that when `lr-solver solve --timeout-ms` expires *after* collecting tight-orbit survivors on a partially explored tree, `lr-solver` reports `SURVIVOR ... tight_only=true` rather than `TIMEOUT`. To eliminate any possibility of falsely validating an incomplete tree, `scripts/validate_floor_k17_k21.py` **never passes `--timeout-ms` to `lr-solver`**; instead, all per-prime and per-chain wall caps are enforced externally via Python `subprocess.run(..., timeout=...)`, and every `SURVIVOR` shard is additionally required to satisfy `collected < max_survivors`.
   - Every `VALIDATED` prime completes **100% of shards** (`LR_SPLIT_DEPTH ∈ {3, 4}`, `sum(work_items) == total_work_items`, `0` timeouts), records exact additive `l1_covers` and exact mod-$2^{128}$ `wrapping_add` `l1_hash`, and satisfies Lean's exact closure criterion:
     - Prime `k ∈ {17, 19}`: `EMPTY` or `tight_only=true` (`non_tight=0`, closed by `TightOrbit.lean`).
     - Composite `k ∈ {18, 20, 21}`: `EMPTY`, or `tight_lift_only=true` with `Q = ℓ·p ≥ Q₀` (`Q₀ = 1621` for `k=18`, `1901` / `2081` for `k=20` std / `u19Base`, `7141` for `k=21`, per `CompositeTightK{18,20,21}.lean`).
2. **Headline Validation Outcomes (`190` `(k, p)` pairs, local `45s` cap, `4` workers × `4` threads):**
   - **`2` primes 100% `VALIDATED`** (both Band-1 prime-`k` exact hits closing at `ℓ = 1` in `4–5 ms`, with **`2/2` `--ref-cpu` bit-for-bit `l1_hash` parity PASS**):
     - **`k = 17, p = 31`** (`ℓ = 1`, `TIGHT`, `l1_covers = 1`, `l1_hash = f17a90e86c7bdec09ce073996c856fbc`, `0.004s`)
     - **`k = 19, p = 37`** (`ℓ = 1`, `TIGHT`, `l1_covers = 1`, `l1_hash = 75ae322f7a12e1e434422a9cf6b737d4`, `0.005s`)
   - **`79` primes excluded after emitting genuine non-tight survivors (`NON_TIGHT`) on shallow levels and blowing up (`TIMEOUT`) on deeper lifting chains** (`k=17`: 19, `k=18`: 24, `k=19`: 27, `k=20`: 8, `k=21`: 1).
   - **`109` primes excluded purely on local compute cap (`PURE_SLOW`)**: either level-1 cover trees of `10^8..10^{13}` Knuth nodes/covers (`p ≳ 73..211`, requiring fleet-scale compute) or Band-1 composite-`k` lifting blowups (`k=20 p=37` and `k=21 p=41`, where `ℓ = 1` already gives a unique tight cover `l1_covers = 1` in `0.1 ms`, but `Q = 37 < 1901` / `Q = 41 < 7141` forces lifting to `2,2,5` / `3,7`, which blows up even with `LR_ORDERLY=0` and `LR_SAT_JOINT=2`).
3. **Final Ready-to-Run Prime Lists (`lr-wbounds pick-primes`, `100% verify_log_bound_cert_sub: PASS`):**
   - Combining Wave 1's `(M = 2048, Q = 256)` bounds + `PrimePowerGate` (`q2_7c` / `5c_7c`) + our validated floor primes (`[31]` at `k=17`, `[37]` at `k=19`) cuts `∑ p^{8.5..10}` search cost by **`11.1%–29.1%` (`1.12×–1.41×`)** vs safe `p ≥ 211` without prime-power gates.
   - Highlights:
     - **`k = 17` Track `G` (`5c_7c` + `[31]`):** `p_max` drops `661 → 643` (`69p`), saving **`25.7%–29.1%`** (`1.35×–1.41×`; floor `[31]` alone contributes `12.0%–14.2%`).
     - **`k = 19` Track `G_SetII` (`q2_7c` + `[37]`):** `p_max` drops `811 → 797` (`92p`), saving **`20.6%–23.3%`** (`1.26×–1.30×`; floor `[37]` alone contributes `7.8%–9.0%`).
     - **`k = 21` Track `G` (`q2_7c`):** `p_max` drops **`1049 → 983`** (`119p`), eliminating **every prime above `1024`** (all primes fit in `BitSet8`/`BitSet10`) and saving **`22.8%–26.8%`** (`1.29×–1.37×`).

---

## 2. Validated Floor Primes & `--ref-cpu` Replay Parity

| `k` (`n`) | `p` | Minimal Chain (`ℓ`) | Verdict | `split_depth` / Shards (`work_items`) | `l1_covers` | Exact `l1_hash` (128-bit additive) | Prod Wall | `--ref-cpu` Wall | `--ref-cpu` Parity |
|---:|---:|---|---|---|---:|---|---:|---:|---|
| **17** (`16`) | **31** | `1` (`ℓ = 1`) | **`TIGHT`** | `3` / `1/1` (`1/1`) | `1` | `f17a90e86c7bdec09ce073996c856fbc` | `0.004s` | `0.006s` | **PASS (exact)** |
| **19** (`18`) | **37** | `1` (`ℓ = 1`) | **`TIGHT`** | `3` / `1/1` (`1/1`) | `1` | `75ae322f7a12e1e434422a9cf6b737d4` | `0.005s` | `0.005s` | **PASS (exact)** |

> [!NOTE]
> **Why `k = 17 p = 31` and `k = 19 p = 37` close at `ℓ = 1`, while `k = 20 p = 37` and `k = 21 p = 41` do not:**
> At `p = 31` (`k = 17`), `p = 37` (`k = 19, 20`), and `p = 41` (`k = 21`), `half_p = (p - 1)/2 ≤ n`, leaving literally **1** canonical level-1 cover (`l1_covers = 1`), which is the standard tight orbit `(1..n) mod p`. For prime `k ∈ {17, 19}`, `TightOrbit.lean` closes every lift of the mod-`p` tight orbit unconditionally at `ℓ = 1`. For composite `k ∈ {20, 21}`, `CompositeTightK20.lean` / `CompositeTightK21.lean` require `Q = ℓ·p ≥ 1901` (`2081` for `u19Base`) / `7141` (or `20 | ℓ` / `21 | ℓ` for `EMPTY`), and lifting that single cover to `2,2,5` / `3,7` still times out locally. Closing `p = 37 @ k = 20` and `p = 41 @ k = 21` directly in Lean (small-modulus tight-lift lemma) is a high-value follow-up target.

---

## 3. Complete Exclusion Summary (`188` Excluded `(k, p)` Pairs Across `p ∈ [29..211]`)

Every non-validated candidate prime is explicitly recorded in [`ideas/lists/floor_validated_k17_k21.json`](lists/floor_validated_k17_k21.json) with its Knuth `(nodes, l1)` estimate and per-chain attempt history. None were silently dropped and zero timed-out runs were marked validated.

| `k` (`n`) | Cascade Chains Tested | Validated | `NON_TIGHT → TIMEOUT` (Count & Primes with Observed Non-Tight Chains) | `PURE_SLOW` (Count & Primes Exceeding Local Cap on Tree Size / Lifting) |
|---:|---|---:|---|---|
| **17** (`16`) | `1`, `2,2,2,2`, `2,2,2,2,2`, `2,2,2,2,3`, `2,3,5`, `2,2,3,5` | **1** (`31`) | **19:** `29` (`1;16`), `37` (`16;30`), `41` (`16`), `43` (`16;32`), `47` (`16;32`), `53` (`16;32`), `59` (`16`), `61` (`16`), `67` (`16`), `71` (`16`), `73` (`16`), `79` (`16`), `89` (`16`), `103` (`16`), `107` (`16`), `109` (`16;32`), `113` (`16;32`), `131` (`16`), `139` (`16`) | **18:** `83` (`2.2e6`), `97` (`8.5e6`), `101` (`6.0e6`), `127` (`3.7e8`), `137` (`1.4e9`), `149..211` (`5.6e8..1.9e10`) *(note: in a dedicated 30s 16T probe, `83` and `97` also emitted `92` non-tight survivors at `ℓ = 16` in `24.6s` / `9.9s`)* |
| **18** (`17`) | `2,2,2,2`, `2,2,2,2,2`, `2,2,2,2,3`, `2,3,5`, `2,2,3,5` | **0** | **24:** `29` (`16`), `31` (`16`), `37` (`16;30`), `41` (`16;32;30`), `43` (`16;32`), `47` (`16`), `53` (`16`), `59` (`16`), `61` (`16;32`), `67` (`16;32`), `73` (`16;32`), `79` (`16`), `83` (`16`), `89` (`16`), `97` (`16`), `101` (`16`), `103` (`16`), `107` (`16`), `109` (`16;32`), `113` (`16;32`), `127` (`16`), `131` (`16`), `149` (`16`), `151` (`16`) | **14:** `71` (`2.6e5`), `137` (`8.7e8`), `139` (`7.6e8`), `157..211` (`2.9e9..7.7e10`) |
| **19** (`18`) | `1`, `2,2,2,2`, `2,2,2,2,2`, `2,2,2,2,3`, `2,2,3,5` | **1** (`37`) | **27:** `29` (`1;16`), `31` (`1;16`), `41` (`16;60`), `43` (`16`), `47` (`16`), `53` (`16;32`), `59` (`16;32`), `61` (`16;32`), `67` (`16`), `71` (`16`), `73` (`16`), `79` (`16;32`), `83` (`16`), `89` (`16`), `97` (`16`), `101` (`16`), `103` (`16`), `107` (`16`), `109` (`32`), `127` (`16`), `131` (`16`), `149` (`16`), `157` (`16`), `163` (`16`), `167` (`16`), `191` (`16`), `193` (`16`) | **10:** `113` (`6.2e7`), `137` (`9.6e9`), `139` (`5.8e9`), `151` (`2.0e9`), `173..181` (`4.7e10..9.1e10`), `197..211` (`1.2e11..3.0e11`) |
| **20** (`19`) | `2,2,5`, `2,2,7`, `5,7`, `2,2,2,2,2`, `2,2,5,7` | **0** | **8:** `29` (`20;28`), `31` (`20;28`), `41` (`20;28;32`), `43` (`20;28`), `47` (`20`), `53` (`20`), `61` (`20`), `97` (`32`) | **30:** `37` (`1.6e1`, Band-1 `Q₀` lift blowup), `59` (`9.5e4`), `67..79` (`1.4e6..6.5e7`), `83..211` (`5.1e8..5.9e11`) |
| **21** (`20`) | `3,7`, `3,3,7`, `2,2,2,2,2,2`, `3,7,7` | **0** | **1:** `31` (`21`) | **37:** `29` (`1.2e4`), `37` (`3.4e1`), `41` (`1.7e1`, Band-1 `Q₀` lift blowup), `43..61` (`4.6e5..4.3e7`), `67..211` (`2.8e6..7.6e12`) |

**Structural takeaway:** Across `k = 17..21`, non-Band-1 primes below `p = 211` split cleanly into two regimes:
1. **Small primes (`p ≲ 113–151`):** Absorption ladders (`mc_h(p) + minE(ℓ) ≤ n`) survive shallow levels (`ℓ = 16, 20, 21, 28, 30, 32`) while deeper levels (`ℓ = 48, 60, 63, 140, 147`) are still intermediate-lift-enumeration bound locally.
2. **Medium floor primes (`p ∈ [127..211]`):** Even the level-1 cover tree itself reaches `5×10^8 .. 7.6×10^{12}` nodes (`k = 17..21`), requiring distributed fleet shards rather than a single-machine `45–180s` run.

---

## 4. Final Ready-to-Run Prime Lists (`lr-wbounds pick-primes`, Wave 1 `M = 2048, Q = 256` + `PrimePowerGate`)

Every list below is generated directly by `lr-wbounds pick-primes` against Wave 1's materialized `StagedCellsW17..21.lean` `baseLcm` targets, verified with `ln D_total ≥ B_target` and **`verify_log_bound_cert_sub: PASS`**, and stored verbatim in [`ideas/lists/floor_validated_k17_k21.json`](lists/floor_validated_k17_k21.json). Cost savings are computed under `∑ p^α` for `α ∈ [8.5, 10.0]` relative to the safe `p ≥ 211` baseline without prime-power gates (`none`).

| `k` (`baseLcm`) | Track (`B_target`) | Bundle (`pp_mult`) | `#p` (`[p_min..p_max]`) | `ln D_total` (Margin) | `cert_sub` | Cost Cut vs Safe `p ≥ 211` (`α=8.5..10`) | Speedup (`α=8.5..10`) | Floor-Only Cut (Same Bundle) |
|---:|---|---|---|---:|---|---:|---:|---:|
| **17** (`12,252,240`) | `G` (`441.1670`) | `none` (`1`, safe `p≥211`) | `71p` (`[211..661]`) | `442.3126` (`+1.1456`) | **PASS** | baseline | `1.00×` | — |
| | | `q2_7c` (`119,119`) + `[31]` | `70p` (`[31..661]`) | `444.5189` (`+3.3519`) | **PASS** | **15.6%–17.3%** | `1.18×–1.21×` | **6.1%–7.8%** |
| | | **`5c_7c` (`2,977,975`) + `[31]`** | **`69p` (`[31..643]`)** | `441.2440` (`+0.0770`) | **PASS** | **25.7%–29.1%** | **`1.35×–1.41×`** | **12.0%–14.2%** |
| | `P` (`446.8025`) | `none` (`1`, safe `p≥211`) | `72p` (`[211..661]`) | `448.7309` (`+1.9284`) | **PASS** | baseline | `1.00×` | — |
| | | `q2_7c` (`119,119`) + `[31]` | `71p` (`[31..661]`) | `450.9437` (`+4.1412`) | **PASS** | **14.5%–16.1%** | `1.17×–1.19×` | `0.0%` |
| | | **`5c_7c` (`2,977,975`) + `[31]`** | **`70p` (`[31..661]`)** | `447.7377` (`+0.9352`) | **PASS** | **19.9%–21.7%** | **`1.25×–1.28×`** | **6.3%–6.7%** |
| **18** (`12,252,240`) | `G` (`512.3971`) | `none` (`1`, safe `p≥211`) | `82p` (`[211..733]`) | `513.9537` (`+1.5566`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`119,119`)** | **`80p` (`[211..719]`)** | `512.5063` (`+0.1092`) | **PASS** | **16.1%–18.5%** | **`1.19×–1.23×`** | `0.0%` |
| | | `5c_7c` (`2,977,975`) | `80p` (`[211..719]`) | `515.7252` (`+3.3281`) | **PASS** | **16.1%–18.5%** | `1.19×–1.23×` | `0.0%` |
| | `P` (`522.7510`) | `none` (`1`, safe `p≥211`) | `84p` (`[211..751]`) | `527.1390` (`+4.3880`) | **PASS** | baseline | `1.00×` | — |
| | | `q2_7c` (`119,119`) | `82p` (`[211..733]`) | `525.6416` (`+2.8906`) | **PASS** | **16.6%–19.2%** | `1.20×–1.24×` | `0.0%` |
| | | **`5c_7c` (`2,977,975`)** | **`81p` (`[211..733]`)** | `522.7898` (`+0.0388`) | **PASS** | **16.7%–19.2%** | **`1.20×–1.24×`** | `0.0%` |
| **19** (`232,792,560`) | `G_SetII` (`592.8470`) | `none` (`1`, safe `p≥211`) | `94p` (`[211..811]`) | `596.4951` (`+3.6481`) | **PASS** | baseline | `1.00×` | — |
| | | `none` (`1`) + `[37]` | `94p` (`[37..811]`) | `593.4714` (`+0.6244`) | **PASS** | **5.1%–5.4%** | `1.05×–1.06×` | **5.1%–5.4%** |
| | | **`q2_7c` (`2,263,261`) + `[37]`** | **`92p` (`[37..797]`)** | `594.7372` (`+1.8902`) | **PASS** | **20.6%–23.3%** | **`1.26×–1.30×`** | **7.8%–9.0%** |
| | | `5c_7c` (`56,581,525`) + `[37]` | `92p` (`[37..797]`) | `597.9561` (`+5.1091`) | **PASS** | **20.6%–23.3%** | `1.26×–1.30×` | `0.0%` |
| | `G_SetI` (`599.4480`) | `none` (`1`, safe `p≥211`) | `95p` (`[211..811]`) | `603.1909` (`+3.7429`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`) + `[37]`** | **`93p` (`[37..797]`)** | `601.4054` (`+1.9574`) | **PASS** | **20.6%–23.4%** | **`1.26×–1.30×`** | **9.2%–10.8%** |
| | `P` (`607.7126`) | `none` (`1`, safe `p≥211`) | `96p` (`[211..829]`) | `609.9111` (`+2.1985`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`) + `[37]`** | **`94p` (`[37..811]`)** | `608.1037` (`+0.3911`) | **PASS** | **20.3%–23.0%** | **`1.25×–1.30×`** | **5.1%–5.4%** |
| **20** (`232,792,560`) | `G` (`680.9709`) | `none` (`1`, safe `p≥211`) | `107p` (`[211..919]`) | `684.1906` (`+3.2197`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`)** | **`105p` (`[211..919]`)** | `685.2747` (`+4.3038`) | **PASS** | **12.1%–13.5%** | **`1.14×–1.16×`** | `0.0%` |
| | `P` (`706.0742`) | `none` (`1`, safe `p≥211`) | `110p` (`[223..937]`) | `706.0894` (`+0.0152`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`)** | **`108p` (`[211..937]`)** | `706.0816` (`+0.0074`) | **PASS** | **11.1%–12.2%** | **`1.12×–1.14×`** | `0.0%` |
| **21** (`232,792,560`) | `G` (`780.7272`) | `none` (`1`, safe `p≥211`) | `121p` (`[211..1049]`) | `780.7542` (`+0.0270`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`)** | **`119p` (`[211..983]`)** | `780.9021` (`+0.1749`) | **PASS** | **22.8%–26.8%** | **`1.29×–1.37×`** | `0.0%` |
| | `P` (`815.2810`) | `none` (`1`, safe `p≥211`) | `126p` (`[211..1069]`) | `815.3094` (`+0.0284`) | **PASS** | baseline | `1.00×` | — |
| | | **`q2_7c` (`2,263,261`)** | **`124p` (`[211..1049]`)** | `815.4917` (`+0.2107`) | **PASS** | **17.4%–19.9%** | **`1.21×–1.25×`** | `0.0%` |

---

## 5. Exact Verification & Reproduction Commands

```bash
# 1. Syntax check harness
python3 -m py_compile scripts/validate_floor_k17_k21.py

# 2. Live --ref-cpu spot-check replay & pick-primes regeneration from saved validation records
python3 scripts/validate_floor_k17_k21.py --ref-cpu-only --threads 8

# 3. Direct minimal-scalar --ref-cpu verification of the two validated floor primes
LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_DOM3=1 LR_GPU=0 LR_WGAIN=0 LR_HW=0 LR_CLIQUE=0 LR_BRANCH=0 LR_DUALINH=0 LR_IRRED=0 LR_NOGOOD=0 LR_SAT_JOINT=0 LR_SPLIT_DEPTH=3 LR_SHARD_INFO=1 LR_SHARD=0/1 \
  /Users/negative/workspace/lonely-runner/tools/solver/target/release/lr-solver solve 16 31 1 --threads 8 --max-survivors 100
LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_DOM3=1 LR_GPU=0 LR_WGAIN=0 LR_HW=0 LR_CLIQUE=0 LR_BRANCH=0 LR_DUALINH=0 LR_IRRED=0 LR_NOGOOD=0 LR_SAT_JOINT=0 LR_SPLIT_DEPTH=3 LR_SHARD_INFO=1 LR_SHARD=0/1 \
  /Users/negative/workspace/lonely-runner/tools/solver/target/release/lr-solver solve 18 37 1 --threads 8 --max-survivors 100

# 4. Full resumable sweep (re-runs all 190 (k, p) pairs if --resume omitted)
python3 scripts/validate_floor_k17_k21.py --workers 4 --threads 4 --cap-s 45 --max-survivors 100 --resume
```
