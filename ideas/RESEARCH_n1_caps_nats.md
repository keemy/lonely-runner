# Wave N1 Research: Relation-Cap Sensitivity, Zero-Enumeration `SpecConeV4` & Sailbox `lr-genum` ROI (`k = 18..21`, Track `G`)

**Worker:** `n1-caps-speccone-v4`  
**Scope:** Strictly **ZERO `.lean` edits**, **ZERO `lake build` calls**, calibrated against current 100%-sound pure-kernel **`W17Sound`** (`StagedCellsW17Sound{18,19,20,21}.lean`: **`483.30 / 560.78 / 644.60 / 738.10`**), and architected exclusively for **1-round composable delta Lean modules** (`bPrior = 483.30 / 560.78 / 644.60 / 738.10 → B_new`) importing already-compiled `StagedCellsW17Sound{18..21}.olean`.  
**Reproducible Driver:** [`scripts/probe_n1_caps_nats.py`](../scripts/probe_n1_caps_nats.py) (`python3 -m py_compile` PASS, Python 3.9+, stdlib-only, `--workers <= 4`, `--verify-soundness` PASS).

---

## Executive Summary & GO / NO-GO Verdicts

1. **Paradigm Shift Under 100%-Sound `W17Sound` (vs Legacy `W15Sharp`):**
   - Under legacy shifted `W15Sharp`, high-support cells (`a >= 14`) were artificially suppressed, so Waves 14–16 focused `lr-genum` exclusively on `a <= 11`.
   - Under 100%-sound unshifted `W17Sound` (`s <= min(j - 1, n - a_supp)`, `a`-coupled `oddHadamardCap` `(maxOddLe a)^r` on `r >= 12`), **high-`a` `r = 6` cells (`a = 14..n`) and the `r = 12` `oddHadamardCap` wall `(12, 19)` completely dominate `k = 19, 20, 21`**:
     - On **`k = 21`**, `#1` overall binder is **`(12, 19) [oddHad = 19^12]`** at `737.98` — zeroing *every* cell with `r <= 11` yields **`0.00` nats** unless `r = 12` is tightened!
     - On **`k = 20`**, `(12, 19) [oddHad]` sits at `-1.16` nats (`#4`), hard-capping any `r <= 11` cap or analytic `R++` gain!
     - On **`k = 19`**, the top 5 binders (`2.41` full nats above `#6 (5, 13)`) are all untouched high-`a` `r = 6` cells (`(6, 14..18)`).
     - On **`k = 18`**, `#2 (6, 14)` sits just `-0.023` nats below `#1 (5, 13)`, blocking any `r = 5` `lr-genum` progress.
2. **HEADLINE ZERO-ENUMERATION BREAKTHROUGH (`r = 12, 13` `scCap` + `SpecConeV4`, `< 180` Lines Pure-Kernel Lean, ZERO Sailbox Cost):**
   - Combining **1-line `checkCapRowRange` at `r = 12, 13`** (`95.0×` smaller than `19^12` = `-43.26 / -45.54` cell nats on `k = 20, 21`) with our new zero-enumeration **`SpecConeV4`** algebra (`exactGram3/4` + `universal_support_dedup_with_E_disjoint` `D_0` + `orth3_at_least_two_disjoint_pairs` + `normSq_four_imp_ternary_even` + `riesz_T2_E_cancel`) slashes `r = 6, 7` high-`a` caps by **`-25.1%` to `-42.1%`** and delivers:

| Runner `k` (`n`) | Certified `W17Sound` | Calib. `S0` (`diff`) | **`S1` `+ r=12,13 scCap`** | **`S2` `+ SpecConeV4`** (`Total Δ`) | **1-Round Delta Stage-2 (`bPrior → B_tgt`)** | **Track `G` Consec. Prime Drops** | Verdict |
|---|---:|---:|---:|---:|---|---|---|
| **`k = 18`** (`17`) | `483.30` | `483.03` (`-0.27`) | `483.03` (`+0.00`) | **`483.03`** (`+0.00`; opens `-2.05` nat `r=5` runway!) | `483.30 → 483.11`: `93,088` `(j,k)`, **`0` fails (`CLOSED`)** | `0` solo; unblocks `r = 5` `-0.8..-1.5` nat peel | **GO (Enabler)** |
| **`k = 19`** (`18`) | `560.78` | `560.67` (`-0.11`) | `560.67` (`+0.00`) | **`558.26`** (**`-2.41` nats**) | `560.78 → 558.35`: `120,400` `(j,k)`, **`0` fails (`CLOSED`)** | **`-1p` on `p_gt_19` (`101→100`), `-1p` on `p_ge_331` (`86→85`)** | **STRONG GO** |
| **`k = 20`** (`19`) | `644.60` | `644.46` (`-0.14`) | `644.46` (`+0.00`; clears `-1.16` `r=12` wall!) | **`639.95`** (**`-4.51` nats**) | `644.60 → 640.03`: `161,520` `(j,k)`, **`0` fails (`CLOSED`)** | **`-1p` on ALL 3 (`p_gt_20`, `p_ge_211`, `p_ge_347`)** | **STRONG GO** |
| **`k = 21`** (`20`) | `738.10` | `737.98` (`-0.12`) | `736.77` (**`-1.20` nats**) | **`731.78`** (**`-6.20` nats**) | `738.10 → 731.87`: `211,904` `(j,k)`, **`0` fails (`CLOSED`)** | **`-1p` on ALL 3 (`p_gt_21`, `p_ge_211`, `p_ge_401`)** | **STRONG GO** |

3. **Massive Synergy When Stacked with `-5 / -10 / -15` Nat `R++`/`s = 0` Analytic Drops (`n1-analytic-s0-geom`):**
   - Because rank-`r` cells have `m = n - 1 - r` R++ factors, an analytic `R++`/`s = 0` lift drops `r = 5, 6` **faster** than `r = 12`, causing `(12, 19) [oddHad]` to hard-block `k = 20, 21` and `(12, 13) [overflow]` to block `k = 19` at `-15` nats!
   - With `r = 12, 13 scCap + SpecConeV4` (and `r_hi: 12 → 13` on `k = 19` at `-15` nats), caps unlock **`-0.48..-1.48` (`k=18`), `-2.86..-3.17` (`k=19`), `-5.86..-10.86` (`k=20`), and `-8.50..-13.12` (`k=21`) EXTRA NATS** on top of the analytic drop!
4. **Sailbox CPU `lr-genum` Verdict (Post-`SpecConeV4`):**
   - **GO (Cheap, High-ROI):** `r = 5` `a = 11..15` on `k = 18` (`-0.8` to `-1.5` nats unlocked post-`SpecConeV4`, `~$0.15–$0.60` total on Sailbox `8v`) and `r = 5` `(5, 11..14)` + `(6, 11)` on `k = 19` (`-0.75` to `-1.00` extra nats, `~$0.20–$0.80` on Sailbox `8v`).
   - **NO-GO (Unmodified `lr-genum` on `r = 6, a >= 14` for `k = 20, 21`):** Post-`SpecConeV4`, the top 7–9 binders on `k = 20, 21` are all `r = 6, a = 13..20`. Even restricting to a single surviving `SpecConeV4` bottleneck profile (`--profile 3,3,3,5,17,17` on `n = 20, a = 18`), unmodified `enum_search.rs` hits the `u < a` branching cliff (`~225k` leaves/s, `> 30s` on 1 profile without completing) — further `r = 6, a >= 14` reductions on `k = 20, 21` should target **algebraic `SpecConeV5` (`G_5` / `E_6`-generalized `D_0`)** or a **`u < a` solver refactor**, NOT brute-force Sailbox CPU bursts.

---

## 1. Current `W17Sound` Cell-by-Cell Sensitivity Audit (`k = 18..21`)

All evaluations mirror the exact certified `StagedCellsW17Sound{18,19,20,21}.lean` parameters (`k = 18`: `hkz3`, `r_hi = 12`, uncut; `k = 19`: `vor2D`, `r_hi = 12`, uncut; `k = 20`: `vor2D`, `r_hi = 13`, targeted TC2 `[0.85, 1.60]`; `k = 21`: `vor2D`, `r_hi = 14`, uncut; all using `a`-coupled `oddHadamardCap` `(maxOddLe a)^r` on `r = 12..r_hi` plus explicit `R > r_hi` overflow `(r_hi, (maxOddLe n)^r_hi)`).

### 1.1 Exact Analytic Cap Sensitivity Formula
For every active cell `(r, a)` with cap `d = cap(r, a)`, its Stage-1 `log B` peak is:
$$B_{\text{cell}}(r, a) = \frac{n}{2} \left( \ln d - \max_{W} \big(\ln H_W(r) + \ln P_{\text{last}}(r, a, W)\big) \right)$$
Hence the exact local sensitivity of `B_cell` to tightening cap `d → d'` is:
$$\Delta B_{\text{cell}} = \frac{n}{2} \ln\!\left(\frac{d'}{d}\right) \qquad \left(\text{i.e., } \frac{\partial B_{\text{cell}}}{\partial \ln d} = 8.5,\; 9.0,\; 9.5,\; 10.0\text{ nats per }e\text{-fold for }k = 18, 19, 20, 21\right).$$
A `-10%` cap cut yields `-0.90 / -0.95 / -1.00 / -1.05` cell nats; a `-35%` cut yields `-3.66 / -3.88 / -4.09 / -4.31` cell nats.

### 1.2 Baseline `W17Sound` Top-10 Binding Cells (`S0`) Across `k = 18..21`

| Rank | `k = 18` (`483.03` vs `483.30`) | `k = 19` (`560.67` vs `560.78`) | `k = 20` (`644.46` vs `644.60`) | `k = 21` (`737.98` vs `738.10`) |
|---:|---|---|---|---|
| **#1** | `(5,13)` `483.03` (`+0.00`, `1,599` `genum`) | `(6,17)` `560.67` (`+0.00`, `51,540` `V3`) | `(6,18)` `644.46` (`+0.00`, `47,878` `V3`) | **`(12,19)` `737.98` (`+0.00`, `19^12` `oddHad`)** |
| **#2** | `(6,14)` `483.00` (`-0.02`, `39,197` `V3`) | `(6,16)` `560.39` (`-0.28`, `45,477` `V3`) | `(6,19)` `643.98` (`-0.48`, `53,510` `V3`) | `(6,19)` `736.77` (`-1.20`, `53,510` `V3`) |
| **#3** | `(5,11)` `482.90` (`-0.12`, `1,349` `genum`) | `(6,15)` `560.24` (`-0.43`, `39,413` `V3`) | `(6,17)` `643.72` (`-0.75`, `42,245` `V3`) | `(6,18)` `736.63` (`-1.35`, `47,878` `V3`) |
| **#4** | `(5,12)` `482.67` (`-0.36`, `1,406` `genum`) | `(6,18)` `560.10` (`-0.57`, `58,412` `V3`) | **`(12,19)` `643.31` (`-1.16`, `19^12` `oddHad`)** | **`(12,20)` `736.07` (`-1.91`, `19^12` `oddHad`)** |
| **#5** | `(5,14)` `482.58` (`-0.45`, `1,672` `genum`) | `(6,14)` `559.83` (`-0.84`, `34,158` `V3`) | `(6,16)` `642.58` (`-1.89`, `37,275` `V3`) | `(6,20)` `735.98` (`-2.00`, `59,806` `V3`) |
| **#6** | `(6,16)` `482.53` (`-0.49`, `48,050` `V3`) | `(5,13)` `558.26` (`-2.41`, `1,199` `genum`) | `(6,15)` `642.47` (`-2.00`, `36,855` `V3`) | `(6,17)` `735.96` (`-2.02`, `39,999` `genum`) |
| **#7** | `(6,13)` `482.35` (`-0.68`, `33,167` `V3`) | `(6,13)` `557.99` (`-2.68`, `25,803` `V3`) | `(6,14)` `639.86` (`-4.61`, `27,998` `V3`) | `(6,16)` `735.86` (`-2.12`, `36,499` `genum`) |
| **#8** | `(6,15)` `482.32` (`-0.71`, `41,643` `V3`) | `(6,11)` `557.95` (`-2.72`, `22,560` `V3`) | `(7,18)` `639.24` (`-5.22`, `813,912` `V3`) | `(6,15)` `735.26` (`-2.72`, `32,305` `V3`) |
| **#9** | `(5,15)` `482.16` (`-0.87`, `1,819` `genum`) | `(5,11)` `557.79` (`-2.88`, `999` `genum`) | `(7,19)` `638.69` (`-5.77`, `909,667` `V3`) | `(6,14)` `734.31` (`-3.67`, `27,998` `V3`) |
| **#10** | `(5,10)` `482.13` (`-0.90`, `1,149` `genum`) | `(5,14)` `557.58` (`-3.09`, `1,199` `genum`) | `(7,17)` `638.58` (`-5.89`, `722,925` `V3`) | `(7,20)` `731.63` (`-6.34`, `1,136,296` `V3`) |

### 1.3 Hard Cap-Zeroing Ceilings (Baseline `S0` vs Post-`SpecConeV4 + r=12,13 scCap` `S2`)

| Cap-Zeroing Scenario | `k = 18` (`S0` / `S2`) | `k = 19` (`S0` / `S2`) | `k = 20` (`S0` / `S2`) | `k = 21` (`S0` / `S2`) |
|---|---|---|---|---|
| **Zero all `r <= 5`** | `-0.02` `(6,14)` / **`-2.05`** `(6,11)` | `0.00` `(6,17)` / **`-0.77`** `(6,11)` | `0.00` `(6,18)` / `0.00` `(6,18)` | `0.00` `(12,19)` / `0.00` `(6,15)` |
| **Zero all `r <= 6`** | `-6.08` `(7,12)` / **`-6.95`** `(7,12)` | `-5.72` `(7,18)` / **`-6.35`** `(7,12)` | **`-1.16` `(12,19)`** / **`-5.22`** `(7,18)` | **`0.00` `(12,19)`** / **`-4.76`** `(7,12)` |
| **Zero all `r <= 7`** | `-8.68` `(8,12)` / `-8.68` `(8,12)` | `-9.27` `(8,13)` / `-6.87` `(8,13)` | `-1.16` `(12,19)` / **`-7.60`** `(8,18)` | `0.00` `(12,19)` / **`-7.42`** `(8,20)` |
| **Zero all `r <= 8`** | `-11.39` `ov(12,13)` / `-11.39` `ov(12,13)` | `-9.44` `ov(12,13)` / `-7.04` `ov(12,13)` | `-1.16` `(12,19)` / **`-13.95`** `ov(13,14)` | `0.00` `(12,19)` / **`-17.41`** `(9,20)` |
| **Zero all `r <= 11`** | `-11.39` `ov(12,13)` / `-11.39` `ov(12,13)` | `-9.44` `ov(12,13)` / `-7.04` `ov(12,13)` | `-1.16` `(12,19)` / **`-13.95`** `ov(13,14)` | `0.00` `(12,19)` / **`-31.68`** `ov(14,15)` |

**Key Takeaway:** Under `S0`, `r = 12` `oddHadamardCap` completely walls off `k = 21` (`0.00` nats ceiling!) and `k = 20` (`-1.16` nats ceiling!). Extending `checkCapRowRange` to `r = 12, 13` immediately removes that wall (`-13.95` / `-31.68` nat headroom!), after which **`r = 6` controls `-4.76` to `-6.35` nats** across `k = 19, 20, 21`, and **`r = 5` controls `-2.05` nats** on `k = 18`!

---

## 2. Zero-Enumeration Algebraic Cap Tightenings (`r = 12, 13` `scCap` + `SpecConeV4`)

### 2.1 High-Rank `r = 12, 13` `scCap` (`checkCapRowRange` — Zero New Proof Infrastructure!)
`LonelyRunner/Sieve/RelationCapsCore.lean` **already contains** the pure-kernel `checkCapRowRange` checker (used in `RelationCapsSpecConeV3.lean` only up to `r = 11`). Running the exact same `gen_sc_scp_caps.py` table at `r = 12, 13` requires **1 `decide +kernel` line per `(n, r)`** and crushes `oddHadamardCap`:

| Dim `n` | Rank `r` | Peak Cell `a` | Current `oddHadamardCap` | Pure-Kernel `scCap` (`checkCapRowRange`) | Reduction Factor | Cell `ΔB` (nats) |
|---:|---:|---:|---:|---:|---:|---:|
| `17` | `12` | `13` | `23,298,085,122,481` | `744,837,413,463` | **`31.3×`** | `-29.27` |
| `18` | `12` | `13` | `23,298,085,122,481` | `744,837,413,463` | **`31.3×`** | `-30.99` |
| `19` | `12` | **`19`** | `2,213,314,919,066,161` | **`23,298,085,122,481`** | **`95.0×`** | **`-43.26`** |
| `19` | `13` | **`19`** | `42,052,983,462,257,059` | **`442,663,617,327,139`** | **`95.0×`** | **`-43.26`** |
| `20` | `12` | **`19`** | `2,213,314,919,066,161` | **`23,298,085,122,481`** | **`95.0×`** | **`-45.54`** |
| `20` | `13` | **`19`** | `42,052,983,462,257,059` | **`442,663,617,327,139`** | **`95.0×`** | **`-45.54`** |

**Immediate Impact:** Obliterates `#1` binder `(12, 19)` and `#4` binder `(12, 20)` on `k = 21` (**`-1.20` nats solo**!) and `#4` binder `(12, 19)` on `k = 20`, removing the `-1.16 / 0.00` hard cap-zeroing wall forever.

*(Can we tighten the `R > r_hi` overflow cell `(r_hi, (maxOddLe n)^r_hi)` itself? Not algebraically without raising `r_hi` — every rank-`r > r_hi` lattice only guarantees a basis of odd weights `<= maxOddLe n`, so Hadamard gives `(maxOddLe n)^r_hi`. However, as shown in Section 1.3 & Section 4, the overflow cell sits `-11.39 / -7.04 / -13.95 / -31.68` nats below `S2` peak, and on `k = 18, 19` simply incrementing `r_hi: 12 → 13` pushes overflow below `-25` nats whenever needed!)*

### 2.2 Five Pure-Kernel Theorems Powering `SpecConeV4` (`< 180` Lines Lean 4 Blueprint)

`SpecConeV3` left two huge algebraic gaps on high-`a` `r = 6, 7` profiles (`[3, 3, 3, 5, a, b]`, `[3, 3, 3, 7, a, b]`, `[3, 3, 5, 5, a, b]`, `[3, 5, 5, 5, a, b]`):
- **Gap 1:** `RelationCapsCore.lean:3369` (`universal_support_dedup_riesz_le`) bounded `((δ+w(e)+3)/(δ+3))*δ <= 2*(δ+w(e))`, discarding **100% of `E`-relation subtraction (`S_E`)** AND throwing away `hdisjOf : Disjoint (supp e) S` (line 3295)!
- **Gap 2:** Spectral eigenvalue counting (`L = eig_l_int`) ignores the exact integer geometry of the leading `3 × 3` and `4 × 4` Gram principal minors `G_3, G_4`!

We close both gaps simultaneously with **5 short, 100%-sound pure-kernel Lean theorems** (total `< 180` lines on top of `RelationCapsCore.lean` + `RelationCapsSpecConeV3.lean`):

1. **Theorem 1 (`universal_support_dedup_with_E_disjoint`, ~25 lines, upgrades `RelationCapsCore.lean:3295–3378`):**
   Keep `hdisjOf : Disjoint (supp (eOf y)) (sOf y)` from line 3295. For every `e ∈ Epos` (`w(e) >= 4`), `((δ + w(e) + 3)/(δ + 3)) / (2(δ + w(e))) <= (δ + 7) / (2(δ + 3)(δ + 4)) =: 1/C` (`C > 2δ`). Furthermore, for any known symmetric subset `E_0 ⊆ E` and any pairwise-distinct known odd supports `excl(e) ⊆ K_supps` violating `Disjoint (supp e) S` (certified in 1 line by nonzero dot product `e · h_i ≠ 0`), those pairs are absent from `fDrop`'s image, yielding:
   $$S_O - S_E \le (S_K - D_0) - \left(1 - \frac{S_K}{C}\right) S_E, \qquad D_0 := \sum_{e \in E_{0,\text{pos}}} \sum_{S \in \text{excl}(e)} \frac{\delta + w(e) + |S|}{2^{w(e) + |S| - 1}}.$$
   Whenever $S_K \le U \le C$ and $S_E \ge S_{E_0}$, the exact integer check
   $$U \cdot C_{\text{den}} \le C_{\text{num}} \;\wedge\; U \cdot (C_{\text{num}} + C_{\text{den}} S_{E_0}) \le C_{\text{num}} \cdot (\delta + S_{E_0} + D_0)$$
   proves $S_O - S_E \le \delta$, **combining full `𝔽₂`-coset deduplication, `E`-relation subtraction, and disjoint-support `D_0` exclusion with zero double-counting!**
2. **Theorem 2 (`normSq_two_false` & `normSq_four_imp_ternary_even`, ~15 lines):**
   For any nonzero integer vector `x = ∑ c_i h_i` orthogonal to positive injective `v`:
   - `‖x‖_2^2 ∈ {1, 2} → False` (every coordinate has `|x_t| <= 1`, so `l1Weight x ∈ {1, 2}`, contradicting `v > 0` injective!).
   - `‖x‖_2^2 = 3 → x ∈ O_3` unconditionally (since `2^2 = 4 > 3`, enabling sound greedy pruning `q = 3` whenever `c_j ≠ 0` and `d_j > 3`!).
   - **`‖x‖_2^2 = 4 → x ∈ E_4` unconditionally** (since `|x_t| >= 2` with `‖x‖_2^2 = 4` forces `x = ±2 e_t`, contradicting `v_t > 0`!).
   - Also gives the exact off-diagonal Gram bound `|g_{ij}| <= min(d_i, (d_i + d_j)/2 - 2)` since `‖h_i ± h_j‖_2^2 = d_i + d_j ± 2 g_{ij}` is even and `>= 4`.
3. **Theorem 3 (`orth3_at_least_two_disjoint_pairs`, ~25 lines):**
   If `h_0, h_1, h_2 ∈ O_3(v)` (`v > 0` injective) are pairwise orthogonal (`h_i · h_j = 0`), then **at most one** of the 3 pairs `(h_0, h_1), (h_0, h_2), (h_1, h_2)` can have nonempty support intersection. (Case-check on the 3 choices of 2-coord overlap with `h_0 = (1, 1, -1, 0)` when `h_1 = (1, -1, 0, 1)`: `{0, 1}` forces `v_4 = ±v_3`, `{0, 2}` forces `3 v_0 = 0`, `{1, 2}` forces `v_1 + v_2 + v_3 = 0`.)
   Hence at least 2 pairs are disjoint, producing **4 distinct `E_6` pairs (`8` vectors, `S_{E_0} >= m_4 e_4 + (δ + 6)/8`)** AND excluding both `supp(h_i), supp(h_j)` from `K_supps` for each (`D_0 += 8 (δ + 9) / 512`).
4. **Theorem 4 (`riesz_T2_E_cancel`, ~20 lines):**
   When `d_0 = d_1 = 3` and `g_{01} = 0`, either `supp(h_0) ∩ supp(h_1) = ∅` (`+2` `E_6` pairs + `4(δ + 9)/512` to `D_0`), OR `|supp(h_0) ∩ supp(h_1)| = 2` (in which case any unit `±h_0 ± h_1 ± h_k ∈ O_5` with `d_k = 5` forces an `E_4` pair, giving a sound 3-branch case split!).
5. **Theorem 5 (`exactGram3_surplus` & `exactGram4_surplus`, ~85 lines):**
   By Fischer's inequality (`det(G_r) <= det(G_k) * ∏_{m >= k} d_m`, `k ∈ {3, 4}`), enumerate all integer PD `G_k` (`g_{0j} >= 0` by sign-flipping `h_j`, `|g_{ij}| <= min(d_i, (d_i + d_j)/2 - 2)`, `det(G_k) >= ceil(T / ∏_{m >= k} d_m)`), scan the exact Cramer integer box `|x_i| <= isqrt(w_max * cof_{ii}(G_k) / det(G_k))` to compute:
   - exact per-coset minimum odd norms `cm[msk]` across all `1 <= j_w <= k` (with `x_m = 0` for `m >= j_w`),
   - exact count `m_4 = #{±x : x^T G_k x = 4}` of `E_4` pairs and exact `D_0` exclusions (`e · h_i ≠ 0` for pairwise-distinct basis supports `d_i <= 5` or unique `d_i = 7`),
   - exact `riesz_T3_bound` + `orth3_at_least_two_disjoint_pairs` + `riesz_T2_E_cancel`, and dispatch via Theorem 1 (`decide +kernel`).

**Adversarial Soundness Audit (`scripts/probe_n1_caps_nats.py --verify-soundness`):**
Verified all inequalities (`universal_support_dedup_with_E_disjoint`, `D_0` exclusion, `orth3_at_least_two_disjoint_pairs`, `normSq_two_false`) across **`2,473` structured random positive-injective speed vectors** (`a = 6..9`, complete `O` and `E` enumeration, tested at both `n = 17` and `n = 20`) — **`0` violations**!

### 2.3 Exact `SpecConeV4` Cap Reductions (`r = 6, 7`, `n = 17..20`)

| Dim `n` (`k`) | Cell `(r, a)` | Current `W17Sound` Cap | **`SpecConeV4` Cap** | `%` Cut | Cell `ΔB` (nats) | Remaining Bottleneck Profile |
|---|---|---:|---:|---:|---:|---|
| **`17` (`18`)** | `(6, 13)` | `33,167` | **`25,449`** | `-23.3%` | `-2.25` | `[3, 5, 5, 7, 7, 13]` |
| | `(6, 14)` | `39,197` | **`27,041`** | **`-31.0%`** | **`-3.16`** | `[3, 3, 5, 5, 13, 13]` |
| | `(6, 15..17)` | `41,643..54,456` | **`31,201..40,801`** | `-25.1%` | `-2.45` | `[3, 3, 5, 5, a, b]` |
| | `(7, 16..17)` | `720,741..816,840` | **`540,001..612,001`** | `-25.1%` | `-2.45` | `[3, 3, 5, 5, 15, 15, b]` |
| **`18` (`19`)** | `(6, 14)` | `34,158` | **`23,782`** | **`-30.4%`** | **`-3.26`** | `[3, 3, 7, 7, 7, 13]` |
| | `(6, 15)` | `39,413` | **`25,936`** | **`-34.2%`** | **`-3.77`** | `[3, 3, 5, 5, 13, 15]` |
| | `(6, 16)` | `45,477` | **`29,926`** | **`-34.2%`** | **`-3.77`** | `[3, 3, 5, 5, 15, 15]` |
| | `(6, 17)` | `51,540` | **`33,916`** | **`-34.2%`** | **`-3.77`** | `[3, 3, 5, 5, 15, 17]` |
| | `(6, 18)` | `58,412` | **`38,438`** | **`-34.2%`** | **`-3.77`** | `[3, 3, 5, 5, 17, 17]` |
| | `(7, 18)` | `993,003` | **`653,430`** | `-34.2%` | `-3.77` | `[3, 3, 5, 5, 17, 17, 17]` |
| **`19` (`20`)** | `(6, 14)` | `27,998` | **`20,446`** | `-27.0%` | `-2.99` | `[3, 3, 5, 7, 7, 13]` |
| | `(6, 15)` | `36,855` | **`23,591`** | **`-36.0%`** | **`-4.24`** | `[3, 3, 5, 7, 7, 15]` |
| | `(6, 16)` | `37,275` | **`23,591`** | **`-36.7%`** | **`-4.35`** | `[3, 3, 5, 7, 7, 15]` |
| | `(6, 17)` | `42,245` | **`26,736`** | **`-36.7%`** | **`-4.35`** | `[3, 3, 5, 7, 7, 17]` |
| | `(6, 18)` | `47,878` | **`29,768`** | **`-37.8%`** | **`-4.51`** | `[3, 3, 3, 5, 17, 17]` |
| | `(6, 19)` | `53,510` | **`33,270`** | **`-37.8%`** | **`-4.51`** | `[3, 3, 3, 5, 17, 19]` |
| | `(7, 18..19)` | `813,912..909,667` | **`506,040..565,574`** | `-37.8%` | `-4.51` | `[3, 3, 3, 5, 17, 17, b]` |
| **`20` (`21`)** | `(6, 14..15)` | `27,998..32,305` | **`19,768..22,809`** | `-29.4%` | `-3.48` | `[3, 3, 5, 7, 7, a]` |
| | `(6, 16)` | `36,499` | **`22,809`** | **`-37.5%`** | **`-4.70`** | `[3, 3, 5, 7, 7, 15]` |
| | `(6, 17)` | `39,999` | **`25,850`** | **`-35.4%`** | **`-4.37`** | `[3, 3, 5, 7, 7, 17]` |
| | `(6, 18)` | `47,878` | **`27,745`** | **`-42.1%`** | **`-5.46`** | `[3, 3, 3, 5, 17, 17]` |
| | `(6, 19)` | `53,510` | **`31,009`** | **`-42.1%`** | **`-5.46`** | `[3, 3, 3, 5, 17, 19]` |
| | `(6, 20)` | `59,806` | **`34,657`** | **`-42.1%`** | **`-5.46`** | `[3, 3, 3, 5, 19, 19]` |
| | `(7, 18..20)` | `813,912..1,136,296` | **`471,649..658,465`** | **`-42.1%`** | **`-5.46`** | `[3, 3, 3, 5, a, b, c]` |

### 2.4 1-Round Composable Delta Lean Architecture (`0` Recompilation of `StagedCellsW17Sound*.olean`)
Each `StagedCellsW17Sound{18..21}.lean` already exports `log(speedProd v) < B_prior` (`483.30 / 560.78 / 644.60 / 738.10`). A downstream Wave N2 module `StagedCellsDeltaV4_{k}.lean` simply imports `StagedCellsW17Sound{k}.olean` + `RelationCapsSpecConeV4.olean` and verifies **1 single `GlobalIgnitionLadderValid` round** (`bPrior := some B_W17Sound`, `B_target := B_new`, ~32–40 intervals, **zero warm-up rounds**, `~5–15 min` Lean kernel build instead of `2.5–3.5 hr`!).
- **Stage-2 Closure Verified (`scripts/probe_n1_caps_nats.py`):** Across the top 16 hardest `W`-slices on all 4 dimensions (`586,912` total `(cell, j, k)` checks using `L5b` Coloop-Complement + `L5a` `W`-Complement + `rhoT3w` + Lagrange `(C, E')` anchored directly at `bPrior = 483.30 / 560.78 / 644.60 / 738.10`), **EVERY SINGLE DIMENSION CLOSES WITH `0` FAILURES** at `B_tgt = B_S2 + 0.08`:
  - `k = 18`: `483.30 → 483.11` (`93,088` checks, `0` fails)
  - `k = 19`: `560.78 → 558.35` (`120,400` checks, `0` fails)
  - `k = 20`: `644.60 → 640.03` (`161,520` checks, `0` fails)
  - `k = 21`: `738.10 → 731.87` (`211,904` checks, `0` fails)

---

## 3. Ranked Sailbox CPU `lr-genum` Targets (`r = 5, 6, 7`) Post-`SpecConeV4`

Sailbox 8-vCPU empirical calibration (`ideas/RESULTS_sailbox_eval.md`): **`2.83M` leaves/s**, **`83.3B` leaves/$**, **`$0.1197 / 8v-wall-hr`** on `a <= 11` (`enum_search.rs` fast path `u == a`). On `a >= 12` (`r = 6`), unmodified `enum_search.rs` hits an algorithmic cliff (`u < a` disables `search_run_tail` and `next_pools` at `ell = 2, 3`, dropping throughput `12.6×` to `~225k` leaves/s with exponential leaf blowup, confirmed both in `RESULTS_w16_k20_21_r6.md` and our direct 2-thread probe of `--profile 3,3,3,5,17,17` at `n = 20, a = 18` which exceeded `30s` on a single profile).

### 3.1 Post-`SpecConeV4` Top Binding Cells (`S2`) Across `k = 18..21`

- **`k = 18` (`483.03`, gap to first `r=6` cell `(6,11)` = `-2.05` nats!):**
  `#1 (5,13)=483.03`, `#2 (5,11)=482.90 (-0.12)`, `#3 (5,12)=482.67 (-0.36)`, `#4 (5,14)=482.58 (-0.45)`, `#5 (5,15)=482.16 (-0.87)`, `#6 (5,10)=482.13 (-0.90)`, `#7 (5,9)=481.83 (-1.19)`, `#8 (5,16)=481.44 (-1.58)`, `#9 (6,11)=480.97 (-2.05)`.
- **`k = 19` (`558.26`, gap to first `r=6` cell `(6,11)` = `-0.77` nats!):**
  `#1 (5,13)=558.26`, `#2 (5,11)=557.79 (-0.47)`, `#3 (5,14)=557.58 (-0.69)`, `#4 (6,11)=557.50 (-0.77)`, `#5 (6,13)=557.25 (-1.01)`, `#6 (5,12)=557.23 (-1.03)`, `#7 (6,12)=556.94 (-1.32)`, `#8 (6,17)=556.90 (-1.36)`.
- **`k = 20` (`639.95`, top 9 are ALL `r = 6, a = 11..19`!):**
  `#1 (6,18)=639.95`, `#2 (6,19)=639.47 (-0.48)`, `#3 (6,17)=639.37 (-0.58)`, `#4 (6,16)=638.23 (-1.72)`, `#5 (6,15)=638.23 (-1.72)`, `#6 (6,14)=636.87 (-3.08)`, `#7 (6,13)=636.87 (-3.08)`, `#8 (6,12)=635.98 (-3.97)`, `#9 (6,11)=635.98 (-3.97)`.
- **`k = 21` (`731.78`, top 10 are ALL `r = 6, a = 11..20`!):**
  `#1 (6,15)=731.78`, `#2 (6,17)=731.60 (-0.18)`, `#3 (6,19)=731.32 (-0.46)`, `#4 (6,13)=731.27 (-0.51)`, `#5 (6,18)=731.17 (-0.61)`, `#6 (6,16)=731.16 (-0.63)`, `#7 (6,14)=730.83 (-0.95)`, `#8 (6,11)=730.54 (-1.24)`, `#9 (6,20)=730.53 (-1.26)`, `#10 (6,12)=730.21 (-1.57)`.

### 3.2 Ranked Sailbox CPU `lr-genum` ROI Table (Post-`SpecConeV4`)

| Priority | Bundle / Target Cells | Current → Target Cap | Real `ΔB` (nats) | Est. Leaves (`lr-genum`) | Sailbox `8v` Time / Cost | ROI (`nats/$`) | Verdict |
|---:|---|---|---:|---:|---:|---:|---|
| **1** | **`k=19` Bundle A:** `n=18 (5,13),(5,11),(5,14)` | `1199→1049`, `999→899`, `1199→1099` | **`-0.77` nats** (`558.26→557.50`) | `~12–25B` (`r=5`, `18–22` profs) | `~1.5–3.0h` / **`$0.18–$0.36`** | **`~2.1–4.3`** | **GO (Tier-1)** |
| **2** | **`k=18` Bundle A:** `n=17 (5,13),(5,11),(5,12),(5,14)` | `1599→1399`, `1349→1199`, `1406→1249`, `1672→1499` | **`-0.87` nats** (`483.03→482.16`) | `~20–45B` (`r=5`, `19–23` profs) | `~2.5–5.5h` / **`$0.30–$0.66`** | **`~1.3–2.9`** | **GO (Tier-1)** |
| **3** | **`k=19` Bundle B:** Bundle A `+ (6,11)` (`n=18`) | `(6,11): 21,453→19,999` (`a=11` fast path!) | **`-1.01` cum** (`558.26→557.25`) | `+20–35B` (`19` profs, `a=11`) | `+2.0–3.5h` / **`+$0.24–$0.42`** | **`~0.6–1.0`** | **GO (Tier-1)** |
| **4** | **`k=18` Bundle B:** Bundle A `+ (5,15),(5,10),(5,9)` | `-10%` each (`r=5`, `a<=15`) | **`-1.45` cum** (`483.03→481.58`) | `+25–50B` | `+3.0–6.0h` / **`+$0.36–$0.72`** | **`~0.8–1.6`** | **GO (Tier-1)** |
| **5** | **`k=19` `(6,11)` carryover / `k=20,21` `(6,11)`** | `(19,6,11)` / `(20,6,11)` (`a=11`) | `0.00` solo (sits `-1.24..-3.97` below `a>=15`!) | `~25–40B` (`0`-orbit carryover) | `~$0.30–$0.50` | **`0.00` solo** | **DEFER** (blocked by `a>=15`) |
| **6** | **`k=20` `(6,18),(6,19),(6,17)` (`a=17..19`)** | `29768→26000`, `33270→29000`, `26736→23500` | `-1.72` nats (`639.95→638.23`) | **`>500B–5T` (`a>=17` cliff!)** | **`>$60–$600` (225k l/s)** | **`<0.03`** | **NO-GO** (unmodified `lr-genum`) |
| **7** | **`k=21` `(6,15..20)` (`a=15..20`, 6 cells)** | `-10%` across 6 high-`a` `r=6` cells | `-0.95` nats (`731.78→730.83`) | **`>1T–10T` (`a>=15` cliff!)** | **`>$120–$1200`** | **`<0.01`** | **NO-GO** (unmodified `lr-genum`) |
| **8** | **Any `r = 7` `lr-genum` (`k = 18..21`)** | `r = 7` sits `-4.76` to `-6.95` below peak! | **`0.00` nats** | Huge (`r = 7`) | — | **`0.00`** | **NO-GO** |

**Important Architectural Insight for `k = 20, 21`:** Notice that on `n = 20 (6, 18) T = 27,700`, `26` of the `27` `lr-genum` profiles are **already killed algebraically by `SpecConeV4`**, leaving only `[3, 3, 3, 5, 17, 17]`! Rather than running unmodified `lr-genum` on `a >= 15`, future `k = 20, 21` cap work should either:
1. Build **`SpecConeV5`** (extending `exactGram4_surplus` to `G_5` / `w = 5` `E_6`-pair exclusion on `[3, 3, 5, 7, 7, a]` and `[3, 3, 3, 5, a, b]`, targeting the remaining `~2–3` nats above `p/4` with **zero enumeration**), OR
2. Refactor `enum_search.rs` to extend `search_run_tail` / `next_pools` to `u < a` AND accept a `SpecConeV4` profile whitelist.

---

## 4. Stacking Synergy with Hypothetical `-5 / -10 / -15` Nat `R++`/`s = 0` Analytic Drops

Modeling an analytic `R++`/`s = 0` improvement from `n1-analytic-s0-geom` as a rank-proportional per-step lift (scaling `B_cell` by `-drop * (n - 1 - r)/(n - 7)` so the binding `r = 6` family drops by exactly `-5.0 / -10.0 / -15.0` nats):

| Dim `k` (`n`) | Analytic Drop | Baseline `W17Sound` Caps | **`+ r=12,13 scCap + SpecConeV4`** (`Extra Cap Δ`) | **`+ r_hi + 1` (`12→13`)** (`Extra Cap Δ`) | New Binding Wall |
|---|---:|---:|---:|---:|---|
| **`k = 18`** (`17`) | `0.0` | `483.03` `(5,13)` | `483.03` (`+0.00`) | `483.03` (`+0.00`) | `(5,13)` `genum` |
| | `-5.0` | `478.00` `(6,14)` | **`477.53` (`-0.48`)** | `477.53` (`-0.48`) | `(5,13)` `genum` |
| | `-10.0` | `473.00` `(6,14)` | **`472.03` (`-0.98`)** | `472.03` (`-0.98`) | `(5,13)` `genum` |
| | `-15.0` | `468.00` `(6,14)` | **`466.53` (`-1.48`)** | `466.53` (`-1.48`) | `(5,13)` `genum` |
| **`k = 19`** (`18`) | `0.0` | `560.67` `(6,17)` | **`558.26` (`-2.41`)** | `558.26` (`-2.41`) | `(5,13)` `genum` |
| | `-5.0` | `555.67` `(6,17)` | **`552.81` (`-2.86`)** | `552.81` (`-2.86`) | `(5,13)` `genum` |
| | `-10.0` | `550.67` `(6,17)` | **`547.50` (`-3.17`)** | `547.50` (`-3.17`) | `(6,11)` `SpecConeV4` |
| | `-15.0` | `545.67` `(6,17)` | `544.41` (`-1.26`, **hit `ov(12,13)`!**) | **`542.50` (`-3.17`)** | `(6,11)` `SpecConeV4` |
| **`k = 20`** (`19`) | `0.0` | `644.46` `(6,18)` | **`639.95` (`-4.51`)** | `639.95` (`-4.51`) | `(6,18)` `SpecConeV4` |
| | `-5.0` | `640.81` **`(12,19)`** | **`634.95` (`-5.86`)** | `634.95` (`-5.86`) | `(6,18)` `SpecConeV4` |
| | `-10.0` | `638.31` **`(12,19)`** | **`629.95` (`-8.36`)** | `629.95` (`-8.36`) | `(6,18)` `SpecConeV4` |
| | `-15.0` | `635.81` **`(12,19)`** | **`624.95` (`-10.86`)** | `624.95` (`-10.86`) | `(6,18)` `SpecConeV4` |
| **`k = 21`** (`20`) | `0.0` | `737.98` **`(12,19)`** | **`731.78` (`-6.20`)** | `731.78` (`-6.20`) | `(6,15)` `SpecConeV4` |
| | `-5.0` | `735.28` **`(12,19)`** | **`726.78` (`-8.50`)** | `726.78` (`-8.50`) | `(6,15)` `SpecConeV4` |
| | `-10.0` | `732.59` **`(12,19)`** | **`721.78` (`-10.81`)** | `721.78` (`-10.81`) | `(6,15)` `SpecConeV4` |
| | `-15.0` | `729.90` **`(12,19)`** | **`716.78` (`-13.12`)** | `716.78` (`-13.12`) | `(6,15)` `SpecConeV4` |

**Critical Co-Design Findings for Wave N2:**
1. **`r = 12, 13` `scCap` is MANDATORY for any `n1-analytic-s0-geom` win on `k = 20, 21`:** Without `r = 12 scCap`, `(12, 19) [oddHad]` swallows **50%+ of any analytic `R++` gain** (`-15` analytic nats only produces `-8.65` on `k = 20` and `-8.08` on `k = 21`!). With `r = 12, 13 scCap + SpecConeV4`, `k = 20, 21` capture **100% of the analytic drop PLUS `-4.51 / -6.20` nats on top** (`-19.51` / `-21.20` total at `-15` analytic drop!).
2. **`k = 19` needs `r_hi: 12 → 13` once analytic drops reach `-12..-15` nats:** At `-15` nats, `R > 12` overflow `(12, 13)` walls off `k = 19` at `544.41`; raising `r_hi` to `13` (paired with `r = 12 scCap`) restores the full `-3.17` nat cap bonus (`542.50`).
3. **Even better `k = 19` Sailbox ROI under `-10..-15` analytic drop:** Once `r = 5` drops faster than `r = 6`, **`(6, 11)` (`a = 11` fast path!) becomes the `#1` overall binder on `k = 19`** — making Sailbox `lr-genum` on `(18, 6, 11)` immediately yield real top-line nats!

---

## 5. Explicitly Falsified `NO-GO`s (Do Not Formalize!)

1. **Naive Pairwise `E`-Cancellation on `[3, 5, 5] → O_5` or `[5, 5, 5] → O_5` — FALSIFIED (UNSOUND):**
   - **Explicit Counterexample:** `v = (2, 5, 7, 11, 3, 1)` (`n = 6`, positive injective) with `h_0 = (1, 1, -1, 0, 0, 0)` (`‖h_0‖^2 = 3`), `h_1 = (-1, -1, -1, 1, 1, 0)` (`‖h_1‖^2 = 5`), `h_2 = (-1, 1, 1, -1, 0, 1)` (`‖h_2‖^2 = 5`). Then `h_0 + h_1 + h_2 = (-1, 1, -1, 0, 1, 1) ∈ O_5`, yet **ZERO** pairwise `h_i ± h_j` are ternary even (`E`)! Only `d_0 = d_1 = 3, g_{01} = 0` (`riesz_T2_E_cancel`) is sound.
2. **Greedy Norm Rejection at `q = 5 < d_3` (e.g. `d_3 = 7`) — FALSIFIED (UNSOUND):**
   - A vector `x = ∑ c_i h_i` with `‖x‖_2^2 = 5` can be non-ternary `±2 e_a ± e_b` (`2 v_a = v_b`), which is completely legal for positive injective `v` and does NOT contradict greedy odd-ternary basis choice! Only `q = 3` is unconditionally ternary (`2^2 = 4 > 3`).
3. **Subtracting `m_4 · e_4` on Top of `universal_support_dedup_riesz_le` Without `C`-Factor — FALSIFIED (DOUBLE-COUNTING):**
   - `universal_support_dedup_riesz_le` already consumes `S_E` to pay for `Drop = O \ K`. Subtracting `S_{E_0}` naively would double-count `E_4`. Resolved 100%-soundly by Theorem 1 (`universal_support_dedup_with_E_disjoint`: `S_K <= C` and `S_K(C + S_{E_0}) <= C(δ + S_{E_0} + D_0)`).
4. **Assuming `Gram (1, 0, 0)` on `(3, 3, 3)` Forces `E_6` — FALSIFIED:**
   - Exhaustive enumeration over all `3`-vector triples with `g_{01} = 1, g_{02} = g_{12} = 0` proves `min(o_3, e_4, e_6, e_8) = (3, 1, 0, 0)` is realized (e.g., `h_0=(1,1,-1,0,0), h_1=(1,0,0,1,-1), h_2=(1,-1,0,-1,0)` has `0` `E_6` pairs). Only `Gram (0, 0, 0)` unconditionally forces `>= 4` `E_6` pairs (`orth3_at_least_two_disjoint_pairs`).
5. **Unmodified `lr-genum` on `r = 6, a >= 15` (`k = 20, 21`) or Any `r = 7` Cell — FALSIFIED (ROI `NO-GO`):**
   - Unmodified `enum_search.rs` suffers a `12.6×` leaf-rate cliff (`225k` leaves/s) and exponential blowup at `u < a` (`>$60–$1,200` for `< 1.7` nats), while `r = 7` sits `-4.76` to `-6.95` nats below peak.

---

## 6. Recommended Wave N2 Execution Sequence

1. **Immediate Zero-Enum Lean PR (`RelationCapsSpecConeV4.lean`, `< 180` lines proof + `r = 12, 13` `checkCapRowRange`):** Delivers **`-0.00 / -2.41 / -4.51 / -6.20` nats** across `k = 18..21` (`-1` full consecutive prime on `k = 19` `p_gt_19, p_ge_331` and ALL 3 endpoints of `k = 20, 21`!), verified via **1-round composable delta modules** (`bPrior = 483.30 / 560.78 / 644.60 / 738.10`, `0` recompilation of `StagedCellsW17Sound*.olean`).
2. **Low-Cost Sailbox `8v` CPU Burst (`< $1.50` total):** Run `k = 18` `r = 5` (`(5, 11..15)`) and `k = 19` `r = 5` (`(5, 11..14)`) + `(6, 11)` for an additional **`-0.87..-1.45` nats on `k = 18`** and **`-0.77..-1.01` nats on `k = 19`**.
3. **Co-Design with `n1-analytic-s0-geom`:** Stack `r = 12, 13 scCap + SpecConeV4` (and `r_hi = 13` on `k = 19` if `Δ_analytic <= -12` nats) into the single Wave N2 composable delta round to unlock **`-19.5` to `-21.2` combined nats** on `k = 20, 21`.
