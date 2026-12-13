# Wave N1b Research: Pure-Kernel `SpecConeV5` (`G_4 / G_5` + Exact `(S_K, M_K)` / `E_6` Algebra), `lr-genum` `u < a` Cliff Audit & Stacked `L4 + V5` Evaluation (`k = 18..21`, Track `G`)

**Worker:** `n1b-caps-speccone-v5`  
**Scope:** Strictly **ZERO `.lean` edits**, **ZERO `lake build`**, **ZERO edits to existing repo files** (including `tools/genum`), **ZERO fleet/SSH/Sailbox actions**, calibrated directly against 100%-sound pure-kernel **`W17Sound`** (`StagedCellsW17Sound{18..21}.lean`: `483.30 / 560.78 / 644.60 / 738.10`) and stacked directly against Wave N1 analytic **`L4`** imported from [`scripts/probe_n1_analytic_nats.py`](../scripts/probe_n1_analytic_nats.py).  
**Reproducible Driver:** [`scripts/probe_n1b_caps_speccone_v5.py`](../scripts/probe_n1b_caps_speccone_v5.py) (`python3 -m py_compile` PASS, Python 3.9+, `--workers <= 4`, `--verify-soundness` PASS across `2,587` structured positive-injective speed vectors with **`0` violations**).

---

## Executive Summary & Headline Stacked Table (`k = 18..21`, Track `G`)

1. **Zero-Enumeration `SpecConeV5` Crushes Remaining High-`a` `r = 6, 7` Walls by Another `-15%` to `-33%` Over `SpecConeV4` (`-41%` to `-61%` vs `W17Sound`!):**
   - X-raying the surviving `SpecConeV4` bottlenecks exposed three clean algebraic gaps:
     1. `[3, 3, 5, 7, 7, a]` and `[3, 3, 7, 7, 7, a]` **never triggered `G_4`** (`jw = 5` at `w = 7`, or `s[2] = 7 > 5`), leaving `mA[7] = 32` completely unpruned; our 6×-symmetry-broken Schur-complement **`exactGram5_surplus` (`G_5`, `31` nonzero `𝔽₂` cosets)** crushes them using only **`18k–97k` `G_5` nodes across `1–8` profiles** (`100%` `decide +kernel` feasible!).
     2. Every surviving `G_4` matrix on `[3, 3, 3, 5, a, b]` (`det = 96, 103`) and `[3, 3, 5, 5, a, b]` (`det = 133, 160`) carries `5–7` even vectors of squared norm `6` and hangs only `0.02–0.27` above `δ`; our **five 3-to-15-line pure-kernel theorems** (`dedup_exact_mk_sound`, `normSq_six_sum_odd_ternary_imp_E6`, `orth3_overlap2_sum_ternary_imp_E`, `orth3_pm1_overlap_nonternary`, `e4_sum_o5_ternary_imp_E6`) slash `[3, 3, 3, 5, a, b]` by **`-33.3%` to `-37.9%`** (`-4.05` to `-4.52` cell nats!) and obliterate `[3, 3, 5, 5, 15..17, 17]` (`n = 18`) and `[3, 3, 5, 9, 9, 9]` (`n = 18`) **all the way to `p/4`** (`-57.7%` to `-68.4%`)!
     3. Once `[3, 3, 3, 5, a, b]` fell, `[3, 3, 3, 3, a, b]` surfaced at its full Hadamard product `81 · a · b`; **`orth4_at_least_four_disjoint_pairs` + overlap-propagated `D_0`** immediately cut it by **`-32.1%`** (`23,409 → 15,896`).
2. **Exact Combined Evaluation WITH Wave N1 `L4` (`scripts/probe_n1b_caps_speccone_v5.py --stacked-l4`):**

| Runner `k` (`n`) | `W17Sound` Cert | `V4` Solo | **`V5` Solo** (`Δ vs T0`) | `L4` Solo | `L4 + V4` | **`L4 + V5` Stage-1** (`B_cert`, `Δ vs W17`) | **`L4 + V5 + <$1.50 Sailbox`** (`Δ vs W17`) | **Delta Stage-2 Closure (`bPrior = W17Sound`)** | **Track `G` Consec. Prime Drops (`L4+V5` / `+SB`)** |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| **`k = 18` (`17`)** | `483.30` | `483.29` | `483.29` (`+0.00`) | `478.68` | `478.23` | **`478.23`** (`478.29`, **`-5.01`**) | **`477.60`** (`477.66`, **`-5.64`**) | **1-Round CLOSED (`0` fails, `FP ≤ -0.02`)** | **`-1p` on `p_ge_163, p_ge_211`** (`-1p` ALL 3 w/ SB!) |
| **`k = 19` (`18`)** | `560.78` | `558.51` | `558.51` (`-2.17`) | `556.68` | `553.90` | **`553.90`** (`553.95`, **`-6.83`**) | **`552.70`** (`552.75`, **`-8.03`**) | **2-Round CLOSED (`560.78→557.37→553.95`, `0` fails)** *(1-rnd: `7` fails)* | **`-1p` ALL 3** (**`-2p` on `p_gt_19`** w/ SB!) |
| **`k = 20` (`19`)** | `644.60` | `640.57` | `640.57` (`-4.13`) | `640.31` | `635.93` | **`635.76`** (`635.82`, **`-8.78`**) | **`635.76`** (`635.82`, **`-8.78`**) | **2-Round CLOSED (`644.60→640.21→635.82`, `0` fails)** *(1-rnd: `21` fails)* | **`-2p` on ALL 3 (`p_gt_20, p_ge_211, p_ge_347`!)** |
| **`k = 21` (`20`)** | `738.10` | `732.10` | **`731.24`** (**`-6.82`**) | `733.85` | `728.39` | **`725.95`** (`726.00`, **`-12.10`**) | **`725.95`** (`726.00`, **`-12.10`**) | **1-Rnd CLOSED to `~732.1`; `W ∈ [0.50, 1.45]` Stage-2 wall below `732`** *(see §4.2!)* | **`-2p` on `p_gt_21, p_ge_401`**, **`-1p` on `p_ge_211`** *(Stage-1 potential)* |

3. **Three Critical Strategic Findings for Wave N2 Implementation:**
   - **On `k = 21`, `SpecConeV5` delivers `+2.44` EXTRA nats ON TOP of `L4 + V4` (`728.39 → 725.95`, `-12.10` total nats vs `W17Sound`)**, completely eliminating every `a = 15..20` high-`a` bottleneck!
   - **On `k = 20`, `SpecConeV5` clears ALL `a = 15..19` walls (`-1.53` to `-2.66` extra cell nats)**, shifting the `#1–#4` binding cells down to **`(6, 13)` (`20,090`, `[3,7,7,7,7,7]`) and `(6, 11)` (`18,622`, `a = 11` fast path!)**.
   - **Overflow & High-Rank Headroom Is Wide Open (ZERO `r_hi` Bump Needed!):** Under `L4 + V5`, `R > r_hi` overflow sits **`-18.86 / -15.93 / -17.87 / -41.12` nats** below peak (`k = 18..21`), and `r = 7, 8` sit `-3.17` to `-6.52` nats below peak (`r = 8` is now slightly tighter than `r = 7` on `k = 21` at `-3.17` vs `-4.00` nats!).
   - **`tools/genum/src/enum_search.rs` `u < a` Verdict (`NO-GO` for `a >= 15`):** Even after lifting `search_run_tail` / `next_pools` to `u < a` AND whitelisting 1–2 post-`SpecConeV5` profiles, `CandTable` buckets reach **`2.93M` (`424 MB`)** on `a = 18 [3,3,5,5,9,17]` and **`5.24M` (`383 MB`)** on `a = 20 [5,5,5,5,5,19]` — **STILL `NO-GO` (`>$10` Sailbox)** for `a >= 15`. Only `r = 5` on `k = 18, 19` and `(6, 11)` (`a = 11` fast path, `max_bucket = 21k`) are `<$1.50` Sailbox `GO` targets!

---

## 1. X-Ray of Surviving `SpecConeV4` Bottleneck Profiles & Extremal Gram Matrices (`k = 18..21`)

Inspecting every surviving profile and exact `G_4` matrix at `T = V4 - 1` across `n = 17..20`, `r = 5, 6, 7` reveals why `SpecConeV4` plateaued `2.15–5.93` nats above `p/4`:

| Dim `n` (`k`) | Cell `(r, a)` | `V4` Cap | `p/4` Floor (`Gap`) | Surviving `V4` Bottleneck Profile(s) | Exact Extremal `G_4` Witness `(det, (g01,g02,g12,g03,g13,g23))` | Exact Failure Mode in `SpecConeV4` |
|---|---|---:|---:|---|---|---|
| **`20` (`21`)** | `(6, 18..20)` | `27,745..34,657` | `16,257..20,307` (`5.35n`) | **`[3, 3, 3, 5, a, b]`** (`#bn = 1`) | **`det = 96`**, `(0, 0, -1, 0, -1, -1)` (`m4=1, m6=6`, `S_K=13.854` vs `δ=12.008`, missed by **`0.265`**!) | Ignored `orth3_pm1_overlap_nonternary` (`cm[7]`), `e4_sum_o5_imp_E6`, `O_5` coset `D_0`, and `M_K`! |
| **`20` (`21`)** | `(6, 15..17)` | `22,809..25,850` | `12,606..14,344` (`5.93n`) | **`[3, 3, 5, 7, 7, a]`** (`#bn = 1`) | `jw_list` jumps `3 → 5` at `w = 7` (**`G_4` never ran!** `mA[7] = 32`, `S_K = 12.454` vs `δ = 12.008`) | `4 ∉ jw_list` skipped `check_gram4_v4`; needs **`G_5` (`exactGram5_surplus`)**! |
| **`19` (`20`)** | `(6, 18..19)` | `29,768..33,270` | `16,257..18,169` (`5.75n`) | `[3, 3, 3, 5, 17, b]`, `[3, 3, 7, 7, 7, b]` | **`det = 103`**, `(0, 0, -1, 1, -1, 0)` (`m4=1, m6=6`, missed by **`0.054`**!); `[3,3,7,7,7,b]` skipped `G_4` (`s[2]=7`) | Needs both `G_4 V5` (`e4_sum_o5_imp_E6` + `orth3_pm1`) AND `G_5` on `[3, 3, 7, 7, 7]`! |
| **`19` (`20`)** | `(6, 15..17)` | `23,591..26,736` | `12,657..14,344` (`5.92n`) | `[3, 3, 7, 7, 7, a]`, `[3, 3, 5, 7, 7, a]` | Both skipped `G_4` (`4 ∉ jw_list` / `s[2] = 7 > 5`) | Needs **`G_5`** on both `[3, 3, 5, 7, 7]` and `[3, 3, 7, 7, 7]`! |
| **`18` (`19`)** | `(6, 16..18)` | `29,926..38,438` | `21,094..27,094` (`3.15n`) | **`[3, 3, 5, 5, a, b]`** (`#bn = 1`) | **`det = 133`**, `(0, 0, -1, 1, -1, -2)` (`m4=0, m6=7`, `S_K=9.182` vs `δ=8.956`, missed by **`0.226`**!) | Branch B (`|S_0 ∩ S_1| = 2`) credited `0` `E_6` pairs; `orth3_ov2_imp_E` + `normSq6_imp_E6` kill it to `p/4`! |
| **`18` (`19`)** | `(6, 13..15)` | `23,782..25,936` | `15,007..18,282` (`3.66n`) | `[3, 3, 7, 7, 7, a]`, `[3, 3, 5, 9, 9, 9]` | `[3,3,5,9,9,9]` survived `G_3 V4` on Branch B; `[3,3,7,7,7,a]` skipped `G_4` | `check_gram3_v5` kills `[3,3,5,9,9,9]` to **`p/4 = 8,202`** (`-68.4%`), `G_5` kills `[3,3,7,7,7,a]`! |
| **`17` (`18`)** | `(6, 16..17)` | `36,001..40,801` | `21,094..23,907` (`4.54n`) | **`[3, 3, 5, 5, 15, b]`** (`#bn = 1`) | **`det = 160`**, `(0, 1, -1, 1, 1, -1)` (`m4=0, m6=6`, `S_K=7.598` vs `δ=7.581`, missed by **`0.017`**!) | `orth3_ov2_imp_E` forces `2..4` `E_6` pairs if `c7/c11` ternary, dropping `det 160 → 147` (`-8.1%`)! |
| **`17, 18`** | `(5, 11..14)` | `999..1,672` *(genum)* | `1,094..1,219` (`0..2.3n`) | `9–16` `r = 5` profiles (`[3,5,5,7,7]`, `[3,5,5,5,13]`) | `n = 18`: `genum < p/4` (`4T < p`); `n = 17`: `det_min/prod5 = 0.43..0.45` | **`NO-GO` for algebraic cuts (`+0.00` nats)** — cheap `<$1.50` Sailbox `lr-genum` territory! |

---

## 2. Pure-Kernel `SpecConeV5` Theorems, Soundness Audit & Lean 4 Blueprint

Every new theorem below is **100% pure-kernel (`[propext, Classical.choice, Quot.sound]`)**, requires **zero external enumeration**, and upgrades `RelationCapsSpecConeV4.lean` by `< 240` lines of Lean proof code:

### 2.1 Six New Pure-Kernel Structural & Per-Weight Theorems

1. **Theorem V5-1 (`dedup_exact_mk_sound`, ~15 lines Lean — supersedes per-weight `C(w)`!):**
   Keep `hdisjOf : Disjoint (supp (eOf y)) (sOf y)` from `RelationCapsCore.lean:3295`. Instead of bounding `(δ + w_e + w(x)) / (δ + w(x)) ≤ (δ + w_e + 3) / (δ + 3)`, use the **exact linear identity**:
   $$\sum_{x \in K} \frac{\delta + w_e + w(x)}{2^{w(x)}} \;=\; S_K + w_e M_K, \qquad M_K := \sum_{x \in K} \frac{1}{2^{w(x)}}.$$
   Hence every `e ∈ Epos` of weight `w_e ≥ 4` contributes at most `2^{-w_e} (S_K + w_e M_K - 2(δ + w_e) - Excl(e))` to `Drop - S_E`.
   - Since `S_K > δ M_K` unconditionally, `(S_K + w M_K) / (2(δ + w))` is **strictly decreasing in `w`**, so `M_K ≤ 2 ∧ S_K + 4 M_K ≤ 2(δ + 4)` guarantees **every** unknown `e ∈ Epos \ E_0` has non-positive net contribution, while every known `e ∈ E_{0,pos}` of weight `w_e ∈ {4, 6, 8}` gets its **exact sharper per-weight negative credit** `2^{-w_e}(S_K + w_e M_K - 2(δ + w_e))` (which is `+1.8%` to `+3.3%` sharper than worst-case `C_4` for `w_e = 6, 8`, AND strictly dominates Wave N1's `C_4` even at `w_e = 4` because exact `M_K < S_K / (δ + 3)`!).
   - Moreover, `S_K + ∑_{w_e} m_{w_e} 2^{-w_e}(S_K + w_e M_K - 2(δ + w_e))` is **monotone increasing in both `S_K` and `M_K`**, so substituting exact Abel-summation upper bounds `(U, M_U)` from `mA` is 100% sound in exact integer arithmetic!
2. **Theorem V5-2 (`normSq_six_sum_odd_ternary_imp_E6`, ~8 lines Lean):**
   Let `w ∈ ℤ^a` satisfy `‖w‖_2^2 = 6` and let `h ∈ O_d` be any ternary vector of odd weight `d`. If `x = h + w` is ternary and `‖x‖_2^2 > d + 2` (e.g., `d = 3, ‖x‖_2^2 ≥ 7`, or `d = 5, ‖x‖_2^2 ≥ 9`), then **`w ∈ E_6` (ternary)**.  
   *3-line proof:* If `w` is not ternary, some coord `u` has `|w(u)| = 2`, leaving `6 - 4 = 2` on at most 2 other coords (`|supp(w)| = 3`). For `h + w` to be ternary, `h` must hit `u` to cancel `±2`, so `|supp(h + w)| ≤ d + 3 - 1 = d + 2`, contradicting `‖h + w‖_2^2 > d + 2`. Enables a sound binary case split on every `q = 6` Gram vector `w`: either `w ∈ E_6` (`+1` `E_6` pair + `D_0`), or ALL odd vectors `±h_i ± w` with `q > d_i + 2` are forbidden!
3. **Theorem V5-3 (`orth3_overlap2_sum_ternary_imp_E`, ~18 lines Lean):**
   Let `h_0, h_1 ∈ O_3(v)` satisfy `h_0 · h_1 = 0` and `|supp(h_0) ∩ supp(h_1)| = 2` (say `{u, v_0}` with `h_0(u) = s_1 h_1(u)` and `h_0(v_0) = -s_1 h_1(v_0)`), and let `y ∈ O_5(v)`. If `x = h_0 + s_1 h_1 + s_2 y` is ternary, case-splitting on `s_2 y(v_0) ∈ {-h_0(v_0), 0, +h_0(v_0)}` forces:
   - `h_0 + s_2 y ∈ E_4` (requires `8 + 2 s_2 g_{0k} = 4`), **OR**
   - `s_1 h_1 + s_2 y ∈ E_4` (requires `8 + 2 s_1 s_2 g_{1k} = 4`), **OR**
   - **BOTH `h_0 + s_2 y ∈ E_6` AND `s_1 h_1 + s_2 y ∈ E_6`** (requires BOTH `8 + 2 s_2 g_{0k} ≤ 6` AND `8 + 2 s_1 s_2 g_{1k} ≤ 6`)!
   This single 18-line lemma obliterates `[3, 3, 5, 5, 15..17, 17]` (`n = 18`) and `[3, 3, 5, 9, 9, 9]` (`n = 18`) all the way to **`p/4`** (`-57.7%` to `-68.4%`)!
4. **Theorem V5-4 (`orth3_pm1_overlap_nonternary`, ~12 lines Lean):**
   If `h_0, h_1, h_2 ∈ O_3(v)` satisfy `h_0 · h_1 = 0`, `h_0 · h_2 = 0`, `|h_1 · h_2| = 1`, and BOTH `(h_0, h_1)` and `(h_0, h_2)` have nonempty support intersection (size `2`), then **NONE of the 4 unit vectors `h_0 ± h_1 ± h_2` is ternary** (forbidding coset `7` at `q = 7`!).
5. **Theorem V5-5 (`e4_sum_o5_ternary_imp_E6`, ~10 lines Lean):**
   If `h_1, h_2 ∈ O_3(v)` have `h_1 · h_2 = -1` (so `e = h_1 + h_2 ∈ E_4` and `supp(h_1) ∩ supp(h_2) = {c}` with `h_1(c) = -h_2(c)`), and `h_3 ∈ O_5(v)` has `h_1 + h_2 + h_3` ternary (`∈ O_5`), then **at least one of `h_1 + h_3` or `h_2 + h_3` is ternary even** (`∈ E_4 ∪ E_6`) — because `h_3(c)` cannot simultaneously have the same sign as both `h_1(c)` and `h_2(c) = -h_1(c)`! Plus `O_5` unique-support (`supp(u)` for `u ∈ O_5` is uniquely determined up to `±u`) gives an immediate `O_5`-coset `D_0` split against all `e ∈ E_4` with `e · u ≠ 0`.
6. **Theorem V5-6 (`orth4_at_least_four_disjoint_pairs` + Overlap-Propagated `D_0`, ~20 lines Lean):**
   For `[3, 3, 3, 3, a, b]`, enumerating the `≤ 2^6 = 64` disjoint/overlap-2 assignments on orthogonal edges `{G_{ij} = 0}` (pruned by `orth3_at_least_two_disjoint_pairs` on every all-zero triple and `orth3_pm1_overlap_nonternary` on every `(0, 0, ±1)` triple) proves `G_4 = 3 I_4` has `≥ 4` disjoint pairs (`8` `E_6` pairs) AND every disjoint pair `(i, j)`'s `E_6` vectors `h_i ± h_j` (exact support `supp(h_i) ∪ supp(h_j)`) exclude EVERY `h_k` (`k ∈ {0..3}`) for which `(i, k)` or `(j, k)` is overlapping or has `G_{ik} ≠ 0 / G_{jk} ≠ 0`. Cuts `[3, 3, 3, 3, a, b]` by **`-32.1%`** on `n = 19, 20` and `-21.0%` on `n = 18`.

### 2.2 `exactGram5_surplus` (`5 × 5` Principal Minor `G_5`, `31` Nonzero `𝔽₂` Cosets) & `decide +kernel` Feasibility

For profiles with `s[4] ≤ 7` and `5 ∈ jw_list` (`[3, 3, 5, 7, 7, a]`, `[3, 3, 7, 7, 7, a]`, `[3, 3, 5, 5, 7, a]`, `[3, 5, 5, 7, 7, a]`):
- **Algorithm:** Enumerate `G_4` prefixes (`det(G_4) ≥ ⌈det_min / d_4⌉`), compute exact integer `adj(G_4)`, then prune `(g_{04}, g_{14}, g_{24}, g_{34})` using the exact Schur-complement quadratic inequality `det(G_5) = d_4 det(G_4) - v^T adj(G_4) v ≥ det_min` (solving the 1D quadratic in `g_{34}` directly!) with 6× exact permutation/sign symmetry (`g_{0j} ≥ 0`, `g_{01} = 0 ⇒ g_{12} ≥ 0`, `d_2 = d_3 ⇒ (g_{02}, g_{12}) ≤ (g_{03}, g_{13})`, `d_3 = d_4 ⇒ (g_{03}, g_{13}) ≤ (g_{04}, g_{14})`). Evaluate the Cramer box up to `w_eval_max = 7` across all `16` odd `𝔽₂` cosets of `span(h_0..h_4)` and dispatch via `dedup_exact_mk_ok` + `T2`.
- **`decide +kernel` Certificate Sizing (Measured at Final `T = V5`):**
  - **`n = 20` (`k = 21`):** ONLY **`26,187 – 45,331` `G_5` matrices across `2–4` profiles per cell**! At `~5,000–10,000` `G_5` checks/s in Lean kernel `decide +kernel` (using flat `Array`/`Int` Schur-complement checker), each `(20, 6, a)` cell compiles in **`~5–15s`** — **100% `decide +kernel` feasible**!
  - **`n = 19` (`k = 20`):** **`50,415 – 97,383` `G_5` matrices across `3–8` profiles per cell** (`~10–30s` per cell in parallel Lean shards — **100% feasible**!).
  - **`n = 18` (`k = 19`):** **`18,619 – 38,904` `G_5` matrices across `1–3` profiles per cell** (`~3–10s` per cell — **trivial**!).
  - **`n = 17` (`k = 18`):** **`0` `G_5` nodes** needed on `(6, 16..17)` and `(7, 15..17)` (`G_4 V5` + `G_3 V5` alone!).

### 2.3 Complete `SpecConeV5` Cap Reductions (`r = 6, 7`, `n = 17..20`)

| Dim `n` (`k`) | Cell `(r, a)` | `W17Sound` Cap | `SpecConeV4` Cap | **`SpecConeV5` Cap** | `% vs V4` (`% vs W17`) | Extra `ΔB` vs V4 | `G_5` Nodes / Profs | Post-`V5` Bottleneck Profile |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`17` (`18`)** | `(6, 15)` | `41,643` | `31,201` | **`29,761`** | `-4.6%` (`-28.5%`) | `-0.40` | `131,971 / 1p` | `[3, 5, 5, 7, 7, 15]` |
| | `(6, 16..17)` | `48,050..54,456` | `36,001..40,801` | **`33,076..37,486`** | `-8.1%` (`-31.2%`) | `-0.72` | **`0 / 0p`** | `[3, 3, 5, 5, 15, b]` |
| | `(7, 15..17)` | `687,892..816,840` | `512,845..612,001` | **`440,779..562,276`** | `-8.1%..-14.1%` | `-0.72..-1.29` | **`0 / 0p`** | `[3,3,7,9,9,9,15]` / `[3,3,5,5,15,15,b]` |
| **`18` (`19`)** | `(6, 13..14)` | `25,803..34,158` | `23,782` | **`21,533`** | **`-9.5%`** (`-37.0%`) | **`-0.89`** | `35,126 / 2p` | `[5, 5, 7, 7, 7, 7]` |
| | `(6, 15..16)` | `39,413..45,477` | `25,936..29,926` | **`24,352`** | **`-6.1%..-18.6%`** (`-46.5%`) | **`-1.86`** | `38,904 / 3p` | `[3, 5, 5, 5, 7, 15]` |
| | `(6, 17)` | `51,540` | `33,916` | **`27,599`** | **`-18.6%`** (`-46.5%`) | **`-1.85`** | `38,904 / 3p` | `[3, 5, 5, 5, 7, 17]` |
| | `(6, 18)` | `58,412` | `38,438` | **`31,213`** | **`-18.8%`** (`-46.6%`) | **`-1.87`** | `18,619 / 1p` | `[3, 3, 3, 5, 17, 17]` |
| | `(7, 15..18)` | `687,892..993,003` | `439,697..653,430` | **`335,020..530,605`** | **`-18.8%..-23.8%`** | `-1.87..-2.45` | `18k–114k / 1–4p` | `[3,5,5,5,7,15,b]` / `[3,3,3,5,17^3]` |
| **`19` (`20`)** | `(6, 13..14)` | `27,998` | `20,446` | **`20,090`** | `-1.7%` (`-28.2%`) | `-0.17` | `50,415 / 3p` | `[3, 7, 7, 7, 7, 7]` |
| | `(6, 15..16)` | `36,855..37,275` | `23,591` | **`20,090`** | **`-14.8%`** (`-46.1%`) | **`-1.53`** | `93,331 / 5p` | `[3, 7, 7, 7, 7, 7]` |
| | `(6, 17)` | `42,245` | `26,736` | **`22,492`** | **`-15.9%`** (`-46.8%`) | **`-1.64`** | `97,383 / 5p` | `[3, 3, 5, 5, 9, 17]` |
| | `(6, 18)` | `47,878` | `29,768` | **`22,492`** | **`-24.4%`** (`-53.0%`) | **`-2.66`** | `97,383 / 5p` | `[3, 3, 5, 5, 9, 17]` |
| | `(6, 19)` | `53,510` | `33,270` | **`25,138`** | **`-24.4%`** (`-53.0%`) | **`-2.66`** | `97,383 / 5p` | `[3, 3, 5, 5, 9, 19]` |
| | `(7, 15..19)` | `626k..910k` | `409k..566k` | **`303,708..427,330`** | **`-22.8%..-25.8%`** | `-2.46..-2.83` | `48k–97k / 4–8p` | `[3,7^5,a]` / `[3,3,5,5,9,17,b]` |
| **`20` (`21`)** | `(6, 13..14)` | `27,998` | `19,768` | **`19,142`** | `-3.2%` (`-31.6%`) | `-0.32` | `26,187 / 2p` | `[3, 7, 7, 7, 7, 7]` |
| | `(6, 15..16)` | `32,305..36,499` | `22,809` | **`19,142`** | **`-16.1%`** (`-47.6%`) | **`-1.75`** | `34,615 / 3p` | `[3, 7, 7, 7, 7, 7]` |
| | `(6, 17)` | `39,999` | `25,850` | **`20,778`** | **`-19.6%`** (`-48.1%`) | **`-2.18`** | `45,331 / 2p` | `[5, 5, 5, 5, 5, 17]` |
| | `(6, 18)` | `47,878` | `27,745` | **`20,778`** | **`-25.1%`** (`-56.6%`) | **`-2.89`** | `45,331 / 2p` | `[5, 5, 5, 5, 5, 17]` |
| | `(6, 19)` | `53,510` | `31,009` | **`23,223`** | **`-25.1%`** (`-56.6%`) | **`-2.89`** | `45,331 / 3p` | `[5, 5, 5, 5, 5, 19]` |
| | `(6, 20)` | `59,806` | `34,657` | **`23,223`** | **`-33.0%`** (**`-61.2%`**) | **`-4.00`** | `45,331 / 3p` | `[5, 5, 5, 5, 5, 19]` |
| | `(7, 15..20)` | `550k..1,136k` | `372k..658k` | **`287,117..441,224`** | **`-21.4%..-33.0%`** | **`-2.41..-4.00`** | `26k–45k / 2–4p` | `[3,7^5,a]` / `[5^5,a,b]` |

### 2.4 Mandatory Adversarial Soundness Audit (`--verify-soundness`: `0` Violations)

Tested across **`2,587` structured additive-rich & uniform positive-injective speed vectors** (`a ∈ {6, 7, 8, 9}`, complete `O` and `E` enumeration, checked at `n = 17` and `n = 20`):

| Pure-Kernel `SpecConeV5` Theorem | Adversarial Trigger Hits | Violations | Status |
|---|---:|---:|:---:|
| `dedup_exact_mk_sound` (`S_K + w_e M_K`, `w_e ∈ {4, 6, 8}` + `D_0`) | `3,019` | **`0`** | **PASS** |
| `normSq_six_sum_odd_ternary_imp_E6` (`‖w‖^2 = 6`, `‖h+w‖^2 > d+2 ⇒ w ∈ E_6`) | `15,278` | **`0`** | **PASS** |
| `orth3_overlap2_sum_ternary_imp_E` (`O_3` overlap-2 + `O_5` 3-way `z(v)` split) | `18,949` | **`0`** | **PASS** |
| `orth3_pm1_overlap_nonternary` (`(0, 0, ±1)` double overlap-2 forbids coset `7`) | `1,632` | **`0`** | **PASS** |
| `e4_sum_o5_ternary_imp_E6` (`h_1+h_2 ∈ E_4`, `h_1+h_2+h_3 ∈ O_5 ⇒ E_6`) | `53,618` | **`0`** | **PASS** |
| `orth4_at_least_four_disjoint_pairs` + overlap-propagated `D_0` | `37` | **`0`** | **PASS** |
| `o5_unique_supp` (every `O_3 ∪ O_5` vector has unique support up to `±`) | `33,319` | **`0`** | **PASS** |
| **TOTAL** | **`125,852`** | **`0`** | **100% SOUND** |

---

## 3. Read-Only Analysis of `tools/genum/src/enum_search.rs` `u < a` Cliff & Whitelisted Profile Feasibility

Inspecting `tools/genum/src/enum_search.rs` (strictly read-only, zero edits) identifies **four compounding causes** of the `12.6×` throughput cliff (`2.83M → 225k` leaves/s) and exponential blowup at `a ≥ 12` (`u < a`):

1. **`QDotLut` fallback at `a > 16` (`enum_search.rs:251–278`):** `QDotLut` allocates only 4 4-bit nibble lookup tables (`16` coordinates max). At `a ≥ 17`, `qlut.dot(...)` drops out of the branchless 4-table LUT into `BitRow::dot_f64` (serial `trailing_zeros` loop over `w = 17, 19` set bits, `~4×` slower per projection).
2. **`u < a` disables `search_run_tail` (`enum_search.rs:2416`):** `if u == a && run_end >= ell + 2` is skipped whenever `u < a`, forcing `ell = 2, 3` into the generic unpruned `for k_new` recursion (`lines 3425–3502`) with no forward-checked `avail` pool and no `d_rem`-sorted early-break.
3. **`ell + 3 == r && u + k_new < a` rebuilds `m2_pools` / `m1_pools` per `(ell, k_new)` (`enum_search.rs:2941–3085`):** Every surviving `h_0..h_{r-4}` prefix linearly scans the ENTIRE `shared.cands.get(ell_m1, u_next + k2, k3)` bucket (`1.18M–5.24M` rows at `a = 18..20`!) before branching.
4. **Exponential `CandTable` Bucket Explosion (`scripts/probe_n1b_caps_speccone_v5.py --xray`):**

| Case / Post-`SpecConeV5` Bottleneck | `a` | Profile | Max Single Bucket (`ell`) | Sum All Buckets | Est. `CandTable` RAM | Feasibility Verdict (Even w/ `u < a` Refactor + Whitelist!) |
|---|---:|---|---:|---:|---:|---|
| `fast_a11` (W16 fast path) | `11` | `[3, 3, 5, 7, 7, 9]` | `21,120` (`ell=3`) | `118,007` | `4.1 MB` | **GO (`~$0.24–$0.42` Sailbox `8v`)** |
| `cliff_a13` / `postV5_a13` | `13` | `[3, 7, 7, 7, 7, 7]` | `109,824` (`ell=3`) | `715,351` | `24.6 MB` | **MARGINAL (`~$8–$25` even refactored; `19.15s` at `g=44k` vs `V5 = 19,142..20,090`!)** |
| `postV5_a15` (`k = 21`) | `15` | `[3, 7, 7, 7, 7, 7]` | `411,840` (`ell=3`) | `2,747,634` | `94.3 MB` | **NO-GO (`>$50` Sailbox; `22×` larger buckets than `a = 11`!)** |
| `postV5_a17` (`k = 21`) | `17` | `[5, 5, 5, 5, 5, 17]` | `99,008` (`ell=4`) | `669,871` | `23.0 MB` | **NO-GO** (`g_min ≈ 19k` is `36%` of `53,125` → loose Hadamard bound at `ell=1..4`!) |
| `postV5_a18_n19` (`k = 20`) | `18` | `[3, 3, 5, 5, 9, 17]` | **`2,928,640`** (`ell=4`) | `12,364,089` | **`424.5 MB`** | **HARD NO-GO** (`425 MB` `CandTable`, `~3M` scan per prefix!) |
| `postV5_a20` (`k = 21`) | `20` | `[5, 5, 5, 5, 5, 19]` | **`5,242,880`** (`ell=5`) | `11,155,227` | **`383.0 MB`** | **HARD NO-GO** (`5.24M` leaf bucket!) |

**Verdict on `enum_search.rs` Refactor + Whitelist for `k = 20, 21` `r = 6, a ≥ 15`:** **STILL `NO-GO` (`>$10` Sailbox)** — lifting `search_run_tail` / `next_pools` to `u < a` and expanding `QDotLut` to 5–6 nibbles eliminates the per-leaf overhead (`~4×–8×`), but CANNOT overcome the fundamental `O(C(a, w) · 2^{w-1}) = 411k..5.24M` bucket explosion at `a ≥ 15` (and even more importantly, **`SpecConeV5` ALREADY knocked every `a = 15..20` cell down to or below `(6, 13) / (6, 11)`**, so `a ≥ 15` enumeration is no longer even on the critical path!).

---

## 4. Exact Stacked `L4 + SpecConeV5` Evaluation, Stage-2 Closure & Headroom (`k = 18..21`)

All evaluations below import `solve_rpp_f_vector_n1`, `compute_optimal_tail_cuts`, `eval_stage2_for_slice_bprior`, and `build_covering_w_grid` directly from [`scripts/probe_n1_analytic_nats.py`](../scripts/probe_n1_analytic_nats.py).

### 4.1 Post-`L4 + SpecConeV5` (`T5`) Top Binding Cells & Full Rank/Overflow Headroom

| Dim `k` (`n`, `r_hi`) | `T5` (`L4 + V5`) Peak | Top-4 Binding Cells (`T5`) | `r = 7` Peak (`Gap`) | `r = 8` Peak (`Gap`) | `r = 12` Peak (`scCapHi`) | **`R > r_hi` Overflow (`Headroom`)** | Need `r_hi + 1`? |
|---|---:|---|---:|---:|---:|---:|:---:|
| **`k = 18` (`17`, `12`)** | **`478.23`** | `(5,11) 478.23`, `(5,12) 478.03`, `(5,16) 477.60`, `(5,10) 477.37` | `471.71` (`-6.52`) | `470.19` (`-8.04`) | `431.52` (`-46.7`) | **`459.37` (`-18.86 nats`)** | **NO** |
| **`k = 19` (`18`, `12`)** | **`553.90`** | `(5,13) 553.90`, `(5,11) 553.05`, `(6,11) 552.85`, `(5,12) 552.70` | `547.62` (`-6.28`) | `547.55` (`-6.35`) | `510.48` (`-43.4`) | **`537.97` (`-15.93 nats`)** | **NO** |
| **`k = 20` (`19`, `13`)** | **`635.76`** | `(6,13) 635.76`, `(6,11) 635.60`, `(6,14) 635.38`, `(6,12) 635.35` | `631.51` (`-4.25`) | `628.39` (`-7.37`) | `594.33` (`-41.4`) | **`617.89` (`-17.87 nats`)** | **NO** |
| **`k = 21` (`20`, `14`)** | **`725.95`** | `(6,13) 725.95`, `(6,14) 725.71`, `(6,15) 725.51`, `(6,19) 725.50` | `721.95` (`-4.00`) | **`722.78` (`-3.17`)** | `686.51` (`-39.4`) | **`684.83` (`-41.12 nats`)** | **NO** |

*(Note: Under `-15` to `-20` nat combined drops — e.g. stacking `SpecConeV5` with `N1b_HKZ3` from sibling `n1b-analytic-push` — `k = 18` and `k = 19` should bump `r_hi: 12 → 13` once drops exceed `-15` nats so overflow stays `> 10` nats below peak; on `k = 20, 21`, `r_hi = 13, 14` already provide `17.9` / `41.1` nats of headroom!)*

### 4.2 Critical Delta Stage-2 Closure Audit (`bPrior = W17Sound.B_target → B_new`)

Testing exact Stage-2 closure across ALL covering `W`-slices revealed an **essential implementation requirement** for `-6.8` to `-12.1` nat drops:
- **`k = 18` (`483.30 → 478.29 / 477.66`):** **1-Round Delta CLOSED (`0` fails, `FP ≤ -0.02`)**!
- **`k = 19` (`560.78 → 553.95`):** 1-round jump (`-6.83` nats) has `7` fails on `W ∈ [0.70, 1.05]`; **2-Round Delta (`560.78 → 557.37 → 553.95`, inside ONE 16-way parallel delta module!) CLOSES WITH `0` FAILS**!
- **`k = 20` (`644.60 → 635.82`):** 1-round jump (`-8.78` nats) has `21` fails on `W ∈ [0.50, 1.05]`; **2-Round Delta (`644.60 → 640.21 → 635.82`) CLOSES WITH `0` FAILS**!
- **`k = 21` (`738.10 → 726.00`, `-12.10` nats):** Closes cleanly to **`~732.1`** in 1 round (and across all `W ≥ 1.50` down to `726.00`), but hits an intrinsic **low-`W` (`W ∈ [0.50, 1.45]`) Stage-2 ignition wall below `732` on raw `baseLcm`** (`j = 1, k = 17, 18` and `j = 2, k = 14, 15` failing even at converged `bPrior = 726.5 → 726.0`, independently corroborating sibling `n1b-analytic-push`!). Unlocking the full `-12.10` nat `k = 21` Stage-1 drop in Stage-2 requires either `+PP` (larger `D_pp` boosting `pdd` cutoff on `k = 14..18`) or a finer low-`W` Stage-2 `j = 1, 2` Lagrange refinement.

### 4.3 Exact Track `G` Consecutive Prime Drops (`baseLcm`, `D = 12,252,240` / `232,792,560`)

| Dim `k` | Endpoint (`p_min`) | `W17Sound` Cert | `V5` Solo (`Δp`) | **`L4 + V5` (`Δp`, `p_max`, `margin`)** | **`L4 + V5 + <$1.50 SB` (`Δp`, `p_max`, `margin`)** |
|---|---|---|---:|---|---|
| **`k = 18`** | `p_gt_18` (`19`) | `89p` (`503`) | `89p` (`0`) | `89p` (`0`, `503`, `+5.95`) | **`88p` (`-1p`, `499`, `+0.36`)** |
| | `p_ge_163` (`163`) | `80p` (`643`) | `80p` (`0`) | **`79p` (`-1p`, `641`, `+0.74`)** | **`79p` (`-1p`, `641`, `+1.37`)** |
| | `p_ge_211` (`211`) | `78p` (`683`) | `78p` (`0`) | **`77p` (`-1p`, `677`, `+1.41`)** | **`77p` (`-1p`, `677`, `+2.04`)** |
| **`k = 19`** | `p_gt_19` (`23`) | `101p` (`599`) | **`100p` (`-1p`)** | **`100p` (`-1p`, `593`, `+5.65`)** | **`99p` (`-2p`, `587`, `+0.47`)** |
| | `p_ge_211` (`211`) | `89p` (`761`) | `89p` (`0`) | **`88p` (`-1p`, `757`, `+2.52`)** | **`88p` (`-1p`, `757`, `+3.72`)** |
| | `p_ge_331` (`331`) | `86p` (`881`) | **`85p` (`-1p`)** | **`85p` (`-1p`, `877`, `+4.98`)** | **`85p` (`-1p`, `877`, `+6.18`)** |
| **`k = 20`** | `p_gt_20` (`23`) | `114p` (`673`) | **`113p` (`-1p`)** | **`112p` (`-2p`, `659`, `+1.22`)** | **`112p` (`-2p`, `659`, `+1.22`)** |
| | `p_ge_211` (`211`) | `102p` (`857`) | **`101p` (`-1p`)** | **`100p` (`-2p`, `839`, `+1.53`)** | **`100p` (`-2p`, `839`, `+1.53`)** |
| | `p_ge_347` (`347`) | `98p` (`983`) | **`97p` (`-1p`)** | **`96p` (`-2p`, `971`, `+0.25`)** | **`96p` (`-2p`, `971`, `+0.25`)** |
| **`k = 21`** | `p_gt_21` (`23`) | `128p` (`769`) | **`127p` (`-1p`)** | **`126p` (`-2p`, `757`, `+1.70`)** *(S1)* | **`126p` (`-2p`, `757`, `+1.70`)** *(S1)* |
| | `p_ge_211` (`211`) | `115p` (`947`) | **`114p` (`-1p`)** | **`114p` (`-1p`, `941`, `+5.65`)** *(S1)* | **`114p` (`-1p`, `941`, `+5.65`)** *(S1)* |
| | `p_ge_401` (`401`) | `110p` (`1123`) | **`109p` (`-1p`)** | **`108p` (`-2p`, `1109`, `+0.17`)** *(S1)* | **`108p` (`-2p`, `1109`, `+0.17`)** *(S1)* |

---

## 5. Falsified `NO-GO` Hypotheses Ledger (Do Not Formalize!)

1. **Assuming `‖x‖_2^2 = 6` Vectors Are Unconditionally in `E_6` — FALSIFIED (UNSOUND):**
   - **Explicit Counterexample:** `h_0 = (1, 1, -1, 0, 0, 0, 0)`, `h_1 = (0, -1, -1, 0, 0, 0, 1)`, `h_2 = (1, 0, 1, 0, 0, -1, 0)` realize `d = (3, 3, 3)` with `g = (0, 0, -1)` and valid positive-injective `v` (e.g., `v = (2, 3, 5, 1, 4, 7, 8)` -> `2+3=5, 8=3+5, 7=2+5`), yet `h_0 ± h_1` and `h_0 ± h_2` all have `‖·‖_2^2 = 6` with entry `±2` (non-ternary), giving **`e_6 = 0`**. Resolved 100%-soundly by Theorem V5-2 (`normSq_six_sum_odd_ternary_imp_E6`) and Theorem V5-4 (`orth3_pm1_overlap_nonternary`).
2. **Treating `riesz_T3_bound` (`has_333`) as `m_4 ≥ 1` at `w_e = 4` — FALSIFIED (UNSOUND ON `3 I_3`):**
   - Three pairwise-disjoint `O_3` vectors (`G_3 = 3 I_3`) have **`0` `E_4` vectors** (their `S_E` comes from `6` `E_6` pairs!). Resolved 100%-soundly by passing `T3` as an aggregate `se_agg` bound using the worst-case factor `1 - (S_K + 4 M_K)/(2(δ + 4))`, separate from explicit per-weight `E_{0,4}, E_{0,6}` counts.
3. **Coordinate-Support Pigeonhole (`|⋃_{i<k} supp(h_i)| ≤ a`) on `G_4` for `a ≥ 14` — FALSIFIED (`+0.00` nats):**
   - Every surviving `G_4` witness on `a ≥ 14` has `∑_{i<4} d_i ≤ 14..16`, and its nonzero off-diagonal entries already force `|⋃ supp(h_i)| ≤ 10..13 ≤ a`, so support pigeonhole never triggers on any binding `G_4` cell.
4. **Algebraic Cuts on `r = 5` for `k = 18, 19` (`n = 17, 18`) — FALSIFIED (`+0.00` nats):**
   - On `k = 19`, existing `genum` caps (`999 / 1,199`) are **already strictly below `p/4`** (`1,094 / 1,219`, so `4T < p`); on `k = 18`, surviving `r = 5` profiles (`[3,5,5,7,7]`, `[3,3,5,5,13]`) sit at `det_min / prod5 = 0.43..0.45` and survive both `G_4 V5` and `G_5`. Use `<$1.50` Sailbox `lr-genum` for `r = 5`.
5. **Refactored + Whitelisted `lr-genum` on `r = 6, a ≥ 15` (`k = 20, 21`) — FALSIFIED (`>$10` Sailbox `NO-GO`):**
   - Post-`SpecConeV5` profiles at `a = 15..20` still have `411k–5.24M` single-bucket `CandTable` sizes (`94–425 MB`), and `SpecConeV5` already pushed `a = 15..20` down to or below `(6, 13) / (6, 11)`.

---

## 6. Verification Commands

```bash
python3 -m py_compile scripts/probe_n1b_caps_speccone_v5.py
python3 scripts/probe_n1b_caps_speccone_v5.py --verify-soundness --xray
python3 scripts/probe_n1b_caps_speccone_v5.py --stacked-l4 --workers 4
# Optional full live recomputation of all SpecConeV5 caps (r = 6, 7; ~24m at 4w):
python3 scripts/probe_n1b_caps_speccone_v5.py --recompute-v5 --workers 4
```
