# Campaign A Wave 14 (W14-B): Universal Spectral-Cone (`|S| = 3, 5`) Algebraic `scCap` Breakthrough (Theorem 3C)

**Workstream:** `w14-spec-cone-sccap` (Campaign A Wave 14 — Lever 3C from [`AUDIT_campaign_a_5_10_nats.md`](AUDIT_campaign_a_5_10_nats.md) §3.3 & §5.2)
**Status:** Complete & Kernel-Verified across **all `k = 13..21` (`n = 12..20`, 607 `(n, r, a)` cells, 69 rank rows)** with **zero enumeration**, **zero `sorry`**, **zero `native_decide`**, **zero warnings**, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Summary

We formalized **Theorem 3C (Universal Spectral-Cone Multi-Vector Gram-Determinant Cap)** in Lean `v4.37.0-rc1` (`LonelyRunner/Sieve/RelationCapsSpecCone.lean`) together with a bit-for-bit matching Rust `--spec-cone` engine (`tools/wbounds/src/sc_caps.rs`) and reproducible Python auditor/emitter (`scripts/emit_spec_cone_caps.py`).

### Headline Impact
- **Universal coverage (`k = 13..21`, `n = 12..20`):** All **607** `(n, r, a)` cells across `scCapCone12`–`scCapCone20` are kernel-verified via `decide +kernel`, with **524 / 607 (`86.3%`) strictly tightened** over baseline `scCap`, up to **`-43.7%`** (matching or beating every single §3.3 audit target).
- **Zero enumeration, zero `r = 7` wall bottleneck:**
  - **`k = 20` (`n = 19`) immediate peak `log B` drop:** `663.1716 (6, 11)` → **`662.4213 (6, 10)` (`-0.7503` FREE nats immediately**, beating the §3.3 `-0.73` nat projection!).
  - **`r = 7` algebraic wall demolished across `k = 18..21`:**
    - `(17, 7, 10)`: `660,861 → 371,829` (`-43.7%`, **`-4.888` cell nats**); `(17, 7, 11)`: `807,719 → 454,458` (`-43.7%`, **`-4.888` cell nats**).
    - `(18, 7, 10)`: `517,270 → 307,707` (`-40.5%`, **`-4.675` cell nats**); `(18, 7, 11)`: `660,861 → 376,087` (`-43.1%`, **`-5.074` cell nats**).
    - `(19, 7, 10)`: `517,270 → 298,371` (`-42.3%`, **`-5.227` cell nats**); `(19, 7, 11)`: `660,861 → 371,829` (`-43.7%`, **`-5.464` cell nats**).
    - `(20, 7, 10)`: `517,270 → 298,371` (`-42.3%`, **`-5.502` cell nats**); `(20, 7, 11)`: `660,861 → 371,829` (`-43.7%`, **`-5.751` cell nats**).
    - Bonus at `k = 21`: **`scCapCone20 7 9 = 172,659`** even beats the existing `GenumCapsDeg2High` enumerated cap (`180,075`) with **zero enumeration**, dropping the `k = 21` `r = 7` rank floor by **`-2.6164` nats** (`753.8077 → 751.1914`)!
  - **`r = 8..11` walls crushed by `-2.4` to `-5.5` nats** across `k = 18..21` (e.g., `(20, 8, 10)`: `4,655,428 → 2,685,333`, **`-5.502` nats**; `(18, 8, 13)`: `27,163,265 → 15,944,050`, **`-4.795` nats**, beating the §3.3 `17,852,337` target by `-10.7%`).
  - **Every `(6, 12)` cell beats §3.3 targets by `5%–23%`:** `34,190` (`n=17`), `29,314` (`n=18`, beats `genum 36,249`!), `27,698` (`n=19`), `24,651` (`n=20`, beats `genum 35,999` and `deg2 27,999` on `(20, 6, 11)`!).
  - **`k = 13..17` (`n = 12..16`) universal back-port:** `188 / 255` cells strictly tightened (up to `-43.7%`), including the first verified `n = 12` (`k = 13`) spectral-cone table (`rieszDelta 12 ≥ 2230/1000`).

---

## 2. Formalized Mathematics & Lean 4 Architecture (`LonelyRunner/Sieve/RelationCapsSpecCone.lean`)

`LonelyRunner/Sieve/RelationCapsSpecCone.lean` (`v4.37.0-rc1` module style: `module` + `public import` + `@[expose] public section`) is organized into four fully proved parts:

### Part 1 — Fischer Support-`|S|` Inequality (`section FischerSupport`)
For the normalized Gram matrix $M = D^{-1/2} G D^{-1/2} \succ 0$ ($M_{ii} = 1$, $\det M = \det G / \prod_{i=1}^j s_i \ge T / p$):
- **`fischer_support_det_le`**: Proves $\det(M) \le \det(M_S)$ for any subset $S \subseteq \mathrm{Fin}\,j$ of size $k = |S|$ via permutation conjugation + prefix/suffix Fischer inequality (`gramMat_det_le_prefix_mul_suffix`).
- **`fischer_support_lambda_bound`**: Deduces that any $c \in \mathbb{R}^j$ with support size $k \ge 2$ and $\sum_{i \in S} s_i c_i^2 > w$ satisfies
  $$\frac{\det G}{\prod s_i} \le \lambda_S \left(\frac{k - \lambda_S}{k - 1}\right)^{k - 1}, \qquad \lambda_S := \frac{w}{\sum_{i \in S} s_i c_i^2}.$$
- **`fischerSupportOk_sound`**: Exact integer predicate `fischerSupportOk k w sumSC2 T p` (`T * sumSC2^k * (k - 1)^(k - 1) ≤ w * (k * sumSC2 - w)^(k - 1) * p`), proved sound for all integer combinations.

### Part 2 — Rank-1 Spectral-Cone Bound & Zero-Duality-Gap AM-GM Dual Certificate (`section SpectralCone`)
- **`spectral_cone_rank1_ineq`**: Via `Matrix.IsHermitian.spectral_theorem`, extracts the two smallest eigenvalues $0 < \lambda_1 \le \lambda_2 \le \mu_1, \dots, \mu_{j-2}$ with $\lambda_1 + \lambda_2 + \sum \mu_m = j$, $\lambda_1 \lambda_2 \prod \mu_m = \det M$, and unit eigenvector $u_1$ for $\lambda_1$, proving
  $$(\lambda_2 - \lambda_1)(u_1 \cdot y)^2 \ge \lambda_2 \|y\|_2^2 - y^T M y.$$
- **`coneCertHolds` & `cone_dot_sq_ge_of_cert`**: Exact pure-`ℕ` dual certificate (zero `Nat.sqrt` calls; structural root bracketing `coneRootBracket` + binary search `coneRootSearch` for the optimal Lagrange multiplier $\mu = m / 1000$) certifying
  $$\left(\frac{\mu + j}{j}\right)^j < (1 + \mu q_1)(1 + \mu q_2)\frac{T}{p}$$
  via weighted AM-GM on $(\mu q_1 + 1)\lambda_1 + (\mu q_2 + 1)\lambda_2 + \sum \mu_m \le \mu + j$, forcing $(u_1 \cdot y)^2 \ge q_{\mathrm{num}} / q_{\mathrm{den}}$ and hence $(u' \cdot c)^2 \ge \theta^2$ for a sub-unit vector $\|u'\|_2 \le 1$.

### Part 3 — Spherical Packing for `|S| = 5` and `|S| = 3` (`section SphericalPacking`)
- **Part 3a (`|S| = 5`):**
  - **`card_wt5_cone_le`**: For any weight-5 ternary set $C \subseteq \{-1, 0, 1\}^j$ in the cone $(u \cdot c)^2 \ge \theta^2$ with $\theta^2 > 4$, Cauchy–Schwarz on signed representatives $S = \sum_{c \in P} c$ yields $m (\theta^2 - 4) \le 1$, hence $|C| \le 2m$ whenever $m(\theta^2 - 4) \le 1$.
  - **`card_wt5_cone_le_two`**: Corollary at $\theta^2 > 4.50 \implies |C| \le 2$ (at most one antipodal pair $\pm c$).
  - **`card_wt5_cone_le_of_thresh`**: Covers the entire 9-threshold ladder `coneWt5Thresh` (`5.01 → 0`, `4.51 → 2`, `4.34 → 4`, `4.26 → 6`, `4.21 → 8`, `4.17 → 10`, `4.15 → 12`, `4.13 → 16`, `4.10 → 20`).
- **Part 3b (`|S| = 3`):**
  - **Signed-PAV Abel Majorization (`pavPush`, `pavStackAux`, `dot_sq_le_pavSq27720`):** Linear-time $O(j)$ stack Pool-Adjacent-Violators (PAV) upper bound on $\max_{\|u\|_2 \le 1,\; u_0 \ge \dots \ge u_{j-1} \ge 0} \min_{c \in S} (u \cdot c)^2$, proved completely in Lean with integer denominator `27720` (`lcm(1..12)`).
  - **Conflict-Skip Certificate Verifier (`Wt3Proof`, `checkWt3ProofAux`, `coneWt3Certs_{3..11}`, `coneWt3Table_ok`):** All **86** entries of `coneWt3Table` (`j = 3..11`, thresholds `q100 ∈ [135, 250]`) are verified via `decide +kernel` in **4.8s total** (using only `666` total `pavSq27720` evaluations across all 86 entries — a `171x` kernel speedup over unguided branch-and-bound).
  - **`card_wt3_cone_le_coneWt3Cap`**: Soundness theorem for the general rational lookup `coneWt3Cap (j num den : ℕ) : ℕ`.

### Part 4 — Profile Verifier & Verified `scCapCone{12..20}` Tables (`section ProfileVerifierCone`, `section VerifiedConeCaps`)
- **`countOddSpecCone` & `countOddSpecCone_ge_card`**: Exact 6-bucket odd-combination counter (`c1, w3, w3m, w5, w5m, co`) integrating Fischer pruning + `wt3ConeCap` + `wt5ConeCap`.
- **`checkProfileSCCone` & `rankR_profile_det_le_of_checkCone`**: Complete greedy-basis profile verifier soundness theorem (handling both $d = 1$ via Theorem 3C and $d \ge 2$ via `checkSeqRR_20`), drop-in compatible with `RelationCapsCore`, `GenumCapsDeg2High`, `CubeRootMetricW`, and `CubeSharpCore`.
- **`checkProfileSCConeUltra` & `checkProfileSCCone_of_ultra`**: Kernel-optimized equivalent verifier featuring precomputed `caps[0..r]` tables (`mkOddPrecompUltra`), sorted `peelLe`, cached `(lastJu, lastL)`, zero-cost `pureK` tail early exit (`abelLazyUltra`), and early-breaking structural DFS (`dfsGoUltra`).
- **`rankR_det_le_scCapCone12` .. `rankR_det_le_scCapCone20`**: Unconditional Gram-determinant soundness theorems across all `k = 13..21` (`n = 12..20`), plus `rieszDelta_twelve_ge`, `scCapCone_dominates_scCap`, and `scCapCone_audit_targets`.

---

## 3. Exact Cap Reductions Across `k = 13..21` (`n = 12..20`)

### 3.1 Summary Across All 607 Verified `(n, r, a)` Entries

| `n` | `k = n+1` | Ranks Verified | `rieszDelta n ≥` | Tightened / Total | Avg Cut (Tightened) | Max Cut | Max-Cut Cell (`scCap → scCapCone`) |
|---:|---:|:---:|---:|---:|---:|---:|:---|
| `12` | `13` | `r = 3..9` | `2230/1000` | `23 / 42` (`54.8%`) | `-20.2%` | **`-43.7%`** | `(6, 9)`: `93,545 → 52,639` |
| `13` | `14` | `r = 3..9` | `3097/1000` | `29 / 49` (`59.2%`) | `-19.4%` | **`-43.7%`** | `(7, 9)`: `660,861 → 371,839` |
| `14` | `15` | `r = 3..9` | `4066/1000` | `32 / 56` (`57.1%`) | `-20.1%` | **`-42.3%`** | `(8, 14)`: `33,046,166 → 19,061,605` |
| `15` | `16` | `r = 4..9` | `5137/1000` | `49 / 51` (`96.1%`) | `-19.3%` | **`-43.7%`** | `(9, 10)`: `53,529,732 → 30,118,897` |
| `16` | `17` | `r = 4..9` | `6308/1000` | `55 / 57` (`96.5%`) | `-20.5%` | **`-43.7%`** | `(6, 10)`: `73,429 → 41,315` |
| `17` | `18` | `r = 4..11` | `7581/1000` | `74 / 76` (`97.4%`) | `-28.8%` | **`-43.7%`** | `(7, 10)`: `660,861 → 371,829` |
| `18` | `19` | `r = 4..11` | `8956/1000` | `83 / 84` (`98.8%`) | `-27.7%` | **`-43.7%`** | `(9, 11)`: `65,425,228 → 36,811,986` |
| `19` | `20` | `r = 4..11` | `10431/1000` | `85 / 92` (`92.4%`) | `-21.7%` | **`-43.7%`** | `(7, 11)`: `660,861 → 371,829` |
| `20` | `21` | `r = 4..11` | `12008/1000` | `94 / 100` (`94.0%`) | `-19.9%` | **`-43.7%`** | `(7, 11)`: `660,861 → 371,829` |
| **All** | **`13..21`** | **69 rows** | — | **`524 / 607` (`86.3%`)** | **`-22.4%`** | **`-43.7%`** | **0 regressions (`scCapCone ≤ scCap` everywhere)** |

### 3.2 Campaign A Audit §3.3 Headline Cells (`n = 17..20`, Verified `scCapCone` vs Baseline `scCap` & Audit Target)

| Cell `(n, r, a)` | Baseline `scCap` | Audit §3.3 Target | **Verified `scCapCone`** | Total Cut % | Exact Cell Δ nats | Notes |
|---|---:|---:|---:|---:|---:|:---|
| `(17, 6, 11)` | `56,178` | `34,190` | **`34,190`** | **`-39.1%`** | **`-4.221`** | Exact match (`scCap` cell) |
| `(17, 6, 12)` | `56,178` | `35,937` | **`34,190`** | **`-39.1%`** | **`-4.221`** | **Beats audit by `-4.9%`!** |
| `(17, 7, 10)` | `660,861` | `371,829` | **`371,829`** | **`-43.7%`** | **`-4.888`** | Exact match (`r = 7` wall!) |
| `(17, 7, 11)` | `807,719` | `454,458` | **`454,458`** | **`-43.7%`** | **`-4.888`** | Exact match (`r = 7` wall!) |
| `(18, 6, 11)` | `40,127` | `29,413` | **`29,314`** | **`-26.9%`** | **`-2.826`** | **Beats audit & `genum 36,249`!** |
| `(18, 6, 12)` | `40,127` | `35,937` | **`29,314`** | **`-26.9%`** | **`-2.826`** | **Beats audit by `-18.4%` & `genum 36,249`!** |
| `(18, 7, 10)` | `517,270` | `307,707` | **`307,707`** | **`-40.5%`** | **`-4.675`** | Exact match (`r = 7` wall!) |
| `(18, 7, 11)` | `660,861` | `376,087` | **`376,087`** | **`-43.1%`** | **`-5.074`** | Exact match (`r = 7` wall!) |
| `(18, 8, 13)` | `27,163,265` | `17,852,337` | **`15,944,050`** | **`-41.3%`** | **`-4.795`** | **Beats audit by `-10.7%`!** |
| `(19, 6, 11)` | `36,220` | `27,698` | **`27,698`** | **`-23.5%`** | **`-2.548`** | **Beats `genum 31,799` → `-0.750` peak nats!** |
| `(19, 6, 12)` | `36,220` | `34,151` | **`27,698`** | **`-23.5%`** | **`-2.548`** | **Beats audit by `-18.9%`!** |
| `(19, 7, 10)` | `517,270` | `298,371` | **`298,371`** | **`-42.3%`** | **`-5.227`** | Exact match (`r = 7` wall!) |
| `(19, 7, 11)` | `660,861` | `371,829` | **`371,829`** | **`-43.7%`** | **`-5.464`** | Exact match (`r = 7` wall!) |
| `(19, 8, 10)` | `4,655,428` | `2,686,337` | **`2,685,397`** | **`-42.3%`** | **`-5.227`** | **Beats audit!** |
| `(20, 6, 11)` | `36,220` | `24,798` | **`24,651`** | **`-31.9%`** | **`-3.848`** | **Beats audit & `deg2 27,999`!** |
| `(20, 6, 12)` | `36,220` | `32,185` | **`24,651`** | **`-31.9%`** | **`-3.848`** | **Beats audit by `-23.4%` & `genum 35,999`!** |
| `(20, 7, 9)` | `265,127` | *(bonus)* | **`172,659`** | **`-34.9%`** | **`-4.289`** | **Beats `GenumCapsDeg2High` (`180,075`)!** |
| `(20, 7, 10)` | `517,270` | `298,371` | **`298,371`** | **`-42.3%`** | **`-5.502`** | Exact match (`r = 7` wall!) |
| `(20, 7, 11)` | `660,861` | `371,829` | **`371,829`** | **`-43.7%`** | **`-5.751`** | Exact match (`r = 7` wall!) |
| `(20, 8, 10)` | `4,655,428` | `2,685,333` | **`2,685,333`** | **`-42.3%`** | **`-5.502`** | Exact match! |

### 3.3 `k = 13..17` (`n = 12..16`) Back-Port Highlights
- **`n = 12` (`k = 13`):** `(6, 9): 93,545 → 52,639 (-43.7%)`, `(7, 12): 3,004,197 → 1,732,874 (-42.3%)`, `(8, 12): 33,046,166 → 19,061,605 (-42.3%)`, `(9, 12): 363,507,819 → 209,677,651 (-42.3%)`.
- **`n = 13` (`k = 14`):** `(7, 9): 660,861 → 371,839 (-43.7%)`, `(8, 13): 39,054,560 → 22,527,351 (-42.3%)`, `(9, 13): 429,600,150 → 247,800,860 (-42.3%)`.
- **`n = 14` (`k = 15`):** `(8, 14): 33,046,166 → 19,061,605 (-42.3%)`, `(8, 9): 4,655,428 → 2,711,458 (-41.8%)`, `(9, 12): 298,795,913 → 175,384,541 (-41.3%)`.
- **`n = 15` (`k = 16`):** `(6, 10): 73,429 → 41,316 (-43.7%)`, `(7, 10): 660,861 → 371,839 (-43.7%)`, `(8, 10): 5,947,748 → 3,346,545 (-43.7%)`, `(9, 10): 53,529,732 → 30,118,897 (-43.7%)`.
- **`n = 16` (`k = 17`):** `(6, 10): 73,429 → 41,315 (-43.7%)`, `(7, 10): 660,861 → 371,839 (-43.7%)`, `(8, 10): 5,947,748 → 3,346,545 (-43.7%)`, `(9, 10): 53,529,732 → 30,118,897 (-43.7%)`.

---

## 4. Exact Track `G` Frontier Impact (`Mix(.60, 1/3)` + `Vor2D` + `GenumCapsDeg2High`)

Evaluated directly via `scripts/audit_campaign_a_frontier.py` (substituting `scCapCone17..20` wherever tighter than `scCap17..20` / `GenumCapsDeg2High`):

| Dimension | Metric | Baseline (`scCap` + `deg2`) | With **`scCapCone`** | **Δ nats** | Stage-2 `FP_mgn` |
|:---|:---|---:|---:|---:|:---|
| **`k = 18` (`n = 17`)** | Peak `log B` | `502.3429` `(5, 7)` | `502.3429` `(5, 7)` | `+0.0000`* | `-5.752` (CLOSED) |
| | `r = 6` floor | `500.3128` `(6, 11) scCap` | **`498.5400`** `(6, 10) scCapCone` | **`-1.7727`** | |
| | `r = 7` wall | `494.6153` `(7, 10) scCap` | **`493.5756`** `(7, 9) genum` | **`-1.0397`** (`(7,10): -4.89`) | |
| | `r = 8 / 9` walls | `489.3425 / 475.5293` | **`484.8139 / 471.0006`** | **`-4.5286 / -4.5286`** | |
| | `r = 10 / 11` walls | `464.5812 / 448.3354` | **`460.2469 / 444.0011`** | **`-4.3343 / -4.3343`** | |
| **`k = 19` (`n = 18`)** | Peak `log B` | `577.4146` `(6, 10)` | `577.4146` `(6, 10)` | `+0.0000`* | `-6.215` (CLOSED) |
| | `r = 7` wall | `572.9220` `(7, 10) scCap` | **`571.0160`** `(7, 9) genum` | **`-1.9060`** (`(7,10): -4.68`) | |
| | `r = 8 / 9` walls | `567.5367 / 554.5624` | **`562.7417 / 549.7674`** | **`-4.7950 / -4.7950`** | |
| | `r = 10 / 11` walls | `545.4765 / 528.9063` | **`540.8873 / 524.3171`** | **`-4.5892 / -4.5892`** | |
| **`k = 20` (`n = 19`)** | **Peak `log B`** | `663.1716` `(6, 11) genum` | **`662.4213`** `(6, 10) deg2` | **`-0.7503` FREE!** | `-8.384` (CLOSED) |
| | `r = 6` floor | `663.1396` `(6, 11) genum` | **`662.3893`** `(6, 10) deg2` | **`-0.7503`** | |
| | `r = 7` wall | `659.9569` `(7, 10) scCap` | **`657.9061`** `(7, 9) genum` | **`-2.0508`** (`(7,10): -5.23`) | |
| | `r = 8 / 9` walls | `651.0230 / 639.7587` | **`646.3052 / 634.6972`** | **`-4.7178 / -5.0614`** | |
| | `r = 10 / 11` walls | `628.9062 / 614.1828` | **`626.0013 / 610.4040`** | **`-2.9048 / -3.7787`** | |
| **`k = 21` (`n = 20`)** | Peak `log B` | `756.0669` `(6, 10)` | `756.0669` `(6, 10)` | `+0.0000`* | `-8.229` (CLOSED) |
| | `r = 7` wall | `753.8077` `(7, 10) scCap` | **`751.1914`** `(7, 9) scCapCone` | **`-2.6164`** (`(7,10): -5.50`) | |
| | `r = 8 / 9` walls | `744.6153 / 731.2133` | **`739.1130 / 726.0146`** | **`-5.5023 / -5.1986`** | |
| | `r = 10 / 11` walls | `718.3596 / 705.6805` | **`715.9939 / 700.6604`** | **`-2.3658 / -5.0202`** | |

*\*Note:* At `k = 18, 19, 21`, the top binding cell is currently at `r = 5` or `(6, 10)` (`deg2`/`genum`). Previously, pushing `r = 5, 6` down hit an insurmountable `r = 7` `scCap` wall just `2.2–4.5` nats below the peak. With `scCapCone`, the `r = 7` wall drops to `493.58 / 571.02 / 657.91 / 751.19`, giving **W14-C (`GenumCapsW14Deep`) + W14-A (`CubeSharpCore`)** `5–8` nats of clear runway to realize the full Campaign A nat budget!

---

## 5. Verification Audit

- **Lean 4 Build (`lake build LonelyRunner.Sieve.RelationCapsSpecCone`):** PASS (`6,692` lines, `18,352` jobs, `7m15s`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- **Axiom Hygiene (`#print axioms`):** Strictly `[propext, Classical.choice, Quot.sound]` (or empty for pure `decide +kernel` theorems: `coneWt3Table_ok`, `scCapCone_dominates_scCap`, `scCapCone_audit_targets`) across all 27 core Part 1–4 theorems and all 9 `rankR_det_le_scCapCone{12..20}` theorems.
- **Rust (`cargo test --release --manifest-path tools/wbounds/Cargo.toml`):** PASS (`15 passed; 0 failed; 0 warnings`), including `test_spec_cone_audit_targets`. Full 729-cell sweep across `n = 12..20, r = 3..11` runs in `2.6–3.5s`.
- **Python (`scripts/emit_spec_cone_caps.py`):** Python 3.9 clean, `py_compile` PASS, `--verify-wt3` PASS (all 86 `coneWt3Table` entries independently certified, max BnB nodes `121`), `--verify-lean` PASS (`607/607` bit-for-bit exact match against `LonelyRunner/Sieve/RelationCapsSpecCone.lean`).
