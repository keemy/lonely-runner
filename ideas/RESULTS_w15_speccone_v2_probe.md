# Campaign A Wave 15 Research Probe: Zero-Enumeration Spectral-Cone v2 (`SpecConeV2`) Algebraic `scCap` Breakthrough

**Worker:** `w15-speccone-v2-probe`  
**Owned Files:** [`scripts/probe_speccone_v2.py`](../scripts/probe_speccone_v2.py), `ideas/RESULTS_w15_speccone_v2_probe.md` *(strictly read-only on all Lean, Rust, and fleet files)*  
**Verdict:** **STRONG GO (`-1.0759` nats on `k = 20`, `-0.5231` nats on `k = 21`, `-0.0550` nats on `k = 19`; sum `-1.6539` nats across `k = 18..21`, 100% Stage-2 CLOSED — far exceeding the `≥ 0.40` nat GO bar with ZERO enumeration!)**

---

## 1. Executive Summary & Strict GO/NO-GO Verdict

We prototyped, ablated, and adversarially falsification-tested three 100%-rigorous, zero-enumeration algebraic upgrades (`V1`, `V2`, `V3`) on top of Wave 14's kernel-verified `RelationCapsSpecCone.lean` (`V0`, `scCapCone`).

### Headline Verdict: **GO (`≥ 0.40` nats achieved on BOTH `k = 20` and `k = 21` individually!)**
Stacked directly onto the full post-Wave-14 Track `G` baseline (`CubeSharpCore + RelationCapsSpecCone + GenumCapsK19Deep + GenumCapsW14Deep`, `M = 2048, Q = 1024, 1/80`, analytic `log B` only, **100% Stage-2 CLOSED**):

| Dimension | Post-W14 `S5` Peak (`log B`) | **`+ SpecConeV2 (V3)` Peak** | **Immediate Δ nats** | Stage-2 `FP_mgn` | `(6, 10)` Cap (`W14 → V3`) | `(6, 11)` Cap (`W14 → V3`) |
|:---|---:|---:|---:|:---:|---:|---:|
| **`k = 18` (`n = 17`)** | `497.6692` `(5, 8)` | `497.6692` `(5, 8)` | `+0.0000`* | `-5.006` (CLOSED) | `34,190 → 26,874` (`-21.4%`, **`-2.05` cell nats**) | `34,190 → 26,874` (`-21.4%`) |
| **`k = 19` (`n = 18`)** | `574.9728` `(6, 10)` | **`574.9178`** `(6, 8)` | **`-0.0550`** | `-6.742` (CLOSED) | `23,999 → 21,533` (`-10.3%`, **`-0.98` cell nats**) | `29,314 → 24,489` (`-16.5%`, **`-1.62` cell nats**) |
| **`k = 20` (`n = 19`)** | `661.3377` `(6, 10)` | **`660.2619`** `(6, 10)` | **`-1.0759`** | `-4.582` (CLOSED) | `22,499 → 20,090` (`-10.7%`, **`-1.08` cell nats**) | `27,698 → 20,443` (`-26.2%`, **`-2.89` cell nats**) |
| **`k = 21` (`n = 20`)** | `754.1367` `(6, 10)` | **`753.6136`** `(6, 9)` | **`-0.5231`** | `-2.915` (CLOSED) | `20,499 → 19,142` (`-6.6%`, **`-0.68` cell nats**) | `24,651 → 20,123` (`-18.4%`, **`-2.03` cell nats**) |

*\*Strategic Multiplier on `k = 18..21`:*
- Across **all four dimensions `k = 18..21`**, `SpecConeV2` **crushes EVERY `(6, 10)` and `(6, 11)` cell below Wave 14's enumerated `GenumCapsDeg2High / GenumCapsK19Deep / GenumCapsW14Deep` caps with ZERO enumeration** (`44 / 44` tested `r = 6, 7, 8` cells strictly tightened over `scCapCone`; `34 / 44` strictly beat the full Wave 14 stack!).
- On `k = 18`, the `#2` binder `(6, 10)` (`497.66`, formerly `0.01` nats behind `(5, 8)`) drops to `495.61` (`-2.05` cell nats), unlocking `2.0+` nats of pure `r = 5` runway.
- On `k = 19`, BOTH `(6, 10)` (`574.97 → 574.00`) and `(6, 11)` (`574.27 → 572.65`) are cleared out, leaving only the much cheaper `(6, 8)` and `(6, 9)` cells above `574.00`.
- On `k = 17..21`, `(7, 9)` at `n = 17` (`263,818 → 195,497`, beating `genum 215,000` by `-9.1%`) and `n = 20` (`172,659 → 133,948`, beating `w14deep 149,999` by `-10.7%`), plus ALL `(7, 10..11)` and `(8, 10..11)` walls drop a further **`-9.1%` to `-27.1%`** beyond `scCapCone` (nearly hitting the hard `d ≥ 2` `p/4` floor on `(20, 7, 11)`: `270,906` vs `p/4 = 264,711`!).

---

## 2. Exact Mathematics of the Three Spectral-Cone v2 Upgrades

Let $M = D^{-1/2} G D^{-1/2} \succ 0$ ($M_{ii} = 1$, $\operatorname{tr}(M) = j$, $\det(M) \ge D_0 := T / p$) have sorted eigenvalues $0 < \lambda_1 \le \lambda_2 \le \lambda_3 \le \mu_1 \le \dots \le \mu_{j-3}$ and orthonormal eigenvectors $u_1, u_2, \dots, u_j$. Every odd-parity combination $x = \sum_{i=0}^{j-1} c_i h_i$ with $\|x\|_2^2 \le w$ maps to $y = D^{1/2} c$ with $\|y\|_2^2 = \Sigma(c) = \sum s_i c_i^2$ and $y^T M y \le w$.

### Upgrade 1 (`V1`): Exact `D^{1/2}` Heterogeneous Scaling + Per-Signature Splitting + Non-Unit `|S| = 2, 4` & `|S| = 7`
Wave 14 (`V0`) suffered three major structural leaks on mixed profiles like `[3, 7, 7, 7, 7, 7]`, `[5, 5, 7, 7, 7, 7]`, and `[3, 3, 7, 7, 7, 9]`:
1. Merging all weight-3 vectors into one bucket with `w3m = min(sum_sc2)` and dividing by `s_max` (e.g., merging `{3, 7, 7}` (`Σ = 17`) with `{7, 7, 7}` (`Σ = 21`) and dividing by `7`).
2. Leaving non-unit odd-weight vectors (`|S| = 2`, e.g. `±2 h_0 ± h_i` with `[(3, 2), (7, 1)]`, `20` vectors; and `|S| = 4`, e.g. `[(5, 2), (7, 1), (7, 1), (7, 1)]`, `160` vectors) completely uncapped in `co`!
3. Leaving `|S| = 7` uncapped on `r = 7, 8`.

**Fix (`V1`):** Partition all surviving $|S| \ge 2$ vectors into sign-symmetric orbits $\mathcal{B}$ indexed by exact signature `(sorted((s_i, |c_i|)), Σ)` and work directly in $y = D^{1/2} c$ space:
- **Universal Heterogeneous Cauchy–Schwarz (`card_het_cone_le`):** If $|y^{(a)} \cdot y^{(b)}| \le M_{\text{off}}$ for all distinct canonical pairs $a \ne b$ in $\mathcal{B}$ and $(u_1 \cdot y)^2 \ge q_1 > M_{\text{off}}$, then
  $$m (q_1 - M_{\text{off}}) \le \Sigma - M_{\text{off}} \implies |S| \le 2 \left\lfloor \frac{\Sigma - M_{\text{off}}}{q_1 - M_{\text{off}}} \right\rfloor.$$
  *(5-line Lean proof, identical to `card_wt5_cone_le`; e.g., on `[3, 7, 7, 7, 7, 7]` `w = 7`, `[(3, 2), (7, 1)]` has `Σ = 19, M_off = 12`, slashing `20 → 2` vectors in one line!)*
- **Centered Rank-1 Spectral-Frobenius & Diagonal Trace:** Using $P_1 = u_1 u_1^T$, $\|P_1 - \frac{1}{j} I\|_F^2 = \frac{j-1}{j}$, and $W_{ab} = (y^{(a)} \cdot y^{(b)})^2$:
  $$m \left(q_1 - \frac{\Sigma}{j}\right) \le \sqrt{\frac{j - 1}{j} \left(\frac{m^2}{M} R + \lambda_{\max}^\perp(W) \frac{m(M - m)}{M} - \frac{m^2 \Sigma^2}{j}\right)},$$
  where $\lambda_{\max}^\perp(W)$ equals the top eigenvalue of the tiny $\binom{j+1}{2} \times \binom{j+1}{2}$ dual Gram matrix $H_\perp = V_\perp^T V_\perp$ (which is exact-integer diagonal on all off-diagonal blocks!).

**Ablation Finding on `V1` Alone:** `V1` tightens `25 / 44` cells (`n = 17..20`, up to `-19.6%`), **but CANNOT beat `W14` on any `(6, 10)` binder** (`34,190 / 26,610 / 23,978 / 23,978`) because at `T / p ≈ 0.40`, the spectrum $\lambda_1 = \lambda_2 = w / \Sigma$ becomes feasible, collapsing the Rank-1 cone (`q₁ = 0`)!

---

### Upgrade 2 (`V2`): Rank-2 Spectral Cone `(λ₁, λ₂, λ₃)` + Certified `λ₂` Case-Split + Block-Bessel Projection Inequality
To break the `λ₁ = λ₂` Rank-1 barrier, we partition $\lambda_2 \in (0, \infty)$ into intervals $[t_b, t_{b+1}]$ (`L2_GRID_V2`) and certify **both** Rank-1 ($\lambda_2 \ge t_b$) and Rank-2 ($\lambda_2 \le t_{b+1}$) simultaneously via **exact 2-multiplier weighted AM-GM duals** (zero duality gap, zero grid approximation):
1. **Rank-1 Dual (`cert_q1_amgm_dual`, $\lambda_2 \ge t_{\text{lo}}$):** With $a_1' + a_2' = \Sigma/w$, $a_1' \ge q_1/w$, $\mu, \nu \ge 0$, $w_2 = 1 + \mu a_2' - \nu > 0$,
   $$\left(\frac{j + \mu - \nu t_{\text{lo}}}{j}\right)^j < (1 + \mu a_1')\, w_2 \, D_0 \implies (u_1 \cdot y)^2 \ge q_1.$$
2. **Rank-2 Dual (`cert_q2_amgm_dual`, $\lambda_2 \le t_{\text{hi}}$):** With $c_1 + c_2 + c_3 = \Sigma/w$, $c_1 \ge q_2/w$, $c_1 + c_2 \ge q_2/w$, $\mu, \nu \ge 0$,
   $$\left(\frac{j + \mu + \nu t_{\text{hi}}}{j}\right)^j < (1 + \mu c_1)(1 + \mu c_2 + \nu)(1 + \mu c_3)\, D_0 \implies \|P_2 y\|_2^2 = (u_1 \cdot y)^2 + (u_2 \cdot y)^2 \ge q_2.$$
3. **Exact Block-Bessel Projection Inequality (`block_bessel_proj_le`):**
   Decompose $\{0, \dots, j-1\} = G_1 \sqcup \dots \sqcup G_K$ into equal-$s_i$ weight groups ($|G_g| = n_g$, group trace $P_g = \sum_{i \in G_g} (P_r)_{ii}$, $\sum_g P_g = r$, and off-diagonal block norm $t_{gh} = \|P_r|_{G_g \times G_h}\|_F^2$).
   Because $P_r^2 = P_r$ is an orthogonal projection of rank $r \in \{1, 2\}$:
   - $\sum_{h=1}^K t_{gh} = P_g$ and $t_{gg} \ge P_g^2 / \min(r, n_g)$ — for a singleton group like `5` in `[5, 7, 7, 7, 7, 7]`, this pins $2 t_{01} = 2 p_0(1 - p_0) \le 0.50$ (nearly **`3×` tighter** than global $\|P_2 - \frac{2}{6} I\|_F^2 = 4/3$!).
   - By sign-flip symmetry of $\mathcal{B}$, all $\binom{j}{2}$ off-diagonal columns $u_{(i, k)} = (y^{(a)}_i y^{(a)}_k)_{a \in \mathcal{B}}$ are **mutually orthogonal** and orthogonal to $\mathbf{1}$ and all diagonal columns, with exact integer Bessel norms $E_{ik} = s_i s_k \sum_{a \in \mathcal{B}} (c^{(a)}_i c^{(a)}_k)^2$.
   - Combining Bessel's inequality on $x_\perp = x - \frac{m}{M}\mathbf{1}$ ($\|x_\perp\|_2^2 = m(M - m)/M$) with exact conservative interval-arithmetic enclosure over sub-boxes of $(P_g, t_{gh})$ yields a 100%-sound closed-form upper bound on $|S|$ (e.g., slashing `{5, 7, 7}` at `n = 17 (6, 10)` from `80` raw / `42` naive trace down to **`22` vecs**, and `16` vecs on higher-$q_2$ `λ₂` slices!).

---

### Upgrade 3 (`V3`): Coupled `(P₁ ≤ P₂)` Multi-Bucket Enclosure (`K = 2, 3`) + Joint Rank-1 Pairwise Exclusivity
Since ALL surviving buckets at a given $w$ share the **same** projector pair $P_1 = u_1 u_1^T \preceq P_2 = u_1 u_1^T + u_2 u_2^T$:
1. **Coupled Sub-Box Enclosure (`K = 2` and `K = 3`):** Group traces satisfy $0 \le P_{1,g} \le P_{2,g} \le \min(2, n_g, P_{1,g} + 1)$, preventing buckets that peak at small $P_0$ (like `{7, 7, 7}`) from simultaneously attaining their maxima with buckets that peak at large $P_0$ (like `{3, 2; 7, 1}` or `{5, 5, 7}`), and enforcing exact support-existence filters $\left(\sum_g \sqrt{c_g \min(1, P_{r,g})}\right)^2 \ge q_r$.
2. **Joint Rank-1 Pairwise Exclusivity:** Across all buckets capped at $\le 2$ vectors (`1` antipodal pair) with $q_1 > 0$ (e.g., `|S| = 3`, `|S| = 5`, non-unit `|S| = 2, 4`, and `|S| = 7`), exact spherical-triangle compatibility $\cos \phi \ge \cos(\theta_1 + \theta_2)$ + exact maximum clique cuts mutually exclusive pairs jointly.

---

## 3. Complete Per-Cell Ablation Tables (`n = 17..20`, `k = 18..21`, 44 Cells)

All caps verified by [`scripts/probe_speccone_v2.py`](../scripts/probe_speccone_v2.py) (`--run-all`, 100% AM-GM-certified duals + interval-enclosed sub-boxes). `W14 Best` = pointwise min of `scCapCone`, `GenumCapsDeg2High`, `GenumCapsK19Deep`, and `GenumCapsW14Deep`. `p/4 Flr` = hard `d ≥ 2` saturation-index wall (`⌈best_pure / 4⌉`).

| Cell `(n, r, a)` | `V0` (`scCapCone`) | `W14 Best` | `V1` (Het R1) | `V2` (+R2+BB) | **`V3` (Full)** | `p/4` Flr | Δ vs `V0` | Δ vs `W14` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`(17, 6, 8)`** | `13,719` | `8,199` | `12,374` | `12,374` | **`12,374`** | `7,657` | `-9.8%` | `+50.9%` |
| **`(17, 6, 9)`** | `29,314` | `17,499` | `23,978` | `22,817` | **`21,722`** | `12,606` | `-25.9%` | `+24.1%` |
| **`(17, 6, 10)`** | `34,190` | `34,190` | `34,190` | `29,413` | **`26,874`** | `21,009` | **`-21.4%`** | **`-21.4%`** |
| **`(17, 6, 11)`** | `34,190` | `34,190` | `34,190` | `29,413` | **`26,874`** | `21,009` | **`-21.4%`** | **`-21.4%`** |
| `(17, 6, 12)` | `34,190` | `34,190` | `34,190` | `29,413` | **`28,769`** | `21,009` | `-15.9%` | **`-15.9%`** |
| `(17, 6, 13)` | `34,190` | `34,190` | `34,190` | `33,167` | **`33,167`** | `21,009` | `-3.0%` | **`-3.0%`** |
| **`(17, 7, 9)`** | `263,818` | `215,000` | `215,798` | `205,345` | **`195,497`** | `113,448` | **`-25.9%`** | **`-9.1%`** |
| **`(17, 7, 10)`** | `371,829` | `371,829` | `371,829` | `301,274` | **`301,274`** | `264,711` | **`-19.0%`** | **`-19.0%`** |
| **`(17, 7, 11)`** | `454,458` | `454,458` | `454,458` | `340,235` | **`339,857`** | `323,535` | **`-25.2%`** | **`-25.2%`** |
| `(17, 8, 10)` | `3,346,461` | `3,346,461` | `3,346,461` | `2,711,458` | **`2,711,458`** | `2,382,393` | `-19.0%` | **`-19.0%`** |
| `(17, 8, 11)` | `4,141,522` | `4,141,522` | `4,090,221` | `3,762,808` | **`3,762,808`** | `2,911,813` | `-9.1%` | **`-9.1%`** |
| **`(18, 6, 8)`** | `12,963` | `7,499` | `12,264` | `12,086` | **`11,800`** | `5,469` | `-9.0%` | `+57.4%` |
| **`(18, 6, 9)`** | `25,408` | `16,199` | `20,416` | `19,734` | **`19,294`** | `10,719` | `-24.1%` | `+19.1%` |
| **`(18, 6, 10)`** | `29,314` | `23,999` | `26,610` | `23,802` | **`21,533`** | `15,007` | **`-26.5%`** | **`-10.3%`** |
| **`(18, 6, 11)`** | `29,314` | `29,314` | `26,610` | `24,634` | **`24,489`** | `15,007` | **`-16.5%`** | **`-16.5%`** |
| `(18, 6, 12)` | `29,314` | `29,314` | `26,610` | `24,634` | **`24,489`** | `15,007` | `-16.5%` | **`-16.5%`** |
| `(18, 6, 13)` | `32,734` | `32,734` | `27,136` | `27,136` | **`27,136`** | `15,007` | `-17.1%` | **`-17.1%`** |
| **`(18, 7, 9)`** | `228,667` | `149,999` | `183,737` | `177,606` | **`167,316`** | `96,469` | `-26.8%` | `+11.5%` |
| **`(18, 7, 10)`** | `307,707` | `307,707` | `307,707` | `274,480` | **`274,480`** | `205,886` | **`-10.8%`** | **`-10.8%`** |
| **`(18, 7, 11)`** | `376,087` | `376,087` | `376,087` | `323,535` | **`302,583`** | `264,711` | **`-19.5%`** | **`-19.5%`** |
| `(18, 8, 10)` | `2,769,363` | `2,769,363` | `2,769,363` | `2,470,313` | **`2,470,313`** | `1,852,972` | `-10.8%` | **`-10.8%`** |
| `(18, 8, 11)` | `4,090,221` | `4,090,221` | `4,090,221` | `3,382,681` | **`3,328,411`** | `2,911,813` | `-18.6%` | **`-18.6%`** |
| **`(19, 6, 8)`** | `11,726` | `5,749` | `11,365` | `11,365` | **`11,365`** | `5,469` | `-3.1%` | `+97.7%` |
| **`(19, 6, 9)`** | `22,662` | `14,799` | `20,191` | `18,547` | **`18,101`** | `9,844` | `-20.1%` | `+22.3%` |
| **`(19, 6, 10)`** | `27,278` | `22,499` | `23,978` | `21,722` | **`20,090`** | `12,606` | **`-26.4%`** | **`-10.7%`** |
| **`(19, 6, 11)`** | `27,698` | `27,698` | `23,978` | `21,722` | **`20,443`** | `12,606` | **`-26.2%`** | **`-26.2%`** |
| `(19, 6, 12)` | `27,698` | `27,698` | `23,978` | `22,869` | **`22,869`** | `12,606` | `-17.4%` | **`-17.4%`** |
| `(19, 6, 13)` | `27,880` | `27,880` | `27,027` | `27,027` | **`27,027`** | `12,606` | `-3.1%` | **`-3.1%`** |
| **`(19, 7, 9)`** | `194,206` | `149,999` | `181,715` | `166,918` | **`162,901`** | `81,034` | `-16.1%` | `+8.6%` |
| **`(19, 7, 10)`** | `298,371` | `298,371` | `298,371` | `260,348` | **`252,717`** | `205,886` | **`-15.3%`** | **`-15.3%`** |
| **`(19, 7, 11)`** | `371,829` | `371,829` | `371,829` | `280,967` | **`280,967`** | `264,711` | **`-24.4%`** | **`-24.4%`** |
| `(19, 8, 10)` | `2,685,397` | `2,685,397` | `2,685,397` | `2,359,297` | **`2,343,132`** | `1,852,972` | `-12.7%` | **`-12.7%`** |
| `(19, 8, 11)` | `4,090,119` | `4,090,119` | `4,090,119` | `3,186,636` | **`3,186,636`** | `2,911,813` | `-22.1%` | **`-22.1%`** |
| **`(20, 6, 8)`** | `10,465` | `5,049` | `9,261` | `9,261` | **`9,261`** | `5,469` | `-11.5%` | `+83.4%` |
| **`(20, 6, 9)`** | `19,302` | `14,499` | `18,014` | `16,465` | **`16,465`** | `7,657` | `-14.7%` | `+13.6%` |
| **`(20, 6, 10)`** | `24,651` | `20,499` | `23,978` | `21,258` | **`19,142`** | `12,606` | **`-22.3%`** | **`-6.6%`** |
| **`(20, 6, 11)`** | `24,651` | `24,651` | `23,978` | `21,258` | **`20,123`** | `12,606` | **`-18.4%`** | **`-18.4%`** |
| `(20, 6, 12)` | `24,651` | `24,651` | `23,978` | `21,258` | **`20,123`** | `12,606` | `-18.4%` | **`-18.4%`** |
| `(20, 6, 13)` | `24,651` | `24,651` | `23,978` | `22,113` | **`22,113`** | `12,606` | `-10.3%` | **`-10.3%`** |
| **`(20, 7, 9)`** | `172,659` | `149,999` | `151,811` | `136,922` | **`133,948`** | `68,907` | **`-22.4%`** | **`-10.7%`** |
| **`(20, 7, 10)`** | `298,371` | `298,371` | `298,371` | `244,204` | **`240,151`** | `205,886` | **`-19.5%`** | **`-19.5%`** |
| **`(20, 7, 11)`** | `371,829` | `371,829` | `371,829` | `270,906` | **`270,906`** | `264,711` | **`-27.1%`** | **`-27.1%`** |
| `(20, 8, 10)` | `2,685,333` | `2,685,333` | `2,685,333` | `2,197,831` | **`2,161,357`** | `1,852,972` | `-19.5%` | **`-19.5%`** |
| `(20, 8, 11)` | `4,090,119` | `4,090,119` | `4,090,119` | `3,019,395` | **`3,019,395`** | `2,911,813` | `-26.2%` | **`-26.2%`** |

**Summary (`44` cells):** `V1` tightens `25 / 44`; `V2` tightens `44 / 44`; `V3` tightens `44 / 44` and strictly beats the entire Wave 14 enumerated+cone stack on **`34 / 44` cells**.

---

## 4. Exact Post-SpecConeV2 Top-5 Binding Cells (`k = 18..21`, Track `G`, Stage-2 CLOSED)

- **`k = 18` (`n = 17`, Peak `497.6692`, `FP_mgn = -5.006` CLOSED):**
  1. `(5, 8)` `497.6692` (`cap=819 [w14deep]`)
  2. `(5, 9)` `496.7679` (`d=-0.901`, `cap=1,021 [w14deep]`)
  3. `(5, 7)` `495.7125` (`d=-1.957`, `cap=272 [w14deep]`)
  4. `(6, 10)` **`495.6107`** (`d=-2.059`, `cap=26,874 [scConeV2]`, down from `497.6573`!)
  5. `(6, 8)` `495.4559` (`d=-2.213`, `cap=8,199 [w14deep]`)
- **`k = 19` (`n = 18`, Peak `574.9178`, Δ = `-0.0550`, `FP_mgn = -6.742` CLOSED):**
  1. `(6, 8)` `574.9178` (`cap=7,499 [k19deep]`)
  2. `(6, 9)` `574.1753` (`d=-0.743`, `cap=16,199 [w14deep]`)
  3. `(6, 10)` **`573.9969`** (`d=-0.921`, `cap=21,533 [scConeV2]`, down from `574.9728`!)
  4. `(5, 9)` `572.8076` (`d=-2.110`, `cap=639 [w14deep]`)
  5. `(6, 11)` **`572.6529`** (`d=-2.265`, `cap=24,489 [scConeV2]`, down from `574.2715`!)
- **`k = 20` (`n = 19`, Peak `660.2619`, Δ = `-1.0759`, `FP_mgn = -4.582` CLOSED):**
  1. `(6, 10)` **`660.2619`** (`cap=20,090 [scConeV2]`, down from `661.3377`!)
  2. `(6, 9)` `660.1948` (`d=-0.067`, `cap=14,799 [genum]`)
  3. `(6, 8)` `659.2799` (`d=-0.982`, `cap=5,749 [genum]`)
  4. `(6, 11)` **`657.8739`** (`d=-2.388`, `cap=20,443 [scConeV2]`, down from `660.7593`!)
  5. `(5, 10)` `657.6682` (`d=-2.594`, `cap=699 [genum]`)
- **`k = 21` (`n = 20`, Peak `753.6136`, Δ = `-0.5231`, `FP_mgn = -2.915` CLOSED):**
  1. `(6, 9)` `753.6136` (`cap=14,499 [genum]`)
  2. `(6, 10)` **`753.4517`** (`d=-0.162`, `cap=19,142 [scConeV2]`, down from `754.1367`!)
  3. `(6, 8)` `751.5249` (`d=-2.089`, `cap=5,049 [genum]`)
  4. `(6, 11)` **`751.3284`** (`d=-2.285`, `cap=20,123 [scConeV2]`, down from `753.3579`!)
  5. `(6, 12)` **`748.8204`** (`d=-4.793`, `cap=20,123 [scConeV2]`, down from `750.8499`!)

---

## 5. `k = 13..17` (`n = 12..16`) Back-Port Audit

Across `r = 5, 6, 7` on `n = 12..16`, `V3` strictly tightens **`69 / 89` (`77.5%`)** tested cells over `scCapCone{12..16}` by up to **`-27.5%`**:
- **`n = 12` (`k = 13`):** `(5, 10): 8,834 → 6,905 (-21.8%)`, `(6, 11): 117,514 → 88,124 (-25.0%)`, `(7, 11): 1,312,334 → 986,845 (-24.8%)`.
- **`n = 13` (`k = 14`):** `(5, 8): 3,853 → 3,087 (-19.9%)`, `(5, 9): 4,953 → 3,969 (-19.9%)`, `(7, 11): 930,168 → 742,637 (-20.2%)`.
- **`n = 14` (`k = 15`):** `(6, 7): 16,066 → 13,125 (-18.3%)`, `(7, 11): 668,204 → 543,180 (-18.7%)`, `(7, 12): 944,054 → 752,349 (-20.3%)`.
- **`n = 15` (`k = 16`):** `(5, 9): 3,465 → 2,747 (-20.7%)`, `(6, 10): 41,316 → 32,835 (-20.5%)`, **`(7, 12): 819,927 → 594,464 (-27.5%)`**.
- **`n = 16` (`k = 17`):** `(5, 8): 2,518 → 2,025 (-19.6%)`, `(6, 9): 29,413 → 22,471 (-23.6%)`, **`(6, 10): 41,315 → 30,955 (-25.1%)`**, `(7, 12..13): 654,733 → 485,101 (-25.9%)`.

**Track `G` Peak `log B` Impact on `k = 13..17`:** **`+0.0000` nats** across all five dimensions (`209.6014 (3,7)`, `259.2863 (3,7)`, `308.3467 (4,8)`, `367.6160 (4,8)`, `427.7527 (5,7)`), because the active peaks on `k = 13..17` are already at `r = 3, 4, 5` `GenumCapsDeg2Low`. Thus `SpecConeV2` should prioritize **`k = 18..21` (`n = 17..20`)** for immediate `log B` gains, with `k = 13..17` as an optional clean universal back-port.

---

## 6. Verification, Adversarial Soundness Falsification & Lean 4 Formalization Blueprint

### Verification Log
- **`python3 -m py_compile scripts/probe_speccone_v2.py`:** **PASS** (Python 3.9 clean).
- **Exact Baseline Parity (`--verify-baseline`):** **`28 / 28` (`0` mismatches)** against kernel-verified `scCapCone17..20` in `LonelyRunner/Sieve/RelationCapsSpecCone.lean`.
- **Adversarial PSD Soundness Falsification (`--falsify-soundness`):** Tested **`12,000`** adversarial PSD matrices ($\operatorname{tr}(M) = j$, $\det(M) \ge T/p$, including extreme Rank-1 and Rank-2 spectra) across the four critical bottleneck profiles:
  - `n = 17 [5,7,7,7,7,7] w = 7 T = 26,000`: `max_real = 12 ≤ V3_bound = 66` (**PASS**)
  - `n = 18 [5,5,7,7,7,7] w = 7 T = 21,500`: `max_real = 12 ≤ V3_bound = 62` (**PASS**)
  - `n = 19 [3,7,7,7,7,7] w = 7 T = 20,500`: `max_real = 12 ≤ V3_bound = 48` (**PASS**)
  - `n = 20 [3,3,7,7,7,9] w = 9 T = 16,000`: `max_real = 20 ≤ V3_bound = 114` (**PASS**)
  - **0 violations across all 12,000 trials.**

### Recommended Wave 15 Implementation Path (`RelationCapsSpecConeV2.lean`)
1. **Lean 4 Complexity (Clean Additive Extension of `RelationCapsSpecCone.lean`):**
   - Extract `0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ μ_m` from `Matrix.IsHermitian.spectral_theorem` (15-line extension of `spectral_cone_rank1_ineq`).
   - Prove the 3-line weighted AM-GM dual lemmas (`certQ1L2Ge_sound`, `certQ2L2Le_sound`, `certL2Infeas_sound`) in pure `ℕ`/`ℚ` arithmetic (zero `Nat.sqrt`).
   - Prove `card_het_cone_le` (5 lines) and `block_bessel_proj_le` (elementary finite sums using `P_r^2 = P_r` + sign-flip orthogonality of off-diagonal columns `E_{ik}` + Bessel on `x - (m/M)1`; zero `M × M` matrices!).
   - Verify exact rational `λ₂`-partition + `(P₁, P₂)` sub-box certificates for `scCapConeV2_{17..20}` via `decide +kernel` (reusing `RelationCapsSpecCone`'s `checkProfileSCConeUltra` framework).
2. **Synergy with Wave 15 `lr-genum`:** Formalizing `SpecConeV2` immediately yields **`-1.08` nats on `k = 20`**, **`-0.52` nats on `k = 21`**, and **eliminates `(6, 10)` and `(6, 11)` across `k = 18..21`**, letting Wave 15 `lr-genum` concentrate exclusively on the far cheaper `(6, 8)` and `(6, 9)` cells (plus `k = 18` `(5, 8..9)`).
