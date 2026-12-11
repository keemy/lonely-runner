# Campaign D Deep-Math Breakthrough Report: Universal Analytic `R++` & Stage-2 Geometry (`-21` to `-38+` Nats Post-Wave-16)

**Author:** `d1-rpp-geom-research`  
**Scope:** Track `G` analytic `log B` ONLY (`baseLcm`, zero `+PP`/`+Cherry` bonus nats), 100% Stage-2 (`PddWaste` / `Dmax`) verified across `k = 18..21` (`n = 17..20`) and back-ported to `k = 12..17` (`n = 11..16`).  
**Companion Probe Suite:** `scripts/probe_d1_rpp_geometry.py` (`python3 -m py_compile` PASS; Monte Carlo soundness audits, `Dmax` tables, waterfall, back-port, and falsification suite).

---

## 1. Executive Summary & Stage-2-Verified Headline Waterfall

The Campaign D target of shaving **`>= 5.0` additional Track `G` analytic `log B` nats strictly post-Wave-16** across `k = 18..21` is exceeded by **`4.2×` to `7.6×`** via two brand-new, elementary, 100% universal provable theorems — with **zero new enumeration** and **zero changes to `Vor2D` or `L3+`**:

1. **Breakthrough #1 — Universal `Coloop λ-Shift R++` (`∀ n`, ~200 lines of Lean, ZERO changes to `H_W`, `L3+`, `Vor2D`, or `PddWaste`):**  
   Shifting the lonely-runner witness time inside the rounding lattice from $\tau$ to $\tau' = \tau + \lambda \frac{\langle y, v_F \rangle_q}{W_F}$ (where $F = S^c$ is the non-coloop complement of the $s$ coloops of $V_j$) collapses the binding $s = j - 1$ non-coloop leverage sum from $2 - W_F/W$ down to **$1 + (1 - \lambda)^2 (1 - W_F/W)$** (`= 1.000` at $\lambda = 1$), while *strictly preserving* $\tilde{h}_k \le 1 - w_k/W \le 1$ on every $k \in F$ (so `FlagDispatch.lean`'s `L3+` contraction holds verbatim!).  
   **Standalone Gain (existing Wave-16 `Mix(.60, 1/3)` metric):** **`-20.96 / -22.96 / -26.27 / -29.60` nats** across `k = 18..21` (`FP_mgn = -5.09 / -6.08 / -2.15 / -2.50`, ALL Stage-2 CLOSED under existing `PddWaste`!).

2. **Breakthrough #2 — Stage-2 `Lagrange-(C, E')` Theorem + Quartic Metric `Mix(.50, 1/4)` (`q(u) = 1 + u^{1/4}`):**  
   Auditing `CubeSharpCore.lean:3529, 3537` revealed why steeper metrics (`F1` in the graveyard, `Mix(.60, 1/4)`, `Mix(.50, 1/4)`) previously stalled in Stage-2 `PddWaste`: the existing lemma discarded $q_i^{-(n-1)}$ on all $k - |J \cap C|$ coordinates of $J^c \cap C$ (`10–18` nats of Stage-2 safety!) and bounded $\prod_{J \cap C^c} u_i^2 \le 1$. Our 5-line 2-multiplier `Lagrange-(C, E')` proof retains $q_i^{-n}$ on $J^c \cap C$ and couples $E' = C^c \setminus \{k_0\}$ via $\sum_{E'} w_i \le W - w_{\max}$.  
   Stacked with `Coloop λ-Shift`, it unlocks a **`+8.4` to `+9.0` nat super-additive synergy** on **`Mix(.50, 1/4)`** ($q(t) = 1 + t$, $w(t) = t^8/(1+t)$ with a 3-line `positivity` strict-concavity proof and $w_{\max} = 1/2$ compatible with `RelationRankTierB`!):  
   **Stacked Gain (`Mix(.50, 1/4)` with mid-`W` slicing):** **`-29.08 / -31.27 / -34.95 / -38.24` nats** (`-28.49 / -30.55 / -34.13 / -37.26` even on legacy coarse `[3.0, 3.5]` slices!), with **Stage-2 safety margin `FP_mgn = -7.22` to `-8.49` (`4×` safer than Wave-16!)**.

3. **Supporting Provable Levers:**
   - **Inductive Subset-GCD `Dmax` (`GcdShiftGen.lean`):** Pure `decide +kernel` drop from `[1,1,2,6,24,240,2880]` to `[1,1,2,4,8,24,80]` (`n = 17, 18`) and `[1,1,2,4,8,24,72]` (`n = 19, 20`).
   - **`W`-Coupled `th2` (`FlagDispatch.lean:1777, 1805`):** 3-line proof replacing `Q_max^j` with `qProdCapW(W_hi, j)` (`+3..4` nats Stage-2 safety on `j >= 13`).
   - **Optional Tier 3 (`Tail-Cut T_s` Cascade + `Universal Rank-2 Flat λ-Shift`):** Adds another **`+1.6` to `+3.5` nats** on top of Tier 1 / Tier 2 (`-31` to `-41` nats total!).
   - **Orthogonal Stacking:** All gains below use Wave-16 `W15Sharp` caps ONLY — they stack *orthogonally* with `w16-k20-21-r6-mesa` (`-1.11 / -0.74` nats landed in `f347414`) and `SpecConeV3` (`d1-post-w16-audit-caps`, `c1db441`).

### Headline Stage-2-Verified Waterfall (`k = 18..21`, Track `G`, `baseLcm`, Analytic `log B` ONLY)

| Tier / Configuration (Wave-16 `W15Sharp` Caps Only) | `k = 18` (`n = 17`) `log B` (`Δ`, `FP`) | `k = 19` (`n = 18`) `log B` (`Δ`, `FP`) | `k = 20` (`n = 19`) `log B` (`Δ`, `FP`) | `k = 21` (`n = 20`) `log B` (`Δ`, `FP`) |
|---|---:|---:|---:|---:|
| **W16 Lean Baseline** (`Mix(.60, 1/3)`, `B_scen / B_tgt`) | `496.7419` / `496.7581` (`-5.02`) | `572.5019` / `572.5121` (`-4.39`) | `658.4070` / `658.4276` (`-1.99`) | `751.6094` / `751.6300` (`-1.03`) |
| *Ablation A-only:* `Mix(.50, 1/4) + LagS2` *(NO Coloop)* | `497.5981` (`+0.86`, `-4.07`) | `573.5978` (`+1.10`, `-12.98`) | `659.5488` (`+1.14`, `-4.43`) | `752.9841` (`+1.37`, `-13.56`) |
| **Tier 1 (PR 1):** `Coloop λ-Shift` (`Mix(.60, 1/3)`, `step=80`) | **`475.7774`** (**`-20.96`**, `-5.09`) | **`549.5467`** (**`-22.96`**, `-6.08`) | **`632.1419`** (**`-26.27`**, `-2.15`) | **`722.0057`** (**`-29.60`**, `-2.50`) |
| **Tier 2a:** `+ LagS2 + Mix(.60, 1/4)` *(same `Q_max=5/3`)* | **`472.9012`** (**`-23.84`**, `-4.00`) | **`545.9043`** (**`-26.60`**, `-4.82`) | **`627.8557`** (**`-30.55`**, `-4.25`) | **`717.3432`** (**`-34.27`**, `-4.06`) |
| **Tier 2b:** `+ LagS2 + Mix(.50, 1/4)` *(legacy `W`-grid)* | **`468.2508`** (**`-28.49`**, `-8.55`) | **`541.9507`** (**`-30.55`**, `-8.95`) | **`624.2820`** (**`-34.13`**, `-9.07`) | **`714.3451`** (**`-37.26`**, `-8.20`) |
| **Tier 2b+ (PR 2 Rec.):** `+ mid-W [2.25,4.25] @ 1/20` | **`467.6578`** (**`-29.08`**, `-8.42`) | **`541.2271`** (**`-31.27`**, `-8.49`) | **`623.4551`** (**`-34.95`**, `-8.31`) | **`713.3651`** (**`-38.24`**, `-7.22`) |
| **Tier 2c:** `+ LagS2 + Mix(.50, 1/5)` *(legacy `W`-grid)* | **`468.1410`** (**`-28.60`**, `-5.90`) | **`541.6831`** (**`-30.82`**, `-6.26`) | **`623.7849`** (**`-34.62`**, `-5.81`) | **`713.5208`** (**`-38.09`**, `-5.07`) |
| **Tier 3 (Optional):** `T1 + Tail-Cut T_s` *(joint C1+C2)* | **`474.0092`** (**`-22.73`**, closed) | **`547.9024`** (**`-24.60`**, closed) | **`630.5238`** (**`-27.88`**, closed) | **`720.3158`** (**`-31.29`**, closed) |
| **Consecutive Primes (`p > k`, `baseLcm`) `W16 → T1 → T2b+`** | `92p(523)→88p→`**`87p(491)`** (`-5p`) | `102p(601)→99p→`**`98p(577)`** (`-4p`) | `116p(683)→112p→`**`110p(647)`** (`-6p`) | `130p(787)→125p→`**`124p(743)`** (`-6p`) |

*(Note: All Stage-2 `FP_mgn` values are strictly negative across every `W`-slice, every `j = 1..n-2`, and every `k_cls = 2..n-j`. Notice that simply refining `[2.25, 4.25]` to `1/20` on `Mix(.50, 1/4)` beats even `Mix(.50, 1/5)` on the legacy grid across ALL four dimensions (`-29.08 / -31.27 / -34.95 / -38.24` nats)!)*

---

## 2. Wave-16 Calibration & X-Ray Root-Cause Diagnosis

### 2.1 Exact Calibration Against `StagedCellsW15Sharp{18..21}.lean`

Using exact Wave-16 caps (`pointwise min` of `RelationCapsSpecConeV2.scCapConeV2_{n}` and `GenumCapsW15R6.genumCaps{n}_w15`), `CubeSharpCore.phiUpNWCubeQ` (Lever 2B sharp $k = n$ concavity), `Voronoi2DPooling` (`Vor2D`/`HKZ-3`), and Wave-16 `PddWaste`/`Dmax`, our probe suite calibrates tightly against the Lean kernel certificates:
- `k = 18` (`fine_step = 80`): model `B = 496.7902` vs Lean `B_scen = 496.7419` (`+0.0483` nats, conservative); Stage-2 `FP_mgn = -5.02` (exact match to Lean `-5.02`).
- `k = 16` back-port (`fine_step = 40`, with `RelationRankTierB` `(4, 6)` clearance): model `B = 367.7136` vs Lean `B_scen = 367.6304` (`+0.0832` nats).

### 2.2 Root Cause #1: Why Wave-16's `R++` Floor Was `21–30` Nats Too High

In Wave-16 `TorusRppClosure.lean` and `WeightedRounding.lean`, given a $(j + 1)$-dimensional subspace $V_j \ni v > 0$ with $s \in \{0, \dots, j - 1\}$ coloops $S \subset \{0, \dots, n - 1\}$ and non-coloop complement $F = S^c$ ($|F| = n - s$, $\dim V_j|_F = j - s + 1$), the lonely-runner rounding step projects orthogonally onto $L_j = V_j \cap v^{\perp_q}$. This fixes the time-shift coefficient $\tau$ by exact $v$-orthogonality across ALL $n$ coordinates simultaneously.

An X-ray audit of the binding constraints determining every shift `a_j` (`j = 1..n-2`) across `k = 18..21` reveals a striking bottleneck:
- **For `100%` of levels `j >= 2`**, `a_j` is throttled by the **maximum-coloop edge `s = j - 1`** ($\rho = 2$, $|F| = n - j + 1$).
- Why? Because $L_j$ decomposes orthogonally as $L_j = L_F \oplus_\perp L_S \oplus_\perp \operatorname{span}(u_*)$, where $L_F = V_F \cap v_F^{\perp_q}$ has dimension ONLY $j - s = 1$, yet the 1-dimensional **cross-coupling vector**
  $$u_* = \sqrt{\frac{W_F W_S}{W}} \left(\frac{v_F}{W_F} - \frac{v_S}{W_S}\right) \in L_j$$
  adds an extra $(1 - W_F / W) \approx 0.9$ units of leverage onto $F$! Thus $\sum_{k \in F} h_k(L_j) = (j - s) + (1 - W_F/W) = 2 - W_F/W \approx 1.9$ instead of $1.0$ — inflating $\sqrt{\sum q_k \sum h_k}$ by $\approx \sqrt{2}$ and shrinking the allowed rounding radius $r_j$ by **$\sim 25–35\%$ at every single level `j = 2..n-2`**!
- Meanwhile, the $s$ coloops in $S$ have *massive unused slack*: for $j = 2..12$, coloop leverage is $\le 1$ with single-coordinate constraint $r_j \sqrt{Q_{\max}} \le \frac{1}{2} - g \approx 0.444$, whereas the actual $r_j$ is only `0.02..0.15`!

### 2.3 Root Cause #2: Why Steeper Metrics Previously Stalled in Stage-2 (`Graveyard F1`)

In `CubeSharpCore.lean:3406-3560` (`prod_u_sq_div_q_W_le_cell_amgm_cube_W` and `..._sharp_cube_W`), Stage-2 `PddWaste` bounds
$$\Pi(u; J, C) \;=\; \frac{1}{W^n} \left(\prod_{i \in J} u_i^2\right) \left(\prod_{i \notin J} \frac{u_i^2}{q_i^n}\right)$$
subject to $\sum_{i \in C} w_i \le \rho_{\text{hi}} W$ ($|C| = k$, $|J| = r$). Two crude inequalities were used:
1. **`CubeSharpCore.lean:3529`:** On all $k - |J \cap C| \approx 10..15$ coordinates $i \in J^c \cap C$, it bounded $\frac{u_i^2}{q_i^n} = \frac{w_i}{q_i^{n-1}} \le w_i$, **discarding $q_i^{-(n-1)}$ completely** (`10–18` nats of Stage-2 safety thrown away on `Mix(.50, 1/4)`!).
2. **`CubeSharpCore.lean:3537`:** On $J \cap C^c$, it bounded $\prod_{i \in J \cap C^c} u_i^2 \le 1$, ignoring the exact weight budget $\sum_{i \in E'} w_i \le W - w_{\max}$ on $E' = C^c \setminus \{k_0\}$ (when $k_0 \notin C$).

Because $Q_{\max}$ enters $q_i^{-n}$ exponentially, dropping $q_i^{-(n-1)}$ made Stage-2 blow up to `FP = +12.7` to `+21.9` on `Mix(.50, 1/4)`, falsely flagging low-`c0` / fourth-root metrics as Stage-2 dead ends (`F1`).

---

## 3. Breakthrough #1: Universal Master Flat Time-Shift & `Coloop λ-Shift R++`

### 3.1 The Master Flat Time-Shift Theorem (Arbitrary Flat $G$)

Let $v \in \mathbb{R}_{>0}^n$, $q \in \mathbb{R}_{>0}^n$, $w_k := v_k^2 / q_k$, $W_A := \sum_{k \in A} w_k$, $W := W_{\{0,\dots,n-1\}}$, and equip $\mathbb{R}^n$ with the weighted inner product $\langle x, y \rangle_q := \sum_{k=0}^{n-1} \frac{x_k y_k}{q_k}$. Let $V_j \subseteq \mathbb{R}^n$ be any $(j + 1)$-dimensional subspace with $v \in V_j$, and set $L_j := V_j \cap v^{\perp_q}$ ($\dim L_j = j$).

**Key Observation (Time-Shift Gauge Freedom):** In `WeightedRounding.lean`, a lonely-runner witness needs ANY $t \in \mathbb{R}$ and lattice point $z \in \mathbb{Z}^n$ (or equivalently, for a given $y \in L_j$, ANY $\tau \in \mathbb{R}$) such that $y - \tau v$ avoids the bad band around integers. Shifting the witness time linearly in $y$ from $\tau$ to
$$\tau'(y) \;=\; \tau + \lambda \frac{\langle y, v_G \rangle_q}{W_G} \qquad (\lambda \in [0, 1])$$
for ANY nonempty subset $G \subseteq \{0, \dots, n-1\}$ replaces the rounding residual $y \in L_j$ by the linear image
$$T_\lambda(y) \;:=\; y - \lambda \frac{\langle y, v_G \rangle_q}{W_G} v, \qquad y \in L_j.$$
Because $T_\lambda(y) - \tau'(y) v = y - \tau v$, the lattice-covering geometry on $L_j$ (`StagedClosure`, `Vor2D`, `HKZ-3`, determinant $\det(L_j)$) is **100% UNCHANGED** — only the coordinate projections $y_k \mapsto T_\lambda(y)_k$ change, replacing the leverage scores $h_k(L_j)$ by the **shifted leverage scores**
$$\tilde{h}_k \;:=\; \frac{1}{q_k} \sum_{a=1}^j \bigl(T_\lambda(b_a)_k\bigr)^2,$$
where $\{b_1, \dots, b_j\}$ is ANY $\langle \cdot, \cdot \rangle_q$-orthonormal basis of $L_j$ (basis-independent!).

> **Theorem 3.1 (Universal Master Flat Time-Shift Inequality).** For ANY $(j + 1)$-dimensional subspace $V_j \ni v$, ANY nonempty $G \subseteq \{0,\dots,n-1\}$, ANY $\lambda \in [0, 1]$, and ANY nonempty subset $H \subseteq \{0,\dots,n-1\}$ of $V_j$-rank $\rho_H := \dim(V_j|_H)$,
> $$\sum_{k \in H} \tilde{h}_k \;\le\; \min(\rho_H - 1,\, j) + 1 - 2\lambda \frac{W_{H \cap G}}{W_G} + \lambda^2 \frac{W_H}{W_G} - (1 - \lambda)^2 \frac{W_H}{W}.$$

*Proof (6 lines):* Expand $\sum_{k \in H} \tilde{h}_k = \sum_{a=1}^j \|(T_\lambda b_a)_H\|_q^2$ using $P_{L_j}$ as the $\langle \cdot, \cdot \rangle_q$-orthogonal projector onto $L_j$:
$$\sum_{k \in H} \tilde{h}_k = \operatorname{tr}(P_H P_{L_j}) - \frac{2\lambda}{W_G} \langle P_{L_j} v_H, P_{L_j} v_G \rangle_q + \frac{\lambda^2 W_H}{W_G^2} \|P_{L_j} v_G\|_q^2.$$
Since $L_j \subseteq v^{\perp_q}$, $P_{L_j} v_G$ has $\|P_{L_j} v_G\|_q^2 \le \|P_{v^{\perp_q}} v_G\|_q^2 = W_G - W_G^2 / W$. Completing the square via $P_{L_j} v_H = \frac{W_H}{W_G} P_{L_j} v_G + (P_{L_j} v_H - \frac{W_H}{W_G} P_{L_j} v_G)$ and decomposing $V_j|_H = (V_j|_H \cap v_H^{\perp_q}) \oplus_\perp \operatorname{span}(v_H)$ gives:
$$\operatorname{tr}(P_H P_{L_j}) \le \min(\rho_H - 1, j) + \frac{\|P_{L_j} v_H\|_q^2}{W_H}.$$
Substituting $P_{L_j} = P_{v^{\perp_q}} - P_{V_j^\perp \cap v^{\perp_q}}$ (negative semidefinite correction on quadratic form) and writing $\tilde{v}_H := P_{L_j} v_H$, $\tilde{v}_G := P_{L_j} v_G$:
$$\frac{\|\tilde{v}_H\|_q^2}{W_H} - \frac{2\lambda}{W_G}\langle \tilde{v}_H, \tilde{v}_G\rangle_q + \frac{\lambda^2 W_H}{W_G^2}\|\tilde{v}_G\|_q^2 = \frac{1}{W_H}\left\|\tilde{v}_H - \lambda \frac{W_H}{W_G}\tilde{v}_G\right\|_q^2 \le \frac{1}{W_H}\left\|P_{v^{\perp_q}}\!\left(v_H - \lambda \frac{W_H}{W_G} v_G\right)\right\|_q^2.$$
Expanding $\|P_{v^{\perp_q}} z\|_q^2 = \|z\|_q^2 - \frac{\langle z, v\rangle_q^2}{W}$ for $z = v_H - \lambda \frac{W_H}{W_G} v_G$ (where $\langle z, v \rangle_q = (1 - \lambda) W_H$ and $\|z\|_q^2 = W_H - 2\lambda \frac{W_H}{W_G} W_{H \cap G} + \lambda^2 \frac{W_H^2}{W_G}$) yields **exact algebraic equality** with the right-hand side! $\square$

### 3.2 Exact `Coloop λ-Shift` Decomposition ($G = F = S^c$) — Even Cleaner for Lean 4!

When $S$ is the set of $s \in \{1, \dots, j - 1\}$ coloops of $V_j$ and $G = F := S^c$, $V_j$ splits orthogonally as $V_j = V_F \oplus_\perp \mathbb{R}^S$ ($\dim V_F = j - s + 1$, $v_F \in V_F$). This induces an **exact 3-piece orthogonal decomposition of $L_j$**:
$$L_j \;=\; L_F \;\oplus_\perp\; L_S \;\oplus_\perp\; \operatorname{span}(u_*),$$
where $L_F := V_F \cap v_F^{\perp_q}$ ($\dim = j - s$), $L_S := \mathbb{R}^S \cap v_S^{\perp_q}$ ($\dim = s - 1$), and $u_* := \sqrt{\frac{W_F W_S}{W}}\left(\frac{v_F}{W_F} - \frac{v_S}{W_S}\right)$ ($\|u_*\|_q = 1$).

Watch what $T_\lambda(y) = y - \lambda \frac{\langle y, v_F \rangle_q}{W_F} v$ does to each summand:
- $T_\lambda|_{L_F} = \operatorname{id}_{L_F}$ (since $\langle y, v_F\rangle_q = 0$);
- $T_\lambda|_{L_S} = \operatorname{id}_{L_S}$ (supported on $S$, disjoint from $F$);
- $T_\lambda(u_*) = (1 - \lambda)\sqrt{\frac{W_S}{W W_F}}\, v_F \;-\; \sqrt{\frac{W_F}{W W_S}}\!\left(1 + \lambda \frac{W_S}{W_F}\right) v_S$.

Reading off $\tilde{h}_k$ directly from an adapted orthonormal basis immediately yields **four exact identities** (requiring ZERO operator norms in Lean 4!):

> **Theorem 3.2 (`Coloop λ-Shift` Exact Identities).** For every $\lambda \in [0, 1]$ and coloop split $F = S^c$ ($s = |S| \in \{1,\dots,j-1\}$):
> 1. **Every subset $H \subseteq F$ of $V_j$-rank $\rho_H$** (including the edge $H = F$, $\rho_F = j - s + 1$):
>    $$\sum_{k \in H} \tilde{h}_k \;=\; \sum_{k \in H} h_k(L_F) + (1 - \lambda)^2 \frac{W_H}{W_F}\!\left(1 - \frac{W_F}{W}\right) \;\le\; \min\!\left(\rho_H - \frac{W_H}{W_F},\; j - s\right) + (1 - \lambda)^2 \frac{W_H}{W_F}\!\left(1 - \frac{W_F}{W}\right).$$
>    In particular, on the binding edge $H = F$ ($s = j - 1$):
>    $$\sum_{k \in F} \tilde{h}_k \;=\; (j - s) + (1 - \lambda)^2 \left(1 - \frac{W_F}{W}\right) \;\xrightarrow{\lambda = 1}\; j - s \;=\; 1!$$
> 2. **On-`F` pointwise `L3+` contraction (CRITICAL!):** For EVERY $k \in F$,
>    $$\tilde{h}_k \;=\; h_k(V_F) - \frac{w_k}{W} - \bigl(1 - (1 - \lambda)^2\bigr)\!\left(\frac{1}{W_F} - \frac{1}{W}\right) w_k \;\le\; 1 - \frac{w_k}{W} \;\le\; 1.$$
>    Since coloops $i \in S$ NEVER have parallel partners ($e_i \in V_j$ is linearly independent of all other coordinates), **every coordinate participating in an `L3+` parallel-partner merge lies in $F$**, so `FlagDispatch.lean`'s `L3+` contraction theorem holds **100% verbatim without modification!**
> 3. **Exact coloop leverage:** For EVERY coloop $i \in S$,
>    $$\tilde{h}_i \;=\; 1 + w_i\!\left(\frac{\lambda^2}{W_F} - \frac{(1 - \lambda)^2}{W}\right) \;\le\; 1 + w_i\!\left(\frac{\lambda^2}{W_F} - \frac{(1 - \lambda)^2}{W_{\text{hi}}}\right).$$
> 4. **Monotonicity in $w_i$ and $W$:** Let $w_{\text{cap}} := w_{\max}$ if $k_0 \in S$ (Case B) and $w_{\text{cap}} := \min(w_{\max}, W_{\text{hi}} - W_F)$ if $k_0 \in F$ (Case A). Whenever $r^2 q(w_{\text{cap}}) \le (\frac{1}{2} - g)^2$, the single worst-case check at $w = w_{\text{cap}}$ implies $r^2 q(w_i)\tilde{h}_i \le (\frac{1}{2} - g)^2$ for **all** $w_i \in [0, w_{\text{cap}}]$ and **all** $W \in [W_{\text{lo}}, W_{\text{hi}}]$:
>    - If $\alpha := \frac{\lambda^2}{W_F} - \frac{(1-\lambda)^2}{W_{\text{hi}}} \ge 0$, both $q(w)$ and $1 + \alpha w$ are increasing in $w$, so max is at $w = w_{\text{cap}}$.
>    - If $\alpha < 0$, then $1 + \alpha w \le 1$, so $r^2 q(w)(1 + \alpha w) \le r^2 q(w_{\text{cap}}) \le (\frac{1}{2} - g)^2$. $\square$

### 3.3 Monte Carlo Soundness Audit (100% PASS)

Verified by `python3 scripts/probe_d1_rpp_geometry.py --mc-audit`:
- **Audit 1 (Theorem 3.1 across 2,500 random `(V_j, G, H, λ)` tuples, `n = 8..16`):** `max(LHS - RHS) = +1.776e-15` (IEEE-754 machine zero).
- **Audit 2 (Theorem 3.2(2) `L3+` contraction $\tilde{h}_k \le 1 - w_k/W$ across 2,500 random trials):** `max(h_tilde_k - (1 - w_k/W)) = -8.815e-09 <= 0`.

### 3.4 Exact Tier 1 Results (`Mix(.60, 1/3)`, `fine_step = 80`, Full All-Slice + Stage-2)

With **ZERO** changes to the metric (`Mix(.60, 1/3)`), `H_W`, `Vor2D`/`HKZ-3`, `L3+`, or `PddWaste` (`task-129` full `fine_step = 80` verification):

| `k` (`n`) | Wave-16 `B_scen` | **Tier 1 `B_new`** | **Analytic Gain (`Δ`)** | Binding Slice & Cell | `max_blen` | Stage-2 `FP_mgn` (W16 → T1) |
|---:|---:|---:|---:|---|---:|---|
| `18` (`17`) | `496.7419` | **`475.7774`** | **`-20.9645` nats** | `W=[1.2000,1.2125]`, `(6, 10)` | `3` | `-5.02` → **`-5.09` [CLOSED]** |
| `19` (`18`) | `572.5019` | **`549.5467`** | **`-22.9552` nats** | `W=[1.2000,1.2125]`, `(6, 8)` | `9` | `-4.39` → **`-6.08` [CLOSED]** |
| `20` (`19`) | `658.4070` | **`632.1419`** | **`-26.2651` nats** | `W=[0.8000,0.9000]`, `(6, 10)` | `9` | `-1.99` → **`-2.15` [CLOSED]** |
| `21` (`20`) | `751.6094` | **`722.0057`** | **`-29.6037` nats** | `W=[0.8000,0.9000]`, `(6, 9)` | `11` | `-1.03` → **`-2.50` [CLOSED]** |

*(Even better: Tier 1 IMPROVES Stage-2 `FP_mgn` on every dimension because larger `a_j` values increase `f_delta` and tighten Stage-2's `th2`!)*

### 3.5 Lean 4 Formalization Blueprint (`PR 1`, ~200 lines)

1. **`WeightedRounding.lean` (~60 lines):** Add `shiftedRounding_of_coloopSplit` taking $\lambda \in [0, 1]$ and a coloop set $S \subset \text{Fin } n$ ($F = S^c$). Prove the 3-piece orthogonal decomposition $L_j = L_F \oplus_\perp L_S \oplus_\perp \operatorname{span}(u_*)$ and derive the exact shifted leverage formulas for $H \subseteq F$, $k \in F$ ($\tilde{h}_k \le 1 - w_k/W$), and $i \in S$ ($\tilde{h}_i = 1 + w_i(\lambda^2/W_F - (1-\lambda)^2/W)$).
2. **`TorusRppClosure.lean` (~80 lines):** Generalize `rpp_closure_of_coloop_bounds` to accept an existential $\exists \lambda \in [0, 1]$ per $W_F$ (instead of hard-coding $\lambda = 0$). Notice that for `L3+` contraction, only `h_tilde_k <= 1` on $F$ is needed, which holds for ALL $\lambda \in [0, 1]$!
3. **`CubeSharpCore.lean` (~60 lines — Zero `Real.sqrt` Certificate Trick!):** Partition $W_F$ into $M$ cells $[w_{F,m}, w_{F,m+1}]$ (exactly like existing `phiCellWCubeQ`). Instead of formalizing the quadratic formula for $\lambda$, the Python emitter supplies a **rational witness $\lambda_m \in [0, 1] \cap \frac{1}{256}\mathbb{Z}$** per $W_F$-cell (or computes the lower rational bound via `Nat.sqrt`), and Lean's `decide +kernel` checks pure rational inequalities on each cell $[w_{F,m}, w_{F,m+1}]$:
   - Coloop check: $r^2 q(w_{\text{cap},m}) \le (\frac{1}{2}-g)^2$ AND $r^2 q(w_{\text{cap},m})\bigl(1 + w_{\text{cap},m}(\frac{\lambda_m^2}{w_{F,m}} - \frac{(1-\lambda_m)^2}{W_{\text{hi}}})\bigr) \le (\frac{1}{2}-g)^2$,
   - Edge check: $4r^2 q_F(w_{F,m+1})\bigl((j - s) + (1 - \lambda_m)^2(1 - \frac{w_{F,m}}{W_{\text{hi}}})\bigr) \le (j - s + 1 - 2(n-s)g)^2$,
   - Interior check ($H \subsetneq F$): over $W_H$-subcells $[w_{H,p}, w_{H,p+1}]$, $4r^2 q_H(w_{H,p+1})\bigl(\min(\rho - \frac{w_{H,p}}{w_{F,m+1}}, j - s) + (1-\lambda_m)^2 \frac{w_{H,p+1}}{w_{F,m}}(1 - \frac{w_{F,m}}{W_{\text{hi}}})\bigr) \le (\rho - 2kg)^2$.

---

## 4. Breakthrough #2: Stage-2 `Lagrange-(C, E')` Theorem + `Mix(.50, 1/4)`

### 4.1 The Stage-2 `Lagrange-(C, E')` Theorem

For any metric $q(u) \in [1, Q_{\max}]$ with $w(u) = u^2/q(u)$ strictly increasing and $w(1) = w_{\max} = 1/Q_{\max}$, define the two 1-variable smooth suprema for $\mu \ge 0$:
$$M_{\text{in}}(\mu) \;:=\; \sup_{u \in (0, 1]} u^2 e^{-\mu w(u)}, \qquad M_{\text{out}}(\mu) \;:=\; \sup_{u \in (0, 1]} \frac{u^2}{q(u)^n} e^{-\mu w(u)}.$$

> **Theorem 4.1 (Stage-2 `Lagrange-(C, E')` Inequality).** Let $u \in (0, 1]^n$ with $u_{k_0} = 1$, $W = \sum_{i=0}^{n-1} w(u_i) \in [W_{\text{lo}}, W_{\text{hi}}]$, $C \subseteq \text{Fin } n$ of size $k$ with $\sum_{i \in C} w(u_i) \le \rho_{\text{hi}} W$, and $J \subseteq \text{Fin } n$ of size $r$. Set $e := n - k$, $r_C := |J \cap C|$, and $r_E := r - r_C = |J \cap C^c|$. Then:
> 1. **On $C$:** For EVERY $\mu_C \ge 0$,
>    $$\frac{1}{W^k} \left(\prod_{i \in J \cap C} u_i^2\right)\!\left(\prod_{i \in C \setminus J} \frac{u_i^2}{q_i^n}\right) \;\le\; \max_{W \in \{W_{\text{lo}}, W_{\text{hi}}\}}\!\left(\frac{e^{\mu_C \rho_{\text{hi}} W}}{W^k}\right) \cdot M_{\text{in}}(\mu_C)^{r_C} \cdot M_{\text{out}}(\mu_C)^{k - r_C}.$$
> 2. **On $C^c$ (General branch):** For EVERY $\mu_E \ge 0$,
>    $$\frac{1}{W^e} \left(\prod_{i \in J \cap C^c} u_i^2\right)\!\left(\prod_{i \in C^c \setminus J} \frac{u_i^2}{q_i^n}\right) \;\le\; \max_{W \in \{W_{\text{lo}}, W_{\text{hi}}\}}\!\left(\frac{e^{\mu_E W}}{W^e}\right) \cdot M_{\text{in}}(\mu_E)^{r_E} \cdot M_{\text{out}}(\mu_E)^{e - r_E}.$$
> 3. **On $C^c$ (Sharp branch $k_0 \notin C$, where $E' := C^c \setminus \{k_0\}$ satisfies $\sum_{i \in E'} w_i \le W - w_{\max}$):** For EVERY $\mu_E \ge 0$,
>    - If $k_0 \in J$ ($r_E \ge 1$, $r_{E'} = r_E - 1$): factor $u_{k_0}^2 = 1$, so bound is $\max_{W \in \{W_{\text{lo}}, W_{\text{hi}}\}}\!\left(\frac{e^{\mu_E(W - w_{\max})}}{W^e}\right) M_{\text{in}}(\mu_E)^{r_E - 1} M_{\text{out}}(\mu_E)^{e - r_E}$.
>    - If $k_0 \notin J$ ($r_E \le e - 1$, $r_{E'} = r_E$): factor $u_{k_0}^2 / q_{k_0}^n = Q_{\max}^{-n}$, so bound is $Q_{\max}^{-n} \max_{W \in \{W_{\text{lo}}, W_{\text{hi}}\}}\!\left(\frac{e^{\mu_E(W - w_{\max})}}{W^e}\right) M_{\text{in}}(\mu_E)^{r_E} M_{\text{out}}(\mu_E)^{e - 1 - r_E}$.
> Taking the product of (1) and (2) (or (3)) and maximizing over $r_C \in [\max(0, r - e), \min(r, k)]$ gives a rigorous upper bound on $\Pi(u; J, C)$!

*Proof (5 lines):*
1. Multiply the $C$-product by $e^{\mu_C (\rho_{\text{hi}} W - \sum_{i \in C} w_i)} \ge 1$ (since $\mu_C \ge 0$ and $\sum_C w_i \le \rho_{\text{hi}} W$). The factors decouple completely across $i \in C$: each $i \in J \cap C$ contributes $u_i^2 e^{-\mu_C w_i} \le M_{\text{in}}(\mu_C)$ and each $i \in C \setminus J$ contributes $(u_i^2/q_i^n) e^{-\mu_C w_i} \le M_{\text{out}}(\mu_C)$.
2. Multiply the $E'$-product by $e^{\mu_E ((W - w_{\max}) - \sum_{i \in E'} w_i)} \ge 1$ (or $e^{\mu_E(W - \sum_{C^c} w_i)} \ge 1$ in the general branch). Again every coordinate decouples into $M_{\text{in}}(\mu_E)$ or $M_{\text{out}}(\mu_E)$.
3. Finally, $f(W) := \mu \alpha W - m \log W$ satisfies $f''(W) = m / W^2 > 0$ (strictly convex on $(0, \infty)$!), so $\sup_{W \in [W_{\text{lo}}, W_{\text{hi}}]} f(W) = \max(f(W_{\text{lo}}), f(W_{\text{hi}}))$. $\square$

**Adversarial Monte Carlo Soundness Audit (`scripts/probe_d1_rpp_geometry.py --mc-audit`):**  
Across 1,000 random & adversarial trials (including corner vectors with $u_i$ down to $10^{-10}$, tiny $\rho_{\text{hi}}$, sharp & non-sharp splits, `Mix(.50, 1/4)`): **`max(log_LHS - log_RHS) = -0.6366 <= 0` [PASS]**.

### 4.2 Why `Mix(.50, 1/4)` ($q(u) = 1 + u^{1/4}$) Is a Super-Additive Miracle & Lean 4 Sweet Spot

Look at the ablation in §1 (`task-265`):
- **Without `Coloop λ-Shift` (`A-only`):** `Mix(.50, 1/4) + LagS2` **LOSES** `+0.86 / +1.10 / +1.14 / +1.37` nats vs Wave-16 (`497.60 / 573.60 / 659.55 / 752.98`). Why? Because on unshifted Wave-16, raising $Q_{\max}$ from $5/3$ to $2$ hurts the unshifted $s = j - 1$ edge radius more than $H_W$ gains!
- **WITH `Coloop λ-Shift` (`A + B`):** `Coloop λ-Shift` eliminates the $s = j - 1$ edge bottleneck completely, letting $H_W$ reap the full `q(u) = 1 + u^{1/4}` steepness bonus (**`-7.5` to `-8.1` ADDITIONAL nats** on top of Tier 1!), creating **`+8.4` to `+9.0` nats of super-additive synergy**!

And look how absurdly clean **`Mix(.50, 1/4)`** is for Lean 4 formalization (`QuarticSharpCore.lean`):
1. **Rational reparameterization $t := u^{1/4} \in [0, 1]$:**
   $$u = t^4, \qquad q(t) = 1 + t \;\text{(LINEAR!)}, \qquad w(t) = \frac{t^8}{1 + t}, \qquad Q_{\max} = 2, \qquad w_{\max} = \frac{1}{2}.$$
2. **3-line `positivity` strict-concavity proof of $q(w)$:** Since $q'(t) = 1$ is constant, $\frac{d^2 q}{dw^2} = -\frac{w''(t)}{(w'(t))^3} < 0$ reduces to showing $w'(t) > 0$ and $w''(t) > 0$ on $(0, 1]$:
   $$w'(t) = \frac{t^7(8 + 7t)}{(1 + t)^2} > 0, \qquad w''(t) = \frac{t^6(56 + 98t + 42t^2)}{(1 + t)^3} > 0 \qquad (\text{literally } \texttt{by positivity}!).$$
3. **Exact `RelationRankTierB` Compatibility:** $w_{\max} = 1/2$ matches `RelationRankTierB`'s exact $w = 1/2$ threshold, so Tier B's `n = 15` `(4, 6)` clearance carries over unconditionally!
4. **4× Larger Stage-2 Safety Margin:** Across `k = 18..21`, Stage-2 `FP_mgn` improves from `-1.03..-5.02` (Wave-16) to **`-8.20..-9.07`** (all `j = 1` cases disappear completely, leaving only `j = 2` at `FP <= -8.20`!).

### 4.3 Full Concave Metric Sensitivity Sweep (`Coloop λ-Shift + Lagrange-(C, E')`, `task-244`)

| Metric `Mix(c0, α)` (`Q_max = 1/c0`) | `d²q/dw²` max | `k = 18` (`Δ`, `FP`) | `k = 19` (`Δ`, `FP`) | `k = 20` (`Δ`, `FP`) | `k = 21` (`Δ`, `FP`) |
|---|---:|---:|---:|---:|---:|
| `Mix(.60, 1/3)` *(W16 metric)* | `-0.270` | `475.78` (`-20.96`, `-5.09`) | `549.55` (`-22.96`, `-6.08`) | `632.14` (`-26.27`, `-2.15`) | `722.01` (`-29.60`, `-2.50`) |
| `Mix(.60, 1/4)` *(same `Q_max=5/3`)* | `-0.211` | `472.90` (`-23.84`, `-4.00`) | `545.90` (`-26.60`, `-4.82`) | `627.86` (`-30.55`, `-4.25`) | `717.34` (`-34.27`, `-4.06`) |
| `Mix(.55, 1/4)` (`Q_max=20/11`) | `-0.310` | `469.55` (`-27.19`, `-5.55`) | `542.84` (`-29.67`, `-7.28`) | `625.03` (`-33.38`, `-5.66`) | `714.74` (`-36.87`, `-5.23`) |
| **`Mix(.50, 1/4)` (`1 + u^{1/4}`)** | `-0.462` | **`468.25`** (`-28.49`, `-8.55`) | **`541.95`** (`-30.55`, `-8.95`) | **`624.28`** (`-34.13`, `-9.07`) | **`714.35`** (`-37.26`, `-8.20`) |
| **`Mix(.50, 1/5)` (`1 + u^{1/5}`)** | `-0.377` | **`468.14`** (`-28.60`, `-5.90`) | **`541.68`** (`-30.82`, `-6.26`) | **`623.78`** (`-34.62`, `-5.81`) | **`713.52`** (`-38.09`, `-5.07`) |
| `Mix(.45, 1/5)` (`Q_max=20/9`) | `-0.571` | `468.06` (`-28.69`, `-5.47`) | `541.63` (`-30.87`, `-5.05`) | `623.84` (`-34.57`, `-5.03`) | `713.73` (`-37.88`, `-5.11`) |
| `Mix(.40, 1/5)` (`Q_max=5/2`) | `-0.892` | `467.98` (`-28.76`, `-5.23`) | `541.59` (`-30.92`, `-5.13`) | `624.26` (`-34.15`, `-5.04`) | `713.99` (`-37.62`, `-5.07`) |

*(Notice the flat global optimum right at **`Mix(.50, 1/4)` / `Mix(.50, 1/5)`**: going below `c0 = 0.50` yields `< 0.1` nats while degrading `FP_mgn` and breaking `w_max = 1/2` compatibility!)*

### 4.4 Mid-`W` Slice Refinement Bonus on `Mix(.50, 1/4)`

Because `Mix(.50, 1/4)` shifts the peak from `W ≈ 1.2` to the flatter basin `W ≈ 2.85–2.95` (where the legacy W16 grid used coarse `0.50`-wide intervals `[3.0, 3.5]`), simply refining `[2.25, 4.25]` to `1/20` width (`refine_mid_w=True`, `task-340`) recovers **`-0.59` to `-0.98` extra free nats** across all four dimensions:
- `k = 18`: `468.2508 →` **`467.6578`** (**`-29.0841` nats**, `W = [2.85, 2.90]`, `cell = (6, 8)`, `mbl = 3`, `FP = -8.42`)
- `k = 19`: `541.9507 →` **`541.2271`** (**`-31.2748` nats**, `W = [2.90, 2.95]`, `cell = (6, 8)`, `mbl = 9`, `FP = -8.49`)
- `k = 20`: `624.2820 →` **`623.4551`** (**`-34.9519` nats**, `W = [2.85, 2.90]`, `cell = (6, 10)`, `mbl = 9`, `FP = -8.31`)
- `k = 21`: `714.3451 →` **`713.3651`** (**`-38.2443` nats**, `W = [2.90, 2.95]`, `cell = (6, 9)`, `mbl = 11`, `FP = -7.22`)

### 4.5 Lean 4 Formalization Blueprint (`PR 2`, ~350 lines)

1. **`QuarticSharpCore.lean` (~180 lines):** Mirror `CubeSharpCore.lean` with $t = u^{1/4}$, $q(t) = 1 + t$, $w(t) = t^8/(1+t)$ (3-line `positivity` strict concavity). Exact $M_n$ is attained at $t_* = \frac{8}{n - 8}$ for $n \ge 16$ ($t_* = 1$ for $n \le 15$):
   $$M_n = \frac{u^2}{(1 + u^{1/4})^n} = \frac{t^8}{(1+t)^n} \le \begin{cases} 2^{-n} & (n \le 15), \\ \frac{8^8 (n-8)^{n-8}}{n^n} & (n \ge 16). \end{cases}$$
2. **Certifying $M_{\text{in}}(\mu)$ and $M_{\text{out}}(\mu)$ in Lean 4 (~100 lines):**  
   In $t = u^{1/4} \in (0, 1]$:
   - $\log(u^2 e^{-\mu w}) = 8\log t - \mu \frac{t^8}{1+t}$ has derivative $\frac{8}{t} - \mu \frac{t^7(8 + 7t)}{(1+t)^2} = \frac{1}{t}\bigl(8 - \mu \frac{t^8(8+7t)}{(1+t)^2}\bigr)$. Since $\frac{t^8(8+7t)}{(1+t)^2}$ is **strictly increasing** in $t \in (0, 1]$, this derivative has **at most ONE root $t_* \in (0, 1]$**! Thus any rational witness $t_0$ with interval bracket $[t_0, t_1]$ immediately certifies $M_{\text{in}}(\mu) \le t_1^8 e^{-\mu w(t_0)}$ (or even simpler: evaluate `exp` via rational Taylor/Padé upper bound like `CubeCalcPosCert.lean`).
   - $\log(\frac{u^2}{q^n} e^{-\mu w}) = 8\log t - n\log(1+t) - \mu \frac{t^8}{1+t}$ has derivative $\frac{1}{t(1+t)}\bigl(8 - (n-8)t - \mu \frac{t^8(8+7t)}{1+t}\bigr)$, whose numerator is **strictly decreasing** for ALL $n \ge 8$ and $\mu \ge 0$! Hence it ALSO is **unimodal with a unique global maximum** on $(0, 1]$, making 1-variable certification trivial (`~10` lines per bound using `strictAntiOn` + `MonotoneOn`)!
3. **`Stage2Lagrange.lean` (~70 lines):** Formalize Theorem 4.1 directly as a drop-in replacement for `CubeSharpCore.prod_u_sq_div_q_W_le_cell_{amgm,sharp}_cube_W`, feeding rational witnesses $(\mu_C, \mu_E)$ per `(W-slice, j, k_cls, r_C)` into `FlagDispatch.lean`.

---

## 5. Supporting Provable Levers

### 5.1 Inductive Subset-GCD `Dmax` (`GcdShiftGen.lean`, Zero-Cost Pure Kernel)

Wave-16 `GcdShiftGen.lean` bounds $d = \gcd(v_i : i \in C)$ via a loose product of gaps (`[1, 1, 2, 6, 24, 240, 2880]` for `n = 17, 18`). However, if $e = n - |C|$ speeds lie outside $C$, then for EVERY nonempty subset $S \subseteq C^c$ ($1 \le |S| \le e$), adding $S$ to $C$ produces a set of size $n - (e - |S|)$ whose gcd divides $d$ AND is bounded by `Dmax(n, e - |S|)`! Since $\gcd(v_i : i \in C) = d$ and the original speeds are globally coprime ($\gcd(v) = 1$), each prime power $p^a \mid d$ must fail to divide at least one speed in $C^c$, and applying the pigeonhole/induction constraint across all subsets of $C^c$ yields the exact recurrence (`subset_gcd_dmax` in `probe_d1_rpp_geometry.py`):

| `n` (`k`) | Wave-16 `Dmax` (`e = 0..6`) | **New Subset-GCD `Dmax` (`e = 0..6`)** | Ratio Drop at `e = 5, 6` |
|---:|---|---|---|
| `11` (`12`) | `[1, 1, 2, 6, 48, 1200]` | **`[1, 1, 2, 4, 14, 104]`** | `11.5×` (`e=5`) |
| `12` (`13`) | `[1, 1, 2, 6, 48, 720]` | **`[1, 1, 2, 4, 14, 63]`** | `11.4×` (`e=5`) |
| `13, 14` (`14, 15`) | `[1, 1, 2, 6, 48, 480, 11520]` | **`[1, 1, 2, 4, 9, 36, 288]`** | `13.3×`, `40.0×` |
| `15, 16` (`16, 17`) | `[1, 1, 2, 6, 30, 360, 5760]` | **`[1, 1, 2, 4, 9, 36, 180]`** | `10.0×`, `32.0×` |
| `17, 18` (`18, 19`) | `[1, 1, 2, 6, 24, 240, 2880]` | **`[1, 1, 2, 4, 8, 24, 80]`** | `10.0×`, **`36.0×`** |
| `19, 20` (`20, 21`) | `[1, 1, 2, 6, 24, 120, 1440]` | **`[1, 1, 2, 4, 8, 24, 72]`** | `5.0×`, **`20.0×`** |

### 5.2 `W`-Coupled `th2` (`FlagDispatch.lean:1777, 1805`, 3-Line Proof)

In `FlagDispatch.lean:1805`, `th2` currently uses the naive `Q_max^j * (f_delta / j)^j`. Because the $j$ selected indices $J$ form a $j$-element subset of $\text{Fin } n$ with $\sum_{i \in J} w_i \le W_{\text{hi}}$, applying the *already-formalized* `prod_qCube_subset_le_of_totalW` immediately replaces `Q_max^j` with `qProdCapW(W_hi, j)` = $Q_{\max} \cdot q\bigl(\min(w_{\max}, \frac{W_{\text{hi}} - w_{\max}}{j - 1})\bigr)^{j-1}$. This is a 3-line proof gaining **`3.0` to `4.3` extra nats** of Stage-2 margin on `j >= 13` (seen directly in `task-129`: `j=15` `-19.59 → -23.01`, `j=18` `-30.05 → -34.33`).

### 5.3 Intermediate `Sharp-E'` Lemma (Subsumed by Theorem 4.1)

Replacing $\prod_{i \in J \cap C^c} u_i^2 \le 1$ in `CubeSharpCore.lean:3537` with $\prod_{E'} w_i \le \left(\frac{W - w_{\max}}{e - 1}\right)^{e-1}$ alone yields `max(LHS/RHS) = 0.0967 <= 1.0` across 5,000 MC trials and adds `1.0–1.7` nats of Stage-2 margin (`task-233`), closing `Mix(.60, 1/4)` on `k = 18, 19` (`FP = -2.30, -2.48`) but still leaving `k = 20, 21` open (`+1.45, +1.61`). Theorem 4.1 (`Lagrange-(C, E')`) strictly subsumes `Sharp-E'` with `10–18` nats of margin.

### 5.4 Optional Tier 3: `Tail-Cut T_s` Cascade & `Universal Rank-2 Flat λ-Shift`

In `Coloop λ-Shift`, the remaining `s >= 1` bottleneck occurs ONLY when $W_F$ is tiny (all weight concentrated on the $s$ coloops!). Define the **order-statistic tail weight** $T_s(u) := \sum_{i = s}^{n-1} w(u_{(i)})$ (the sum of the $n - s$ smallest weights). Because $F$ has size $n - s$, we ALWAYS have $W_F \ge T_s(u)$! Splitting each $W$-slice exhaustively into:
- **Case 1 ($T_s(u) \ge W_{\text{cut}}$):** `Coloop λ-Shift` (and `Universal Rank-2 Flat λ-Shift` on $s = 0$!) uses the guaranteed floor $W_F \ge W_{\text{cut}}$;
- **Case 2 ($T_s(u) < W_{\text{cut}}$):** $H_W$ gains a massive tail-weight penalty via `H_dual_tail_cut` (`probe_d1_rpp_geometry.py`), multiplying the dual by $e^{\nu (W_{\text{cut}} - T_s(u))} \ge 1$!

**Honest Joint Verification (`task-213`, `task-205`):**
- On `Mix(.60, 1/3)` (`task-213`), a conservative 3-tier exhaustive Case 1 + Case 2 ladder adds **`+1.77 / +1.64 / +1.62 / +1.69` nats** over Tier 1 (`474.01 / 547.90 / 630.52 / 720.32`, **`-22.73 / -24.60 / -27.88 / -31.29` nats** vs W16).
- On `Mix(.50, 1/4)` (`k = 18, W = [1.00, 1.025]`), `B(T_2)` rises monotonically from `448.84` (`T_2 = 0.005`) to `465.62` (`T_2 = 0.500`), adding **`~2.6–3.5` extra nats** on top of Tier 2b (`~ -31` to `-41` nats total!).
- **Universal Rank-2 Flat `λ-Shift` (`task-205`):** Shifting on a rank-2 flat inside $s = 0$ shatters the Case 1 ceiling at $W_F \ge 0.25$ down to **`464.54 / 536.86 / 618.82 / 709.37`** (`-32.20 / -35.64 / -39.59 / -42.24` nats vs W16!), though in the joint Case 1 + Case 2 optimization on `Mix(.60, 1/3)` the `s = 2` tail-cut crossover limits the net joint gain to the `+1.6..1.8` nats above. Because Tier 1 + Tier 2 already delivers **`-28.5` to `-38.1` nats** with ZERO `H_W` branching, Tier 3 is cleanly deferred to optional `PR 3`.

---

## 6. Universal Back-Port Table (`k = 12..17`, `n = 11..16`, Stage-2 Verified)

Every lever in Tier 1 and Tier 2 is **100% dimension-universal (`∀ n`)** and back-ports seamlessly to `k = 12..17` (`StagedCellsW15Sharp{12..17}.lean`, `task-275`, `task-266`, `task-362`):

| `k` (`n`) | Track & W15 `B_scen` | **Tier 1** (`Coloop`, `.60, 1/3`) `B` (`Δ`, `old FP`) | **Tier 2a** (`+LagS2`, `.60, 1/4`) `B` (`Δ`, `FP`) | **Tier 2b** (`+LagS2`, `.50, 1/4`) `B` (`Δ`, `FP`) | Consecutive Primes (`p > k`) `W15 → T2b` |
|---:|---|---:|---:|---:|---|
| `12` (`11`) | Track `P`, `175.751` | `165.779` (`-9.97`, `+1.62` *stall!*) | **`165.489`** (`-10.26`, **`-4.81`**) | **`162.754`** (**`-13.00`**, **`-5.57`**) | `39p(193) →` **`36p(179)`** (`-3p`) |
| `13` (`12`) | Track `G`, `215.331` | `203.887` (`-11.44`, `+0.30` *stall!*) | **`203.326`** (`-12.01`, **`-4.85`**) | **`200.024`** (**`-15.31`**, **`-5.20`**) | `45p(233) →` **`42p(223)`** (`-3p`) |
| `14` (`13`) | Track `G`, `262.535` | `248.764` (`-13.77`, `+0.11` *stall!*) | **`247.981`** (`-14.55`, **`-4.01`**) | **`243.909`** (**`-18.63`**, **`-4.36`**) | `53p(277) →` **`50p(263)`** (`-3p`) |
| `15` (`14`) | Track `G`, `311.295` | `296.145` (`-15.15`, `-2.55`) | **`294.766`** (`-16.53`, **`-4.16`**) | **`290.062`** (**`-21.23`**, **`-8.09`**) | `62p(337) →` **`58p(311)`** (`-4p`) |
| `16` (`15`) | Track `G+TierB`, `367.630` | `350.477` (`-17.15`, `-1.96`) | **`348.885`** (`-18.75`, **`-4.01`**) | **`343.714`** (**`-23.92`**, **`-9.11`**) | `71p(389) →` **`67p(367)`** (`-4p`) |
| `17` (`16`) | Track `G`, `433.224` | `412.278` (`-20.95`, `-1.82`) | **`410.419`** (`-22.81`, **`-4.00`**) | **`404.810`** (**`-28.41`**, **`-8.34`**) | `81p(457) →` **`77p(433)`** (`-4p`) |

**Crucial Back-Port Finding:** On `k = 12, 13, 14`, Wave-16's legacy `PddWaste` **stalls** under `Coloop λ-Shift` (`old FP = +1.62, +0.30, +0.11` because `B` drops faster than legacy `PddWaste`!). **`Stage-2 Lagrange-(C, E')` is therefore ESSENTIAL to close the full `k = 12..17` back-port**, flipping every single dimension to deeply negative `FP = -4.36` to `-9.11`!

---

## 7. Honest Falsification Ledger (Brief Items 1–4 & Graveyard Compliance)

Every candidate in Brief Items 1–4 was rigorously analyzed and quantitatively falsified (`scripts/probe_d1_rpp_geometry.py --falsify`). All Strict No-Retry Graveyard items (`D_forced`, `W*`, `s=0`-only `hcoloop`, `F1–F7`, Bohr/Freiman, `p`-adic `L3`, generic SDP/RLT, non-`ℤ^L` dual covolume, `Vor2D L >= 9`) were strictly respected (our `Mix(.50, 1/4)` result is explicitly *not* `F1` because Theorem 4.1 fixes the exact Stage-2 stall that killed `F1`, and we independently verified `Mix(.60, 1/4)` at Wave-16's own `Q_max = 5/3`).

| Brief Item & Candidate | Verdict | Quantitative / Mathematical Proof of Falsification |
|---|---|---|
| **1A. 1-Harmonic `(α, β)` Riesz Kernel & Beurling–Selberg Majorants on $\mathbb{R}/\mathbb{Z}$** | **NO-GO** (`0.00` nats) | 1-harmonic $(α, β)$ attains optimum at existing $(1, 1)$ (`1.0000×`). Any nonnegative trigonometric majorant $M(t) \ge \mathbf{1}_{[-g, g]}(t)$ has $\int_{\mathbb{T}} M \ge 2g = \frac{2}{n+1}$, so sum over $n$ runners is $\ge \frac{2n}{n+1} > 1$ (cannot beat the exact indicator integral $2g$ used in `TorusRppClosure`). |
| **1A. Degree-2 Fejér–Riesz Kernel $P_2(t) = \frac{2}{3}(1 - \cos 2\pi t)^2$** | **NO-GO** (net loss) | Shifts integer relations from ternary `{-1, 0, 1}` to quinary `{-2, -1, 0, 1, 2}`, inflating Gram determinant caps by $\sim 4^r$ (`+r log 2 ≈ +4.2..6` nats). Explicit check at `n = 17` (`C_2 = 1139.8`): `{1..6}` gives `RHS/LHS = 95.41`, `{1..9}` gives `344.80`, `{1..17}` gives `3152.03` — the quinary norm penalty completely destroys the higher rank floor. |
| **1B. 2D Torus Covering / Non-Uniform Measure $d\mu(t)$ on $\mathbb{T}^2$** | **NO-GO** (tiny/open) | Edmonds' base polytope (`HasTorusMargins`, $\sum 2\delta_i \le 2$) is **exact** for $n = 3, 4, 6$ (Farey max-min $= 1/n$, $n \cdot 2d = 2.000$). At $n = 17$, greedy Farey search finds max-min $= 0.1000$ ($n \cdot 2d = 3.400$), leaving a general tight constant $\mu(17, 2)$ open — and it ONLY touches `j = 1` (`F_1`, ceiling `~1.5` nats). |
| **2A. `FlagGeometry` `sharpMCube_n = 531441(n-6)^{n-6}/n^n`** | **NO-GO** for `k >= 16` | Exact (`ratio = 1.0000`) for all `n >= 15` (`k = 16..21`). Only loose for `n <= 14` (`1.6044×` at `n = 11`, `1.0239×` at `n = 14`), where `M_n = (3/5)^n` is exact (and `QuarticSharpCore` automatically uses exact $2^{-n}$ for $n \le 15$). |
| **2B. Coupled `SchurW` Primal (with Sorting $u_1 \ge \dots \ge u_{n-1}$)** | **NO-GO** (`<= 0.20` nats) | Exact primal-dual gap vs decoupled `H_dual` at `r = 6` is only **`0.137` nats** (`n = 17`) and **`0.200` nats** (`n = 20`); sorting is already automatically satisfied at the saddle (`u_in = 0.32..0.42 > u_out = 0.13..0.19`). |
| **2C. Naive Coloop `W`-Coupling & Dual `h_i <= 1 - w_i/W` at `k = n`** | **NO-GO** (`0.000` nats) | Both `max q(u)(1 - w(u)/W_hi)` and `h_i <= 1 - w_i/W` at $k = n$ yield `0.0000` nats because $\sum h_i = j$ already saturates the trace bound. |
| **3A. Beyond `Vor2D` `ρ = 1` in `StagedClosure` (`HKZ-4/5/6/8`, `D_4`, `E_8`, Blichfeldt, Rogers, Minkowski-2nd)** | **NO-GO** (structural barrier) | **Orthogonal Rectangular Lattice Barrier:** For ANY $0 < t_0 \le \dots \le t_{m-1}$, the diagonal lattice $\Lambda = \operatorname{diag}(\sqrt{t_0}, \dots, \sqrt{t_{m-1}})\mathbb{Z}^m$ is HKZ-reduced, satisfies EVERY universal lattice-packing/covering/Minkowski-2nd/`D_4`/`E_8` inequality, and attains **exact equality** $4\mu(\Lambda_j)^2 = \sum_{i < j} t_i$ at every prefix `j`. Hence NO abstract lattice inequality can beat `Vor2D` `ρ = 1` (`L <= 8` already hits exact `L^L`; `L = 9..11` on `k = 19..21` already uses `Voronoi2DPooling.hkz3CertC16`). |
| **3B. Probabilistic Babai Rounding ($\mathbb{E}[\alpha_i^2] = 1/12$ vs $1/4$)** | **NO-GO** (measure barrier) | While random rounding gives `mean = 0.0833`, `p50 = 0.062..0.083`, `p99 = 0.136..0.245` (vs worst-case $0.25$), the lonely set on $\mathbb{T}^{j+1}$ can have arbitrarily small measure (union bound on bad strips is $2n/(n+1) > 1$), so a randomized shift cannot discharge deterministic Theorem `G`. |
| **4. Rank-Dependent Metrics `q_r(u)`** | **NO-GO** (`< 0.1` nats) | Under Tier 2b (`Mix(.50, 1/4) + Coloop + LagS2`), `r = 5` and `r = 6` peak within `0.5–5.2` nats and share the exact same optimal metric (`Mix(.50, 1/4)` / `Mix(.50, 1/5)`), giving `< 0.1` nats over a single global metric. |

---

## 8. Recommended Lean 4 Implementation Roadmap (Wave 17 / 18)

| PR | Scope & Files | Approx. Lean LOC | Verified Gain (`k = 18..21`, analytic `log B`) | Risk & Dependencies |
|---|---|---:|---|---|
| **PR 1 (Ship First!)** | **`Coloop λ-Shift R++`** on existing `Mix(.60, 1/3)` (`WeightedRounding.lean`, `TorusRppClosure.lean`, `CubeSharpCore.lean`, rational per-cell $\lambda_m$) | `~200` | **`-20.96 / -22.96 / -26.27 / -29.60` nats** (`FP = -5.09..-2.15`, ZERO `H_W`/`L3+`/`Vor2D`/`PddWaste` changes!) | **Ultra-low risk.** Drop-in replacement for `rpp_closure`; immediately drops `3–5` top primes per dim! |
| **PR 2 (Big Unlock)** | **`Stage-2 Lagrange-(C, E')` + `QuarticSharpCore` (`Mix(.50, 1/4)`) + `Subset-GCD Dmax` + `W`-Coupled `th2`** + **`k = 12..17` Back-Port** | `~350` | **`-29.08 / -31.27 / -34.95 / -38.24` nats** (`FP = -7.22..-8.49`!) + **`-13.00..-28.41` nats** on `k = 12..17` | **Low risk.** 3-line `positivity` concavity, unimodal 1-var `M_in/M_out` certs, `w_max = 1/2` preserves `TierB`, drops `4–6` top primes on `k = 18..21` and `3–4` on `k = 12..17`! |
| **PR 3 (Optional)** | **`Tail-Cut T_s` Cascade + `Universal Rank-2 Flat λ-Shift`** (plus optional `Mix(.50, 1/5)`) | `~250` | **`+2.5` to `+4.0` additional nats** (`-31` to `-41` nats total!) | **Medium effort** (adds `T_s` split inside `H_W`), optional since PR 1 + PR 2 already achieves `6×–7.6×` the 5-nat target. |

*(Stacking PR 1 + PR 2 with the already-landed `GenumCapsW16HighR6` [`f347414`] and `SpecConeV3` [`c1db441`] pushes `k = 20, 21` down another `~1.0–1.5` nats on top of the numbers above!)*

### Reproducibility Commands

```bash
python3 -m py_compile scripts/probe_d1_rpp_geometry.py
python3 scripts/probe_d1_rpp_geometry.py --mc-audit --dmax --falsify          # ~0.6s: MC audits + Dmax + falsifications
python3 scripts/probe_d1_rpp_geometry.py --waterfall --ks 18 19 20 21        # full Stage-2-verified waterfall
python3 scripts/probe_d1_rpp_geometry.py --backport --ks 12 13 14 15 16 17   # full k=12..17 back-port
```
