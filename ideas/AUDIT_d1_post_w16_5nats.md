# Campaign D Post-Wave-16 Frontier Audit, Cap-Ceiling Decomposition & Ranked Nat-Budget Waterfall (`k = 18..21`, Track `G`, `>= 5.0` Additional Analytic Nats)

**Workstream:** `d1-post-w16-audit-caps` (Campaign D)  
**Scope:** Strictly **Track `G`** (`baseLcm`, analytic `log B` ONLY — zero `+PP` / `+Cherry` bonus nats), 100% Stage-2 `PddWaste` / `Dmax` checked, back-port audit down to `k = 12..17`.  
**Strictly Owned Files:** [`scripts/audit_d1_post_w16.py`](../scripts/audit_d1_post_w16.py) (`python3 -m py_compile` PASS, single-threaded, read-only on all Lean/Rust/fleet files), `ideas/AUDIT_d1_post_w16_5nats.md` *(this report)*.

---

## 1. Executive Summary & Strict GO / NO-GO Scorecard

### Headline Findings
1. **Irreducible `R++` / Geometry Floor Gap Proves Caps Alone Cannot Deliver `>= 5.0` Post-Wave-16 Nats:**
   Even under the **hard mathematical ceiling** of driving **every single `r = 5` and `r = 6` relation cap to `0`** (leaving only the `r >= 7` `SpecConeV3 + W15R6` floor), `k = 19, 20, 21` max out at **`-4.20 / -3.60 / -4.62` nats** (`-7.10` at `k = 18`), leaving an **irreducible `0.80 / 1.40 / 0.38`-nat floor gap** on `k = 19..21`. Under **realistic CPU-feasible `r = 5, 6` `lr-genum` + `d_ker = 4` SOS + `SpecConeV3` + metric re-optimization** (`Stage S4`), caps + metric tuning deliver **`-2.47 / -1.59 / -2.27 / -2.05` nats** across `k = 18..21` — meaning **`2.53 / 3.41 / 2.73 / 2.95` additional universal analytic nats MUST come from lowering the `R++` / `FlagGeometry` / `StagedClosure` floor** (`d1-rpp-geom-research`).
2. **Hidden Stage-2 `PddWaste` Wall Exposed on `k = 21` — And Completely Shattered (`+8.0` Nats Headroom!) by Post-`CubeSharpCore` Metric Re-Optimization:**
   - Under current `Mix(.60, 1/3)` (`StagedCellsW15Sharp21`), Stage-2 `FP_mgn` is only **`-0.88` nats** (`W = [2.60, 2.70]`, `j = 1, k = 16, e = 4`, mode `pdd`, `dom_r = 5`). Because `log_lam[5]` at `(20, 5, 10) = 549` (`83.175`) exceeds `log_lam[6]` (`83.072`), `w16-k20-21-r6-mesa`'s `r = 6`-only drop (`751.60 → 750.86`) immediately shrinks `FP_mgn` to **`-0.185` nats**, and stacking `SpecConeV3` (`750.67`, `-0.92` nats) hits **`FP_mgn ≈ -0.00` (a hard Stage-2 `PddWaste` wall!)**.
   - **Fix 1 (Universal Analytic — Back-Ports to ALL `k = 12..21`!):** Because `CubeSharpCore`'s `R++` `k = n` concavity fix evaluates `q(w_avg)` at small `w_avg ≈ 0.04`, the post-`CubeSharpCore` optimal metric shifts to higher `α`! Sweeping `68` strictly concave-in-`w` metrics shows **`Mix(.62, 0.45)`** (and **`Mix(.60, 0.40)`**) beats `Mix(.60, 1/3)` on **ALL `10 / 10` dimensions `k = 12..21`** (`-0.20` to `-0.24` nats on `k = 12..17`; `-0.18 / -0.15 / -0.12 / -0.01..0.10` nats on `k = 18..21`) **while expanding `k = 21` Stage-2 `FP_mgn` from `-0.0` to `-8.0` nats (`+8.0` nats Stage-2 runway!)**.
   - **Fix 2 (Cheap `r = 5` Enumeration):** Pushing `(20, 5, 10)` from `549 → ~440` (`0`-orbit `r = 5` enum) independently lowers `n · log_lam[5]` by `-4.4` nats, adding `+2.5` nats of Stage-2 safety on `k = 21` even on `Mix(.60, 1/3)`.
3. **NEW Zero-Enumeration Algebraic Breakthrough — `SpecConeV3` (`𝔽₂`-Coset Support Deduplication + Disjoint `[3, 3, 3]`-Hybrid):**
   - **5-Line Pure-Kernel Proof:** On the deduplicated odd-relation set `K ⊆ O` already constructed by [`RelationCapsCore.universal_support_dedup_riesz_le`](../LonelyRunner/Sieve/RelationCapsCore.lean#L3000-L3035), any two integer-coordinate vectors `x₁ = Hᵀ c₁, x₂ = Hᵀ c₂ ∈ K` with `c₁ ≡ c₂ (mod 2)` satisfy `x₁ - x₂ ∈ 2ℤᵃ`, hence `suppVec x₁ = suppVec x₂` (by `hternary_suppVec_scalar`), hence `x₂ = ±x₁`. Therefore **every `𝔽₂`-coset `(c mod 2)` contributes `≤ 2` vectors (`1` antipodal pair) to `K`**, immediately collapsing ALL `f2_wt = 1` non-unit buckets (`2h₀ ± hₖ`, etc.) into `c₁ = 2 j_w` (`0` extra vectors!) and capping every `f2_wt ∈ {3, 5, 7}` orbit at `2 · (# cosets)`. Combined disjointly (Branch A OR Branch B, zero even-relation double-counting) with `[3, 3, 3]` even-relation cancellation + raw `V3`:
   - Tightens **`22 / 24` tested `r = 6, 7` cells across `k = 18..21` by `-2.5%` to `-13.6%` (`-0.21` to `-1.46` cell nats)** with **ZERO enumeration**:
     - **`(19, 6, 11)`:** `20,443 → 18,622` (`-8.91%`, beats `w16-r6-mesa`'s multi-hour `19,199` run!)
     - **`(20, 6, 11)`:** `20,123 → 17,395` (`-13.56%`, crushes `w16-r6-mesa`'s `19,199` by `-9.4%` / `-0.99` cell nats!)
     - **`(19, 6, 12)`:** `22,869 → 20,208` (`-11.64%`, `-1.18` cell nats on `k = 20`'s `#4` post-`w16mesa` binder!)
     - **`(20, 6, 12)`:** `20,123 → 17,395` (`-13.56%`, `-1.46` cell nats!)
     - **`(18, 6, 11)`:** `24,489 → 22,559` (`-7.88%`, beats `w15r6`'s `3,709s` `9.1B`-leaf `24,149` enumeration!)
     - **`(17, 6, 10)`:** `26,874 → 23,241` (`-13.52%`, `-1.24` cell nats!)
     - **`(19, 7, 9)`:** `162,901 → 145,738` (`-10.54%`, beats `w15r6`'s `149,999` `#1` `r=7` floor binder!)
     - **`(20, 7, 9)`:** `133,948 → 126,188` (`-5.79%`, drops `k = 21`'s `r=7` floor by `-0.60` nats!)
     - **`(16, 6, 10)` (`k = 17` back-port):** `30,955 → 29,413 = p/4` (exact hard algebraic `d ≥ 2` floor!).

### Strict GO / NO-GO Classification Table (Campaign D Caps & Metric Screening)

| Candidate Lever | `k=18` Δ | `k=19` Δ | `k=20` Δ | `k=21` Δ | Stage-2 `FP_mgn` (`18/19/20/21`) | Back-Port `k=12..17` | Verdict |
|---|---:|---:|---:|---:|:---:|:---:|:---:|
| **`w16-k20-21-r6-mesa`** *(in-flight)* | `0.00` | `0.00` | **`-1.11`** | **`-0.74`** | `-3.9 / -3.4 / -2.6 / -0.19` *(tight!)* | — | **GO (In-Flight)** |
| **`SpecConeV3` (`𝔽₂`-dedup + `[333]`-hybrid)** | `0.00`* | `0.00`* | **`-0.11`** *(r6,11..13; r7,9)* | **`-0.18`** *(r6,11..13; r7,9)* | Needs `S3` metric on `k=21` (`-0.0 → -8.0`) | YES (`(16,6,10)→p/4`) | **STRONG GO (Zero-Enum)** |
| **Post-`CubeSharpCore` `Mix(.62, 0.45)`** *(or `Mix(.60, 0.40)`)* | **`-0.18`** | **`-0.15`** | **`-0.12`** | **`-0.01..-0.10`** | **`-9.5 / -9.1 / -9.6 / -8.0`** (**+8 nat unlock!**) | **YES (`-0.20..-0.24` ∀k=12..17!)** | **STRONG GO (Stage-2 Unlock)** |
| **Sparse `d_ker = 4` `ThmKMOut` SOS** (`(17,5,9)`) + `d_ker = 2` `thmk_deg3` (`(19,6,8)`) | **`-0.82..-2.29`** | `0.00` *(0-orb)* | `-0.1..` *(post-r6)* | `0.00` *(0-orb)* | CLOSED (`-9.5`) | — | **GO (Targeted `k=18` `(5,9)`)** |
| **2-Piece Concave-in-`w` Splines (`Spl2W`)** | `-0.12..-0.32` | `-0.15..-0.25` | `-0.14..-0.16` | `-0.09..-0.17` | `-5.9..-10.8` | YES (`~-0.2`) | **LOW-ROI** *(subsumed by simpler `Mix(.62, 0.45)`)* |
| **Rank-3 Spectral Cone (`q₃`, 2D `(λ₂, λ₃)`)** | `0.00` | `0.00` | `0.00` | `0.00` | — | `0.00` | **NO-GO (Falsified: `q₂ > 0` everywhere!)** |
| **`mOut > 0` `λ`-Reweighted Riesz in `SpecCone`** | `0.00` | `0.00` | `0.00` | `0.00` | — | `0.00` | **NO-GO (Exact proof: `λ = 1` optimal!)** |
| **Rational `q(u) = (1+au)/(1+bu)` / `RatW` / `PWLinW`** | `+1.2..+13.5` | `+2.5..+16.4` | `+3.7..+18.7` | `+5.3..+22.0` | Worse | Worse | **NO-GO (Falsified: finite `q'(0)` hurts `H_W`)** |
| **Deg-3/4 Putinar SOS on `k = 19..21` `r = 5, 6`** | — | `0.00` | `0.00` | `0.00` | — | — | **NO-GO (Binding cells are `0`-orbit pure enum!)** |

*\*`SpecConeV3` clears `(17,6,10) 26,874 → 23,241` (`-1.24` cell nats), `(18,6,11) 24,149 → 22,559` (`-0.61` cell nats), `(17,7,9) 195,497 → 177,302` (`-0.83` cell nats), `(19,7,9) 149,999 → 145,738` (`-0.27` cell nats), and `(20,7,9) 133,948 → 126,188` (`-0.60` cell nats), lowering the `r = 7` ceiling across `k = 18, 20, 21` and clearing `(6, 11..13)` across all `k = 18..21`.*

---

## 2. Exact Post-Wave-16 Ceiling Decomposition (`k = 18, 19, 20, 21`, Track `G`, `baseLcm`)

### 2.1 Calibration Against Pure-Kernel `StagedCellsW15Sharp{18..21}.lean` & Complete Floor Hierarchy

Understanding every floor is essential because in Track `G` (`k = 18..21`), ranks `r = 0..3` are eliminated by `rieszDelta` and `r = 4` is eliminated by `genum = 0`. Setting `cap = 0` for **all** `r >= 5` eliminates every rank `r = 0..n-1` (empty cell list ⇒ direct proof of `LonelyRunnerPosInt n`, `B = -∞`), which is impossible because ternary lattices do exist at `r >= 5`. The mathematically meaningful lower/reference floors are:
- **`r = 0` Relation-Free `R++` (`dc = 1`):** Pure `CubeSharpCore` bound with zero ternary relations (`+38.6` to `+51.1` nats *above* `W15Sharp`, eliminated by `rieszDelta`).
- **Cap-Free `R++` Base Floor `B(r, dc = 1)`:** The pure `R++ + FlagGeometry + H_W + Vor2D` floor at rank `r` if `det(G) = 1`; every cell `(r, a)` sits literally `(n/2) ln(d_cell)` above `B(r, a, 1)`.
- **`r >= 7` Ceiling (`cap = 0` for `r = 5, 6`):** Hard ceiling for ANY amount of `r = 5, 6` `lr-genum` / SOS effort under `SpecConeV2 + W15R6` (and updated under `SpecConeV3`).
- **`r >= 8` Ceiling (`cap = 0` for `r = 5, 6, 7`):** Hard ceiling if `r = 7` is also eliminated.

| `k` (`n`) | `baseLcm` (`D`) | Lean `W15Sharp` `B_scen` / `B_target` | Model `rppW` *(cal)* | `r=0` No-Rel Ref *(elim)* | `r=5` `dc=1` Base | `r=6` `dc=1` Base | **`r>=7` Floor (`W15` / `SpecV3`)** | **`r>=7` Gap vs `W15`** | `r>=8` Floor (`W15`) | Stage-2 `FP_mgn` (`W15` → `w16mesa`) |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`18` (`17`)** | `12,252,240` | `496.7419` / `496.7581` | `496.7240` *(`1/160`)* | `535.40` | `448.06` | `418.86` | `490.58` / **`489.75`** | `-6.15` / **`-6.98`** | `483.94` (`-12.78`) | `-3.94` (`pdd`, `r=5`) |
| **`19` (`18`)** | `232,792,560` | `572.5019` / `572.5121` | `572.4888` *(`1/160`)* | `617.73` | `525.37` | `494.62` | `568.38` / **`568.38`** | `-4.11` / **`-4.11`** | `561.80` (`-10.69`) | `-3.36` (`pdd`, `r=5`) |
| **`20` (`19`)** | `232,792,560` | `658.4070` / `658.4276` | `658.3911` *(Lean `658.3955`)* | `706.81` | `609.37` | `577.04` | `655.14` / **`654.86`** | `-3.25` / **`-3.53`** | `645.30` (`-13.09`) | `-1.88` → **`-2.58`** (`pdd`, `r=5`) |
| **`21` (`20`)** | `232,792,560` | `751.6094` / `751.6300` | `751.5955` *(Lean `751.5979`)* | `802.66` | `700.17` | `666.26` | `747.50` / **`746.91`** | `-4.09` / **`-4.69`** | `737.24` (`-14.35`) | `-0.88` → **`-0.19`** (`pdd`, `r=5`!) |

*Model calibration:* Within `0.0024–0.0044` nats of exact Lean `rppW` on `k = 20, 21` (`1/80`), and `0.013–0.018` nats below Lean `B_scen` (exact rational `B_scen` rounding cushion) on `k = 18, 19` (`1/160`).

### 2.2 Stage-2 `PddWaste` / `Dmax` Margin Audit & `dom_r = 5` Bottleneck Diagnosis

Every worst-case Stage-2 fixed-point margin across `k = 18..21` is bound by **`mode = pdd` at `j = 1`, `dom_r = 5`** (with `dmax` slack `+17.6` to `+49.3` nats above `B_target`):

| `k` (`n`) | Worst `W`-Slice | Slice `B` | Binder `(j, k, e)` | Mode (`dom_r`) | `log_lam[5]` Driver `(5, a)` | `W15Sharp` `FP_mgn` | `w16mesa` `FP_mgn` | `w16mesa + SpecV3` `FP_mgn` | `+ Mix(.62, 0.45)` `FP_mgn` |
|---:|---|---:|:---:|:---:|---|---:|---:|---:|---:|
| **`18` (`17`)** | `[3.000, 3.500]` | `495.77` | `(1, 14, 3)` | `pdd` (`r = 5`) | `(5, 9) = 1,021` (`65.645`) | `-3.94` | `-3.94` | `-3.94` | **`-9.5`** |
| **`19` (`18`)** | `[3.000, 3.500]` | `571.70` | `(1, 15, 3)` | `pdd` (`r = 5`) | `(5, 10) = 829` (`71.226`) | `-3.36` | `-3.36` | `-3.36` | **`-9.1`** |
| **`20` (`19`)** | `[1.0875, 1.100]` | `657.76` | `(1, 15, 4)` | `pdd` (`r = 5`) | `(5, 10) = 699 → 574` (`76.877`) | `-1.88` | **`-2.58`** *(safer!)* | `-2.52` | **`-9.6`** |
| **`21` (`20`)** | `[2.600, 2.700]` | `750.85` | `(1, 16, 4)` | `pdd` (`r = 5`) | `(5, 10) = 549` (`83.175 > r6: 83.072!`) | `-0.88` | **`-0.19`** *(near wall!)* | **`-0.00`** *(WALL!)* | **`-8.0`** *(+8.0 unlock!)* |

**Why `k = 20` got safer (`-1.88 → -2.58`) while `k = 21` hit a wall (`-0.88 → -0.19 → -0.00`):** On `k = 20`, `w16-k20-21-r6-mesa` lowered `(19, 5, 10)` from `699 → 574`, cutting `n · log_lam[5]` by `-3.74` nats. On `k = 21`, `(20, 5, 10) = 549` was unchanged while `r = 6` lowered `B_target` by `-0.74..-0.92` nats, shrinking `le_sh = (2 B_target - lp_sh)/k` almost 1-for-1. Switching to `Mix(.62, 0.45)` (or lowering `(20, 5, 10)` to `≤ 440`) eliminates this wall completely.

### 2.3 Top-10 Binding `(r, a)` Cells per `k` (`W15Sharp{18..21}` & `w16-k20-21-r6-mesa` Preview)

#### `k = 18` (`n = 17`, `W15Sharp18` Peak = `496.7240`, `r >= 7` Floor = `490.5763` [`SpecV3`: `489.746`])

| # | `(r, a)` | Peak `B` | Δ vs `#1` | Height Above `r>=7` | Cap (`d_cell`) | Source | Peak `W`-Slice |
|---:|:---:|---:|---:|---:|---:|:---:|---|
| 1 | **`(5, 9)`** | **`496.7240`** | `+0.000` | `+6.148` | `1,021` | `w15r6` | `[1.4563, 1.4625]` |
| 2 | `(5, 8)` | `495.9058` | `-0.818` | `+5.329` | `669` | `w15r6` | `[1.4563, 1.4625]` |
| 3 | `(5, 7)` | `495.6638` | `-1.060` | `+5.087` | `272` | `w15r6` | `[1.4187, 1.4250]` |
| 4 | `(6, 10)` | `495.5716` | `-1.152` | `+4.995` | `26,874` *(SpecV3: `23,241` → `494.34`)* | `scConeV2` | `[1.4875, 1.4937]` |
| 5 | `(6, 8)` | `495.4138` | `-1.310` | `+4.837` | `8,199` | `w15r6` | `[1.5000, 1.5063]` |
| 6 | `(5, 10)` | `495.1810` | `-1.543` | `+4.605` | `1,149` | `w15r6` | `[1.4563, 1.4625]` |
| 7 | `(6, 9)` | `494.5778` | `-2.146` | `+4.001` | `17,499` | `w15r6` | `[1.4875, 1.4937]` |
| 8 | `(5, 11)` | `494.0964` | `-2.628` | `+3.520` | `1,349` | `w15r6` | `[1.4563, 1.4625]` |
| 9 | `(6, 11)` | `493.1237` | `-3.600` | `+2.547` | `26,874` *(SpecV3: `24,154` → `492.22`)* | `scConeV2` | `[1.4875, 1.4937]` |
| 10 | `(5, 12)` | `492.0234` | `-4.701` | `+1.447` | `1,406` | `w15r6` | `[1.4563, 1.4625]` |

#### `k = 19` (`n = 18`, `W15Sharp19` Peak = `572.4888`, `r >= 7` Floor = `568.3812`)

| # | `(r, a)` | Peak `B` | Δ vs `#1` | Height Above `r>=7` | Cap (`d_cell`) | Source | Peak `W`-Slice |
|---:|:---:|---:|---:|---:|---:|:---:|---|
| 1 | **`(5, 10)`** | **`572.4888`** | `+0.000` | `+4.108` | `829` | `w15r6` | `[1.4125, 1.4187]` |
| 2 | **`(6, 11)`** | `572.4795` | `-0.009` | `+4.098` | `24,149` *(SpecV3: `22,559` → `571.87`)* | `w15r6` | `[1.4375, 1.4438]` |
| 3 | **`(6, 10)`** | `572.4578` | `-0.031` | `+4.077` | `18,249` | `w15r6` | `[1.4563, 1.4625]` |
| 4 | **`(6, 9)`** | `572.4180` | `-0.071` | `+4.037` | `13,399` | `w15r6` | `[1.4812, 1.4875]` |
| 5 | **`(6, 8)`** | `572.4006` | `-0.088` | `+4.019` | `5,699` | `w15r6` | `[1.4812, 1.4875]` |
| 6 | `(5, 8)` | `571.8339` | `-0.655` | `+3.453` | `418` | `w15r6` | `[1.4312, 1.4375]` |
| 7 | `(5, 11)` | `571.6648` | `-0.824` | `+3.284` | `999` | `w15r6` | `[1.4312, 1.4375]` |
| 8 | `(5, 9)` | `571.5604` | `-0.928` | `+3.179` | `559` | `w15r6` | `[1.4125, 1.4187]` |
| 9 | `(6, 12)` | `570.1694` | `-2.319` | `+1.788` | `24,489` *(SpecV3: `22,559` → `569.43`)* | `scConeV2` | `[1.4563, 1.4625]` |
| 10 | `(6, 7)` | `569.6730` | `-2.816` | `+1.292` | `4,209` | `w15r6` | `[1.4812, 1.4875]` |

*Note:* Five cells (`(5,10)`, `(6,11)`, `(6,10)`, `(6,9)`, `(6,8)`) sit within `0.088` nats of each other! All 5 must drop simultaneously for `k = 19` to move.

#### `k = 20` (`n = 19`, `W15Sharp20` = `658.3911` → `w16-r6-mesa` Preview = **`657.2775` [`-1.1136` nats]**, `r >= 7` Floor = `655.1367` [`SpecV3`: `654.863`])

| # | `W15Sharp20` `(r, a)` (`B` / `vs r>=7` / `cap`) | **`w16-k20-21-r6-mesa` Preview `(r, a)`** | **Preview `B`** | **Δ vs `#1`** | **Above `r>=7`** | **Preview Cap [Src]** | **`+ SpecConeV3` Effect** |
|---:|---|:---:|---:|---:|---:|---:|:---|
| 1 | `(6, 10)` `658.3911` (`+3.254`, `16,499`) | **`(6, 11)`** | **`657.2775`** | `+0.000` | `+2.141` | `19,199` [`w16mesa`] | **`18,622` → `656.99` (`-0.29`)!** |
| 2 | `(6, 9)` `658.0426` (`+2.906`, `11,799`) | **`(6, 10)`** | `657.1635` | `-0.114` | `+2.027` | `14,499` [`w16mesa`] | New `#1` (`657.16`, `-1.23` cum) |
| 3 | `(6, 11)` `657.8739` (`+2.737`, `20,443`) | `(6, 9)` | `656.7509` | `-0.527` | `+1.614` | `10,299` [`w16mesa`] | `656.75` |
| 4 | `(5, 10)` `657.6682` (`+2.531`, `699`) | **`(6, 12)`** | `656.4715` | `-0.806` | `+1.335` | `22,869` [`scConeV2`] | **`20,208` → `655.30` (`-1.17`)!** |
| 5 | `(6, 8)` `657.3640` (`+2.227`, `4,699`) | `(6, 8)` | `656.0593` | `-1.218` | `+0.923` | `4,096` [`w16mesa`] | `d_ker=2` `thmk_deg3` ready! |
| 6 | `(5, 9)` `657.1675` (`+2.031`, `499`) | `(5, 9)` | `655.7978` | `-1.480` | `+0.661` | `432` [`w16mesa`] | `655.80` |
| 7 | `(6, 12)` `656.4715` (`+1.335`, `22,869`) | `(5, 10)` | `655.7965` | `-1.481` | `+0.660` | `574` [`w16mesa`] | `655.80` |
| 8 | `(5, 8)` `655.7122` (`+0.575`, `312`) | `(5, 8)` | `655.7122` | `-1.565` | `+0.575` | `312` [`w15r6`] | `655.71` |
| 9 | `(5, 11)` `655.6434` (`+0.507`, `739`) | `(5, 11)` | `655.6434` | `-1.634` | `+0.507` | `739` [`w15r6`] | `655.64` |
| 10 | `(6, 13)` `655.6188` (`+0.482`, `27,027`) | `(6, 13)` | `655.6188` | `-1.659` | `+0.482` | `27,027` [`scConeV2`] | **`23,691` → `654.37` (`-1.25`)!** |

#### `k = 21` (`n = 20`, `W15Sharp21` = `751.5955` → `w16-r6-mesa` Preview = **`750.8583` [`-0.7371` nats]**, `r >= 7` Floor = `747.5042` [`SpecV3`: `746.907`])

| # | `W15Sharp21` `(r, a)` (`B` / `vs r>=7` / `cap`) | **`w16-k20-21-r6-mesa` Preview `(r, a)`** | **Preview `B`** | **Δ vs `#1`** | **Above `r>=7`** | **Preview Cap [Src]** | **`+ SpecConeV3` Effect** |
|---:|---|:---:|---:|---:|---:|---:|:---|
| 1 | `(6, 10)` `751.5955` (`+4.091`, `15,899`) | **`(6, 11)`** | **`750.8583`** | `+0.000` | `+3.354` | `19,199` [`w16mesa`] | **`17,395` → `749.87` (`-0.99`)!** |
| 2 | `(6, 9)` `751.5529` (`+4.049`, `11,799`) | **`(6, 10)`** | `750.6737` | `-0.185` | `+3.169` | `14,499` [`w16mesa`] | New `#1` (`750.67`, `-0.92` cum) |
| 3 | `(6, 11)` `751.3284` (`+3.824`, `20,123`) | `(6, 9)` | `750.1933` | `-0.665` | `+2.689` | `10,299` [`w16mesa`] | `750.19` |
| 4 | `(6, 8)` `750.8065` (`+3.302`, `4,699`) | `(6, 8)` | `749.1935` | `-1.665` | `+1.689` | `3,999` [`w16mesa`] | `749.19` |
| 5 | `(6, 12)` `748.8204` (`+1.316`, `20,123`) | **`(6, 12)`** | `748.8204` | `-2.038` | `+1.316` | `20,123` [`scConeV2`] | **`17,395` → `747.36` (`-1.46`)!** |
| 6 | `(5, 10)` `748.7155` (`+1.211`, `549`) | `(5, 10)` | `748.7155` | `-2.143` | `+1.211` | `549` [`w15r6`] | Stage-2 `log_lam[5]` driver! |
| 7 | `(5, 11)` `748.5094` (`+1.005`, `699`) | `(5, 11)` | `748.5094` | `-2.349` | `+1.005` | `699` [`w15r6`] | `748.51` |
| 8 | `(7, 9)` `747.5042` (`+0.000`, `133,948`) | **`(7, 9)`** | `747.5042` | `-3.354` | `+0.000` | `133,948` [`scConeV2`] | **`126,188` → `746.91` (`-0.60`)!** |
| 9 | `(6, 13)` `747.3133` (`-0.191`, `22,113`) | `(6, 13)` | `747.3133` | `-3.545` | `-0.191` | `22,113` [`scConeV2`] | **`19,768` → `746.19` (`-1.12`)!** |
| 10 | `(6, 14)` `747.2279` (`-0.276`, `27,998`) | `(6, 14)` | `747.2279` | `-3.630` | `-0.276` | `27,998` [`scConeV2`] | `747.23` |

---

## 3. Prototype & Falsification Results (Task 2)

### 3.1 `SpecConeV3`: Rank-3 Falsification, `mOut > 0` Optimality, & Exact `𝔽₂`-Coset Dedup + `[3, 3, 3]`-Hybrid

1. **Rank-3 Spectral Cone (`q₃`) → FALSIFIED (`+0.00%` across `21 / 21` cells):**
   Evaluating the triple-degenerate spectrum (`λ₁ = λ₂ = λ₃ = w / Σ`, where `q₁ = q₂ = 0`) on every binding `r = 6, 7` profile gives:
   - `[3, 7, 7, 7, 7, 7]` (`{7,7,7}`): `det(3-deg) = 0.1715 < D₀ = 0.380..0.398` (**INFEASIBLE**); `{3,7,7}`: `0.2797 < 0.398` (**INFEASIBLE**).
   - `[7, 7, 7, 7, 7, 7, 7]` (`{7,7,7}`): `det(3-deg) = 0.1875 < D₀ = 0.292..0.307` (**INFEASIBLE**).
   - `[3, 5, 7, 7, 7, 7, 7]` (`{7,7,7}`): `det(3-deg) = 0.1875 < D₀ = 0.514` (**INFEASIBLE**).
   Thus `q₂ > 0` ALREADY holds on every `λ₂`-slice; Rank-3 never triggers.
2. **`mOut > 0` (`a < n`) Coupling Inside `SpecCone` → FALSIFIED (`+0.00%`, Exact Proof):**
   For degree-1 (ternary) test functions `A(x) = 1 + α x ≥ 0`, `B(x) = 1 + β x ≥ 0` (`|α|, |β| ≤ 1`) on `x = cos(2π v_j t)`, the worst-case ratio on `x ∈ [1 - ε_n, 1]` is `(1 + β(1 - ε_n)) / (1 + α(1 - ε_n))`, uniquely maximized at `β = +1, α = -1` (`C_out = (2 - ε_n)/ε_n`). Numeric sweep of `λ ∈ [0.05, 1.00]` in `1 - λ cos_j` for `j ∈ S` across `n = 17..20, a = 8..11` confirmed `λ* = 1.000` (`0.00%` gain) everywhere: `rieszDelta(n)` is already the exact `mOut = n - a` degree-1 optimum.
3. **NEW `SpecConeV3` (`𝔽₂`-Coset Support Deduplication + Disjoint `[3, 3, 3]`-Hybrid) → STRONG GO:**
   Using **disjoint** Branch A (`universal_support_dedup_riesz_le` `𝔽₂`-coset dedup: every `c mod 2` has `≤ 2` vectors in `K`, collapsing all `f2_wt = 1` non-unit buckets into `c₁ = 2 j_w`) OR Branch B (`[3, 3, 3]` even-relation cancellation `(5 δ + 14)/8` + raw `V3`, zero even-relation double-counting):

| Cell `(n, r, a)` | `SpecConeV2` (`W15`) | **`SpecConeV3` (Disjoint)** | `p/4` Floor | Δ vs `V2` | Cell Δ nats | Strategic Impact |
|:---|---:|---:|---:|---:|---:|:---|
| `(17, 6, 10)` | `26,874` | **`23,241`** | `21,009` | **`-13.52%`** | `-1.235` | Clears `#4` binder on `k = 18` |
| `(17, 6, 11)` | `26,874` | **`24,154`** | `21,009` | **`-10.12%`** | `-0.907` | Clears `#9` binder on `k = 18` |
| **`(17, 7, 9)`** | `195,497` | **`177,302`** | `113,448` | **`-9.31%`** | **`-0.830`** | **Drops `k = 18` `r=7` floor `-0.83` nats!** |
| `(17, 7, 10)` | `301,274` | **`269,418`** | `264,711` | **`-10.57%`** | `-0.950` | Within `1.8%` of `p/4` wall |
| `(17, 7, 11)` | `339,857` | **`324,349`** | `323,535` | `-4.56%` | `-0.397` | Within `0.25%` of `p/4` wall |
| `(18, 6, 10)` | `21,533` | **`18,922`** | `15,007` | **`-12.13%`** | `-1.163` | Near `w15r6` `18,249` with 0 enum |
| **`(18, 6, 11)`** | `24,489` | **`22,559`** | `15,007` | **`-7.88%`** | **`-0.739`** | **Beats `w15r6` `24,149` (`3,709s` enum)!** |
| `(18, 6, 12)` | `24,489` | **`22,559`** | `15,007` | `-7.88%` | `-0.739` | Clears `(6,12)` on `k = 19` |
| `(18, 7, 10)` | `274,480` | **`264,229`** | `205,886` | `-3.73%` | `-0.343` | Tightens `k = 19` `r=7` |
| **`(19, 6, 11)`** | `20,443` | **`18,622`** | `12,606` | **`-8.91%`** | **`-0.886`** | **Beats `w16mesa` `19,199` (`#1` binder)!** |
| **`(19, 6, 12)`** | `22,869` | **`20,208`** | `12,606` | **`-11.64%`** | **`-1.175`** | **Clears `#4` post-`w16mesa` binder!** |
| `(19, 6, 13)` | `27,027` | **`23,691`** | `12,606` | `-12.34%` | `-1.252` | Clears `#10` binder on `k = 20` |
| **`(19, 7, 9)`** | `162,901` | **`145,738`** | `81,034` | **`-10.54%`** | **`-1.058`** | **Beats `w15r6` `149,999` `r=7` floor!** |
| **`(20, 6, 11)`** | `20,123` | **`17,395`** | `12,606` | **`-13.56%`** | **`-1.457`** | **Crushes `w16mesa` `19,199` by `-0.99` nats!** |
| **`(20, 6, 12)`** | `20,123` | **`17,395`** | `12,606` | **`-13.56%`** | **`-1.457`** | **Clears `#5` post-`w16mesa` binder!** |
| `(20, 6, 13)` | `22,113` | **`19,768`** | `12,606` | `-10.60%` | `-1.121` | Clears `(6,13)` on `k = 21` |
| **`(20, 7, 9)`** | `133,948` | **`126,188`** | `68,907` | **`-5.79%`** | **`-0.597`** | **Drops `k = 21` `r=7` floor `-0.60` nats!** |
| `(16, 6, 10)` *(k=17)* | `30,955` | **`29,413`** | `29,413` | `-4.98%` | `-0.409` | **Hits exact `p/4` algebraic wall!** |

### 3.2 Deg-3 / Deg-4 Putinar SOS (`tools/genum/src/thmk_deg3.rs` / `thmk_deg2.rs`) Audit

Inspection of [`tools/genum/src/thmk_deg3.rs`](../tools/genum/src/thmk_deg3.rs#L1836) and [`tools/genum/src/thmk_deg2.rs`](../tools/genum/src/thmk_deg2.rs#L2298) reveals that `thmk_deg3.rs` is restricted to `d_ker = a - r <= 2` (`|B| <= 260`), `thmk_deg2.rs` to `d_ker <= 3` (`|B_0| <= 480`), and neither populates `sos_a2` (both solve degree-1 Putinar strips with padded monomial bases). Auditing all 20 binding `r = 5, 6` cells across `k = 18..21`:

| Cell `(n, r, a)` | Cap | `d_ker` | `mOut` | `tVal - mOut` | Solver Ready? | Actual Regime & Actionable Finding |
|:---|---:|---:|---:|---:|:---:|:---|
| **`(17, 5, 9)`** (`k=18` `#1`) | `1,021` | **`4`** | `8` | `24.16` | **BLOCKED (`d_ker > 3`)** | **`4` orbits in `[900..1021]`**: blocked ONLY by `d_ker <= 3` cap, NOT Putinar degree! `tVal - mOut = 24.16 > (17,5,8)`'s `23.16` (where `mainObj = -1.85`), so sparse `d_ker = 4` `ThmKMOut` SOS unlocks **`-0.82` immediate nats** on `k = 18`. |
| `(17, 5, 8)` (`k=18` `#2`) | `669` | `3` | `9` | `23.16` | `thmk_deg2` OK | `17/17` in `[670..960]` already refuted (`mainObj = -1.85`); ready to push `669 → ~520`. |
| `(17, 5, 7)` (`k=18` `#3`) | `272` | `2` | `10` | `22.16` | `thmk_deg3` OK | `112/112` `≥ 273` refuted; only cell where true Deg-2 `A_2` / Deg-3 Putinar cross-strips could matter (`g = 272`). |
| **`(18, 5, 10)`** (`k=19` `#1`) | `829` | `5` | `8` | `27.91` | BLOCKED (`d_ker=5`) | **`0` orbits** (pure enum, ~25s on W15 accel!) — **no SOS needed** to push `829 → ~660`. |
| **`(19, 5, 10)`** (`k=20`) | `574` | `5` | `9` | `30.86` | BLOCKED (`d_ker=5`) | Already dropped `699 → 574` by `w16mesa` (`655.80`, `-1.48` below peak). |
| **`(20, 5, 10..11)`** (`k=21`) | `549 / 699` | `5 / 6` | `10 / 9` | `34.0 / 35.0` | BLOCKED | **`0` orbits** (pure enum) — pushing `(20,5,10) 549 → 440` needs zero SOS and buys `+2.5` nats Stage-2 safety. |
| **`(19, 6, 8)`** (`k=20` `#5`) | `4,096` | **`2`** | `11` | **`28.86`** | **`thmk_deg3` READY!** | **Only `r = 6` cell hitting an orbit (`g = 4,096`)**; `d_ker = 2` with huge `tVal - mOut = 28.86`, so existing `thmk_deg3.rs` cracks it directly! |
| `(18..20, 6, 9..11)` (`k=19..21`) | `10.3k..24.1k` | `3..5` | `7..10` | `26.9..35.0` | — | **100% `0`-orbit pure-enumeration regime** (CPU tree-search bound; `14.8B` leaves / `38m` for `(19,6,10)=14,499`). Deg-3/4 SOS adds **`0.00` nats** here. |

### 3.3 Post-`CubeSharpCore` Re-Optimization of `q(u)` (`68` Metrics Tested, Strict Concavity + Stage-2 Closure)

Sweeping `68` metrics jointly with full `CubeSharpCore` (`exact H_W`, sharp `k = n` `R++`, `M = 2048, Q = 1024`, `W`-coupled `PddWaste`) and `W15Sharp` caps (`fine_step = 40` screening + `fine_step = 80 / 160` verification):

| Metric Family & Candidate | `max d²q/dw²` | `k = 18` (`Δ / FP`) | `k = 19` (`Δ / FP`) | `k = 20` (`Δ / FP`) | `k = 21` (`Δ / FP`) | `k = 12..17` Back-Port Δ | Verdict |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **`Mix(.60, 1/3)` [W15 BASE]** | `-0.27` | `+0.00 / -4.06` | `+0.00 / -3.49` | `+0.00 / -2.92` | `+0.00 / -0.98` | `0.00` | Base *(tight `k=21` S2!)* |
| **`Mix(.62, 0.45)` [WINNER]** | `-0.29` | **`-0.18 / -9.57`** | **`-0.14 / -9.60`** | **`-0.12 / -9.06`** | **`-0.10 / -8.92`** | **`-0.20..-0.23` (`6/6`!)** | **STRONG GO (`+8` nat S2!)** |
| **`Mix(.60, 0.40)` (`α = 2/5`)** | `-0.31` | **`-0.19 / -6.04`** | **`-0.14 / -5.65`** | **`-0.11 / -4.65`** | **`-0.08 / -4.31`** | **`-0.21..-0.24` (`6/6`!)** | **GO (`+3.3` nat S2)** |
| `Mix(.60, 0.45)` | `-0.34` | `-0.25 / -7.44` | `-0.18 / -7.51` | `+0.00 / -6.79` | `+0.29 / -6.03` | — | Per-`k` only (`k=18,19`) |
| `Mix(.58, 1/3)` | `-0.31` | `-0.12 / -1.66` | `-0.09 / -0.73` | `-0.06 / -0.30` | `-0.04 / +2.49` | — | **FP-WALL (`k=21`)** |
| `Mix(.60, 0.25)` | `-0.21` | `+0.59 / -1.67` | `+0.61 / -0.57` | `+0.56 / +2.37` | `+0.54 / +2.97` | — | **FP-WALL & Worse** |
| `Mix(.60, 0.50)` (`WSqrt` `c₀=.6`) | `-0.36` | `-0.23 / -8.80` | `+0.16 / -9.42` | `+0.43 / -9.11` | `+0.77 / -8.64` | — | Worse `k ≥ 19` |
| `Spl2W(.60, .15, .60, p=.25)` | `0.00` | `-0.32 / -8.61` | `-0.25 / -8.88` | `-0.16 / -8.14` | `+0.16 / -7.74` | — | Max spline (`≤0.32` nats) |
| `Spl2W(.62, .20, .65, p=.25)` | `0.00` | `-0.23 / -10.48` | `-0.18 / -10.78` | `-0.16 / -10.22` | `-0.09 / -10.22` | — | `<0.1` over `Mix(.62,.45)` |
| `Spl2W(.60, .10, .55, p=.20)` | `0.00` | `-0.12 / -8.45` | `-0.15 / -7.11` | `-0.16 / -5.89` | `-0.17 / -6.87` | — | Best universal `k=21` (`-0.17`) |
| `RatUG(.60, g=.50, b=1.0)` | `-0.25` | `-0.12 / -2.52` | `-0.05 / -1.78` | `+0.03 / -1.53` | `+0.14 / -0.62` | — | NO-GO |
| `RatU(.60, b=2..20)` | `-0.07..-0.40` | `+1.22..+3.39` | `+3.10..+4.52` | `+4.67..+6.05` | `+6.47..+7.90` | — | **NO-GO (Falsified)** |
| `RatW(.60, b=5..40)` | `-0.14..-0.70` | `+6.22..+12.34` | `+7.45..+15.29` | `+8.25..+17.68` | `+9.41..+20.17` | — | **NO-GO (Falsified)** |
| `PWLinW(.60, .08..15)` | `0.00` | `+7.25..+9.28` | `+8.86..+10.81` | `+9.97..+11.66` | `+11.68..+13.40` | — | **NO-GO (Falsified)** |

**Key Insight:** Single-variable `q(u)` re-optimization caps out at **`-0.10` to `-0.32` nats** (`Mix(.62, 0.45)` is the sweet spot: universal across all `k = 12..21`, simple fractional power `u^{9/20}` or rational `u^{2/5}` via `Mix(.60, 0.40)`, AND unlocks **`+8.0` nats of Stage-2 `PddWaste` margin** needed for Campaign D's `5.0+` nat push).

---

## 4. Campaign D Ranked Nat-Budget Waterfall (`scripts/audit_d1_post_w16.py --section waterfall`)

All stages evaluated strictly on Track `G` (`baseLcm`, analytic `log B` ONLY, `1/80` + `1/160` peak slices matching `W15Sharp{18..21}`, `M = 2048, Q = 1024`, full Stage-2 `W`-coupled `PddWaste`/`Dmax` verified across EVERY `W`-slice):

| Waterfall Stage | `k = 18` (`step / cum`, `FP`) | `k = 19` (`step / cum`, `FP`) | `k = 20` (`step / cum`, `FP`) | `k = 21` (`step / cum`, `FP`) | Stage-2 |
|---|---:|---:|---:|---:|:---:|
| **S0.** Wave-16 Baseline (`W15Sharp18..21`, `Mix(.60,1/3)`) | `496.72` (`+0.00 / +0.00`, `-3.9`) | `572.49` (`+0.00 / +0.00`, `-3.4`) | `658.39` (`+0.00 / +0.00`, `-1.9`) | `751.60` (`+0.00 / +0.00`, `-0.9`) | **CLOSED** |
| **S1.** `+ w16-k20-21-r6-mesa` *(in-flight `r=5,6` caps)* | `496.72` (`+0.00 / +0.00`, `-3.9`) | `572.49` (`+0.00 / +0.00`, `-3.4`) | **`657.28` (`-1.11 / -1.11`, `-2.6`)** | **`750.86` (`-0.74 / -0.74`, `-0.2`)** | **CLOSED** *(tight!)* |
| **S2.** `+ SpecConeV3` *(zero-enum `𝔽₂`-dedup + `[333]`-hybrid)* | `496.72` (`+0.00 / +0.00`, `-3.9`) | `572.49` (`+0.00 / +0.00`, `-3.4`) | **`657.16` (`-0.11 / -1.23`, `-2.5`)** | **`750.67` (`-0.18 / -0.92`, `-0.0`)** | **WALL on `k=21`!** |
| **S3.** **`+ Universal Metric Mix(.62, 0.45)`** *(+8 nat S2 unlock!)* | **`496.55` (`-0.18 / -0.18`, `-9.5`)** | **`572.34` (`-0.15 / -0.15`, `-9.1`)** | **`657.04` (`-0.12 / -1.35`, `-9.6`)** | **`750.67` (`-0.01 / -0.93`, `-8.0`)** | **CLOSED (`-8.0..-9.6`)** |
| **S4.** `+ Realistic Deep r = 5, 6 Genum & d_ker = 4 SOS` | **`494.26` (`-2.29 / -2.47`, `-9.5`)** | **`570.90` (`-1.44 / -1.59`, `-9.6`)** | **`656.12` (`-0.92 / -2.27`, `-9.6`)** | **`749.54` (`-1.12 / -2.05`, `-8.9`)** | **CLOSED (`-8.9..-9.6`)** |
| **S5.** *HARD CEILING:* `cap = 0` on ALL `r = 5, 6` (`r >= 7` `SpecV3`) | `489.63` (`-4.63 / -7.10`, `-11.4`) | `568.29` (`-2.61 / -4.20`, `-12.8`) | `654.79` (`-1.33 / -3.60`, `-13.2`) | `746.98` (`-2.57 / -4.62`, `-12.3`) | **CLOSED** |

### Exact Mandatory Universal Analytic Floor Gap (Target: `>= 5.00` Additional Nats Post-Wave-16)

| Dimension | Immediate Verified (`S3`: `w16mesa` + `SpecV3` + `Mix(.62,.45)`) | Realistic Caps + Metric (`S4`) | Hard `r >= 7` Ceiling (`S5`) | **Required from `R++` / `FlagGeometry` / `StagedClosure` (`5.00 - S4`)** | **Irreducible Floor Gap (`max(0, 5.00 - S5)`)** |
|---|---:|---:|---:|---:|---:|
| **`k = 18` (`n = 17`)** | `0.18` nats | `2.47` nats | `7.10` nats | **`2.53` nats** | `0.00` nats |
| **`k = 19` (`n = 18`)** | `0.15` nats | `1.59` nats | `4.20` nats | **`3.41` nats** | **`0.80` nats** |
| **`k = 20` (`n = 19`)** | `1.35` nats | `2.27` nats | `3.60` nats | **`2.73` nats** | **`1.40` nats** |
| **`k = 21` (`n = 20`)** | `0.93` nats | `2.05` nats | `4.62` nats | **`2.95` nats** | **`0.38` nats** |

### Strategic Recommendations for Campaign D Execution
1. **Priority 0 (Deep Math — `d1-rpp-geom-research`):** Must deliver **`>= 3.0–3.5` universal analytic nats** by lowering the `R++` / `FlagGeometry` / `StagedClosure` floor (which automatically multiplies across all `k = 12..21` and lifts the `r >= 7` wall simultaneously).
2. **Priority 1 (Zero-Enumeration Pure-Kernel Formalization):**
   - Formalize **`SpecConeV3`** (`RelationCapsSpecConeV3.lean`: ~5-line `𝔽₂`-coset support-dedup lemma on top of `universal_support_dedup_riesz_le` + disjoint `[3, 3, 3]`-hybrid) — immediately clears `(6, 11..13)` and lowers `r = 7` `(7, 9..11)` across `k = 17..21` with zero enumeration.
   - Upgrade universal metric from `Mix(.60, 1/3)` → **`Mix(.62, 0.45)`** (or **`Mix(.60, 0.40)`**, cleaner `u^{2/5}` rational root) — shaves `-0.10..-0.24` nats across ALL `k = 12..21` **and** buys `+8.0` nats of Stage-2 `PddWaste` runway on `k = 21` so Campaign D's `5.0+` nat push never hits a Stage-2 wall.
3. **Priority 2 (Targeted `lr-genum` / SOS):**
   - `k = 18`: Implement sparse `d_ker = 4` `ThmKMOut` SOS to crack `(17, 5, 9)`'s `4` orbits in `[900..1021]` (`-0.82` immediate nats, unlocking `(17, 5, 8)` & `(17, 5, 10)` for `~2.3` nats total).
   - `k = 21`: Cheap `0`-orbit `r = 5` push on `(20, 5, 10)` (`549 → 440`) as an independent `+2.5`-nat Stage-2 safety buffer.

---

## 5. Verification & Repository Hygiene Log

- **`python3 -m py_compile scripts/audit_d1_post_w16.py`:** **PASS** (`0` errors).
- **`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 scripts/audit_d1_post_w16.py --section waterfall`:** **PASS** (`116.09s`, exact Stage-2-verified waterfall matching all tables above).
- **Hygiene:** Strictly owned files only (`scripts/audit_d1_post_w16.py`, `ideas/AUDIT_d1_post_w16_5nats.md`); `0` Lean, Rust, `tools/**`, or `fleet.db` files touched; `0` personal Windows usernames anywhere; `git push` not run.
