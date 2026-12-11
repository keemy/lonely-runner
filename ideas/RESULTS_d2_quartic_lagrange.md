# Campaign D Wave D2 Results: Pure-Kernel `QuarticSharpCore.lean` (`Mix(.50, 1/4)` + Stage-2 `Lagrange-(C, E')` + Subset-GCD `Dmax` + `W`-Coupled `th2`)

**Agent:** `d2-quartic-lagrange-lean`  
**Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`module` + `public import` + `@[expose] public section`)  
**Strictly Owned New Files:**
- `LonelyRunner/Sieve/QuarticSharpCore.lean` (4,369 lines, 159 public declarations)
- `ideas/RESULTS_d2_quartic_lagrange.md`

**Hygiene & Audit Summary:**
- `lake build LonelyRunner.Sieve.QuarticSharpCore`: **PASS** (`18384` jobs, `34s`, **`0` errors**, **`0` warnings**).
- `0` `sorry`, `0` `native_decide`, `0` `admit`, `0` custom `axiom`s.
- `#print axioms` on all **59 audited flagship theorems**: strictly `[propext, Classical.choice, Quot.sound]`.
- Zero edits to any existing Lean/Rust/`fleet.db` file.

---

## 1. Module Architecture & Exported Theorem Signatures (`LonelyRunner.QuarticSharpCore`)

### §1  `Mix(.50, 1/4)` Quartic Speed-Weight Metric (`q(u) = 1 + u^{1/4}`)
Reparametrizes $t := u^{1/4} \in (0, 1]$, $u = t^4$, $q(t) = 1 + t$ (linear!), $w(t) = t^8 / (1 + t)$, with $Q_{\max} = 2$ and $w_{\max} = 1/2$ (preserving `RelationRankTierB`'s exact $w = 1/2$ threshold):

- **Core Definitions:** `qdrtPos`, `speedWeightQuarticT`, `speedWeightQuarticTQ`, `speedWeightQuartic`, `rppWQuartic`, `rppWQuarticT`, `rppWQuarticTQ`, `totalWQuartic`, `classWeightShareQuartic`, `rppWQuarticTDeriv`, `rppWQuarticTDeriv2`, `qOfWQuarticSlope`.
- **Exact Derivatives & `positivity` Strict Concavity of $q(w)$:**
  - `hasDerivAt_rppWQuarticT`: `HasDerivAt rppWQuarticT (t ^ 7 * (8 + 7 * t) / (1 + t) ^ 2) t` for `0 ≤ t`.
  - `hasDerivAt_rppWQuarticTDeriv`: `HasDerivAt rppWQuarticTDeriv (t ^ 6 * (56 + 96 * t + 42 * t ^ 2) / (1 + t) ^ 3) t` for `0 ≤ t`.  
    *(Kernel-verified correction: the exact linear coefficient of $w''(t)$ is $56 + 56 - 16 = 96$, not $98$; $w''(1) = (56 + 96 + 42)/8 = 97/4$.)*
  - `rppWQuarticTDeriv_pos`, `rppWQuarticTDeriv2_pos`: proved directly by `positivity`.
  - `rppWQuarticT_strictMonoOn`, `rppWQuarticTDeriv_strictMonoOn`, `qOfWQuarticSlope_strictAntiOn`: strict monotonicity of $w$ and $w'$, hence strict concavity ($dq/dw = (w')^{-1}$ strictly decreasing).
  - `rppWQuarticT_ge_tangent`, `speedWeightQuarticT_le_tangent`: exact tangent concavity dominance derived directly from $w''(t) > 0$.
  - `exists_rppWQuarticT_eq`: IVT existence on $[0, 1/2]$.
  - `sum_speedWeightQuartic_le_card_mul_of_avg`: Jensen concavity bound on $\sum_{i \in F} q(u_i)$.
  - `jensenAlphaQuarticQ`, `jensenBetaQuarticQ`, `sq_ge_jensen_tangent_quartic`: global convexity of $u^2 = t^8$ in $w(t) = t^8/(1+t)$ for all $t_0, u \ge 0$.
- **Exact Sharp $M_n$ Bound:**
  - `sharpMQuarticQ (n : ℕ) : ℚ`: exact $2^{-n}$ for $n \le 15$ and $8^8 (n - 8)^{n - 8} / n^n$ for $n \ge 16$.
  - `speedSq_div_speedWeightQuartic_pow_le_small` (`n ≤ 15`), `speedSq_div_speedWeightQuartic_pow_le_large` (`n ≥ 9`, 2-term weighted AM-GM), and unified `speedSq_div_speedWeightQuartic_pow_le (n : ℕ) : u ^ 2 / (speedWeightQuartic u) ^ n ≤ (sharpMQuarticQ n : ℝ)`.
- **Binary-Search Rational Ceiling & `W`-Coupled $q$-Product Caps:**
  - `findTCeilWQuarticAux`, `findTCeilWQuartic`, `findTCeilWQuartic_spec`, `qQuarticOfWUpQ`, `speedWeightQuarticT_le_qQuarticOfWUpQ`.
  - `qProdNoK0CapWQuartic`, `qProdCapWQuartic`, `qProdCapWQuartic_le_pow_two`.
  - `prod_qQuartic_subset_not_mem_le_of_totalW`: `∏ i ∈ S, speedWeightQuartic (u i) ≤ qProdNoK0CapWQuartic M W_hi s` (`k₀ ∉ S`).
  - `prod_qQuartic_subset_le_of_totalW`: `∏ i ∈ J, speedWeightQuartic (u i) ≤ qProdCapWQuartic M W_hi r` (any `r`-subset `J`).

### §2  Exact 1-Variable Calculus `H_W` Certifiers (`QuarticCalcNegCert` / `QuarticCalcPosCert`)
Mirrors `CubeSharpCore.lean` §3 using `hiQuarticR t = t^8 (8 + 7t) / (1 + t)^2` (`hiQuarticR_strictMono`) and `psiQuarticR t = t^7 (64 + 111t + 49t^2) / (1 + t)` (`psiQuarticR_strictMono`), reusing `CubeSharpCore.taylorExpLoQ` / `taylorExpNegLoStepQ`:

- `QuarticCalcNegCert`, `checkQuarticBotCalculusNeg`, `botCoordQuarticCalcNeg_ge`.
- `QuarticCalcPosCert`, `checkQuarticBotCalculusPos`, `botCoordQuarticCalcPos_ge` (with simplified $w_{\max} = 1/2$ endpoint checks `ciNum^2 * cNum ≤ ciDen^2 * cDen` and `cbNum^2 * cNum ≤ 4 * cbDen^2 * cDen`).
- Tail checkers & full `H_W` theorems:
  - `checkDirectWQuarticPosTail` / `direct_W_quartic_pos_of_calc`
  - `checkDirectWQuarticNegTail` / `direct_W_quartic_neg_of_calc`
  - `checkSchurWJensenQuarticPosTail` / `schur_W_jensen_quartic_pos_of_calc`
  - `checkSchurWJensenQuarticNegTail` / `schur_W_jensen_quartic_neg_of_calc`

### §3  Stage-2 `Lagrange-(C, E')` Theorem (Theorem 4.1) & Unimodal Rational Bracket Certifiers
- **Endpoint Convexity:**
  - `exp_linear_div_pow_le_max_endpoints`: for any `μ α β : ℝ`, `m : ℕ`, `0 < W_lo ≤ W ≤ W_hi`, proves `exp(μ (α W - β)) / W^m ≤ max (exp(μ (α W_lo - β)) / W_lo^m) (exp(μ (α W_hi - β)) / W_hi^m)` via convexity of `μ (α W - β) - m log W`.
- **Decoupled Exponential-Multiplier Bounds:**
  - `prod_stage2_subset_le_lagrange`: universal subset decoupling inequality for any `S, J ⊆ Fin n` and `∑_{i ∈ S} w_i ≤ B_w`.
  - `stage2_lagrange_on_C_quartic` (Part 1: on $C$, retaining $q_i^{-n}$ on $C \setminus J$).
  - `stage2_lagrange_on_Cc_general_quartic` (Part 2: on $C^c$, general branch).
  - `stage2_lagrange_on_Cc_sharp_quartic` (Part 3: on $C^c$, sharp branch $k_0 \notin C$, $E' = C^c \setminus \{k_0\}$, splitting $k_0 \in J$ vs $k_0 \notin J$ with factor $2^{-n}$ and budget $\sum_{E'} w_i \le W - 1/2$).
  - `stage2_lagrange_general_quartic` & `stage2_lagrange_sharp_quartic` (full combined bounds on $\Pi(u; J, C)$, with `sharp` automatically deducing $k_0 \notin C$ from $\rho_{\text{hi}} < \frac{1}{2 W_{\text{hi}}}$).
- **Zero-`Real.sqrt`, `decide +kernel`-Checkable Unimodal Bracket Certifiers:**
  - `LagrangeMinCert`, `checkLagrangeMinCert`, `lagrangeMin_le_of_cert`: uses `g_in'(t) = (1/t)(8 - μ hiQuarticR(t))` (antitone numerator) and `taylorExpLoQ` reciprocal bound on `exp(-μ w(tL))`.
  - `hOutQuarticQ`, `hOutQuarticR`, `hOutQuarticR_strictMono`, `LagrangeMoutCert`, `checkLagrangeMoutCert`, `lagrangeMout_le_of_cert`: uses `g_out'(t) = (1/(t(1+t)))(8 - (n - 8) t - μ hOutQuarticR(t))` (antitone numerator for all `n ≥ 8`, `μ ≥ 0`).
  - `checkExpDivPowQ`, `exp_div_pow_le_of_checkExpDivPowQ`, `ExpEndpointCert`, `checkExpEndpointCert`, `exp_linear_div_pow_le_of_cert`: rational upper bounds on `exp(x) / W^m` via `taylorExpNegLoStepQ` (`x > 0`) and `taylorExpLoQ` (`x ≤ 0`).
  - `Stage2LagrangeSplitCert`, `checkStage2LagrangeSplitCert`, `stage2_lagrange_of_split_cert`: unified pure-rational end-to-end Stage-2 split verifier.
  - `decide +kernel` smoke tests: `smoke_checkLagrangeMinCert_ok` (`M_in(16) ≤ 1/20` on `[76/100, 77/100]`) and `smoke_checkLagrangeMoutCert_ok` (`M_out(16, n=17) ≤ 1/100000` on `[61/100, 62/100]`).

### §4  Inductive Subset-GCD `Dmax` (§5.1) & Kernel-Checked Tables (`n = 11..20`)
- **Executable Branch-and-Bound Recurrence:** `badShiftNat`, `listGcd`, `SubsetGcdProp`, `allSublistsOk`, `insertDescBySnd`, `divisorBadPairs`, `pairGcdOk`, `checkSubsetDmaxDfs`, `checkSubsetDmaxD`, `checkSubsetDmaxRange`, `checkSubsetDmaxStep`, `checkSubsetDmaxTable`.
- **Soundness Theorems:**
  - `gcd_le_subsetDmax_of_step`: inductive step enforcing `S.gcd (fun j => gcd d (v j)) ≤ prevCaps.getD (e - |S|) 1` over every nonempty `S ⊆ Cᶜ` via `GcdShiftGen.card_bad_shifts_le`.
  - `gcd_le_subsetDmax_of_table`: strong-induction table soundness for any primitive positive counterexample `v`.
- **Kernel-Verified (`decide +kernel`) Tables `subsetDmaxTable` (`n = 11..20`) & Unified `gcd_le_subsetDmax_n`:**

| `n` (`k`) | `subsetDmaxTable n` | Kernel Proof |
|---:|---|---|
| `11` (`12`) | `[1, 1, 2, 4, 14, 104]` | `checkSubsetDmaxTable_11_ok` (`decide +kernel`) |
| `12` (`13`) | `[1, 1, 2, 4, 14, 63]` | `checkSubsetDmaxTable_12_ok` (`decide +kernel`) |
| `13` (`14`) | `[1, 1, 2, 4, 9, 36, 288]` | `checkSubsetDmaxTable_13_ok` (`decide +kernel`) |
| `14` (`15`) | `[1, 1, 2, 4, 9, 36, 288]` | `checkSubsetDmaxTable_14_ok` (`decide +kernel`) |
| `15` (`16`) | `[1, 1, 2, 4, 9, 36, 180]` | `checkSubsetDmaxTable_15_ok` (`decide +kernel`) |
| `16` (`17`) | `[1, 1, 2, 4, 9, 36, 180]` | `checkSubsetDmaxTable_16_ok` (`decide +kernel`) |
| `17` (`18`) | `[1, 1, 2, 4, 8, 24, 80]` | `checkSubsetDmaxTable_17_ok` (`decide +kernel`) |
| `18` (`19`) | `[1, 1, 2, 4, 8, 24, 80]` | `checkSubsetDmaxTable_18_ok` (`decide +kernel`) |
| `19` (`20`) | `[1, 1, 2, 4, 8, 24, 72]` | `checkSubsetDmaxTable_19_ok` (`decide +kernel`) |
| `20` (`21`) | `[1, 1, 2, 4, 8, 24, 72]` | `checkSubsetDmaxTable_20_ok` (`decide +kernel`) |

### §5  `W`-Coupled `th2` Tightening Helper (§5.2)
- `th2QuarticW (M j : ℕ) (W_hi Fj etaSq : ℚ) : ℚ := qProdCapWQuartic M W_hi j * (Fj / (j : ℚ)) ^ j / etaSq`.
- `th2QuarticW_le_naive`: proves `th2QuarticW M j W_hi Fj etaSq ≤ 2^j * (Fj / j)^j / etaSq`.
- `inv_prod_qQuartic_subset_ge_of_totalW`: 3-line proof replacing `2^(-j) ≤ ∏ k ∈ J, (q k)⁻¹` with `(qProdCapWQuartic M W_hi j)⁻¹ ≤ ∏ k ∈ J, (q k)⁻¹`.
- `classWeightShareQuartic_le_th2_W`: end-to-end Stage-2 `th2` tightening lemma upgrading `classWeightShare ≤ d_div² * Q_max^j * (Fj / j)^j` to `classWeightShare ≤ d_div² * qProdCapWQuartic M W_hi j * (Fj / j)^j`.

---

## 2. Exact Verification Transcript

### Build Command (`0` errors, `0` warnings)
```text
$ lake build LonelyRunner.Sieve.QuarticSharpCore
Build completed successfully (18384 jobs).
Duration: 34s
```

### Hygiene Check (`0` `sorry`, `0` `native_decide`, `0` `admit`, `0` custom `axiom`)
```text
$ grep -nE "sorry|native_decide|admit|\baxiom\b" LonelyRunner/Sieve/QuarticSharpCore.lean
49:zero `sorry`, and zero `native_decide`.
```
(Only match is the module docstring comment on line 49.)

### `#print axioms` Audit (All 59 Flagship Theorems)
```text
'LonelyRunner.QuarticSharpCore.hasDerivAt_rppWQuarticT' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.hasDerivAt_rppWQuarticTDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.rppWQuarticTDeriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.rppWQuarticTDeriv2_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.rppWQuarticT_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.rppWQuarticTDeriv_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.qOfWQuarticSlope_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.rppWQuarticT_ge_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.speedWeightQuarticT_le_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.exists_rppWQuarticT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.sum_speedWeightQuartic_le_card_mul_of_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.sq_ge_jensen_tangent_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.speedSq_div_speedWeightQuartic_pow_le_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.speedSq_div_speedWeightQuartic_pow_le_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.speedSq_div_speedWeightQuartic_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.findTCeilWQuartic_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.speedWeightQuarticT_le_qQuarticOfWUpQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.prod_qQuartic_subset_not_mem_le_of_totalW' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.prod_qQuartic_subset_le_of_totalW' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.hiQuarticR_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.psiQuarticR_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.botCoordQuarticCalcNeg_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.botCoordQuarticCalcPos_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.direct_W_quartic_pos_of_calc' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.direct_W_quartic_neg_of_calc' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.schur_W_jensen_quartic_pos_of_calc' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.schur_W_jensen_quartic_neg_of_calc' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.exp_linear_div_pow_le_max_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.prod_stage2_subset_le_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_on_C_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_on_Cc_general_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_on_Cc_sharp_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_general_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_sharp_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.hOutQuarticR_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.lagrangeMin_le_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.lagrangeMout_le_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.exp_div_pow_le_of_checkExpDivPowQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.exp_linear_div_pow_le_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.stage2_lagrange_of_split_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.smoke_checkLagrangeMinCert_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.smoke_checkLagrangeMoutCert_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.gcd_le_subsetDmax_of_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.gcd_le_subsetDmax_of_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_11_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_12_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_13_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_14_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_15_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_16_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_17_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_18_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_19_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_20_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.checkSubsetDmaxTable_n_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.gcd_le_subsetDmax_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.th2QuarticW_le_naive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.inv_prod_qQuartic_subset_ge_of_totalW' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.QuarticSharpCore.classWeightShareQuartic_le_th2_W' depends on axioms: [propext, Classical.choice, Quot.sound]
```
