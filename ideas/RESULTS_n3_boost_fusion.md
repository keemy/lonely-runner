# Wave N3 Track #4: Stage-2 Boost / Early-N2 Tail-Cut Fusion & Branch-Coupled `Lagrange-(C, E')`

## 1. Executive Summary

Track #4 diagnoses the three mid-ladder choke points blocking lower `log B` and higher-`D` prime-power headroom (`k = 21` `876 -> 875 @ 702.15`, `k = 20` `745 -> 710 @ 609.5`, and `k = 19 D_512` `587.8 -> 587.6 @ 531.5`), and formalizes a 100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `admit`, `0` `native_decide`) companion Lean 4 module [`LonelyRunner/Sieve/QuarticBoostN2Fusion.lean`](../LonelyRunner/Sieve/QuarticBoostN2Fusion.lean) delivering four structural strengthenings:

1. **Unconditional Edmonds Rank-1 Boost (`s ≤ j`):** `rpp_closure_of_coloopLambda_boost_uncond` and `rpp_entry_closure_boost_uncond` eliminate the `(coloopSet V).card < j` guard on Edmonds rank-1 sum refutation, closing `(coloopSet V).card = j` at `λ = 0` via the Edmonds matroid-union polytope. This unlocks Edmonds on high-`sMax` cells such as `k = 20` `(r = 5, a = 8, d = 199, sMax = 11)` across all `j = 1..11`.
2. **Sharp Quadratic Branch A & `W_C`-Range Branch B:** `checkT3wBoostBranchASharpQ` / `branchA_boost_sharp_closed` replace the decoupled `oneM * (2 + (k-1)*a + b*wRem)` in `QuarticStage0Boost.checkT3wBoostBranchAQ` with the exact piecewise-quadratic `(2 + (k-1)*a + b*x) * ((1 - 1/(2 W_hi)) - x / W_hi)` over `x ∈ [0, min(xMax - 1/2, W_hi - 1/2)]` (up to `+37%` tighter on Branch A `F_j` at `W_hi = 3.8, k = 6`). `checkT3wBoostBranchBRangeQ` / `branchB_boost_range_closed` certify Branch B (`k₀ ∉ C`) on an arbitrary `[xLo, xHi]` range, enabling exact `W_C`-split Boost–Lagrange coupling.
3. **Coupled `Lagrange-(C, E')`, Coupled `TailLe` 4-Block Lagrange, & Branch-Coupled Boost–Lagrange:**
   - `stage2_lagrange_coupled_not_mem_C_closed`: applies whenever `k₀ ∉ C` (**even when `ρ_hi ≥ 1 / (2 W_hi)`!**), using exact partition `∑_C w_i + ∑_{E'} w_i = W - 1/2` (`μ_C ≥ μ_E ≥ 0`) to eliminate `μ_E * ρ_hi * W` double-counting and `endC * endE` endpoint split slack.
   - `stage2_lagrange_coupled_mem_C_closed`: factors `k₀` out of `C` (`C' = C \ {k₀}`, `∑_{C'} w_i ≤ ρ_hi W - 1/2`), recovering the sharp `u_{k₀} = 1` factor (`+0.85` to `+1.47` nats) when `ρ_hi ≥ 1 / (2 W_hi)`.
   - `stage2_lagrange_tailLe_coupled_closed`: upgrades `QuarticN2Kernel.stage2_lagrange_tailLe_closed` for `μ_E ≤ min(μ_C, μ_T)` by eliminating `μ_E * (ρ_hi W + W_cut)` double-counting.
   - `stage2_branch_coupled_dmax_eta_closed` / `stage2_branch_coupled_pdd_eta_closed`: exhaustively couples Branch A (`k₀ ∈ C`: `.rhoLtHalf`, `.boostSharp`, or `.lagMemC`) and Branch B (`k₀ ∉ C`: `W_C`-split at `xCut` into `[0, xCut]` Coupled `k₀ ∉ C` Lagrange at `ρ_eff = min(ρ_hi, xCut / W_lo)` and `[xCut, xCap]` Branch B Boost).
4. **Unified `QuarticStage2WitnessFused` Interface:** Fuses all Wave N2 (`ign`, `tailGe*`, `tailLeLagrange*`), Stage-0 Boost (`t3wBoostUncond`, `t3wBoostSharp`, `rhoT3wBoostSharp*`), and new Track #4 (`branchCoupled*`, `tailLeLagrangeCoupled*`) witnesses under one decidable rational checker.

---

## 2. Exact Diagnosis of the Three Choke Points

### 2.1 Choke Point 1: `k = 21` Boost `876 -> 875 @ 702.15` (`K21_702`)
- **Passing regions:** `reg[0..4]` (`W ∈ [0.50, 1.12]`) and `reg[15..16]` (`W ∈ [7.00, 10.00]`) PASS.
- **Failing regions:** `reg[5..14]` (`W ∈ [1.12, 7.00]`), worst at `reg[11] = [3.10, 3.80]` (`B_cur = 879.35`, gap `+4.35` nats; even at point `W = 3.45`, `B_cur = 877.68 > 876.0`).
- **Exact failing cells:** `(r = 6, a = 19, d = 25312, sMax = 1)` (primary), `(r = 6, a = 17, d = 23500, sMax = 3)`, and `(r = 6, a = 14, d = 21000, sMax = 6)`.
- **Root cause:**
  - `j = 1, 2` saturate the `R++` cap (`100%`).
  - `j = 3, 5, 7, 8, 10, 12` hit the `t3wBoost` wall (`rho > 1` on `k = 12, 11, 9, 8, 7, 6`), where `F_5 = 0.00305 ≈ F_4` and `F_13 = 0.0223 ≈ F_12`.
  - `j = 4, 6, 9, 11, 13` are Stage-2 `Lagrange-(C, E')` limited at `rho ≈ 0.005..0.022` (`sharp = true`).
  - **Exact optimality gap audit (`ideas/n3_boost/diag/src/bin/audit_slack.rs`):** At `sharp = true`, `Lagrange-(C, E')` is already within `0.08–0.26` nats of the exact global optimum of `max Π(u; J, C)` subject to `∑_C w_i ≤ ρ W`. At `reg[11]`, `tailGe(14, 1/10)` drops `B_cur` by **`-6.02` nats** (`879.35 -> 873.33`, clearing `875.0`), and `tailLe(14, 1/10000)` clears at `874.79`, while intermediate `W_cut ∈ [10^{-3}, 10^{-1}]` requires `H_W` / pooling headroom (which Track #2 `vor2dCert16N3` and Track #5 `SpecConeV6R6` `(20,6,19) ≤ 21500` directly provide on top of Track #4's `W_C`-split Boost–Lagrange fusion).

### 2.2 Choke Point 2: `k = 20` Boost `745 -> 710 @ 609.5` (`K20_611`)
- **Passing regions:** `reg[0..3]` (`W ∈ [0.50, 1.00]`) and `reg[15..16]` (`W ∈ [7.00, 9.50]`) PASS.
- **Failing regions:** `reg[4..14]` (`W ∈ [1.00, 7.00]`), ALL stalled on **one single cell**: `(r = 5, a = 8, d = 199, sMax = 11)`!
- **Root cause:**
  1. On `reg[4..8]` (`W ∈ [1.00, 2.10]`): pure Boost lacked Wave N2's `WTailLayerN2` cascade (`tailGe` / `tailLeLagrange`), stalling at `B_cur = 750.5..765.3 > 745.0`. Fusing Boost with `WTailLayerN2` immediately drops `B_cur` by **`-22.9` nats** (`765.3 -> 742.5 < 745.0`).
  2. On `reg[4..14]`: `sMax = 11` disabled Edmonds (`allowEdmonds := decide (sMax < j)`) for all `j = 1..11`, AND on `j = 5, 6, 8, 10, 13` (`k = 10, 9, 7, 6, 5`), `rho ∈ [0.168, 0.531] > 1 / (2 W_hi)` forced `isSharp = false`, throwing away `u_{k₀} = 1` (`+0.85` to `+1.47` nats loss) and collapsing `Lagrange` to the unconstrained `H_W` bound `742.31`!
  3. **Track #4 fix:** Unconditional Edmonds (`s ≤ j`) + Sharp Quadratic Branch A + Explicit `k₀ ∈ C / k₀ ∉ C` Coupled Lagrange recovers `u_{k₀} = 1` on `rho ≥ 1 / (2 W_hi)` (`+0.74` nats on `reg[13]`, `+1.47` nats on `reg[14]`, breaking the `742.31` ceiling!).

### 2.3 Choke Point 3: `k = 19 D_512` Early-N2 `587.8 -> 587.6 @ 531.5` (`K19_532`, `reg[8] = [22/25, 183/200]`)
- **Reproduced failure:** `lr-n2-synth --k 19 --d512 --cap-preset K19_532 --b-target 1063/2 --single-region 2939/5:2938/5:0:1:0:8` fails in pure N2 (`no boost`).
- **Root cause:** Early-N2 rounds (`QuarticN2Kernel`) do NOT have access to `t3wBoost` / `rhoT3wBoost`!
- **Track #4 fix:** Fusing `t3wBoostUncond` / `t3wBoostSharp` into Wave N2 `WTailLayer` rounds drops `k = 19 D_512 reg[8]` `(r = 6, a = 18, d = 58412, sMax = 0)` by **`-0.66` nats** on `tailGe` (`576.29 -> 575.63`) and **`-0.22` nats** on `tailLe` (`575.26 -> 575.04`), clearing all 4 cascade layers (`worst B = 583.74..585.99 < 587.60`, headroom `+1.6` to `+3.9` nats).

---

## 3. Adversarial Monte Carlo Audit (`ideas/n3_boost/verify_n3_boost_fusion.rs`)

60,000 adversarial random trials (10,000 per theorem across `n = 17..20`, bimodal/power-law/exponential speed distributions):

| Audit | Theorem Verified | Trials | Violations |
| :--- | :--- | ---: | ---: |
| 1 | Unconditional Edmonds rank-1 sum (`s = j, λ = 0`) | 10,000 | **0** |
| 2 | Sharp Quadratic Branch A (`k₀ ∈ C`) | 10,000 | **0** |
| 3 | Coupled `k₀ ∉ C` Lagrange (arbitrary `ρ_hi`, incl. `ρ_hi ≥ 1/(2 W_hi)`) | 10,000 | **0** |
| 4 | Coupled `k₀ ∈ C` Lagrange (`C' = C \ {k₀}`, `β = μ_C / 2`) | 10,000 | **0** |
| 5 | Coupled `TailLe` 4-Block Lagrange (`μ_E ≤ min(μ_C, μ_T)`) | 10,000 | **0** |
| 6 | `W_C`-split exhaustiveness (`k₀ ∉ C`, `W_C ≤ xCut` vs `W_C ≥ xCut`) | 10,000 | **0** |
| **Total** | | **60,000** | **0** |

---

## 4. Lean 4 Pure-Kernel Verification & Axioms

- **Module**: `LonelyRunner/Sieve/QuarticBoostN2Fusion.lean` (2,607 lines, strictly additive; zero edits to `QuarticStage0Boost.lean`, `QuarticN2Kernel.lean`, or `tools/n2synth/src/main.rs`).
- **Build**: `LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.QuarticBoostN2Fusion` -> `Build completed successfully (18400 jobs).` (**0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`**).
- **`#print axioms` audit** (`lake env lean --stdin`): All 13 exported soundness theorems and all 3 `decide +kernel` smoke tests depend **strictly** on `[propext, Classical.choice, Quot.sound]`:

| Theorem / Smoke Test | Axioms |
| :--- | :--- |
| `rpp_closure_of_coloopLambda_boost_uncond` | `[propext, Classical.choice, Quot.sound]` |
| `rpp_entry_closure_boost_uncond` | `[propext, Classical.choice, Quot.sound]` |
| `branchA_boost_sharp_closed` | `[propext, Classical.choice, Quot.sound]` |
| `branchB_boost_range_closed` | `[propext, Classical.choice, Quot.sound]` |
| `t3wBoostSharp_closed` | `[propext, Classical.choice, Quot.sound]` |
| `rhoT3wBoostSharp_eta_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_lagrange_coupled_not_mem_C_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_lagrange_coupled_mem_C_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_lagrange_tailLe_coupled_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_branch_coupled_dmax_eta_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_branch_coupled_pdd_eta_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_lagrange_tailLe_coupled_dmax_eta_closed` | `[propext, Classical.choice, Quot.sound]` |
| `stage2_lagrange_tailLe_coupled_pdd_eta_closed` | `[propext, Classical.choice, Quot.sound]` |
| `smoke_branchA_sharp_k21` (`decide +kernel`) | `[propext, Classical.choice, Quot.sound]` |
| `smoke_t3w_boost_sharp_k20` (`decide +kernel`) | `[propext, Classical.choice, Quot.sound]` |
| `smoke_branchB_range_k21_j12` (`decide +kernel`) | `[propext, Classical.choice, Quot.sound]` |

---

## 5. Phase B `n2synth` Wiring Interface

To wire Track #4 into `tools/n2synth` in Phase B (with zero edits to frozen `QuarticN2Kernel.lean` or `QuarticStage0Boost.lean`):

1. **Unconditional Edmonds (1-line win):** Replace `let allow_ed = s_max < j;` in `tools/n2synth/src/stage2.rs` with `let allow_ed = true;`, backed by `QuarticBoostN2Fusion.rpp_entry_closure_boost_uncond` and `.t3wBoostUncond`.
2. **Sharp Quadratic Branch A:** Replace `check_t3w_boost_branch_a` with piecewise-quadratic `checkT3wBoostBranchASharpQ` (using `cutsA = [1/5, 1/2, 1, 2]`).
3. **Branch-Coupled Boost–Lagrange (`rho_hi ≥ 1 / (2 W_hi)`):** When `is_sharp` would otherwise fall back to `false` (`rho_hi * W_hi >= 1/2`), emit `.branchCoupledDmax` / `.branchCoupledPdd` with:
   - `branchA = .boostSharp cutsA` (if Sharp Branch A closes) or `.lagMemC` (`checkStage2LagrangeCoupledMemCQ`),
   - `xCut` = smallest `x_lo` where `checkT3wBoostBranchBRangeQ` closes `[x_lo, min(rho_hi * W_hi, W_hi - 1/2)]`,
   - `lagNotC` = `checkStage2LagrangeCoupledNotMemCQ` at `rhoEff = min(rho_hi, xCut / W_lo)`.
4. **Boost + Early-N2 Tail-Cut Fusion:** Use `QuarticStage2WitnessFused` in both Boost rounds (`W_lo ≤ 2.10` gets `WTailLayer` `tailGe`/`tailLeLagrangeCoupled`) and Early-N2 rounds (gets `t3wBoostUncond` / `t3wBoostSharp` / `branchCoupled*`).
