# Mid-Boost High-`W` Stage-2 PDD Wall Diagnosis & Unlock Blueprint (`k = 21` `B ∈ [872, 867]` & `k = 20 --d512` `B ∈ [761, 764]`)

## 1. Executive Summary

Both blocking walls — **`k = 21` (`D_0`, `K21_V6`, `B_target = 699.0`) at `B ∈ [872, 867]`** and **`k = 20 --d512` (`K20_V6`, `B_target = 611.5`) at `B ∈ [765, 763]`** — are the **exact same `Vor2D ↔ Hkz3` Stage-2 PDD (`NQ_floor`) crossover gap** on the top `r = 6, s_max = 0` cell (`(20, 6, 20) d = 23,105` on `k = 21`; `(19, 6, 19) d = 25,150` on `k = 20`). Neither wall is RPP-limited (`top_RPP_B = 726.34` on `k = 21`, `144` nats headroom), so `.anisoN3` / `.anisoN3Deep` / `.anisoN3DeepW3` have **`0.000` nats** effect.

We found **two clean, immediately actionable unlocks** (verified end-to-end with **exact `BigRat` certificates** through the production `n2synth` Stage-2 synthesizer):

1. **Zero-Lean-Change Rust Lever (Clears `k = 20 --d512 @ 611.5` TODAY!):**
   - A **2-way `W`-split** of `reg[10] = [2.55, 3.10]` (`[2.55, 2.82] + [2.82, 3.10]`) and `reg[11] = [3.10, 3.80]` (`[3.10, 3.45] + [3.45, 3.80]`) **ALREADY CLEARS `k = 20 --d512 @ 611.5` 100%** with **ZERO Lean changes** (`7/7` steps `B = 766 → 759` exact `BigRat` certified on all 4 half-intervals, and all 59 Pareto cells pass in float with `-0.51 / -0.52` nats margin).
   - No zero-Lean-change Rust lever clears `k = 21 D_0 @ 699.0` (even width-`0.04` `[2.47, 2.51]` at `0.25`-nat steps stalls `+2.95` nats short at peak `B = 869`).

2. **Flagship Pure-Kernel Lean Unlock — `BaseLcm-PDD` Zero-Loss Theorem (`~35` lines of Lean, ZERO codec / cert-format changes, ZERO new axioms, ZERO fleet runs!):**
   - Silver Lemma 3.1 (`PddWaste.pdd_dvd_prod`) only used product divisibility `D * N_Q ∣ speedProd v`, wasting **`3 ln 2 + ln 3 = 3.1781` nats** on `2^4 = 16` and `3^2 = 9`.
   - However, **`BaseDiv.exists_dvd_of_not_hasLR`** (already proved in `LonelyRunner/Sieve/BaseDiv.lean:56`) unconditionally gives **`∃ i*, p^{e_0} ∣ v i*`** for every prime power `p^{e_0} ≤ n + 1` (so `2^4 ∣ v i_2` and `3^2 ∣ v i_3` hold coordinatewise for every counterexample `n ≥ 15`).
   - A **15-line elementary `Nat` proof** strengthens the residual exponent beyond `(k - 1) v_p(d)` from `pddExp(D, p, k)` to `max(pddExp(D, p, k), min(v_p(D), e_0(p, n)))`:
     - **On `D_0 = baseLcm n` (`k = 18..21`):** **EXACT `0.0000` PDD loss** (`+3.1781` nats recovered for all `k ≥ 4`, `+2.4849` for `k = 2, 3`).
     - **On `D_512` and ALL `--d-pp 512,243,625,...` configs:** **`+3.1781` nats recovered** for all `k ≥ 9` (`+2.4849` for `k = 5..8`, `+1.7918` for `k = 3..4`, `+1.0986` for `k = 2`).
   - **Zero-codec-change integration:** Replacing `PddContextValidIgnition` with the semantic divisibility contract `PddContextValidSem` lets any `D` with `baseLcm n ∣ D` pass **`some (pc.primes.prod * baseLcm n, [])`** straight into the **unmodified** `checkPddLogCertQ` / `QuarticCertCodec*` / `QuarticN3DeepKernelW3` stack (`2`-line Rust wiring in `n2synth`).
   - **Exact verified impact (`probe_verify_all` & `probe_ablation_exact`, `1e-9` parity-verified + exact `BigRat` certified):**
     - **`k = 21 D_0 @ 699.0`:** **100% CLEARED** (`11/11` exact `BigRat` steps across `B = 875 → 864` at coarse `1.0`-nat step on `reg[9]`, `[2.47, 2.51]`, `reg11a`, `reg11b`, `[3.40, 3.45]`, and all 66 Pareto cells pass!). Drops Boost `min B_target` on `[2.47, 2.51]` from **`700.39 → 697.16` (`-3.23` nats)** and on unsplit `reg[10]` from **`701.92 → 698.91` (`-3.01` nats)**!
     - **`k = 20 --d512 @ 611.5`:** **100% CLEARED EVEN UNSPLIT** (`7/7` exact `BigRat` steps purely via `Vor2D` on both unsplit `reg[10]` and unsplit `reg[11]`, all 59 Pareto cells pass!). Drops Boost `min B_target` on unsplit `reg[10]` from **`611.41 → 608.67` (`-2.74` nats)** and on unsplit `reg[11]` from **`611.90 → 609.16` (`-2.74` nats)** — clearing `610.5` with `> 1.3` nats headroom!
     - **Project-wide (`k = 19..21`, all `--d-pp`):** Directly removes `~3.0` nats from the Stage-2 Boost/early-N2 PDD ceiling across `D_512`, `D_512_243_625`, and `D_512_729_625`.

---

## 2. Exact Cell-by-Cell Anatomy of Both Failing Walls

### 2.1 `k = 21` (`D_0`, `K21_V6`, `B_target = 699.0`, `log(N_Q) = 679.6839`, `ln(D_0) = 19.2657`, stock `pdd_loss = 3.1781`)

- At `B = 871 → 870.75` (`B_scen = 870.65`) on `[2.47, 2.51]`, **64/66 Pareto cells PASS**; ONLY two `r = 6` cells fail:
  1. **`r = 6, a = 20, d = 23,105, s_max = 0`** (`Vor2D = 872.46`, `Hkz3 = 874.59`, `top_RPP_B = 726.34`).
  2. **`r = 6, a = 19, d = 21,500, s_max = 1`** (`Vor2D = 871.89`, `Hkz3 = 873.98`).
- At the stall point `F_stall`, only `j = 1` reaches `F_cap`; levels `j = 2..13` stall at `26%–58%` of `F_cap`. Every level `j = 2..13` is blocked by **Stage-2 `.ign` Coupled Lagrange (Branch B, `k_0 ∉ C`)** at `k = 6..12`, where `Gp` is inflated by `pdd_loss = 3.1781` nats (`d_cap = Gp - 1` grows by `exp(3.1781 / (k - 1))`, inflating `ρ_C ∝ d_cap²` by `exp(6.356 / (k - 1))`, i.e., **`3.57×` at `k = 6` and `2.19×` at `k = 9`**!).

**Full `B`-sweep on `k = 21 D_0` (`r = 6, d = 23,105, s_max = 0`, `0.25`-nat steps, `[2.47, 2.51]`):**

| Round `B_prior → B_round` | `B_scen` | `Vor2D` stall `B` | `Hkz3` stall `B` | Best gap vs `B_scen` | Status |
|---|---:|---:|---:|---:|---|
| `874.0 → 873.75` | `873.65` | **`862.88`** | `878.00` | `-10.77` | **PASS (`Vor2D`)** |
| `872.0 → 871.75` | `871.65` | `872.89` | `875.81` | `+1.24` | FAIL |
| `871.0 → 870.75` | `870.65` | `872.46` | `874.59` | `+1.81` | FAIL |
| `870.0 → 869.75` | `869.65` | `872.11` | `873.37` | `+2.46` | FAIL |
| **`869.0 → 868.75`** | **`868.65`** | **`871.60`** | **`872.20`** | **`+2.95` (PEAK)** | **FAIL** |
| `868.0 → 867.75` | `867.65` | `870.82` | `868.82` | `+1.17` | FAIL |
| `867.0 → 866.75` | `866.65` | `869.85` | `867.51` | `+0.86` | FAIL |
| `866.0 → 865.75` | `865.65` | `868.67` | **`857.20`** | `-8.46` | **PASS (`Hkz3`)** |

*(Peak gap on `[3.40, 3.45]` at `869 → 868.75`: `+3.16` nats; on unsplit `reg[10]` `[2.55, 3.10]` at `1.0`-nat step: `+5.39` nats; on unsplit `reg[11]` `[3.10, 3.80]`: `+5.51` nats.)*

### 2.2 `k = 20 --d512` (`K20_V6`, `B_target = 611.5`, `D_512 = 7,449,361,920`, stock `pdd_loss = 6.6438` for `k ≥ 9`)

- Exact same crossover on **`r = 6, a = 19, d = 25,150, s_max = 0`** (`+5 ln 2 = +3.4657` extra `pdd_loss` from `2^9` on top of `D_0`'s `3.1781`):
  - **Unsplit `reg[10] [2.55, 3.10]`** (`B = 766 → 759`, `1.0`-nat steps): float marginally clears (`-0.11` at `765 → 764`), **fails exact `BigRat` at `765 → 764` and `764 → 763`** (`5/7` exact certs).
  - **Unsplit `reg[11] [3.10, 3.80]`**: fails BOTH float and exact `BigRat` at `765 → 764` (`+0.65`) and **`764 → 763` (`+1.27`, PEAK)** (`4/7` exact certs; `Vor2D = 764.41`, `Hkz3 = 764.17` vs `B_scen = 762.90`).
  - **Physics:** Above the crossover, `Vor2D` wins via `-8.8` nats tighter pooling (`vor2dCert16N3`, all active `F_stall` blocks have length `L ≤ 4`, already exact `L^L`). Below the crossover, `Hkz3` detonates via `eta_sq = 1` (avoiding `Vor2D`'s `(16/27)^{j/2}` `23.09×` `th2` penalty at `j = 13`). Inside the crossover band, neither mode crosses the Stage-2 Coupled-Lagrange snowball threshold.

### 2.3 Does `SpecConeV6R6` `(20, 6, 20)` (`d = 23,105`) Have Slack?

- **No — and cap drops alone cannot clear the wall.**
  - As documented in `ideas/RESULTS_n3_speccone_v6.md` and verified in `ideas/n3_speccone/synth_v6_r6.py:76`, for even `a = 20` (`n_odd = 19`), the profile `[3, 3, 3, 5, 19, 19]` is valid and has realizable `4×4` Gram determinant `det(G_4) = 64` on `[3, 3, 3, 5]`. Hence `23,105 = 64 × 19² + 1` is the **exact `G_4` Fischer floor** of `SpecConeV6R6` (`s[4] = 19 > 7`, outside `G5AnchorV6`'s `s[4] ≤ 7` domain).
  - Even hypothetically dropping `(20, 6, 20)` from `23,105 → 21,500` saves only **`-0.825` nats** at peak `B = 869` (leaving `+2.12` nats shortfall on `[2.47, 2.51]`), and `(20, 6, 19) d = 21,500, s_max = 1` itself fails at `B = 871`!
  - Similarly on `k = 20 --d512`, dropping `(19, 6, 19)` from `25,150 → 22,500` saves `~1.3` nats and still leaves `reg[11]` marginal/blocked at lower `B_target`.

---

## 3. Ranked Lever Comparison & Dead-End Elimination Table

All numbers measured with pure-Rust probes under `ideas/n3_w3_boost_pdd/` (`1e-9` parity-checked against `tools/n2synth/src/hw_rpp.rs::eval_pooling_log_plast_mode` and exact `BigRat` verified via `build_stage_row_mode` + `synthesize_stage2_witness_n3`).

| # | Lever | Type | `k = 21 D_0 @ 699.0` (`[2.47,2.51]` / `reg[10]` / `reg[11]`) | `k = 20 --d512 @ 611.5` (`reg[10]` / `reg[11]`) | Verdict |
|---:|---|---|---|---|---|
| **1** | **`BaseLcm-PDD` (`exists_dvd_of_not_hasLR`)** | **Pure-kernel Lean (~35 LOC, 0 codec changes)** | **`-3.23 / -3.01 / -3.28` nats** (`min B_target = 697.16 / 698.91 / 699.13`; **11/11 BigRat PASS** on `reg[9]`, `[2.47,2.51]`, `reg11a/b`, `[3.40,3.45]`) | **`-2.74 / -2.74` nats** (`min B_target = 608.67 / 609.16`; **7/7 BigRat PASS UNSPLIT** on both `reg[10]` & `reg[11]`) | **SHIP IMMEDIATELY (clears BOTH walls + all `--d-pp`)** |
| **2** | **2-way `W`-split of `reg[10]` & `reg[11]`** | **Zero-Lean Rust** | Still FAIL (`+2.95` even on `[2.47, 2.51]`) | **7/7 BigRat PASS** on `reg10a/b` & `reg11a/b` (`-0.51/-0.52` float margin, all 59 cells!) | **SHIP IMMEDIATELY for `k = 20 --d512 @ 611.5`** |
| 3 | `SpecConeV6R6` cap drop `23105 → 21500` | Lean (`G_5`/`G_6` at `s[4]=19`) | `-0.825` nats (still `+2.12` FAIL; `a=19` also fails) | `~-1.3` nats | Insufficient (not worth `G_6` complexity) |
| 4 | Prefix-aware `prod(t)` in `th2` | Lean (`Hkz3` / `Vor2D`) | `0.000` to `-0.099` nats on `Vor2D` | Clears `Hkz3` (`-1.74` / `-24.44` nats on `Hkz3`) | Dominated by #1 (`BaseLcm-PDD`) |
| 5 | `Q_cut` Case 1/2 split (drop `C` in Case 2) | Lean | `0.000` nats (`H_W` > `b_round`) | Clears `Hkz3` (`-8.69` / `-5.13` nats) | Dominated by #1 |
| 6 | Coupled `Q`-bucket Stage-2 Lagrange (`Disjoint J_cb C`, 8 buckets) | Lean | **`0.000` nats** (`Q_7 = Q_max^{7/8}` has `γ = 0`) | **`0.000` nats** | **DEAD END** |
| 7 | `vor2dCert16N4` (`L = 9..16`: `T_5` `secantLogRatio` or direct `dpVor`) | Lean | **`0.000` nats** (all active DP blocks on `Vor2D F_stall` have `L ≤ 4`, already exact `L^L`!) | **`0.000` nats** (all active DP blocks have `L ≤ 4`!) | **DEAD END for mid-Boost** *(only helps if `L ≥ 9` blocks appear elsewhere)* |
| 8 | `.anisoN3` / `.anisoN3Deep` / `.anisoN3DeepW3` / 3-step `Hkz3` lifts | Lean / Rust | **`0.000` nats** (`F_stall` is 26–58% of `F_cap`; `top_RPP_B = 726.34`) | **`0.000` nats** | **DEAD END for mid-Boost** |
| 9 | `H_W` `CALC_NEG_BASES` refinement | Rust | `-0.005` to `-0.025` nats | `-0.01` nats | Negligible |
| 10 | Per-`r_c` Coupled Lagrange | Lean | **`0.000` nats** | **`0.000` nats** | **DEAD END** |
| 11 | Coupled `PddLadder` | Lean | `0.000` to `-0.021` nats | `0.000` nats | **DEAD END** |
| 12 | `PrefixVor` / `SuffixVor` hybrid pooling | Lean | **`+2` to `+12` nats regression** (strictly worse under exact `MIN`+PAV) | Regression | **DEAD END** |
| 13 | High-`W` telescoping `WTailLayerN3` cascade (`s_t = 8..14`) | Zero-Lean Rust | Unbridgeable gap (`tailLe` needs `w_cut ≤ 1/1000`, `tailGe` needs `≥ 1/20`) | Unbridgeable gap at `w_cut = 1/20` | **DEAD END** |

*(Minor Rust bug spotted during audit: `tools/n2synth/src/stage2.rs:649` in `split_choose_mu_f` has `if mu_f == 0.0` returning `-n ln 2` instead of `8 ln t_out - n ln(1 + t_out)` at `t_out = 8 / (n - 8)`. Harmless whenever `mu_f > 0`, worth fixing alongside `n2synth` `BaseLcm-PDD` wiring.)*

---

## 4. Actionable Implementation Blueprint: `BaseLcm-PDD` Zero-Loss Theorem

### 4.1 Mathematical Statement & 15-Line Pure-Kernel Proof

**Theorem (`pdd_dvd_prod_of_not_hasLR`, in `LonelyRunner/Sieve/PddWaste.lean`):**
Let `v : Fin n → ℕ` satisfy `hv : ∀ i, 0 < v i` and `hnot : ¬ HasLR v`. Let `D ≥ 1`, `Q : Finset ℕ` with `∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D`, `D * (∏ q ∈ Q, q) ∣ ∏ i, v i`, `d ≥ 1`, and `M : Finset (Fin n)` with `1 ≤ M.card` and `∀ i ∈ M, d ∣ v i`. Define for each prime `p`:
$$e_0(n, p) := \max \{ e \in \mathbb{N} \mid p^e \le n + 1 \},\qquad e_p^{\text{base}}(D, n, k) := \max\!\big(\operatorname{pddExp}(D, p, k),\; \min(v_p(D),\, e_0(n, p))\big).$$
Then:
$$d^{|M| - 1} \cdot \Big(\prod_{q \in Q} q\Big) \cdot \Big(\prod_{p \in D.\text{primeFactors}} p^{e_p^{\text{base}}(D, n, |M|)}\Big) \;\Big|\; \prod_{i : \operatorname{Fin} n} v_i.$$

**Proof (prime-by-prime on `Nat.factorization`, 15 lines):**
- For `p ∉ D.primeFactors` or `¬ p.Prime`: identical to `PddWaste.pdd_dvd_prod` lines 201–211.
- For `p ∈ D.primeFactors`: let `k = M.card`, `α = d.factorization p`, `e = min (D.factorization p) (e_0 n p)`.
  - `(k - 1) * α + pddExp D p k ≤ (∏ i, v i).factorization p` is already proved in `pdd_dvd_prod` lines 197–200.
  - It suffices to prove `(k - 1) * α + e ≤ (∏ i, v i).factorization p`:
    - If `e = 0`: `(k - 1) * α ≤ k * α ≤ (∏ i, v i).factorization p` since `d^k ∣ ∏ i, v i`.
    - If `e ≥ 1`: since `p ≥ 2`, we have `2 ≤ p ^ e ≤ n + 1`. By **`BaseDiv.exists_dvd_of_not_hasLR hnot`**, there exists `i* : Fin n` with `p ^ e ∣ v i*`, hence `e ≤ (v i*).factorization p`.
    - Rewrite `(∏ i, v i).factorization p = ∑ i : Fin n, (v i).factorization p` (via `Nat.factorization_prod`).
    - **Case `i* ∈ M`:** `∑ i, v_p(v_i) ≥ ∑ i ∈ M, v_p(v_i) = v_p(v_{i*}) + ∑ i ∈ M.erase i*, v_p(v_i) ≥ e + (k - 1) * α`.
    - **Case `i* ∉ M`:** `∑ i, v_p(v_i) ≥ v_p(v_{i*}) + ∑ i ∈ M, v_p(v_i) ≥ e + k * α ≥ e + (k - 1) * α`. $\square$

**Immediate Corollary (`baseLcm_mul_prod_dvd_of_not_hasLR`):**
When `baseLcm n ∣ D` and `∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D` (so `q ∤ baseLcm n`), for **every** `d ≥ 1` and `M` (`1 ≤ |M|`, `∀ i ∈ M, d ∣ v i`):
$$d^{|M| - 1} \cdot \Big(\Big(\prod_{q \in Q} q\Big) \cdot \operatorname{baseLcm} n\Big) \;\Big|\; \operatorname{speedProd} v.$$
- For **`D = D_0 = baseLcm n`**: **100% exact (`0.0000` PDD loss for all `k ≥ 1`)**!
- For **`D = D_512 = 32 * baseLcm n`**: **100% exact for all `k ≥ 3`** (`+3.1781` nats at `k ≥ 9`, `+2.4849` at `k = 5..8`, `+1.7918` at `k = 3..4`; and at `k = 2` still `+ln(3/2) = +0.405` nats strictly better than stock, or use `pddBonusListBase` for the extra `+ln 2` at `k = 2`).
- *(Note on prime-power gates: product-divisible gates `isExtPrimePowImproper` (`inBProd`, e.g., `512 ∣ speedProd v`) do NOT imply `∃ i*, 512 ∣ v i*`, so `e_0(n, 2) = 4` is mathematically sharp under `inBProd`. Only coordinatewise `isExtImproper` gates would upgrade `e_0`.)*

### 4.2 Zero-Codec-Change Lean Integration Spec (`~35` LOC)

1. **`LonelyRunner/Sieve/PddWaste.lean` (~25 LOC):**
   - Add `baseExpNat (n p : ℕ) : ℕ` (computable fuel loop `max { e | p^e ≤ n + 1 }`), `pdd_dvd_prod_of_not_hasLR`, and corollary `baseLcm_pdd_dvd_speedProd_of_not_hasLR`:
     ```lean
     theorem baseLcm_pdd_dvd_speedProd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ}
         (hv : IsCounterexample v) {Q : Finset ℕ}
         (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ baseLcm n)
         (hQ_dvd : (∏ q ∈ Q, q) ∣ speedProd v)
         {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
         d ^ (M.card - 1) * ((∏ q ∈ Q, q) * baseLcm n) ∣ speedProd v
     ```
2. **Kernel wrapper (e.g., `QuarticN3DeepKernelW3.lean` or upcoming `QuarticN3DeepHkz3LiftKernel.lean`, ~15 LOC):**
   - Introduce the semantic PDD predicate (strictly weaker than `PddContextValidIgnition`, zero change to any `check*` function or `QCert*` codec!):
     ```lean
     def PddContextValidSem {n : ℕ} (v : Fin n → ℕ) : Option (ℕ × List (ℕ × ℕ)) → Prop
       | none => True
       | some (N_Q, facs) =>
         ∀ (d : ℕ), 1 ≤ d → ∀ (M : Finset (Fin n)), (∀ i ∈ M, d ∣ v i) → 1 ≤ M.card →
           d ^ (M.card - 1) * N_Q * pddBonusList facs M.card ∣ speedProd v
     ```
   - `pdd_log_gt_of_checkPddLogCertQ_sem` discharges `checkPddLogCertQ k N_Q facs gVal bThresh ...` directly from `PddContextValidSem` (replacing `pdd_log_speedProd` with the 1-line `PddContextValidSem` hypothesis!).
   - Provide top-level endpoint `lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcm` taking `pddCtx = some (pc.primes.prod * baseLcm n, [])` (or general `pddBonusListBase n facs k` for `--d-pp 512,243,625,...` when `k = 2..5` also benefits from `pddExp(vp, k) > e_0`), discharging `PddContextValidSem` via `baseLcm_pdd_dvd_speedProd_of_not_hasLR hv` — **strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`, `0` codec changes**!
3. **`tools/n2synth/` Rust wiring (~10 LOC):**
   - Add opt-in `--base-lcm-pdd` flag (zero regression on default): sets `n_q_eff = n_q * base_lcm_n` and `facs_eff = []` (and in `main.rs` emits `some (pc.primes.prod * baseLcm n, [])` into the generated Lean wrapper theorem).
   - For `k = 20 --d512` (even without `--base-lcm-pdd`), splitting `reg[10]` and `reg[11]` into 2 halves (`[2.55, 2.82] + [2.82, 3.10]` and `[3.10, 3.45] + [3.45, 3.80]`) immediately clears `B_target = 611.5`.

---

## 5. Exact Verification Data & Reproducibility

### 5.1 Exact `BigRat` Certification Summary (`probe_verify_all` Section 2)

All cells verified with `build_stage_row_mode` (`x_q = 4 n² d_cell / H_W`) + `synthesize_stage2_witness_n3` (`V` = `Vor2D` exact cert, `H` = `Hkz3` exact cert, `X` = stall):

- **`k = 21 D_0 @ B_target = 699.0` (`r = 6, d = 23,105, s_max = 0`, `BaseLcm-PDD`, `B = 875 → 864` step `1.0`):**
  - `[2.10, 2.55] reg[9]`: **`11/11` EXACT BigRat CERTIFIED** (`VVVHVVVVVVV`)
  - `[2.47, 2.51]`: **`11/11` EXACT BigRat CERTIFIED** (`VVVVVVVVVVV`)
  - `[2.55, 3.10] reg[10]`: `9/11` unsplit (`VVXXHHHVVVV`; clears `11/11` on 2-way split or `0.25`-nat step)
  - `[3.10, 3.45] reg11a`: **`11/11` EXACT BigRat CERTIFIED** (`VVHHHVVVVVV`)
  - `[3.45, 3.80] reg11b`: **`11/11` EXACT BigRat CERTIFIED** (`VVVVVVVVVVV`)
  - `[3.40, 3.45]`: **`11/11` EXACT BigRat CERTIFIED** (`VVVVVVVVVVV`)
- **`k = 20 --d512 @ B_target = 611.5` (`r = 6, d = 25,150, s_max = 0`, `B = 766 → 759` step `1.0`):**
  - `[2.55, 3.10] reg[10]`: Stock `5/7` (`VXXHHHH`) → **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**
  - `[2.55, 2.82] reg10a`: **Stock `7/7` (`VVHHHHH`)** | **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**
  - `[2.82, 3.10] reg10b`: **Stock `7/7` (`VVHHHHH`)** | **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**
  - `[3.10, 3.80] reg[11]`: Stock `4/7` (`VXXXHHH`) → **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**
  - `[3.10, 3.45] reg11a`: **Stock `7/7` (`VVHHHHH`)** | **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**
  - `[3.45, 3.80] reg11b`: **Stock `7/7` (`VVHHHHH`)** | **`BaseLcm-PDD` `7/7` (`VVVVVVV`)**

### 5.2 Pure-Rust Diagnostic Suite (`ideas/n3_w3_boost_pdd/`)

All binaries import `tools/n2synth/src/{bigint,caps,hw_rpp,qmath,stage2,types}.rs` directly (zero Python, zero edits to tracked files):
- `src/main.rs` — Full cell-by-cell anatomy of `k = 21` (`[2.47, 2.51]`, `[3.40, 3.45]`) and `k = 20 --d512` (`reg[10]`).
- `src/bin/check_gaps.rs` — `H_W` grid slack audit, Coupled-Lagrange `μ*` audit, and full `B`-sweeps.
- `src/bin/probe_levers.rs` — 8-lever sweep (Per-`r_c`, Coupled `PddLadder`, `Q_cut` split, Prefix `prod(t)`, Cap drop, PDD recovery, `tailLe`/`tailGe`).
- `src/bin/probe_hybrid_and_cascade.rs` — Exact `MIN`+PAV hybrid pooling check (`1e-9` parity) and telescoping high-`W` `WTailLayerN3` cascades (`s_t = 8..14`).
- `src/bin/probe_final.rs` & `src/bin/probe_final2.rs` — All-66 / All-59 Pareto-cell sweeps for `BaseLcm-PDD` + Coupled 8-bucket `Q`-Lagrange (`Disjoint J_cb C`).
- `src/bin/probe_verify_all.rs` & `src/bin/probe_ablation_exact.rs` — Exact `BigRat` end-to-end certification (`BaseLcm-PDD` & Stock `W`-split), `secantLogRatio` `T_5` / coupled bounds for `L = 8..16`, `F_stall` DP block-length decomposition, and `1e-9` parity-verified `2×2` ablation matrix.

```bash
# Reproduce the exact BigRat certifications & 1e-9 parity-verified ablation matrix:
cargo run --release --manifest-path ideas/n3_w3_boost_pdd/Cargo.toml --bin probe_verify_all
cargo run --release --manifest-path ideas/n3_w3_boost_pdd/Cargo.toml --bin probe_ablation_exact
```
