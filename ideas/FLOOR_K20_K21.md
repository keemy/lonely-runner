# Floor program for k = 20 / 21 (claim: Floor-k20-21)

Goal: make small primes (23..~211) usable at k = 20 (n = 19, K = 20) and k = 21 (n = 20, K = 21). The floor decides
~2.5–3.5× level-1 cost at k = 21 and whether p_max ≤ 1025 fits (see `GEOMETRY_BREAKTHROUGH_ANALYSIS.md` §6c).
Plan: (1) survivor census at small p, (2) classify families (2-adic / W near-misses?), (3) a family-level lemma
(sharper W / C.2-style), (4) Lean.

## Progress log
- 2026-12-05 09:40 — claim added; reading solver + screen_floor.py.
- 09:38 — added opt-in `LR_DUMP_SURV=<file>` hook to `lr-solver solve` (main.rs; prints every collected survivor as
  `n p ell v0,...`; no effect when unset). Rebuilt: md5 `593e3a61b4d18ca5e28f5f2706762fe4` (was `644a9622…`).
  Analyzer: `scripts/floor_census.py <dump> [--height]`.
- 09:39 — **First census, k = 20 (n = 19), ℓ = 16 (`[2,2,2,2]`), W on, O4+LEAF**: p = 211 and p = 127 both SURVIVOR
  (3000-survivor cap hit; 2992 non-tight-lift each). Structure (`ideas/floor/k20_l16.txt`):
  - **One dominant family: the "dyadic ladder".** Sorted 2-adic valuation profile is `(0, 0, 1, 2, 3, 4, 4, …, 4)`:
    two odd coordinates, one with v₂ = 1, one with v₂ = 2, one with v₂ = 3, and 14 coordinates ≡ 0 mod 16. p = 211: 2976/3000. p = 127: 1224 of
    them, plus close variants (`0,0,0,1,2,3,4…` 1008, `0,0,1,1,2,3,4…` 328).
  - It sits **exactly on the W boundary**: with `E_d` = coords not divisible by d, Toner's sum
    `S_d = Σ_{E_d} g_i⌈2d/(K g_i)⌉` equals `d` for d = 2, 4, 8 (W needs `S_d < d`), and is 18 vs 16 at d = 16.
    The bad shift sets `{j ∈ Z_d}` of the ladder runners (sizes 1, 1, 2, 4, …) can **exactly tile** Z_d, like the dyadic
    covering system {0 mod 2, 1 mod 4, 3 mod 8, 7 mod 8}. So these are *dyadic covering systems*, not near-tight vectors.
  - Mod p they look generic (min-height unit scaling 47–87 ≈ 0.37–0.41p). The remaining few are tight-orbit survivors.
- 09:45 — **k = 20 p = 211, deeper chains (150 s timeouts, so the trees did not finish):** ℓ = 32 `[2,2,2,2,2]` and ℓ = 48 `[2,2,2,2,3]`
  both collected only 32 survivors. **No dyadic ladders remain** in the explored part. What's left is 16 tight-orbit survivors
  plus 16 of a **tight variant: (1..19) with 18 replaced by 36** (mod-p min height 36; profile `(0×10, 1,1,1,1,2,2,2,3,4)`).
  Survivors are in `ideas/floor/k20_p211_chains.txt`.
  ⇒ Floor obstacles at k = 20 look like: (i) dyadic ladders, which die after one more ×2 at p = 211 (cheap); (ii) tight-type
  vectors (the tight orbit and variants like "18→36"), which survive every ℓ with 20 ∤ ℓ and need ×5 or a tight lemma.
- 09:48 — **Tight-variant census** (`scripts/tight_variants.py n r`: exact rational check of "no strictly lonely time"
  over all ≤ r replacements k → 2k or 3k in (1..n)):
  - n = 19 (k = 20): **exactly one variant, u* = (1..17, 19, 36), i.e. 18 → 36.** ML(u*) = 1/20 exactly.
  - n = 20 (k = 21): none with ≤ 2 replacements.
  - **IMPORTANT, beyond the floor:** u* is tight, so its orbit is improper at *every* level ℓp with 5 ∤ ℓ, for *every* prime p.
    The k = 20 composite-K tight-lift path (`is_tight_lift_mod_q` / `isTightLiftMod` / `rustTightLiftLog`,
    `hypTightH_20_of_trees`) only knows the standard orbit (1..19). So `tight_lift_only` can never be true at k = 20 unless
    the u* orbit is also handled. Needed: (a) the solver/Lean tight-lift predicate extended to "standard orbit OR u* orbit",
    and (b) an interval-model theorem for u* (generalize `CompositeTightOrbit.interval_model`, which is specific to (1..K)),
    **or** run ×5 lifts on the u* survivors only.
  - k = 20 p = 211 ℓ = 64 (150 s, unfinished): 64 survivors = 32 tight + 32 u*. Still no ladders.
- 16:23 — **Batch at ℓ = 32 (`[2,2,2,2,2]`, 120 s caps):**
  | k | p | result | dominant survivors |
  |---|---|---|---|
  | 20 | 151 | 16 survivors, all tight (unfinished) | tight orbit only |
  | 20 | 127 | ≥ 2000 | ladder `(0,0,1,2,3,4,5,…)` (1824) + variants |
  | 20 | 101 | ≥ 2000 | ladder `(0,0,1,2,3,4,4|5,…)` |
  | 21 | 211 ℓ=16 / ℓ=32 | ≥ 2000 / ≥ 2000 | ladder `(0,0,1,2,3,4,4…)` / `(0,0,1,2,3,4,5,…)` |
  | 21 | 127 | ≥ 2000 | ladder `(0,0,1,2,3,4,5,…)` + variants |
  **The dyadic ladder is THE floor family at k = 20/21.** It grows with each ×2: at ℓ = 2^m the profile is `(0,0,1,…,m−1, m,…)`.
  So doubling the 2-power alone may never clear it below ~211 (it cleared at k = 20 p = 211, but not at k = 21 p = 211).
  Why W can't fire: the union bound `S_d = Σ g⌈2d/(Kg)⌉` equals d for d ≤ 8 (exact dyadic tiling) and exceeds d for d ≥ 16.
  **Real-variable analysis (equality case d = 2):** with D = even coords and t0 in the D-lonely interval I
  (`|I| ≥ 2(1/(|D|+1) − δ)/max_D v`), the obstruction needs every odd runner to stay inside `N_0 ∪ N_{1/2}` along I.
  That forces `v_odd ≤ (n−1)/2 · max_D v`, which is a constraint, not a contradiction. So no easy W-sharpening is in sight.
  Next test: an odd lift (×3), which should break the dyadic tiling.
- 16:30 — **Odd lift ×3 (ℓ = 48, 120 s caps):**
  - k = 21 p = 211 `[2,2,2,2,3]`: 16 survivors, **all tight**, so the ladders are gone in the explored part (ℓ = 32 alone did not clear them). *(Erratum 2026-12-06: this 120 s capped run was incomplete and the "ℓ = 48 clean" inference is FALSE — an explicit `h = 0` absorption survivor with `|R| = 14` covering `Z_211^*` lifted to `0 mod 48` plus `E mod 48 = (1,1,2,4,8,16)` has 0 witnesses on `1/10128` and passes `few_except` and `W` at every `d | 48`, e.g. `v = [2352, 2160, 5376, 1920, 7200, 2784, 4224, 6384, 4464, 3024, 48, 3216, 5712, 9552, 1, 1057, 1058, 4, 6968, 9712]`; see `FLOOR_small_primes_k20_k21.md` §2 and `PLAN_k20_k21.md`.)*
  - k = 21 p = 127: `[2,2,2,2,3]` found 8 non-tight after only 2067 covers (slow: ×3 last). `[3,2,2,2,2]` hit the 2000 cap in 3.7 s:
    ladders `(0,0,1,2,3,4,…)` with ~7 coordinates prime to 3. **The ladders survive ℓ = 48 at p = 127.**
  - k = 20 p = 127 ℓ = 48: ≥ 1984 ladders. k = 20 p = 101 ℓ = 48: TIMEOUT.
  ⇒ With ×2/×3 lifting, the k = 20/21 floor sits around **150–211**. Below that the ladders are robust, so a ladder lemma would be needed.
  **Ladder mechanism** (from the CRT split T = s/2^m + r/p): coords ≡ 0 mod 2^m see only the level-1 time r. For every hole r
  of that "rest" subsystem, the m+1 ladder runners must cover all of Z_{2^m}, and their bad sets (each ≈ 2δ·2^m) tile it
  dyadically. It is a two-branch structure (Allikvere Prop 4.2 style): a near-cover by n−m−1 runners plus a dyadic tiling.
  No clean lemma found yet.
- 16:31 — **u* is a k = 20 blocker at EVERY prime (verified directly):** u* = (1..17,19,36) has **0 grid witnesses** at
  p = 941, 947, 211 for ℓ = 16, 32, 48, 64, and 8 witnesses once 20 | ℓ (ℓ = 20, 40, 80), exactly like the standard tight orbit.
  So k = 20 tight-lift-only runs (`--mode tight-lift`) can never pass while u* is unhandled. Fix options:
  (a) solver: let `is_tight_lift_mod_q` accept the u* orbit too (k = 20 only);
  (b) Lean: generalize `CompositeTightOrbit` §1 (`liftVec`, `DiagLift`, `interval_model`, …, hard-coded to base `(i+1)`) to an
      arbitrary tight base vector b, then build `HypTightH`-style certificates for b = u* at d = 4 and d = 5, and extend
      `isTightLiftMod` / `rustTightLiftLog` to the union of both orbits;
  (c) or pay ×5 lifts on the u* survivors only (what the tight-lift machinery was built to avoid).
  k = 21: no tight variant found with ≤ 2 replacements (k → 2k, 3k). Wider families are still unchecked.
- 18:03 — **Workstream 1 closure: `u*` Lean generalization + `d=2, 2→4` certificates + dyadic ladder analysis**
  - **Generalized-base Lean module (`LonelyRunner/Sieve/CompositeTightBase.lean`):**
    - Generalized §1–§2 of `CompositeTightOrbit.lean` to arbitrary positive `base : Fin K → ℕ`: `IsTightLiftBase`, `liftVecBase`, `WitnessFreeLiftBase`, `DiagLiftBase`, `HypTightHBase`, `witnessFreeLiftBase_congr`, `witnessFreeLiftBase_of_not_hasLR`, `witnessFreeLiftBase_of_dvd`, `floor_const_of_no_breakpoint_base`, `interval_model_base`, `tight_orbit_grid_of_H_base`, `tight_orbit_of_H_base`, `tight_lift_hasLR_of_H_base`, `tight_lift_hasLR_of_H_base_nat`, `tight_residue_int_hasLR_of_H_base`, `tight_residue_hasLR_of_H_base`, `tight_orbit_hasLR_of_H_base`.
    - Parameterized kernel checkers `checkTightStepTreeBase`, `checkTightCertTreeBase`, `checkTightMaskTreeBase` with soundness theorems `diagLiftBase_step_of_checkTightStepTreeBase`, `diagLiftBase_of_checkTightCertTreeBase`, `diagLiftBase_mul_of_stepTreesBase`, `diagLiftBase_of_checkTightMaskTreeBase`, `hypTightHBase_of_trees`, `hypTightHBase_of_two_trees`, `hypTightHBase_19_of_stepTrees`.
    - Defined `u19Base : Fin 19 → ℕ := ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,36]`, proved `u19Base_pos` and `u19Base_ndvd20` (`by decide`).
  - **Embedded `u19Base` certificates (`scripts/build_u19_tight_certs.py`):**
    - `u19Base` has `2640` breakpoint-free intervals in `[0, 1]` (`max q_req = 13681`).
    - **`d = 2`**: exact minimal `Q₀ = 2081`, 75-node `TightCertTree` (`certTree_u19_d2_2081`, theorem `diagLift_u19_2_ge2081`).
    - **`2 → 4` step lift**: minimal `Q₀ = 2081` on both branches (`j₀ = 0`: 75 nodes, `j₀ = 1`: 95 nodes; total 245 nodes; theorems `stepTrees_u19_2_4_2081_valid`, `diagLift_u19_4_ge2081`). (For reference, `TightMaskTree` at `d = 4` also closes at `Q₀ = 2081` in 215 nodes.)
    - **`d = 5` obstruction (both `u19Base` and standard `1..19`)**: across all rules (`3205` for `u19Base`, `2920` for `std19Base`), `min_fail = 6/19`, forcing `≥ 5^6 = 15,625` leaves in any raw `TightCertTree`. Even `TightMaskTree` aborts at the 10,000-node budget (`Q₀ = 10000`) and 3,000-node budget (`Q₀ = 20000` for `u19Base`). Thus `d = 5` stays outside `by decide` certificate trees (same wall as `CompositeTightOrbit` `1..19`); `hypTightH_u19_of_d5Tree` and `hasLR_u19Lift_of_H` expose the clean conditional bridge.
    - Verified `lake build LonelyRunner.Sieve.CompositeTightBase` with **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, and `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.
  - **Dyadic ladder quantitative analysis (`scripts/ladder_analysis.py` on `k20_l16.txt`, `k20_b.txt`, `k20_c.txt`, `k21_a.txt`, `k21_b.txt`):**
    - **Exact `Z_d` union covering vs Toner's `S_d`:**
      - On the dumped survivors themselves, for `d ∈ {2, 4, 8}` (`S_d = d`), `|D_d_wits| = 0` on `1/m_grid` except `k20 p=101 ℓ=32 d=2` (`4/1616` witnesses, `|union| = 2`). For `d = 16` (`S_{16} = 18` or `26`) and `d = 32` (`S_{32} = 40` or `56`), whenever `|D_d_wits| > 0`, `∑ |B_i| = 17..21` (`d = 16`) or `37..46` (`d = 32`) and `|⋃ B_i| = d` (exact covering with `1–6` overlaps). So exact modular `Z_d` covering cannot eliminate already-dumped ladder survivors.
      - On **random lifts** (`×2, ×3, ×5`, 100 trials per group): Toner's `S_d < d` (`W`) catches **0/100**, whereas exact `Z_d` union covering at `D_d`-witnesses `a / m_grid'` catches **100/100** (`other_grid = 0, surv = 0`).
    - **Why ladders die vs why they survive below `p = 151–211` (the `|D_ℓ_wits| = 0` escape channel):**
      - Exact branch-and-bound over all lifts (`×2`, `×3+W`, `×5+W`): whenever `|D_ℓ_wits| > 0` (`k20 p=101 ℓ=32`, `p=127 ℓ=16,32`, `p=211 ℓ=16`; `k21 p=127 ℓ=32,48`, `p=211 ℓ=16,32`), **100% of tested distinct ladders are completely killed** by `×2` (`50/50` or `20/20` in `11–59` nodes), `×3+W` (`5/5` in `49–145` nodes), and `×5+W` (`5/5` in `335–1237` nodes).
      - However, `88.9%–97.3%` of the `ℓ = 32` ladder projections mod `16p` (`232/261` at `k20 p=101`, `515/547` at `k20 p=127`, `238/259` at `k21 p=127`, `576/592` at `k21 p=211`) have **`|D_16_wits| = 0`**: the `13–15` coordinates in `D_16` cover all of `Z_p` on `1/p`!
      - In `k20_c.txt` (`k = 20, p = 127, ℓ = 48`), all `9` distinct `mod-(16·127)` ladder projections have `|D_16_wits| = 0`, and all `200/200` sampled `ℓ = 48` ladders have **`|D_48_wits| = 0`**. On those `|D_ℓ_wits| = 0` ladders, **`×2` kills 0/50 (`50/50` survive)** and **`×5+W` kills 0/5 (`5/5` survive)** because keeping `~13` coordinates `≡ 0 (mod c)` preserves `|D_{cℓ}_wits| = 0` while keeping `|E_c| > few_except(19, c)` (`2` for `c=3`, `4` for `c=5`) and `S_d ≥ d`.
    - **Floor / lemma conclusion:** No purely modular (`mod d`) sharpening of `W` kills dyadic ladders, nor does any short `×2 / ×3 / ×5` chain close `p ≤ 127` while `|D_16_wits| = 0` exists. Closing below `p = 151` (`k=20`, `[2,2,2,2,2]`) or `p = 211` (`k=21`, `[2,2,2,2,3]`) without higher-level lifting would require a **real-time subsystem lemma** on `D_16` (`13–15` runners with gap `1/(n+1)`): either `D_16` has a real-time witness `t₀` where `⋃_{E_16} B_i(t₀) ≠ Z_16`, or `D_16` itself has no real-time lonely time (contradicting LRC on `≤ 15` injective runners).
- **Workstream D2 — Continuous real-time analysis of `|D_16_wits| = 0` dyadic ladders (`scripts/ladder_realtime_analysis.py`):**
  - Tested **100%** of distinct `|D_16_wits| = 0` ladder survivors (and `mod-16p` projections / signed canonical reps `min(v_i, q - v_i)`) across `k = 20, p = 127` (`ℓ = 16`: `160` full / `160` mod-`16p`; `ℓ = 32`: `1184` / `515`; `ℓ = 48`: `1984` / `9`) and `k = 21, p = 211` (`ℓ = 16`: `1480` / `1480`; `ℓ = 32`: `1152` / `576`; note `k21_b.txt` at `p = 211, ℓ = 48` has `0` ladders):
    - **`D_16` continuous lonely intervals `R_{D_16} ⊂ [0, 1)` (`||r · (v_i/16)|| ≥ 1/K`) always exist off the `1/p` grid (`100.0%`):**
      - `k = 20, p = 127`: `226` intervals (`meas = 0.1780`, `max_w = 0.002719`) at `ℓ = 16`, `344–520` (`meas = 0.1330–0.1984`, `max_w ≤ 0.002441`) at `ℓ = 32`, `810–876` (`meas = 0.2034–0.2290`, `max_w = 0.001656`) at `ℓ = 48`.
      - `k = 21, p = 211`: `394` intervals (`meas = 0.2070`, `max_w = 0.003175`) at `ℓ = 16`, `900` (`meas = 0.1971`, `max_w = 0.001454`) at `ℓ = 32`.
      - Why `|D_16_wits| = 0`: every `D_16` lonely interval is strictly narrower than `1/p` (`0.007874` at `p = 127`, `0.004739` at `p = 211`), slipping between `1/p` grid points (`1p` hits `= 0`), even though `R_{D_16}` contains tiny-denominator rationals (`simplest_r` denom `9–19` at `k = 20`, `6–13` at `k = 21`).
    - **CRT real-time witnesses `t = (s + r₀)/16` (`s ∈ Z_16`) invalidate 100% of unlifted/projected vectors on `ℝ/ℤ`:**
      - Across all `R_{D_16}` midpoints, **`100.0%`** of full vectors (`160/160`, `1184/1184`, `1984/1984`, `1480/1480`, `1152/1152`), `mod-16p` projections (`160/160`, `515/515`, `9/9`, `1480/1480`, `576/576`), and signed reps have uncovered shifts `s ∈ Z_16` (`min_covered_s ∈ {1, 2, 3}` out of `16`, and `99.63%–100.00%` of all `R_{D_16}` midpoints leave an uncovered `s`; only rare `1/(2p)` points at `ℓ = 32` cover all `16`).
      - Exact full-vector interval intersection (`100`-vector sample per group): **`100/100`** in all 5 groups have genuine real-time lonely intervals (`2366–12466` intervals, `meas = 0.0765–0.1305`), with minimal rational witness denominators `min_Q = 9–29` (medians `13–19`, e.g. `1/9`, `1/13`, `1/17`, `1/19` off the `1/(ℓp)` grid).
    - **Obstruction verdict for dyadic-ladder lifts `u ≡ v (mod q)`:**
      - *Bounded/fixed `D_16`*: If `D_16` stays unlifted (`R_{D_16}(u) = R_{D_16}(v)`), `E_16` cannot cover `R_{D_16}(v)` for moderate `E_16` lifts: sweeping `u_4 = v_4 + m·q` (`m = 0..1999`) for the `v_2 = 3` (`g = 8`) runner hits at most `24.4%–34.5%` of `R_{D_16}` midpoints with the necessary condition `||r·(u_4/8)|| < 2/K`.
      - *Arbitrary lifts `u ≡ v (mod q)`*: **Does NOT yield a height-free modular obstruction.** First, existence of `R_{D_16}(u) ≠ ∅` for arbitrary `u_{D_16}` requires LRC on `13–15` runners (beyond proved `k ≤ 7`), and lifting `D_16` shifts `R_{D_16}(u)` (tested on `×2`-lifted survivors: `5/5` still keep `R_{D_16}(u) ≠ ∅` and real-time witnesses `min_Q = 9–15`). Second, at any single `r₀`, `E_16` has covering capacity `∑ w_cost = 18 ≥ 16` (`|E_16| = 5`) or `20 ≥ 16` (`|E_16| = 6`), and lifting `m_i·q` tunes `(r₀·u_i/16) mod 1` (and kills small `Q ∤ q` witnesses by making `Q | u_i`). Thus continuous `D_16` gaps eliminate `v` itself (and moderate fixed-`D_16` lifts) on `ℝ/ℤ`, but closing arbitrary lifts below `p = 151–211` still needs higher-level lifting or a height-coupled lemma.
