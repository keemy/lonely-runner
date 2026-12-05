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
  - k = 21 p = 211 `[2,2,2,2,3]`: 16 survivors, **all tight**, so the ladders are gone in the explored part (ℓ = 32 alone did not clear them).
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
