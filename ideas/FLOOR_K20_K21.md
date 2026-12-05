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
