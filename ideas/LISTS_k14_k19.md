# Screened prime lists for k = 14..19 — PAUSED at a clean handoff point (2026-12-03)

Goal: avoid the k = 13 surprise (greedy `primesTwelveDual` 17..283 was unusable; live list became 167..439)
by screening every candidate prime *before* a proof run, per `k`, for the method that will actually be used.

**State at handoff:** method + hard constraints + calibration done; screening driver `scripts/screen_lists.py`
written and smoke-tested (k = 13, output `ideas/lists/k13.jsonl`); **no k = 14..19 screening sweep has been run yet.**
Lean O (`LonelyRunner/Sieve/Orderly.lean`) was **never started** (the subagent hit model quota twice) — spec below.

> [!NOTE]
> For **k = 18 / 19** the low-prime floor is being screened in much more depth by the R18–R21 rounds
> (`ideas/R18_tight_orbit_and_floor.md`, `R19_floor_screens.md`, `R20_*`, `R21_runs.md`: W shift, `LR_SKIP_TIGHT`,
> ℓ = 32/64/96 chains, full trees). Read those before running this script at n = 17/18; this file's remaining value
> there is the exact `linPatterns` table and the k = 19 `p_max` warning.

## 1. Hard constraints (computed exactly)
The tight orbit `(1..n)` is improper at every level `ℓp` with `K ∤ ℓ` (`K = n+1`). So for each prime, either:
- **E-mode** (`rustEmptyLog`): a chain with `K | ℓ` must print `EMPTY`; or
- **B-mode** (`rustTightLog`, prime `K` only): a chain coprime to `K` must be tight-only, AND Lean needs
  `linPatterns p K = true` (Lemma 4.3 / Prop 4.4).

`linPatterns p K` evaluated exactly (Python mirror of `LinPatterns.lean`) for every prime ≤ 1025:

| K | proved threshold `p > K(K-1)` | extra passes below threshold | fails |
|---|---|---|---|
| 13 | 156 | 149, 151 | every prime ≤ 139 |
| 17 | 272 | 257, 263, 269, 271 | every prime ≤ 251 |
| 19 | 342 | 331, 337 (already shards) | every prime ≤ 317 |

No prime above the threshold fails. So B-mode is impossible below 257 (k = 17) and 331 (k = 19). E-mode there
needs a ×17 / ×19 lift (17^15 / 19^17, infeasible). The only other route for those small primes is the exact
criterion C(n,p) (`ideas/B_tightgen.c`, ~1e3 core-h per mid prime; no Lean theorem yet).

**k = 19 warning:** with only `p ≥ 331` usable, reaching `need = 761.85` (RR Tier A `781.12`) needs `p_max = 1097`.
That is above the solver's hard limit `p ≤ 1025`. So k = 19 **requires** small primes via C(n,p)/tightgen (plus a Lean or
rust-trust path for it) or a stronger bound. (At L₄ `788.84` it was 1103.)

Composite `K` (k = 14: 14, k = 15: 15, k = 16: 16, k = 18: 18): E-mode chains must contain the factors of `K`
(`[2,7]`, `[3,5]`, `[2,2,2,2]`, `[2,3,3]`, plus extras).

## 2. Best proved bounds to screen against (as of 2026-11-28; check BOUNDS.md for RelationRank Tier B updates)
| k | n | log B | source | baseLcm ln | need Σ ln p |
|---|---|---|---|---|---|
| 14 | 13 | 337.84 | DualCap+V2 (`ZonotopeAssembly`) | 12.80 | 325.04 |
| 15 | 14 | 411.05 | L₄ (`ZonotopeAssembly`) | 12.80 | 398.26 |
| 16 | 15 | 492.50 | L₄ | 13.49 | 479.01 |
| 17 | 16 | 574.44 | RelRank Tier A (`RelationRank`) | 16.32 | 558.12 |
| 18 | 17 | 673.30 | RelRank Tier A | 16.32 | 656.98 |
| 19 | 18 | 781.12 | RelRank Tier A | 19.27 | 761.85 |

## 3. Calibration findings
- **klift is a reliable FAIL detector where it finishes:** a sampled survivor is a concrete improper tuple. At k = 13
  `[2,2,2,2]` it agreed with full solves on all 5 primes tried: 139 and 151 tight-only (0 non-tight), 157 and 173 FAIL, 167 pass.
  4e6 probes take ~5 s at n = 12. With 20k probes it is too thin to trust.
- **k = 13 hindsight:** full solves show **139 and 151 are tight-only at `[2,2,2,2]`** (0.5 s each). 151 also passes
  `linPatterns`, and ln 151 = 5.02 > 4.78 (the deficit without 439). So `primesTwelveTrust` could have swapped 439 → 151
  (needs a `linPatterns 151 13` shard like `LinPatterns/P331.lean`). k = 13 is already proved; this is only a cost note.
- **Knuth (O4) level-1 node estimates** (200k probes; ~6–9e6 nodes/s on 8–12 M5 threads):

  | n \ p | 61 | 101 | 151 | 211 | 307 | 401 | 509 | 701 |
  |---|---|---|---|---|---|---|---|---|
  | 13 | 2.4e5 | 4.4e6 | 2.1e7 | 4.1e8 | 9.5e8 | 4.6e9 | 2.1e10 | 1.6e11 |
  | 15 | 3.9e4 | 3.7e7 | 3.9e8 | 6.2e9 | 4.9e10 | 2.9e11 | 5.8e11 | 3.6e12 |
  | 17 | 3.7e6 | 4.8e7 | 5.0e9 | 2.0e10 | 1.1e12 | 6.6e12 | 4.0e13 | 1.6e14 |

  Full screening solves (≤ ~5 min) are affordable up to about p ≈ 400 (n = 13), 211 (n = 15), 150–211 (n = 17).
- **klift blow-up at small p, large n:** n = 17 `[2,3,3]`: p = 61 ran > 10 h without finishing. p = 101 took 138 s and
  showed `lift_core_s ≈ 3e7` (≈ 8,400 core-h of lifts) with ~9e11 non-tight survivors, i.e. hopeless. p = 211 FAILs
  (~1e6 non-tight). p = 401 and 701 hit 0 leaves in 1e6 probes (no signal). The script now has `--klift-timeout`
  (default 600 s) and records `LIFTBLOWUP`.

## 4. How to resume (task 2: lists)
```
cd tools/solver && cargo build --release        # binary must exist
# k=14 (E, K=14):
python3 scripts/screen_lists.py --k 14 --mode E --chains "2,7;2,2,7;7,2;2,7,3" --max-p 520 --threads 12
# k=15 (E, K=15):
python3 scripts/screen_lists.py --k 15 --mode E --chains "3,5;5,3;3,5,2;2,3,5" --max-p 600 --threads 12
# k=16 (E, K=16):
python3 scripts/screen_lists.py --k 16 --mode E --chains "2,2,2,2;2,2,2,2,2;2,2,2,2,3" --max-p 700 --threads 12
# k=17 (B, K=17; below 257 is NOLP anyway):
python3 scripts/screen_lists.py --k 17 --mode B --chains "2,2;2,2,2;3,3;2,2,2,2" --min-p 257 --max-p 760 --threads 12
# k=18 / k=19: read R18–R21 first; then e.g.
python3 scripts/screen_lists.py --k 19 --mode B --chains "2,2;2,2,2;2,2,2,2" --min-p 331 --max-p 1021 --threads 12
```
Output is appended to `ideas/lists/k{k}.jsonl` and is resumable. Next step after the sweeps: a small list builder
that takes every non-FAIL prime, sorts by estimated cost per nat (`knuth_nodes / rate + lift_core_s / threads` over
`lnp`), and adds primes until Σ ln p ≥ need (+ ~0.3 margin). Then a `ScreenedLists.lean` with each list's threshold
theorem, following `flag_dual_v2_threshold_twelve_trust` (DualCap) / `flag_l4_threshold_*` (L₄) / `posInt_*_rr_of_primeDivs` (RR).
Screening runs use `LR_ORDERLY=4`. **They are not certificates.** Final rust-trust runs follow HANDOFF's rules.

## 5. Task 1 (Lean O) — DONE at the math level (2026-12-03): see `LonelyRunner/Sieve/Orderly.lean` and `ideas/ORDERLY_PROGRESS.md`. Original spec kept below.
New file `LonelyRunner/Sieve/Orderly.lean`. Do not edit `FastSieve.lean` (forbidden by `.cursor/rules`). Contents:
1. `foldP p x` (rust `fold_mod`), `modInvP p x := x^(p-2) % p`, and `copyAt p a j := fun i => foldP p (a i * modInvP p (a j))`.
   Lemmas: `foldP (c * foldP x) = foldP (c*x)`; `copyAt (copyAt a j) j' = copyAt a j'`; `copyAt a j j = 1`.
2. `exists_orderly_canonical_extImproper` (+ `isImproper` version), for **any** key into a linear order. If I_ext(n,ℓ,p) ≠ ∅,
   with p an odd prime and gcd(ℓ,p) = 1, then some improper u has folded residues in [1,(p-1)/2], one residue equal to 1, and is
   key-minimal among its copies (∀ j, key a ≤ key (copyAt a j)). Proof: pick j* minimizing key(copyAt T j*), scale by a unit mod ℓp
   with a·u_{j*} ≡ 1 (mod p) (`exists_unit_mul_mod_eq_one`, no condition mod ℓ = fix0 off), sign-flip to fold
   (as in `Symmetry.exists_canonical_improper`), then use orbit closure. Don't permute coordinates.
3. `no_extImproper_of_canonical_empty`: the interface form (searching only key-minimal covers containing 1 suffices).
4. Rust key `(ρ, σ, sorted)` with ρ = min rootRank, σ = min rank1 ρ. For key-minimal a, prove that O1 (`orderly_cut`), O3
   (`ensure_of` forbids), O4 (`o4_cut`, assuming the DFS invariant σ = rank1(acc[2])) never fire, and that LEAF accepts.
   All of these are order-theoretic corollaries of 2.
Rough size: 300–600 lines. This also justifies the `--orderly` k = 13 tight log at the math level (not the Rust code).
The current empirical evidence is 201 configs plus round 8 (with no `[2,2,2,2]` at n = 12 in that battery).

## Progress log
- 2026-11-28 05:10: claim added in HANDOFF.md; constraints computed.
- 2026-11-28 13:30: resumed after quota stop; knuth/klift calibration; `screen_lists.py` written.
- 2026-12-03 01:35: klift timeout added, smoke test on k = 13, this handoff written; claim released.
