# SPEED: fast odd ×c lifts (MRV lift at every prime step + SAT for hard final parents)

Author: math helper (r29-silver), 2026-12-06. Box evidence: `/workspace/lr-ideas/work/r29-silver/{notes.md,results.md,lift211/,oddlift/}`.
Status: diagnosed and measured on the box. **Priority 1.** This is the prerequisite for the per-prime odd levels
(ℓ = 140 for k20, 147 for k21) in `FLOOR_small_primes_k20_k21.md`. Complements `LR_DUALINH` (r29-bench), which speeds up the cover DFS;
this lever speeds up the lift chain.

## 1. Diagnosis: the "2900× at ℓ=140" hazard is not the final ×7 lift
r29-bench sample: k20 (n=19), p=211, `LR_SAMPLE=5:9`, `LR_SPLIT_DEPTH=2`, O4+DI10 config, 1 thread, bench binary.

| steps | ℓ | final step algorithm | result | time | lift_prunes |
|---|---|---|---|---|---|
| 2,2,5 | 20 | ×5 = `dom_dfs_prime_lift` (default) | EMPTY | **0.86 s** | — |
| 2,2,5 with `LR_DOM_LIFT=0` | 20 | ×5 = `coord_rec` | EMPTY | **186.6 s** | 2.24e10 |
| 2,2,5,7 | 140 | ×5 is *intermediate* → `coord_rec`; ×7 never reached | EMPTY | **200.9 s** | ≈2.2e10 |

- `lift_step_search` only uses the dom path when `is_last_step` holds (solver.rs, `if ctx.dom_lift && is_last_step && (5..=8)…`).
  Every non-final odd prime step falls back to `coord_rec`, a fixed-order brute force over c^n residues.
- `coord_rec` applies few_except/gcd (`check_div_obstruction`) only once a lift is complete.
  `dom_rec` has two things `coord_rec` lacks:
  - (a) a domain-level few_except lookahead: `can_non_div <= eff_max_e` kills a whole box;
  - (b) witness-MRV over grid times: it branches on the time with the fewest bad (coord, residue) options.
- Result: 217× on the identical computation, with zero survivors at level 20q either way.
  The ℓ=140 run only pays for the ×5 step as an intermediate step.

## 2. Change A: use the MRV lift at every prime step (est. 100–200× on the lift-bound primes)
1. Generalize `dom_dfs_prime_lift(ctx, lvl, c, q_old, v_parent, stats, stop, max_surv, deadline)` with a survivor sink:
   - add a parameter `step_idx: usize`, and a flag `last: bool`;
   - in `dom_rec`, at the `all_singletons` leaf, after the witness and `check_div_obstruction` checks pass:
     - if `last`, push the survivor as today;
     - otherwise call `lift_step_search(ctx, step_idx + 1, &u_full, &mut child_buf, stats, stop, max_surv, deadline)`,
       and if that returns false, propagate `Err`/`Ok(false)` the way the existing `coord_rec` does.
   - Thread `step_idx` and `last` through `dom_rec` (it is a nested fn, so add parameters).
2. In `lift_step_search`, drop `is_last_step` from the dom condition:
   `if ctx.dom_lift && (5..=8).contains(&c) && is_prime(c) && !q_old.is_multiple_of(c) && !fix0 { … }`.
   Keep the t13/u13 cached tight-orbit closures restricted to `is_last_step`.
3. **Canonical first_nz symmetry at intermediate levels.**
   - `dom_dfs_prime_lift` only explores lifts whose first non-c-divisible coordinate has residue ≡ 1 (mod c) (`one_mask`).
   - This stays sound when continuing to later levels. Scaling the whole vector by a unit U of Z/(L_final) with
     U ≡ 1 (mod q_old) and U ≡ r⁻¹ (mod c) maps every lift to a canonical one. It preserves witness-freeness at every
     level, as well as gcd, few_except and the divisibility patterns used by `check_div_obstruction` and W.
   - Before relying on it, check that every later-level rule (tight-orbit tests, wshift) is unit-scale invariant.
     If one is not, enumerate the c−1 scalings at intermediate steps (cost ×(c−1), still ≫ coord_rec).
4. **Do NOT extend dom to c = 3 yet.** I tried it (`LR_DOM3=1`, box `solver_b`).
   - On `solve 8 43 2,3` it drops the tight orbit (1..8): 14 → 13 unit orbits. On `7 31 3`, `7 37 2,3` and `8 41 3,5` it matched.
   - The likely cause is `few_except_max_e(n, 3)` or the domain few_except lookahead at the tight boundary. Find it before enabling.
   - c = 5/7 at intermediate steps was orbit-exact in every test (§2.7).
5. Optional, cheap: in `coord_rec`, add the same domain few_except lookahead (count coordinates that can still be
   non-divisible) at every recursion depth. It's a 10-line change and catches most of the gain even where dom is not used.
6. Test: `dom_lift mismatch` tests already exist (solver.rs ~8233–8263). Add the same for chains `2,2,5,7`, `3,7,7`,
   `2,5,7`, and compare survivors with `LR_DOM_LIFT=0` at small n (n=7..10).

7. **Measured with the prototype** (`SPEED_dom_mid.patch`, env `LR_DOM_MID=1`, on the r29-bench snapshot):

   | case | default | LR_DOM_MID=1 |
   |---|---|---|
   | k20 p=211 sample 5:9, steps 2,2,5,7 (ℓ=140), both EMPTY | 213.5 s, 2.24e10 lift prunes | **0.92 s**, 1.7e6 lift prunes (**232×**) |
   | `8 43 2,5,7` | 10.9 s | 5.1 s |

   Correctness:
   - Small chains (`6 23 5,7`, `6 29 2,5,7`, `7 31 5,7`, `7 37 2,5,7`, `8 41 5,7`, `8 43 2,5,7`, `9 53 5,7`) give identical EMPTY/SURVIVOR status.
   - For the 2,5,7 chains the survivor set is a subset of the default one with exactly 1/(c−1) of the elements (52 → 13, 16 → 4), and the unit orbits are identical.
   - That is the expected effect of the canonical first_nz representative being carried forward.
8. **k21 caveat (ℓ = 147 = 3·7·7).** k21 p=233 sample 0:9 stays slow even with DOM_MID (60 s caps):
   - `3` alone: SURVIVOR in 55 s via coord_rec (5.1e9 prunes).
   - `7`, `7,3`, `7,7,3`: stuck at cover node 11, with dom enumerating ~14M nodes of intermediate survivors.
   - Level-1 covers are abundant at p ≈ 233 for n = 20, and ℓ = 3 or 7 alone kills almost nothing. So the chain is enumeration-bound, not decision-bound.
   - Untested idea: decide ℓ = 147 directly from each level-1 parent with one SAT call over b_i ∈ Z/147, instead of enumerating intermediate levels. Use one-hot b_i or a (mod 3, mod 7, mod 49) factorisation. Use grid clauses per (j, s ∈ Z/147), plus few_except at each prime divisor, as a sound relaxation: UNSAT closes the parent; on SAT, block the model and re-check.
   - Until then, for k21 primes ≲ 300, prefer dyadic or 63-type levels where the floor table allows.

Expected effect: the lift cost at ℓ=140/147 collapses to ≈ the ℓ=20/21 cost plus the final step on the few level-20q
survivors. On the measured sample that is 200.9 s → ≈1 s.

**Schedule trick you can use today, with no code change.** Run the prime at the smallest sub-level first (ℓ1 = 20/28/35 for k20,
21/63 for k21). If that is EMPTY, the prime is closed at ℓ1 and the bigger level is unnecessary.
- The p=211 sample is EMPTY at ℓ=20 in 0.86 s.
- Survivors at ℓ1·c project into survivors at ℓ1 (a witness at level ℓ1q is a witness at ℓ1·c·q, and the final-level kills
  are residue-class-sound). So only the ℓ1 survivors need a final ×c, which is change B.

## 3. Change B: SAT for the final ×c lift on hard parents (measured 100–1000× vs dom on h0 parents)
The floor job saw dom_lift do ~5 covers per 150 s on the h0 ladder parents at chain "…7". Those parents have many partial
survivors, so MRV enumeration is slow. A CDCL solver decides them in milliseconds to seconds.

**Encoding** (prototype `oddlift_proto/sat2.py`, checker `oddlift_sat.py`, self-test 1500/1500 vs direct grid by r29-floor).
Let Q = ℓ·q (the parent level), c prime with c ∤ Q, and the lifted coordinate u_i = v_i + Q·b_i.
- Variables x[i][a], with i < n and a ∈ Z/c, meaning "u_i ≡ a (mod c) in the lifted residue sense used by `kalign`".
  Constraint: exactly one per i (pairwise AMO is fine for c ≤ 7).
- For each parent grid time j = 1..⌊Q/2⌋ (the sign symmetry j ↔ Q−j halves the work):
  - k_i(j) = kalign(v_i·j mod Q) = the unique k ∈ Z/c with ‖(c·t − kQ)/(cQ)‖ < 1/N, or None.
    It is unique because 1/c > 2/N.
  - For each s ∈ (Z/c)*, add the clause OR_{i : k_i(j) ≠ None} x[i][(−k_i(j)·s⁻¹) mod c].
    This says some runner is in the bad zone at the lifted time (j + sQ·…)/(cQ).
  - Dedupe identical clauses with a hash set. This removes ~10–30%.
- few_except: at most n − c coordinates with a = 0 (sequential counter).
- Symmetry breaking for a → λa, using the same unit-scaling argument as §2.3: z_0 = true; z_i ∧ x[i][0] → z_{i+1};
  z_i → ¬x[i][a] for a ≥ 2. So the first nonzero coordinate takes value 1.
- UNSAT means every lift is closed, which is sound because the model is a relaxation (grid + few_except are necessary for survival).
  SAT gives a candidate. Build u, run the existing full checks (`good4`, `check_div_obstruction`, `find_witness_from_chunk`, W).
  If they kill it, add a blocking clause and re-solve; otherwise push it as a survivor.

**Measured** (Python encode + CaDiCaL 1.5.3 via pysat, 1 thread):

| parent (floor h0 constructions) | c | verdict | clauses | encode | solve | conflicts |
|---|---|---|---|---|---|---|
| k20 p127 ℓ32 | 3 / 5 / 7 | SAT / SAT / UNSAT | 3.3k / 8.5k / 12.9k | 35–82 ms | 3 / 8 / 138 ms | 0 / 0 / 5.9k |
| k20 p139 ℓ32 | 7 | SAT | 14k | 107 ms | 14 ms | 0 |
| k21 p211 ℓ32 | 5 / 7 | SAT / UNSAT | 13.8k / 21k | 0.16 / 0.23 s | 17 / 249 ms | 0 / 6.2k |
| k21 p167 ℓ8 | 5 / 7 | UNSAT / UNSAT | 3.1k / 4.7k | 24 / 41 ms | 8 ms / 3.76 s | 263 / 166k |

- Verdicts equal r29-floor's.
- In Rust, the encoding is O(n·Q·c) integer work, about 1 ms.
- Solve time is the C++ CaDiCaL time shown.
- Things tried that did not help:
  - redundant all-different clauses at tight times: no tight times exist in the hard instances;
  - a thin-time hitting-set prefilter (`stage1.py`): undecided on every h0 parent.
- The hard UNSATs are global, so a real CDCL is needed.

**Implementation.**
- Crate options:
  - `cadical` (FFI, best speed; needs a C++ toolchain on the Mac, fine);
  - `varisat` or `splr` (pure Rust, ~2–5× slower on the hard UNSATs, still fine).
- New fn `sat_prime_lift(ctx, lvl, c, q_old, v_parent, stats, stop, max_surv, deadline) -> Result<bool, ()>`.
- Dispatch on the final step:
  1. run `dom_dfs_prime_lift` with a node budget (e.g. 2e5 `lift_checks`);
  2. if it runs out, call `sat_prime_lift` with a conflict budget of 1e6;
  3. if that runs out too, fall back to unbudgeted dom.
- Env `LR_SAT_LIFT=0|1`.
- Test: compare against `dom_dfs_prime_lift` on all survivors of `solve 12 61 2,2,5` / `2,2,7` and on the floor h0 parents.

## 4. Payoff
- r29-bench estimated that using 140/147 at ~2900× on all primes ≤ 300 would add ~1.3e7 (k20) / 5e7 (k21) core-h.
  Change A removes almost all of it.
- With A+B, the floor schedule's 14× (k20) / 31× (k21) (r29-bench's p^8.5–10 model) becomes usable.
- Effort: change A is ~1 day. Change B is 1–2 days.
