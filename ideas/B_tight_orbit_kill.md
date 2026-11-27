# Idea B: kill every lift of the tight orbit (1..n) at level (n+1)p without enumerating lifts

Status: **VALIDATED**; Lean algebraic glue **in** (`TightOrbit.lean`). **Lemma 4.3 `linPatterns` in.** **Assembly splice in** (`TightOrbitAssembly.lean`: CRT + `dvd_speedProd_nineteen_of_tight_stage`). **Stage-1 certificate in** (`FastSieve.fastTightOrbitChainSearch` + `FastCertChecker` soundness / `dvd_speedProd_*_of_tight_search`). Remaining for k=19: real `steps` (`p ≥ 331`), `tightgen`/drop for `p ≤ 317`, LRC1 orbit-leaf for `p ≥ 513`. k=11 is a rehearsal only.
* Published proof: Sungkawichai–Trakulthongchai, arXiv 2604.23906, Prop 4.1 / Lemma 4.3 / Prop 4.4.
* Hypotheses checked against the project's definitions.
* Rigorous computer checks of the underlying criterion at n = 4, 6, 10, 12, cross-checked against `lr-solver`.
* Composite n+1: the *criterion* can hold (checked at n+1 = 6, 8, 10, 12), but there is no Prop 4.1 analogue. At K = 18 it already **fails** at 19, 23, 29, 37, 41, 43, 47, 59, 61 (`PLAN_k18_k19.md` §3.5).

k=16/17 are claimed externally (Allikvere / Toner). **B is now mandatory for k=19** (`K = 19` prime, `19^17` lifts). k=18 has composite `K = 18`.

Lean (`TightOrbit.lean`, lake-built): `prop41`, CRT `tightPi` / `tightT` / `tightC`, `tight_lift_residue` / `hasTimeWitness_of_tightC`, `tight_lifts_extProper`, orbit normalisation `tight_orbit_extProper`. `linPatterns_of_mul_lt` (Lemma 4.3, constructive `r = ⌈a p / K⌉`) covers `p > (K-1)K`; K=19 extras 331, 337 are `native_decide` (`LinPatternsNineteen`). Fails every prime `≤ 317`. Assembly: `TightOrbitAssembly.no_extImproper_mul_of_tight_stage` / `dvd_speedProd_nineteen_of_tight_stage`. Stage-1: `fastTightOrbitChainSearch` (BitSet4, `p ≤ 509`) with soundness `fastTightOrbitChainSearch_sound`; drop-in gates still hardcoded to `[]` / `ell = 1` (not enough at n=18). Smoke `fastTightOrbitChainSearch_three_eleven`.

## 1. Why it matters

The tight tuple (1..n) has witness times only at t ∈ (1/(n+1))Z, so it is improper at every level ℓp with (n+1) ∤ ℓ
(HANDOFF.md: "`11 ∣ ell` is mandatory"). The solver therefore has to lift the surviving orbit through ×(n+1):

* k = 11 (n = 10): stage 2 = 11^9 ≈ 2.59e9 lifts per prime (Rust ~1–3 s; the Lean replay is far worse).
* **k = 19 (n = 18): 19^17 ≈ 5.5e21 lifts per survivor. Infeasible. B is a hard requirement for k = 19.**
* k = 17 was the same shape (`K = 17` prime); Toner closed it externally. k = 18 has composite `K = 18`.
* k = 16 (n = 15): n+1 = 16 = 2^4, so the forced lift is ×2 four times, which is cheap. Allikvere closed it externally.

## 2. Math (paper's k = our n; K := n+1; p prime, p ∤ K)

Let u ≡ (1,…,n) (mod p), u_i < Kp, and let u' := u mod K ∈ Z_K^n. For t = s/K + r/p (every t ∈ (1/(Kp))Z has this
form by CRT, i.e. time index `T = s·p + r·K mod Kp`):
`{t u_i} = { s u'_i / K + r i / p }`.

* **u' = 0:** K | all coordinates, so the gcd condition holds ⇒ proper.
* **u' has no zero coordinate:** s = 1, r = 0 (T = p) gives {t u_i} = u'_i/K ∈ [1/K, 1−1/K] ⇒ proper.
* **Otherwise (u' ∈ N_n: nonzero with a zero coordinate):** Criterion **C(n,p)**: there exist s ∈ Z_K, r ∈ Z_p with
  `s·u'_i + π_r(i) ∉ {0, K−1} (mod K)` for all i, where `π_r(i) = ⌊K·(r i mod p)/p⌋`.
  If C(n,p) holds, then `T u_i mod Kp = p·C_i + ρ_i` with `C_i ∈ {1..K−2}` and `0 ≤ ρ_i < p`. So `T u_i mod Kp ∈ [p, (K−1)p)`,
  i.e. distToInt ≥ 1/K ⇒ proper.

**Prop 4.1** (K odd prime): for every v ∈ N_n there are units s, r with `s v + r(1..n) ∈ {1..K−2}^n`.
Proof sketch (paper §4, polynomial method over F_K):
1. G = {m ∈ F_K^* : v_i + m i ≠ 0 ∀i}. |G| ≥ 1 because there are ≤ n−1 nonzero v_i, each killing one m.
2. If the claim fails, then for good m every s gives an i with s(v_i + m i) = −1, so V_m = {v_i + m i} = F_K^*.
3. Hence ∏(v_i + m i) = n! for m ∈ G, and = 0 for bad m. So P(X) = ∏(v_i i^{-1} + X) is the indicator of G on F_K^*, and
   P(0) = 0 (zero coordinate).
4. Q(X) = Σ_{m∈G} (1 − (X−m)^{K−1}) is also that indicator (Fermat), with deg ≤ n. P = Q because they agree on K points.
5. Leading coefficients: 1 = −|G| (mod K) ⇒ |G| = n ⇒ no bad m ⇒ v = 0, a contradiction.

**Lemma 4.3** (inclusion): if `r_n(Z/K) ⊆ r_n(Z/p)` (true for all p > nK by a gap argument, and checked directly for some
smaller p), then the linear patterns π = a·(1..n) used in Prop 4.1 are available at p, so C(n,p) holds.

## 3. Hypotheses vs. the project (checked)

* Paper Def 2.1 "gcd condition": gcd(ℓ, v_j : j ≠ i) > 1. Project `isProper` (Basic.lean): `gcd(gcdExcept v i, ℓ·p) ≠ 1`.
  These are the same for prime p (and the project's version is at least as permissive).
* Witness: the paper's t ∈ (1/(ℓp))Z with ‖t v_i‖ ≥ 1/(n+1) is exactly `hasTimeWitness ℓ p v` (integer T < ℓp,
  `distToInt (T v_i/(ℓp)) ≥ 1/(n+1)`).
* Extra in the project: the few-exception rule `hasFewExceptionPrime` with d = K. With d = K, `(2K−1)/(n+1)+1 = 2`, so any
  u' with between 1 and (K−1)/2 nonzero coordinates is **ext-proper automatically**. The criterion is only needed for u'
  with ≥ (K+1)/2 nonzeros. This noticeably lowers the p threshold (below).
* Paper Prop 4.4 needs only the inclusion of linear patterns, not p > n(n+1) itself. The paper also mentions
  103, 107, 109 (k = 10) and 149, 151 (k = 12). My inclusion check adds 101 for n = 10, and **257, 263, 269, 271 for
  n = 16**, so B holds at n = 16 for all p ≥ 257.

## 4. Validation (bot box)

Checker `B_tightgen.c` (this folder): exact DFS over u' ∈ Z_K^n. It uses bitsets of (s, pattern) pairs, a union-bound
prune, normalization of the first nonzero coordinate (unit scaling), and the gcd / few-exception exclusions. The
`tightdfs*` variants are the same with K prime. A Knuth tree-size estimator (`argv[4]` = samples) matched exact node
counts to 3 digits.

| n (K) | result (criterion C(n,p) with ext rule, all primes in range) |
|---|---|
| 4 (5) | fails 7, 11; **holds 13–23** |
| 6 (7) | fails 11; **holds 13–47** (without the ext rule: also fails 17) |
| 10 (11) | fails 13, 17, 19; **holds every prime 23–113** (without the ext rule fails up to 29); p > 110 by the paper |
| 12 (13) | fails 17, 19, 23; **holds every prime 29–157** (without the ext rule it still fails at 53!); p > 156 by the paper |
| 16 (17) | **holds for all p ≥ 257** (Prop 4.1 + inclusion, verified). 107 ≤ p ≤ 251 not yet exhaustive: ~1e11 DFS nodes per prime (~15 core-h each); 2e6 random dense samples per prime: 0 failures |

Random sampling is **not** reliable here. n = 12, p = 53 failed exhaustively (without the ext rule) after random tests
passed.

**Cross-check against `lr-solver`** (`solve n p K`, all survivors dumped, tested for membership in the tight orbit mod p):
* n = 4, p = 11: the criterion fails and the solver keeps **3** tight-orbit survivors.
* Every (n,p) where the criterion holds (n = 4: 13–23; n = 6: 13, 17, 19, 23, 29, 31) has **0** tight-orbit survivors.

**k = 11 consequence.** `primesTenFast` = [19, 31, 43, 53, 97, 103, …, 251]. The criterion kills the whole level-11
stage 2 for every prime except 19 (and `orbit-crt` at p = 19 needs the full ℓ = 176 grid anyway). Swapping 19 for a large
prime (e.g. 257, ln 257 = 5.55 > ln 19 = 2.94; margin then 0.93 − 2.94 + 5.55 > 0) gives a list with **no** ×11 lift
enumeration at all.

## 5. Lean plan

New file suggestion: `LonelyRunner/Sieve/TightOrbit.lean`. Reuse: `hasTimeWitness_tight_tuple`,
`le_distToInt_nat_div_iff`, `distToIntNat` (CompositeElim.lean ~567), `isExtImproper_comp_perm` / `_signFlip` /
`_unitScale` (CompositeElim 358–400), `isExtImproper_of_dvd_level` (505), `crt_lift_factors_extImproper` (517),
`dvd_speedProd_of_no_extImproper_prev` (ExtAssembly 75).

1. **`prop41`** (pure algebra, ZMod K, `[Fact K.Prime]`, `K ≠ 2`, n = K−1):
   `∀ v : Fin n → ZMod K, v ≠ 0 → (∃ i, v i = 0) → ∃ s r : (ZMod K)ˣ, ∀ i, s*v i + r*(i+1) ≠ 0 ∧ s*v i + r*(i+1) ≠ -1`.
   Mathlib pieces:
   * `ZMod.pow_card_sub_one_eq_one` (Fermat);
   * `Polynomial.eq_of_natDegree_lt_card_of_eval_eq` / `Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq` (P = Q);
   * `Polynomial.leadingCoeff` / `natDegree` of `∏ (X + C a)` (`Polynomial.natDegree_prod`, `monic_prod_of_monic`);
   * `Finset.prod` over `Finset.univ : Finset (ZMod K)ˣ` (`ZMod.prod_univ_units`, Wilson) for `∏ V_m = n!`, or just
     `Finset.prod_bij` with V_m = units.

   ≈ 250–400 lines. This is the only real math.
2. **`linPatterns p K : Bool`** — **in.** Zero-Mathlib def in `LinPatterns.lean`. Lemma 4.3 is `linPatterns_of_mul_lt`
   (`p > (K-1)K`, constructive `r = ⌈a p / K⌉`). K=19 extras 331, 337 are `native_decide` shards; barrel
   `linPatterns_nineteen`.
3. **`tight_lift_time` (Nat arithmetic):** if `u i % p = i+1`, `C := (s*(u i % K) + K*((r*(i+1))%p)/p) % K ∈ [1, K−2]`,
   T := (s*p + r*K) % (K*p), then `p ≤ (T*u i) % (K*p) < (K−1)*p`, so `1/K ≤ distToInt(T u_i/(Kp))`.
   Proof: `T u_i ≡ p·(s u'_i) + K·(r i) (mod Kp)` and `K·(r i mod p) = p·π + ρ`.
4. **`tight_lifts_extProper`:** for u with `u i < K*p`, `u i % p = i+1`, `isExtProper K p u`. Cases on `u % K`:
   * all zero ⇒ gcd;
   * none zero ⇒ T = p;
   * ≤ (K−1)/2 nonzero ⇒ `hasFewExceptionPrime` with d = K;
   * else `prop41` + `linPatterns` + step 3.

   Prime K uses prop41. For K = 11/13 with p < nK not covered by inclusion, use a verified DFS checker
   (`tightCritCheck n p : Bool` with a soundness lemma, `native_decide`: ~1–2e6 nodes for n = 10, 1.5–13e7 for n = 12).
5. **Orbit normalization `tight_orbit_extProper`:** if the residues mod p of u are a signed permutation of c·(1..n)
   (c ≠ 0 mod p), then u is ext-proper at level K. Apply `unitScale` with a ≡ c^{-1} (mod p), a ≡ 1 (mod K) (CRT, so
   coprime to Kp), then `signFlip` and `comp_perm` (all preserve ext-improperness), to reach `u i % p = i+1`. Then use
   step 4.
6. **Assembly per prime** — **in** (`TightOrbitAssembly.lean`).
   `no_extImproper_mul_of_tight_stage` / `dvd_speedProd_nineteen_of_tight_stage`:
   * Assume `isExtImproper (ell·K) p u`.
   * `crt_lift_factors_extImproper` gives ext-improper at `ell` and at `K`, equal residues mod p.
   * Stage-1 hypothesis: every ext-improper at `ell` is `inTightOrbit` (M1 still supplies this).
   * Step 5 at level `K` (`not_isExtImproper_of_inTightOrbit`) contradicts.
   * Conclude `p ∣ speedProd v` with combined level `ell·K` (no `K^{n-1}` enumeration).

   For k = 17: ℓ = 2^a·17, the stage-1 certificate at 2^a, and step 5 at 17 (prop41 + `linPatterns` for p ≥ 257).

## 6. Composite n+1 (new; relevant to k = 16 and to k = 12, 14, …)

§2 never used primality except inside Prop 4.1. For composite K, the criterion with s ∈ Z_K (all of it), excluding u'
killed by the gcd condition (some prime q | K divides all but ≤ 1 coordinate) or by few-exception primes q | K, checked
exhaustively with `B_tightgen.c`:

| n (K) | criterion fails at | holds at |
|---|---|---|
| 5 (6) | 7, 11, 13, 19 | **all other primes up to 400** (71 primes) |
| 7 (8) | 7, 11, 13, 17, 19 | **all other primes up to 400** |
| 9 (10) | 7, 11, 13, 17, 23 | **all other primes up to 400** |
| 11 (12) | ≤ 37 | **every prime 41–397** |
| 15 (16) | (exhaustive check is ~3e10 nodes per prime) | 2e6 / 1e6 / 3e5 random samples at p = 307 / 521 / 3607: 0 failures |

So for k = 16, the tight orbit's lifts to 16p are very likely all ext-proper for every relevant prime. No Prop 4.1
analogue is known for composite K (linear patterns alone fail, e.g. K = 8, 10), so a proof would be per-prime by
certificate. Since the ×2⁴ lifting is cheap anyway, this is optional for k = 16.

## 6b. Prior art / independent confirmation (online, round 2)

* Allikvere (arXiv 2609.02604) handles composite final levels for k = 14 / 15 (14 = 2·7, 15 = 3·5). His methods:
  * a per-prime level-14 fiber search with the same union bound used in `B_tightgen.c`;
  * a 3·5 factorisation plus the few-exception "shifting" argument.
* Munim Technologies (blog post 24 Nov 2026, repo `munimtechnologies/lonely-runner-16`, AI-generated and not
  human-checked) did a **prime-free** version for (1..14) at level 15 and (1..13) at level 14. They sandwich the failing
  lifts between two p-independent sets, give per-class "kill thresholds", and check exactly up to 2999. Results: every
  lift proper for all p ≥ 239 (resp. ≥ 199). This is the composite-K analogue of Lemma 4.3 and agrees with the
  composite-K table above.
* They also expect (1..15) to die at the binary levels for k = 16 and say they have queued that test. It matches §1:
  for k = 16 the tight-orbit step is cheap, and the level-1 cover search (idea A) is the real cost.

## 7. Commands
```
gcc -O3 -march=native -o tightgen ideas/B_tightgen.c
./tightgen 10 23 113          # n, p_lo, p_hi: exact check with ext rule (K = n+1)
./tightgen 12 29 157          # ~10–100 s per prime
./tightgen 7 9 400            # composite K = 8
./tightgen 16 251 251 20000   # 4th arg = Knuth samples: estimate tree size instead of solving
./tightgen 10 13 31 0 0       # 5th arg 0 = disable the few-exception (ext) rule
```

## 8. Open items (k = 18 / 19; k=16/17 B′ is obsolete)

* **k=19, `p ≥ 331`:** Lean engine + soundness are in. Fill real stage-1 `steps` (not `ell = 1`). BitSet4 covers 31 primes `331…509`. Generalize `dvd_speedProd_*_of_tight_search` off the empty list.
* **k=19, `p ≤ 317`:** `linPatterns` fails every such prime (58 of them). Exact `tightgen` or drop-and-replace from the top (~+1e7 core-h per replacement).
* **k=19, `p ≥ 513`:** BitSet4 fails closed (`half < 256`). LRC1 orbit-leaf replay (emptiness replay already exists), or a larger bitset. Solver tables go to `p ≤ 1025`.
* **k=18, composite K = 18:** Prop 4.1 N/A. Criterion already fails at 19, 23, 29, 37, 41, 43, 47, 59, 61. Drop those primes (priced in PLAN v2) or a combined-level criterion (`t = a/2^j + s/K + r/p`). Chains used with B must be coprime to 18.
* Combined-level criterion would also explain why p = 19 is empty at `ℓ = 176` for k = 11. Not implemented.
