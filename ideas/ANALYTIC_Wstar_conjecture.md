# ANALYTIC: the W* / no-ladder conjecture (from r29-floor §1)

**W\*.** Let N = n+1, d ≥ 2, R = {i : d | v_i} and E = {i : d ∤ v_i}.
If R ≠ ∅ and |E| < N/2, then v has a real-time witness.
If W* were true, it would kill every absorption/ladder family in one step.

## 1. Exact reformulation
Write r = |R| and e = |E|. Since r + e = N−1:

e < N/2 ⟺ 2e < r+e+1 ⟺ **e ≤ r**.

> **W\* ⟺ LRC holds for every speed vector in which some d ≥ 2 divides at least half of the speeds.**

This is a positive-density fragment of LRC, not a sieve-local statement.
- At n = 20 (k=21) with d=2, the class contains the tight vector (1..20): 10 even and 10 odd speeds, with loneliness exactly 1/21.
  So any proof has to be exact at the tight point.
- At n = 19 the d=2 class misses (1..19), but it contains u*-type and many near-tight vectors.

## 2. W* has zero slack, so no soft proof can work
Script `scratch/wstar.py` searches with exact interval arithmetic. It looks for vectors with n runners, gap 1/N, R ≠ ∅,
2e < N, and no witness.

- **N = n+1 (the real W\*):** 0 counterexamples for n ≤ 7 with max speed ≤ 16. This is expected, since LRC is known there.
- **N = n (one notch stronger): counterexamples exist.**

  | n | v | d | R | E |
  |---|---|---|---|---|
  | 6 | (2,5,6,8,10,11) | 2 | 2·(1,3,4,5) | {5,11}, e = 2 < 3 |
  | 7 | (1,2,3,4,5,6,14) | 2 | — | {1,3,5} |
  | 7 | (2,6,7,8,10,13,14) | 2 | — | {7,13} |

  At N = n−1 there are dozens more.
- These counterexamples satisfy every ingredient a "soft" proof would use:
  - (i) R's lonely set is 1/d-periodic and, by LRC(r), nonempty with slack;
  - (ii) e < N/2, so E's bad set has measure ≤ 2e/N < 1;
  - (iii) A.2-type shift counting.

  They fail only through low-height relations between E and R, e.g. 11 = 5+6 and 10 = 2·5.
- **Consequence:** any proof of W* must use the exact count r + e = N−1 (a full unit of LRC slack per E-runner).
  Measure, union-bound, equidistribution or periodicity arguments are provably not enough.
  This makes the floor job's diagnosis ("breaks on low-height relations") precise.

## 3. What is provable
- **e ≤ 1:** trivial. Shifting by j/d moves the single E runner by a nonzero multiple of g/d, and g/d ≤ 1/2.
- **Silver A.2 with no ceiling loss.** Suppose d = mN/2 is a multiple of N/2, and every E coordinate has gcd(v_i,d) | m.
  Then each E coordinate costs exactly m = 2d/N, and A.2 gives exactly "e < N/2 ⇒ witness".
  So **W\* is a theorem at levels d ∈ (N/2)Z**: d = 10, 20, 40, 140 at N=20, and d = 21, 63, 147 at N=21.
  This is why "N | ℓ" and ℓ = 140/147 work in the floor schedule, and the W rule already contains it.
  At dyadic d with N=20 the only failure is the ceiling ⌈2d/N⌉ > 2d/N.
- **New, but height-dependent: "large-E lemma".** It complements the floor job's small-E lemma.
  - R's lonely set at gap 1/N contains an interval J of length λ ≥ 2e/(N(r+1)·max R), by LRC(r) plus Lipschitz.
  - Each E runner x is bad on at most 2λ/N + 2/(Nx) of J.
  - So a witness exists if Σ_E 1/x_i < λ(N−2e)/2. For example, it is enough that every E speed exceeds
    N(r+1)·max R/(N−2e); at N=20, e=9 that is 110·max R.

  With small-E, W* can only fail when the E-speeds lie in a middle band. Heights are unknown in the sieve, so this is not a sieve rule.

## 4. The restricted case "R covers level 1 mod q"
Level-1 coverage is a mod-q condition, and it puts no constraint on real heights. Each such residue class contains lifts that
realise every low-height relation pattern of §2, so the restriction does not remove the obstruction.

A proof of the restricted W* would still prove LRC for every real vector in those classes. I found no argument that uses the
cover, and I don't expect one.

## 5. Verdict
- W* is open and about as hard as a substantial fragment of LRC. Do not plan around it, and do not use it in certificates.
- The lever it was supposed to give is already available from the ceiling-free A.2 levels (ℓ = 140 for k20, ℓ = 63/147 for k21),
  which is the floor job's schedule.
- If someone attacks W* anyway, the sharp target is d = 2, e = r = 10 at N = 21, the class that contains (1..20).
